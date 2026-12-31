module

public import Asymptotic
import Mathlib.Data.Finsupp.Encodable

/-! The subsequence formulation of Proposition 3.2.
Here a block of length L+1 starts at paper index n+1. The selection
decides every polynomial in the joint tuple (y,z), independently
of the Laurent monomials, the costs and the space of relations. -/
@[expose] public noncomputable section
namespace FloorProduct
open Filter Finset Module Real Asymptotics
open FloorRigidity FloorRigidity.Adelic

variable {L h : ℕ} {A : Base} {T : ℕ → ℕ} {z : ℕ → Fin h → ℤ}
  {e : Profile h} {c : Fin h → ℤ} {i₀ : Fin h} {σ : ℕ → ℕ} {F : Ultrafilter ℕ}

/-- Every test in a countable family is eventually constant on one
strictly increasing subsequence. The ultrafilter supplies choices
for the finite initial lists of tests. -/
theorem select_tests {ι : Type} [Nonempty ι] [Countable ι] (P : ι → ℕ → Prop) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ i,
      (∀ᶠ m in atTop, P i (τ m)) ∨ ∀ᶠ m in atTop, ¬ P i (τ m) := by
  obtain ⟨f, hf⟩ := exists_surjective_nat ι
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  let Q := fun i ↦ ∀ᶠ n in U.toFilter, P i n
  have fixed (i) : ∀ᶠ n in U.toFilter, P i n ↔ Q i := by
    rcases U.em (P i) with hp | hn
    · exact hp.mono fun _ h ↦ iff_of_true h hp
    · exact hn.mono fun _ h ↦ iff_of_false h (fun hp ↦ (hn.and hp).exists.elim
        fun _ hx ↦ hx.1 hx.2)
  have step (k b : ℕ) : ∃ n, b < n ∧ ∀ j ∈ range k, P (f j) n ↔ Q (f j) :=
    (((eventually_gt_atTop b).filter_mono hU).and
      ((eventually_all_finset (range k)).mpr fun j _ ↦ fixed (f j))).exists
  choose pick hnext using step
  let τ : ℕ → ℕ := Nat.rec (motive := fun _ ↦ ℕ) 0 fun k b ↦ pick (k+1) b
  refine ⟨τ, strictMono_nat_of_lt_succ fun k ↦ (hnext (k+1) (τ k)).1, ?_⟩
  intro i
  obtain ⟨j, rfl⟩ := hf i
  have ht : ∀ᶠ k in atTop, P (f j) (τ k) ↔ Q (f j) := by
    filter_upwards [eventually_gt_atTop j] with k hk
    cases k with
    | zero => omega
    | succ k => exact (hnext (k+1) (τ k)).2 j (mem_range.mpr hk)
  by_cases hq : Q (f j)
  · exact Or.inl (ht.mono fun _ h ↦ h.mpr hq)
  · exact Or.inr (ht.mono fun _ h ↦ mt h.mp hq)

def jointPoint (A : Base) (T : ℕ → ℕ) (z : ℕ → Fin h → ℤ) (L n : ℕ) :
    Fin L ⊕ Fin h → ℚ :=
  Sum.elim (blockPoint A T L n) (fun i ↦ z n i)

/-- The zero test in §3 for all rational polynomials in the joint tuple. -/
def Selected (A : Base) (T : ℕ → ℕ) (z : ℕ → Fin h → ℤ) (L : ℕ) (σ : ℕ → ℕ) : Prop :=
  ∀ p : MvPolynomial (Fin L ⊕ Fin h) ℚ,
    (∀ᶠ m in atTop, MvPolynomial.eval (jointPoint A T z L (σ m)) p = 0) ∨
     ∀ᶠ m in atTop, MvPolynomial.eval (jointPoint A T z L (σ m)) p ≠ 0

theorem exists_selected (A : Base) (T : ℕ → ℕ) (z : ℕ → Fin h → ℤ) (L : ℕ)
    (σ : ℕ → ℕ) : ∃ τ : ℕ → ℕ, StrictMono τ ∧ Selected A T z L (σ ∘ τ) := by
  let : Countable (MvPolynomial (Fin L ⊕ Fin h) ℚ) :=
    Function.Injective.countable AddMonoidAlgebra.coeff_injective
  exact select_tests (fun p : MvPolynomial (Fin L ⊕ Fin h) ℚ ↦ fun m ↦
    MvPolynomial.eval (jointPoint A T z L (σ m)) p = 0)

/-- The paper's module of eventual relations, viewed as a set of rows. -/
def eventualRows (A : Base) (T : ℕ → ℕ) (z : ℕ → Fin h → ℤ) (L : ℕ) (σ : ℕ → ℕ) :
    Set (Fin h → Polys L) :=
  {g | ∀ᶠ m in atTop, ∑ i, MvPolynomial.eval (blockPoint A T L (σ m)) (g i) *
    (z (σ m) i : ℚ) = 0}

/-- Coordinates of the annihilator of the K-span of the eventual rows. -/
def selectedSpace (A : Base) (T : ℕ → ℕ) (z : ℕ → Fin h → ℤ) (L : ℕ) (σ : ℕ → ℕ) :
    Submodule (Functions L) (Fin h → Functions L) :=
  (Submodule.span (Functions L) (vectorCast '' eventualRows A T z L σ)).dualAnnihilator.map
    (Pi.basisFun (Functions L) (Fin h)).dualBasis.equivFun.toLinearMap

theorem Selected.mem_iff (hs : Selected A T z L σ) (hF : F.toFilter ≤ Filter.map σ atTop)
    (g : Fin h → Polys L) :
    g ∈ eventualRows A T z L σ ↔ polynomialRelation A T F z g := by
  let p : MvPolynomial (Fin L ⊕ Fin h) ℚ :=
    ∑ i, MvPolynomial.rename Sum.inl (g i) * MvPolynomial.X (Sum.inr i)
  have he (n : ℕ) : MvPolynomial.eval (jointPoint A T z L n) p =
      ∑ i, MvPolynomial.eval (blockPoint A T L n) (g i) * (z n i : ℚ) := by
    simp only [p, map_sum, map_mul, MvPolynomial.eval_rename, MvPolynomial.eval_X]
    rfl
  constructor
  · intro hg
    apply Filter.Eventually.filter_mono hF
    rw [eventually_map]
    exact hg
  · intro hg
    have hp := hs p
    simp_rw [he] at hp
    rcases hp with hz | hn
    · exact hz
    · have hu : ∀ᶠ n in Filter.map σ atTop,
          ∑ i, MvPolynomial.eval (blockPoint A T L n) (g i) * (z n i : ℚ) ≠ 0 := by
        rw [eventually_map]
        exact hn
      obtain ⟨_, hy, hx⟩ := (hg.and (hu.filter_mono hF)).exists
      exact (hx hy).elim

/-- The K-span introduces no new polynomial relations on this subsequence. -/
theorem Selected.saturated (hs : Selected A T z L σ) (hσ : StrictMono σ)
    (hT : ∀ n, 0 < T n) (ht : SmallError ((A.a : ℝ)/A.b) T) (g : Fin h → Polys L) :
    vectorCast g ∈ Submodule.span (Functions L) (vectorCast '' eventualRows A T z L σ) ↔
      g ∈ eventualRows A T z L σ := by
  obtain ⟨F, hF⟩ := Ultrafilter.exists_le (Filter.map σ atTop)
  have he : eventualRows A T z L σ = {g : Fin h → Polys L | polynomialRelation A T F z g} :=
    Set.ext (hs.mem_iff hF)
  rw [he, span_relations A (hF.trans hσ.tendsto_atTop) hT ht z L]
  exact mem_relations A (hF.trans hσ.tendsto_atTop) hT ht z g

theorem Selected.space_eq (hs : Selected A T z L σ) (hσ : StrictMono σ)
    (hF : F.toFilter ≤ Filter.map σ atTop) (hT : ∀ n, 0 < T n)
    (ht : SmallError ((A.a : ℝ)/A.b) T) :
    selectedSpace A T z L σ = orthogonalSpace A (hF.trans hσ.tendsto_atTop) hT ht z L := by
  have he : eventualRows A T z L σ = {g : Fin h → Polys L | polynomialRelation A T F z g} :=
    Set.ext (hs.mem_iff hF)
  rw [selectedSpace, he, span_relations A (hF.trans hσ.tendsto_atTop) hT ht z L, orthogonalSpace]

/-- The logarithmic upper bound (3.4) in Proposition 3.2. At a zero there is no
restriction, in accordance with the convention log 0 = −∞. -/
def rowBound (A : Base) (σ : ℕ → ℕ) (x : ℕ → ℚ) (b : ℤ) : Prop :=
  ∃ ε : ℕ → ℝ, ε =o[atTop] (fun m ↦ scale (σ m) * rate A) ∧
    ∀ᶠ m in atTop, x (σ m) ≠ 0 →
      log |(x (σ m) : ℝ)| ≤ b * (scale (σ m) * rate A) + ε m

theorem rowBound.realRate {x : ℕ → ℚ} {b : ℤ} (hx : rowBound A σ x b)
    (hF : F.toFilter ≤ Filter.map σ atTop) : RealRate A F x b := by
  obtain ⟨ε, he, hh⟩ := hx
  intro δ hδ
  apply Filter.Eventually.filter_mono hF
  rw [eventually_map]
  have ha : 0 < rate A := A.rate_pos
  filter_upwards [hh, he.def (div_pos hδ ha)] with m hm hb
  intro hn
  have hM : 0 ≤ scale (σ m) * rate A := mul_nonneg (Nat.cast_nonneg _) ha.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hM] at hb
  rw [av_none]
  refine (hm hn).trans ((add_le_add le_rfl ((le_abs_self _).trans hb)).trans_eq ?_)
  field_simp

/-- Coordinates of the transformed vector, with any distinguished index. -/
def blockRow (A : Base) (T : ℕ → ℕ) (L : ℕ) (z : ℕ → Fin h → ℤ)
    (e : Profile h) (i₀ i : Fin h) : ℕ → ℚ :=
  if i = i₀ then transformed A T L z e i₀ else fun n ↦ z n i

/-- Proposition 3.2 on *any* subsequence satisfying the joint zero
test. Both the hypotheses and the resulting space use ordinary tails. -/
theorem Rank.selected_block_bound (hL : 1 ≤ L) (hT : ∀ n, 0 < T n)
    (ht : SmallError ((A.a : ℝ)/A.b) T) (hσ : StrictMono σ)
    (hs : Selected A T z (L+1) σ) (hne : ∀ᶠ m in atTop, z (σ m) ≠ 0)
    (hh : (fun m ↦ log (height (z (σ m)))) =O[atTop] (fun m ↦ scale (σ m) * rate A))
    (hr : ∀ i, rowBound A σ (blockRow A T L z e i₀ i) (c i)) :
    let V := selectedSpace A T z (L+1) σ
    1 ≤ finrank (Functions (L+1)) V ∧
      0 ≤ (Geometry.system e L i₀).gap (fun i ↦ (c i : ℝ)) V := by
  obtain ⟨F, hF⟩ := Ultrafilter.exists_le (Filter.map σ atTop)
  have hh' : (fun n ↦ log (height (z n))) =O[Filter.map σ atTop] (fun n ↦ scale n * rate A) :=
    isBigO_map.mpr hh
  have hz : ∀ᶠ n in Filter.map σ atTop, z n ≠ 0 := eventually_map.mpr hne
  rw [hs.space_eq hσ hF hT ht]
  refine Rank.asymptotic_block_bound hL (hF.trans hσ.tendsto_atTop) hT ht
    (hz.filter_mono hF) (hh'.mono hF) ?_ ?_
  · simpa [blockRow] using (hr i₀).realRate hF
  · intro i hi
    simpa only [blockRow, ite_eq_right hi] using (hr i).realRate hF

/-- From any initial subsequence on which the estimates hold, choose a
further subsequence and obtain the conclusion for its eventual rows. -/
theorem Rank.subsequence_block_bound (hL : 1 ≤ L) (hT : ∀ n, 0 < T n)
    (ht : SmallError ((A.a : ℝ)/A.b) T) (hσ : StrictMono σ)
    (hne : ∀ᶠ m in atTop, z (σ m) ≠ 0)
    (hh : (fun m ↦ log (height (z (σ m)))) =O[atTop] (fun m ↦ scale (σ m) * rate A))
    (hr : ∀ i, rowBound A σ (blockRow A T L z e i₀ i) (c i)) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ Selected A T z (L+1) (σ ∘ τ) ∧
      let V := selectedSpace A T z (L+1) (σ ∘ τ)
      1 ≤ finrank (Functions (L+1)) V ∧
        0 ≤ (Geometry.system e L i₀).gap (fun i ↦ (c i : ℝ)) V := by
  obtain ⟨τ, hτ, hs⟩ := exists_selected A T z (L+1) σ
  have htau := hτ.tendsto_atTop
  refine ⟨τ, hτ, hs, Rank.selected_block_bound hL hT ht (hσ.comp hτ) hs
    (htau.eventually hne) (hh.comp_tendsto htau) ?_⟩
  intro i
  obtain ⟨ε, he, hu⟩ := hr i
  exact ⟨ε ∘ τ, he.comp_tendsto htau, htau.eventually hu⟩

end FloorProduct
