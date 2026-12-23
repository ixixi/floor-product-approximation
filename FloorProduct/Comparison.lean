module

public import FloorProduct.Block
public import FloorProduct.Minors

/-! Comparison for the minor arrays in §§3–4. The adelic package supplies
the arithmetic inequality and the two geometric bounds. -/
@[expose] public section
noncomputable section
open Module Finset Filter
namespace FloorProduct

/-- The nonzero transformed minors, their orders and the degree of the
original primitive array. In particular the last field is the assertion
about minimum order used for boundedness in §4. -/
structure MinorSystem (K : Type*) [Field K] (h : ℕ) where
  supp : Submodule K (Fin h → K) → Finset (Finset (Fin h))
  ord : Submodule K (Fin h → K) → Finset (Fin h) → ℝ
  degree : Submodule K (Fin h → K) → ℝ
  size : ∀ V, ∀ I ∈ supp V, I.card = finrank K V
  pivot : ∀ V, ∃ I ∈ supp V, ord V I ≤ degree V

namespace MinorSystem

variable {K : Type*} [Field K] {h L : ℕ} (M : MinorSystem K h)
  {c : Fin h → ℝ} {e : Fin h → ℤ} {i₀ : Fin h}

theorem nonempty (V : Submodule K (Fin h → K)) : (M.supp V).Nonempty := by
  obtain ⟨I, hI, _⟩ := M.pivot V
  exact ⟨I, hI⟩

def weight (c : Fin h → ℝ) (V : Submodule K (Fin h → K)) :=
  (M.supp V).inf' (M.nonempty V) fun I ↦ M.ord V I + ∑ i ∈ I, c i

def gap (c : Fin h → ℝ) (V : Submodule K (Fin h → K)) :=
  M.weight c V - M.degree V

theorem shift (c : Fin h → ℝ) (V : Submodule K (Fin h → K)) (ω : ℝ) :
    M.gap (fun i ↦ c i + ω) V = M.gap c V + finrank K V * ω := by
  have he (I) (hi : I ∈ M.supp V) :
      M.ord V I + (∑ i ∈ I, (c i + ω)) =
        (M.ord V I + ∑ i ∈ I, c i) + finrank K V * ω := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, M.size V I hi, add_assoc]
  unfold gap weight
  apply le_antisymm
  · obtain ⟨I, hi, hm⟩ := exists_mem_eq_inf' (M.nonempty V)
      (fun I ↦ M.ord V I + ∑ i ∈ I, c i)
    rw [hm]
    have := inf'_le (fun I ↦ M.ord V I + ∑ i ∈ I, (c i + ω)) hi
    linarith [he I hi]
  · obtain ⟨I, hi, hm⟩ := exists_mem_eq_inf' (M.nonempty V)
      (fun I ↦ M.ord V I + ∑ i ∈ I, (c i + ω))
    rw [hm]
    have := inf'_le (fun I ↦ M.ord V I + ∑ i ∈ I, c i) hi
    linarith [he I hi]

theorem bounded (c : Fin h → ℝ) (V : Submodule K (Fin h → K)) :
    M.gap c V ≤ ∑ i, |c i| := by
  obtain ⟨I, hi, h⟩ := M.pivot V
  have hb : (∑ i ∈ I, c i) ≤ ∑ i, |c i| :=
    (sum_le_sum fun i _ ↦ le_abs_self (c i)).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ ↦ abs_nonneg (c i))
  unfold gap weight
  linarith [inf'_le (fun I ↦ M.ord V I + ∑ i ∈ I, c i) hi]

/-- Data needed from the constant matrix of an invariant space. -/
def InvariantData (e : Fin h → ℤ) (i₀ : Fin h) (Q : ℝ) (V : Submodule K (Fin h → K)) : Prop :=
  (∃ I ∈ M.supp V, i₀ ∈ I ∧ M.ord V I ≤ M.degree V) ∨
  ∃ v : Fin h → Fin (finrank K V) → ℚ, (∑ i, v i) = 0 ∧
    (∀ B, ColumnBasis v univ B → i₀ ∉ B → B ∈ M.supp V ∧ M.ord V B = 0) ∧
    ∀ U W, ColumnBasis v univ U → ColumnBasis v univ W →
      Q * ((∑ i ∈ U, (e i : ℝ)) - ∑ i ∈ W, (e i : ℝ)) ≤ M.degree V

theorem invariant_bound {V : Submodule K (Fin h → K)} {Q : ℝ}
    (hdata : M.InvariantData e i₀ Q V)
    (hcost : BlockCosts e c i₀ Q) (hs : ∑ i, c i ≤ 0) (hp : ∀ i, i ≠ i₀ → 0 ≤ c i) :
    M.gap c V ≤ 0 := by
  unfold gap weight
  apply sub_nonpos.mpr
  rcases hdata with ⟨I, hi, h₀, hu⟩ | ⟨v, hz, hm, hd⟩
  · refine (inf'_le _ hi).trans (add_le_of_le_of_nonpos hu ?_)
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun i _ h ↦ hp i (by rintro rfl; contradiction)).trans hs
  · obtain ⟨B, U, W, hB, hU, hW, hi, hc⟩ := invariant_bases hcost hz
    obtain ⟨hb, ho⟩ := hm B hB hi
    refine (inf'_le _ hb).trans ?_
    rw [ho, zero_add]
    exact hc.trans (hd U W hU hW)

/-- The three inequalities for the factor of the tensor of primitive
minors, evaluated on the two actual neighboring spaces. -/
def DifferentialData (c : Fin h → ℝ) (V : Submodule K (Fin h → K))
    (D : Connection K (Fin h → K)) (q : ℝ) : Prop :=
  ∃ d o : ℝ, d + M.degree (D.lower V) + M.degree (D.upper V) ≤ 2 * M.degree V ∧
    (D.loss V : ℝ) * (q-1) ≤ d - o ∧
    2 * M.weight c V - (D.loss V : ℝ) * q ≤ o + M.weight c (D.lower V) + M.weight c (D.upper V)

def Stable (D : Connection K (Fin h → K)) (V : Submodule K (Fin h → K)) : Prop :=
  ∀ x ∈ V, D.act x ∈ V

/-- Select the first non-invariant variable, then use the dimension and
order calculations. -/
theorem rank_step (D : Fin (L+1) → Connection K (Fin h → K))
    (hcost : BlockCosts e c i₀ ((3 : ℝ)^L)) (hs : ∑ i, c i ≤ 0) (hp : ∀ i, i ≠ i₀ → 0 ≤ c i)
    (hinv : ∀ V, (∀ j, Stable (D j) V) → M.InvariantData e i₀ ((3 : ℝ)^L) V)
    (hdiff : ∀ V j, ¬ Stable (D j) V → (∀ k < j, Stable (D k) V) →
      M.DifferentialData c V (D j) ((3 : ℝ)^j.val)) :
    RankStep (fun V : Submodule K (Fin h → K) ↦ finrank K V) (M.gap c) := by
  classical
  intro V hv
  have hh : (univ.filter fun j ↦ ¬ Stable (D j) V).Nonempty := by
    by_contra! he
    apply hv.not_ge
    refine M.invariant_bound (hinv V ?_) hcost hs hp
    intro j
    by_contra hj
    have : j ∈ univ.filter fun i ↦ ¬ Stable (D i) V := mem_filter.mpr ⟨mem_univ _, hj⟩
    simp [he] at this
  obtain ⟨j, hj, hm⟩ := exists_min_image _ id hh
  have hn := (mem_filter.mp hj).2
  obtain ⟨d, o, h₁, h₂, h₃⟩ := hdiff V j hn (by
    intro k hk
    by_contra h
    exact hk.not_ge (hm k (mem_filter.mpr ⟨mem_univ _, h⟩)))
  unfold Stable at hn
  push Not at hn
  exact ⟨_, _, _, (D j).loss_pos V hn, (D j).dim_lower V, (D j).dim_upper V,
    differential_loss h₁ h₂ h₃⟩

end MinorSystem

open MinorSystem

/-- Conditional direct assertion. The input labelled hlow is the arithmetic
comparison of Proposition 3.2. The two remaining geometric inputs describe
the invariant pivots and the three inequalities of the exterior calculation.
None of these inputs is an assumption about the desired coefficient estimate. -/
theorem box_of_minor_estimates {a b h : ℕ} {e : Fin h → ℤ} {T : ℕ → ℕ}
    (ha : 0 < a) (hb : 0 < b) (hA : 1 < (a : ℝ) / b)
    (hT : ∀ n, 0 < T n) (ht : SmallError ((a : ℝ) / b) T) (hh : 2 ≤ h)
    {K : ℕ → Type*} [∀ L, Field (K L)]
    (M : ∀ L, Fin h → MinorSystem (K L) h)
    (D : ∀ L, Fin (L+1) → Connection (K L) (Fin h → K L))
    (hlow : ∀ L ≥ 1, ∀ i₀ c, BlockSolution ((a : ℝ) / b) T e L i₀ c →
      ∃ V ≠ ⊥, 0 ≤ (M L i₀).gap (fun i ↦ (c i : ℝ)) V)
    (hinv : ∀ L ≥ 1, ∀ i₀ V, (∀ j, Stable (D L j) V) →
      (M L i₀).InvariantData e i₀ ((3 : ℝ)^L) V)
    (hdiff : ∀ L ≥ 1, ∀ i₀ c V j, ¬ Stable (D L j) V → (∀ k < j, Stable (D L k) V) →
      (M L i₀).DifferentialData c V (D L j) ((3 : ℝ)^j.val)) :
    BoxEstimate T e := by
  by_contra hf
  obtain ⟨L, hL, i₀, c, hsum, hpos, hcost, hsol⟩ := ((eventually_ge_atTop 1).and
    (failing_block ha hb hA hT ht (by omega) hf)).exists
  obtain ⟨V, hv, hlo⟩ := hlow L hL i₀ c hsol
  let c' := fun i ↦ (c i : ℝ) + h + 1
  have hp (i) (hi : i ≠ i₀) : 0 ≤ c' i := by
    have : 0 ≤ c i := hpos i hi
    unfold c'
    positivity
  have hs := (M L i₀).rank_step (D L) hcost hsum.le hp
    (hinv L hL i₀) (hdiff L hL i₀ c')
  have hr (W : Submodule (K L) (Fin h → K L)) : finrank (K L) W ≤ h := by
    simpa [Module.finrank_pi] using W.finrank_le
  apply shift_contradiction hr ((M L i₀).bounded c') hs V
    (Submodule.one_le_finrank_iff.mpr hv) (ω := (h : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) h])
  have he : c' = fun i ↦ (c i : ℝ) + (h + 1 : ℝ) := by funext i; exact add_assoc _ _ _
  change _ ≤ (M L i₀).gap c' V
  rw [he, (M L i₀).shift (fun i ↦ (c i : ℝ))]
  exact le_add_of_nonneg_left hlo

end FloorProduct
