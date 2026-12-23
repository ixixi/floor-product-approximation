module

public import FloorProduct.VaryingBlock
public import FloorProduct.Exterior

/-! The varying-exponent corollary of §5 under the block comparison of
§3 and the constant and exterior data of §4. The field and connections
may depend on the block. Only separated arrays enter the three inputs. -/

@[expose] public section
noncomputable section
namespace FloorProduct.Varying
open Filter Finset Module MinorSystem

/-- The fixed-block comparison applies to the Laurent monomials defined
by w. For the invariant calculation we need only the final exponent
column of w. The gaps in all earlier columns are available to construct
the earlier pivots required by ExteriorData. -/
theorem limit_of_minor_estimates {a b h : ℕ} {T : ℕ → ℕ} {u : Fin h → ℕ → ℤ}
    (ha : 0 < a) (hb : 0 < b) (hA : 1 < (a:ℝ)/b)
    (hT : ∀ n, 0 < T n) (ht : SmallError ((a:ℝ)/b) T) (hh : 2 ≤ h)
    (hu : Bounded u) (hg : Gaps u)
    {K : ℕ → Type*} [∀ L, Field (K L)]
    (M : ∀ L, (Fin h → Fin (L+1) → ℤ) → Fin h → MinorSystem (K L) h)
    (D : ∀ L, (Fin h → Fin (L+1) → ℤ) → Fin (L+1) → Connection (K L) (Fin h → K L))
    (hlow : ∀ L ≥ 1, ∀ w, Separated w → ∀ i₀ c, BlockSolution ((a:ℝ)/b) T w i₀ c →
      ∃ V ≠ ⊥, 0 ≤ (M L w i₀).gap (fun i ↦ (c i : ℝ)) V)
    (hinv : ∀ L ≥ 1, ∀ w, Separated w → ∀ i₀ V, (∀ j, Stable (D L w j) V) →
      (M L w i₀).ConstantData (last w) i₀ ((3:ℝ)^L) V)
    (hdiff : ∀ L ≥ 1, ∀ w, Separated w → ∀ i₀ c V j, ¬ Stable (D L w j) V →
      (∀ k < j, Stable (D L w k) V) → (M L w i₀).ExteriorData c V (D L w j) j.val) :
    BoxEstimate ((a:ℝ)/b) T u ∧ FiniteEstimate ((a:ℝ)/b) T u ∧ LimitEstimate ((a:ℝ)/b) T u := by
  suffices hb' : BoxEstimate ((a:ℝ)/b) T u by
    have hf := hb'.finite hA hh hg
    exact ⟨hb',hf,transfer hA hT ht hu hf⟩
  by_contra hf
  obtain ⟨L,hL,w,i₀,c,hw,hsum,hpos,hcost,hsol⟩ := ((eventually_ge_atTop 1).and
    (failing_block ha hb hA hT ht (by omega) hu hg hf)).exists
  obtain ⟨V,hv,hlo⟩ := hlow L hL w hw i₀ c hsol
  let c' := fun i ↦ (c i : ℝ) + h + 1
  have hp (i) (hi : i ≠ i₀) : 0 ≤ c' i := by
    have : 0 ≤ c i := hpos i hi
    unfold c'
    positivity
  have hs := (M L w i₀).rank_step (D L w) hcost hsum.le hp
    (fun W h ↦ (M L w i₀).invariant_of_constant (by positivity) (hinv L hL w hw i₀ W h))
    (fun W j hn hp ↦ (M L w i₀).differential_of_exterior (hdiff L hL w hw i₀ c' W j hn hp))
  have hr (W : Submodule (K L) (Fin h → K L)) : finrank (K L) W ≤ h := by
    simpa [Module.finrank_pi] using W.finrank_le
  apply shift_contradiction hr ((M L w i₀).bounded c') hs V
    (Submodule.one_le_finrank_iff.mpr hv) (ω := (h : ℝ)+1) (by linarith [Nat.cast_nonneg (α := ℝ) h])
  have he : c' = fun i ↦ (c i : ℝ) + (h+1 : ℝ) := by funext i; exact add_assoc _ _ _
  change _ ≤ (M L w i₀).gap c' V
  rw [he, (M L w i₀).shift (fun i ↦ (c i : ℝ))]
  exact le_add_of_nonneg_left hlo

variable {A : ℝ} {T : ℕ → ℕ} {h : ℕ} {u : Fin h → ℕ → ℤ}

/-- Use the scale of the last included factor for both the coefficient
widths and the multiplicative lower bound. -/
theorem BoxEstimate.last_scale (hb : BoxEstimate A T u) (hA : 1 < A)
    (μ : Fin h → ℝ) (hμ : ∀ i, 0 ≤ μ i) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, Region (fun i ↦ u i n) μ → ∀ x : Fin h → ℤ,
      1 ≤ height x → (∀ i, |(x i : ℝ)| ≤ target A n ^ μ i) →
      target A n ^ (-η) ≤ weight x (fun i ↦ partialProd A T (u i) (n+1)) := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (hb μ hμ (η/3) (by positivity))]
    with n hn
  have hs (r : ℝ) : target A (n+1) ^ (r / 3) = target A n ^ r := by
    rw [target_cube, ← Real.rpow_natCast_mul (zero_le_one.trans (target_one hA n))]
    push_cast
    congr 1
    ring
  intro hr x hx h
  rw [← hs (-η), neg_div]
  refine hn hr x hx (fun i ↦ ?_)
  rw [hs]
  exact h i

/-- The threshold works simultaneously for every possible value of
the minimum gap in the last column, including gaps larger than two. -/
theorem BoxEstimate.current_gap (hb : BoxEstimate A T u) (hA : 1 < A) (hu : Bounded u)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ k, MinGap (fun i ↦ u i n) k → ∀ x : Fin h → ℤ,
      1 ≤ height x → height x ≤ target A n ^ ((k:ℝ) - ε) →
      target A n ^ (-η) ≤ weight x (fun i ↦ partialProd A T (u i) (n+1)) := by
  obtain ⟨E,hE⟩ := hu
  let m (k : ℕ) := max 0 ((k:ℝ)-ε)
  have h : ∀ᶠ n in atTop, ∀ k ∈ range (2*E+1),
      Region (fun i ↦ u i n) (fun _ ↦ m k) → ∀ x : Fin h → ℤ,
      1 ≤ height x → (∀ i, |(x i : ℝ)| ≤ target A n ^ m k) →
      target A n ^ (-η) ≤ weight x (fun i ↦ partialProd A T (u i) (n+1)) :=
    (eventually_all_finset _).mpr fun k _ ↦
      hb.last_scale hA (fun _ ↦ m k) (fun _ ↦ le_max_left _ _) hη
  filter_upwards [h] with n hn
  intro k hk x hx hcap
  obtain ⟨i,j,_,hij⟩ := hk.2.2
  dsimp only at hij
  have hmem : k ∈ range (2*E+1) := by
    have hi := hE i n
    have hj := hE j n
    exact mem_range.mpr (by omega)
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk.1
  have hm : m k < k := max_lt hk' (by linarith)
  refine hn k hmem (hk.region hm) x hx (fun i ↦ (coeff_le x i).trans (hcap.trans ?_))
  exact Real.rpow_le_rpow_of_exponent_le (target_one hA n) (le_max_right _ _)

end FloorProduct.Varying
