module

public import RankFree
public import Concrete

/-! The concrete orthogonal space in the arithmetic comparison. The
projection estimates are required only for nonzero relation spaces:
the full-dimensional case follows from the test with no deletions. -/

@[expose] public section
noncomputable section
namespace FloorProduct
open Filter Finset Module FloorRigidity MinorSystem Geometry

/-- Reduction for the regular profile to the projected polynomial
kernels at the two kinds of places and the first non-invariant pivot. -/
theorem finite_of_projections {h : ℕ} {T : ℕ → ℕ} {e : Fin h → ℤ}
    (A : Base) (hT : ∀ n, 0 < T n) (ht : SmallError ((A.a : ℝ) / A.b) T) {k : ℕ}
    (hh : 2 ≤ h) (hk : MinGap e k)
    (hproj : ∀ L ≥ 1, ∀ i₀ c (U : Ultrafilter ℕ) (hu : U.toFilter ≤ atTop)
      (B : ℝ) (w : ℕ → Fin h → ℤ),
      (∀ᶠ n in U.toFilter, integerBounds A T L (regular e) i₀ c B n (w n)) →
      relations A hu hT ht w (L+1) ≠ ⊥ →
      let V := orthogonalSpace A hu hT ht w (L+1)
      Rank.ProjectionEstimates A U T w L (regular e) i₀ c B (finrank (Functions (L+1)) V)
        ((system (regular e) L i₀).gap (fun i ↦ (c i : ℝ)) V))
    (hdiff : ∀ L ≥ 1, ∀ i₀ c V j, ¬ Stable (connection (regular e) L j) V →
      (∀ l < j, Stable (connection (regular e) L l) V) →
      (system (regular e) L i₀).ExteriorData c V (connection (regular e) L j) j.val) :
    BoxEstimate T e ∧ FiniteEstimate T e k := by
  suffices hb : BoxEstimate T e from ⟨hb,hb.finite hT hk⟩
  have ha : 1 < (A.a : ℝ) / A.b :=
    (one_lt_div (by exact_mod_cast A.b_pos : (0 : ℝ) < A.b)).mpr (by exact_mod_cast A.larger)
  by_contra hf
  obtain ⟨L,hL,i₀,c,hsum,hpos,hcost,hsol⟩ := ((eventually_ge_atTop 1).and
    (failing_block (A.b_pos.trans A.larger) A.b_pos ha hT ht (by omega) hf)).exists
  obtain ⟨U,hu,B,w,hw⟩ := select_block A hsol
  have hrel : relations A hu hT ht w (L+1) ≠ ⊥ := by
    intro hempty
    have hn := Rank.free_bound hL hu hT ht hempty hw
    rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at hsum
    nlinarith [show (2:ℝ) ≤ h by exact_mod_cast hh]
  let V := orthogonalSpace A hu hT ht w (L+1)
  let M := system (regular e) L i₀
  have hv : V ≠ ⊥ := orthogonalSpace_nonzero A hu hT ht w _ (hw.mono fun _ h ↦ h.1)
  have hlo : 0 ≤ M.gap (fun i ↦ (c i : ℝ)) V :=
    Rank.projection_bound hL hT hu ht hw (hproj L hL i₀ c U hu B w hw hrel)
  let c' := fun i ↦ (c i : ℝ) + h + 1
  have hp (i) (hi : i ≠ i₀) : 0 ≤ c' i := by
    have : 0 ≤ c i := hpos i hi
    unfold c'
    positivity
  have hs := M.rank_step (connection (regular e) L) hcost hsum.le hp
    (fun W h ↦ M.invariant_of_constant (by positivity) (by
      have hd := constant_data (regular e) L W i₀ h
      rw [show regular e L L = e by funext i; simp [regular]] at hd
      exact hd))
    (fun W j hn hp ↦ M.differential_of_exterior (hdiff L hL i₀ c' W j hn hp))
  have hr (W : Submodule (Functions (L+1)) (Fin h → Functions (L+1))) :
      finrank (Functions (L+1)) W ≤ h := by
    simpa [Module.finrank_pi] using W.finrank_le
  apply shift_contradiction hr (M.bounded c') hs V
    (Submodule.one_le_finrank_iff.mpr hv) (ω := (h:ℝ)+1) (by linarith [Nat.cast_nonneg (α := ℝ) h])
  have he : c' = fun i ↦ (c i : ℝ) + (h+1 : ℝ) := by funext i; exact add_assoc _ _ _
  change _ ≤ M.gap c' V
  rw [he, M.shift (fun i ↦ (c i : ℝ))]
  exact le_add_of_nonneg_left hlo

end FloorProduct
