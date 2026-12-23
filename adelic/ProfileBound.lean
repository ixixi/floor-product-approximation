module

public import Pivots

/-! Proposition 4.1. Earlier exponent columns enter only through the
separation used in the corrected derivative rows. The block costs
depend solely on the last exponent column. -/
@[expose] public section
noncomputable section
namespace FloorProduct.Geometry
open Module

variable {h L k : ℕ} {i₀ : Fin h} {c : Fin h → ℝ}

/-- The rank bound for the actual primitive array of any subspace.
The first L columns may vary independently, in either exponent order. -/
theorem profile_bound (e : Profile h)
    (hk : ∀ l : Fin (L+1), l < Fin.last L → ∀ i t : Fin h, i ≠ t →
      2 ≤ |e L l.val i - e L l.val t|)
    (hc : BlockCosts (e L L) c i₀ ((3 : ℝ)^L))
    (hs : ∑ i, c i ≤ 0) (hp : ∀ i, i ≠ i₀ → 0 ≤ c i)
    (V : Submodule (Functions (L+1)) (Fin h → Functions (L+1))) :
    let r := finrank (Functions (L+1)) V
    (system e L i₀).gap c V ≤ (r : ℝ) * (h - (r : ℝ)) / 2 := by
  have hr (W : Submodule (Functions (L+1)) (Fin h → Functions (L+1))) :
      finrank (Functions (L+1)) W ≤ h := by
    simpa [Module.finrank_pi] using W.finrank_le
  refine rank_bound hr ((system e L i₀).bounded c) ?_ V
  refine (system e L i₀).rank_step (connection e L) hc hs hp ?_ ?_
  · intro W hW
    exact (system e L i₀).invariant_of_constant (by positivity) (constant_data e L W i₀ hW)
  · intro W j _ hW
    exact (system e L i₀).differential_of_exterior
      (exterior_data W i₀ c j (fun l hl ↦ hk l (hl.trans_le (Fin.le_last j))) hW)

/-- For the fixed product, the earlier exponent differences are doubled. -/
theorem regular_bound {e : Fin h → ℤ} (hk : MinGap e k)
    (hc : BlockCosts e c i₀ ((3 : ℝ)^L))
    (hs : ∑ i, c i ≤ 0) (hp : ∀ i, i ≠ i₀ → 0 ≤ c i)
    (V : Submodule (Functions (L+1)) (Fin h → Functions (L+1))) :
    let r := finrank (Functions (L+1)) V
    (system (regular e) L i₀).gap c V ≤ (r : ℝ) * (h - (r : ℝ)) / 2 := by
  have he : regular e L L = e := by funext i; simp [regular]
  exact profile_bound (regular e) (regular_gap hk (Fin.last L)) (by rw [he]; exact hc) hs hp V

/-- The same estimate for a separated window of the varying product. -/
theorem varying_bound {w : Fin h → Fin (L+1) → ℤ} (hw : Varying.Separated w)
    (hc : BlockCosts (Varying.last w) c i₀ ((3 : ℝ)^L))
    (hs : ∑ i, c i ≤ 0) (hp : ∀ i, i ≠ i₀ → 0 ≤ c i)
    (V : Submodule (Functions (L+1)) (Fin h → Functions (L+1))) :
    let r := finrank (Functions (L+1)) V
    (system (Varying.profile w) L i₀).gap c V ≤ (r : ℝ) * (h - (r : ℝ)) / 2 := by
  have he : Varying.profile w L L = Varying.last w := by
    funext i
    simp [Varying.profile, Varying.last, Fin.last]
  exact profile_bound (Varying.profile w) (varying_gap hw (Fin.last L))
    (by rw [he]; exact hc) hs hp V

end FloorProduct.Geometry
