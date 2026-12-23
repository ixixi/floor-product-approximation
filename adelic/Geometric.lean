module

public import RankJet
public import Pivots

/-! With the actual primitive arrays, all cases of §4 are proved.
RankReal supplies the real projection estimate for this reduction. -/
@[expose] public section
noncomputable section
namespace FloorProduct
open Filter Module FloorRigidity Geometry

theorem finite_of_real_estimate {h : ℕ} {T : ℕ → ℕ} {e : Fin h → ℤ}
    (A : Base) (hT : ∀ n, 0 < T n) (ht : SmallError ((A.a : ℝ) / A.b) T) {k : ℕ}
    (hh : 2 ≤ h) (hk : MinGap e k)
    (hreal : ∀ L ≥ 1, ∀ i₀ c (U : Ultrafilter ℕ) (hu : U.toFilter ≤ atTop)
      (B : ℝ) (w : ℕ → Fin h → ℤ),
      (∀ᶠ n in U.toFilter, integerBounds A T L (regular e) i₀ c B n (w n)) →
      relations A hu hT ht w (L+1) ≠ ⊥ →
      Rank.RealProjection A U T w L (regular e) i₀ c B (orthogonalSpace A hu hT ht w (L+1)))
    : BoxEstimate T e ∧ FiniteEstimate T e k :=
  finite_of_real_projection A hT ht hh hk hreal
    (fun _ _ i₀ c V j _ hs ↦ exterior_data V i₀ c j (regular_gap hk j) hs)

end FloorProduct
