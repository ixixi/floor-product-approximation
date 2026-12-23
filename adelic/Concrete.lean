module

public import StableArray

/-! The fixed primitive arrays and connections in the arithmetic
and geometric comparisons of §§3–5. -/
@[expose] public section
noncomputable section
namespace FloorProduct
open Filter Module FloorRigidity MinorSystem Geometry

/-- The minor system and the differential operators are now fixed by the
exponent vector. The rank growth and non-invariant local pivot calculations are still
explicit hypotheses. -/
theorem finite_of_plucker {h : ℕ} {T : ℕ → ℕ} {e : Fin h → ℤ}
    (A : Base) (hT : ∀ n, 0 < T n) (ht : SmallError ((A.a : ℝ) / A.b) T) {k : ℕ}
    (hh : 2 ≤ h) (hk : MinGap e k)
    (hrank : ∀ L ≥ 1, ∀ i₀ c (U : Ultrafilter ℕ) (hu : U.toFilter ≤ atTop)
      (B : ℝ) (w : ℕ → Fin h → ℤ),
      (∀ᶠ n in U.toFilter, integerBounds A T L (regular e) i₀ c B n (w n)) →
      let V := orthogonalSpace A hu hT ht w (L+1)
      RankEstimates A U T w L (regular e) i₀ c B (finrank (Functions (L+1)) V)
        ((system (regular e) L i₀).gap (fun i ↦ (c i : ℝ)) V))
    (hdiff : ∀ L ≥ 1, ∀ i₀ c V j, ¬ Stable (connection (regular e) L j) V →
      (∀ l < j, Stable (connection (regular e) L l) V) →
      (system (regular e) L i₀).ExteriorData c V (connection (regular e) L j) j.val) :
    BoxEstimate T e ∧ FiniteEstimate T e k :=
  finite_of_filtrations A hT ht hh hk (system (regular e)) (connection (regular e)) hrank
    (fun L _ i₀ V hs ↦ by
      have he : regular e L L = e := by funext i; simp [regular]
      simpa only [he] using constant_data (regular e) L V i₀ hs) hdiff

end FloorProduct
