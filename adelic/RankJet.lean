module

public import RankConcrete
public import RankFinite

/-! Reduction to the low-weight real projections. All estimates at
the finite places use the degree of the actual primitive array. -/

@[expose] public section
noncomputable section
namespace FloorProduct
open Filter Finset Module FloorRigidity Geometry MinorSystem

namespace Rank

variable {h L : ℕ} {A : Base} {F : Ultrafilter ℕ} {T : ℕ → ℕ}
  {z : ℕ → Fin h → ℤ} {e : Profile h} {c : Fin h → ℤ} {i₀ : Fin h} {B : ℝ}

/-- The low-coordinate estimate at the real place.
The total shift is bounded by the minimum weight of the transformed
complementary minor. -/
def RealProjection (A : Base) (F : Ultrafilter ℕ) (T : ℕ → ℕ)
    (z : ℕ → Fin h → ℤ) (L : ℕ) (e : Profile h) (i₀ : Fin h) (c : Fin h → ℤ)
    (B : ℝ) (V : Submodule (Functions (L+1)) (Fin h → Functions (L+1))) : Prop :=
  let r := finrank (Functions (L+1)) V
  ∃ (J C : ℕ) (H : ℝ) (a' : Fin (h-r) → ℕ),
    B ≤ J ∧ (∀ i, c i ≤ (J:ℤ)) ∧ 1 ≤ C ∧ reserve L e i₀ ≤ C ∧ 0 ≤ H ∧
    (∑ j,(a' j:ℝ)) ≤ (∑ i,(bonus c J i:ℝ)) - (r:ℝ)*J +
      (system e L i₀).weight (fun i ↦ (c i : ℝ)) V ∧
    ∀ N, ∀ t ≤ N, ∑ i, count (L+1) t (a' i) ≤
      (finrank ℚ (realMap A F T z e i₀ c J L (N+C) t).ker : ℝ) + H * ((N:ℝ)+1)^(L-1)

theorem projections (hF : F.toFilter ≤ atTop) (hT : ∀ n, 0 < T n)
    (ht : SmallError ((A.a : ℝ)/A.b) T)
    (hp : RealProjection A F T z L e i₀ c B (orthogonalSpace A hF hT ht z (L+1))) :
    let V := orthogonalSpace A hF hT ht z (L+1)
    ProjectionEstimates A F T z L e i₀ c B (finrank (Functions (L+1)) V)
      ((system e L i₀).gap (fun i ↦ (c i : ℝ)) V) := by
  obtain ⟨a,hd,hf⟩ := finite_projection hF hT ht z (L+1)
  obtain ⟨J,C,H,a',hB,hc,hC,hC',hH,hs,hw⟩ := hp
  refine ⟨J,C,H,a,a',hB,hc,hC,hC',hH,?_,hf,hw⟩
  change (system e L i₀).degree (orthogonalSpace A hF hT ht z (L+1)) = _ at hd
  unfold MinorSystem.gap
  linarith only [hd,hs]

end Rank

/-- The concrete block argument, with just the real projection bound
for nontrivial relation spaces and the non-invariant exterior estimate. -/
theorem finite_of_real_projection {h : ℕ} {T : ℕ → ℕ} {e : Fin h → ℤ}
    (A : Base) (hT : ∀ n, 0 < T n) (ht : SmallError ((A.a : ℝ) / A.b) T) {k : ℕ}
    (hh : 2 ≤ h) (hk : MinGap e k)
    (hreal : ∀ L ≥ 1, ∀ i₀ c (U : Ultrafilter ℕ) (hu : U.toFilter ≤ atTop)
      (B : ℝ) (w : ℕ → Fin h → ℤ),
      (∀ᶠ n in U.toFilter, integerBounds A T L (regular e) i₀ c B n (w n)) →
      relations A hu hT ht w (L+1) ≠ ⊥ →
      Rank.RealProjection A U T w L (regular e) i₀ c B (orthogonalSpace A hu hT ht w (L+1)))
    (hdiff : ∀ L ≥ 1, ∀ i₀ c V j, ¬ Stable (connection (regular e) L j) V →
      (∀ l < j, Stable (connection (regular e) L l) V) →
      (system (regular e) L i₀).ExteriorData c V (connection (regular e) L j) j.val) :
    BoxEstimate T e ∧ FiniteEstimate T e k :=
  finite_of_projections A hT ht hh hk
    (fun L hL i₀ c U hu B w hw hrel ↦ Rank.projections hu hT ht (hreal L hL i₀ c U hu B w hw hrel))
    hdiff

end FloorProduct
