module

public import RankTransport
public import RankJetAggregate
public import RankOptimal
public import Geometric

/-! Proposition 3.2 and the uniform finite estimate. The hypotheses on
the sequence are positivity and the small perturbation condition. -/
@[expose] public noncomputable section
namespace FloorProduct
open Filter Finset Module FloorRigidity Geometry

namespace Rank
variable {h L : ℕ} {A : Base} {F : Ultrafilter ℕ} {T : ℕ → ℕ}
    {z : ℕ → Fin h → ℤ} {e : Profile h} {c : Fin h → ℤ} {i₀ : Fin h} {B : ℝ}

theorem real_projection (hL : 1 ≤ L) (hF : F.toFilter ≤ atTop)
    (hT : ∀ n, 0 < T n) (ht : SmallError ((A.a : ℝ)/A.b) T) :
    RealProjection A F T z L e i₀ c B (orthogonalSpace A hF hT ht z (L+1)) := by
  obtain ⟨J,hJ⟩ := exists_nat_ge (max B (↑(univ.sup fun i ↦ (c i).natAbs) : ℝ))
  have hc (i) : c i ≤ (J:ℤ) := by
    have hi : (c i).natAbs ≤ univ.sup fun j ↦ (c j).natAbs :=
      le_sup (f := fun j ↦ (c j).natAbs) (mem_univ i)
    have := Nat.cast_le.mp ((le_max_right _ _).trans hJ)
    omega
  let V := orthogonalSpace A hF hT ht z (L+1)
  obtain ⟨p,G,hg,hs,hl⟩ := optimal_pivot e c i₀ hc V
  obtain ⟨C,H,hH,hk⟩ := all_parts hL (bonus c J) hg hl
  let C' := C + reserve L e i₀ + 1
  refine ⟨J,C',H,fun j ↦ ord (G j) + bonus c J (p j),(le_max_left _ _).trans hJ,
    hc,by unfold C'; omega,by unfold C'; omega,hH,hs,?_⟩
  intro N t htN
  apply hk N t htN
  intro v hv hd
  exact kills_kernel hF hT ht c J v hv (fun i ↦ by have := hd i; unfold C'; omega)

theorem estimates (hL : 1 ≤ L) (hF : F.toFilter ≤ atTop)
    (hT : ∀ n, 0 < T n) (ht : SmallError ((A.a : ℝ)/A.b) T) :
    let V := orthogonalSpace A hF hT ht z (L+1)
    RankEstimates A F T z L e i₀ c B (finrank (Functions (L+1)) V)
      ((system e L i₀).gap (fun i ↦ (c i : ℝ)) V) := by
  have hr : finrank (Functions (L+1)) (orthogonalSpace A hF hT ht z (L+1)) ≤ h := by
    simpa [Module.finrank_pi] using (orthogonalSpace A hF hT ht z (L+1)).finrank_le
  exact of_projections hL hT hr (projections hF hT ht (real_projection hL hF hT ht))

/-- Arithmetic lower bound for the orthogonal space of the actual block. -/
theorem block_bound (hL : 1 ≤ L) (hF : F.toFilter ≤ atTop)
    (hT : ∀ n, 0 < T n) (ht : SmallError ((A.a : ℝ)/A.b) T)
    (hz : ∀ᶠ n in F.toFilter, integerBounds A T L e i₀ c B n (z n)) :
    0 ≤ (system e L i₀).gap (fun i ↦ (c i : ℝ)) (orthogonalSpace A hF hT ht z (L+1)) :=
  RankEstimates.nonneg hF ht hz (estimates hL hF hT ht)

end Rank

/-- The uniform box estimate and its finite multiplicative consequence. -/
theorem finite_estimates {h : ℕ} {T : ℕ → ℕ} {e : Fin h → ℤ}
    (A : Base) (hT : ∀ n, 0 < T n)
    (ht : SmallError ((A.a : ℝ) / A.b) T) {k : ℕ} (hh : 2 ≤ h) (hk : MinGap e k) :
    BoxEstimate T e ∧ FiniteEstimate T e k :=
  finite_of_real_estimate A hT ht hh hk
    (fun _ hL _ _ _ hu _ _ _ _ ↦ Rank.real_projection hL hu hT ht)

end FloorProduct
