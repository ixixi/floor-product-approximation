module

public import RankProjection

/-! Projection dimensions in Proposition 3.2. The two intermediate
inequalities concern kernels of explicit maps on lists of rational
coefficients. In particular no choice of tests or limiting rank
hypotheses appears in the input. -/

@[expose] public section
noncomputable section
namespace FloorProduct.Rank
open Filter Finset Module Submodule FloorRigidity FloorRigidity.Adelic
open scoped Classical

variable {h L r s J C : ℕ} {A : Base} {F : Ultrafilter ℕ} {T : ℕ → ℕ}
  {z : ℕ → Fin h → ℤ} {e : Profile h} {c : Fin h → ℤ} {i₀ : Fin h} {B H : ℝ}

theorem sum_count (d t : ℕ) (a : Fin s → ℕ) :
    ∑ i, count (d+1) t (a i) = (s:ℝ) * count (d+1) t 0 - shifts d t a := by
  rw [shifts,sum_sub_distrib]
  simp

theorem finite_of_kernel (a : Fin s → ℕ) (hs : r+s=h)
    (hd : ∀ t, (finrank ℚ (finiteMap A F T z (L+1) t).ker : ℝ) ≤ ∑ i, count (L+1) t (a i)) :
    FiniteRanks A F T z L r a := by
  intro t
  have hk := hd t
  rw [sum_count] at hk
  have hh : (r:ℝ)+s=h := by exact_mod_cast hs
  linarith only [hk,finite_dimension A F T z (L+1) t,
    congrArg (fun x ↦ x*count (L+1) t 0) hh]

theorem real_of_kernel (a' : Fin s → ℕ) (hs : r+s=h)
    (hT : ∀ n, 0 < T n) (hc : reserve L e i₀ ≤ C)
    (hd : ∀ N, ∀ t ≤ N, ∑ i, count (L+1) t (a' i) ≤
      (finrank ℚ (realMap A F T z e i₀ c J L (N+C) t).ker : ℝ) + H * ((N:ℝ)+1)^(L-1)) :
    RealRanks A F T z e i₀ c J L r a' C H := by
  intro N t ht
  have hk := hd N t ht
  have hm := real_dimension A F T z e i₀ c J hT (Nat.add_le_add ht hc)
  rw [sum_count] at hk hm
  have hh : (r:ℝ)+s=h := by exact_mod_cast hs
  linarith only [hk,hm,congrArg (fun x ↦ x*count (L+1) t 0) hh]

/-- The projection bounds. The degrees a and centred orders
with bonuses a' determine the degree and order totals of the selected
complementary minors. -/
def ProjectionEstimates (A : Base) (F : Ultrafilter ℕ) (T : ℕ → ℕ)
    (z : ℕ → Fin h → ℤ) (L : ℕ) (e : Profile h) (i₀ : Fin h) (c : Fin h → ℤ)
    (B : ℝ) (r : ℕ) (gap : ℝ) : Prop :=
  ∃ (J C : ℕ) (H : ℝ) (a a' : Fin (h-r) → ℕ),
    B ≤ J ∧ (∀ i, c i ≤ (J:ℤ)) ∧ 1 ≤ C ∧ reserve L e i₀ ≤ C ∧ 0 ≤ H ∧
    (r:ℝ) * J - gap ≤ (∑ i,(a i:ℝ)) + (∑ i,(bonus c J i:ℝ)) - (∑ i,(a' i:ℝ)) ∧
    (∀ t, (finrank ℚ (finiteMap A F T z (L+1) t).ker : ℝ) ≤ ∑ i, count (L+1) t (a i)) ∧
    ∀ N, ∀ t ≤ N, ∑ i, count (L+1) t (a' i) ≤
      (finrank ℚ (realMap A F T z e i₀ c J L (N+C) t).ker : ℝ) + H * ((N:ℝ)+1)^(L-1)

theorem of_projections {gap : ℝ} (hL : 1 ≤ L) (hT : ∀ n, 0 < T n) (hr : r ≤ h)
    (hp : ProjectionEstimates A F T z L e i₀ c B r gap) :
    RankEstimates A F T z L e i₀ c B r gap := by
  obtain ⟨J,C,H,a,a',hB,hc,hC,hC',hH,hg,hf,hw⟩ := hp
  exact rank_estimates hT hB hc hL hC hH
    (finite_of_kernel a (Nat.add_sub_of_le hr) hf)
    (real_of_kernel a' (Nat.add_sub_of_le hr) hT hC' hw) hg

theorem projection_bound {gap : ℝ} (hL : 1 ≤ L) (hT : ∀ n, 0 < T n)
    (hF : F.toFilter ≤ atTop) (ht : SmallError ((A.a : ℝ) / A.b) T)
    (hz : ∀ᶠ n in F.toFilter, integerBounds A T L e i₀ c B n (z n))
    (hp : ProjectionEstimates A F T z L e i₀ c B
      (finrank (Functions (L+1)) (orthogonalSpace A hF hT ht z (L+1))) gap) :
    0 ≤ gap := by
  have hr : finrank (Functions (L+1)) (orthogonalSpace A hF hT ht z (L+1)) ≤ h := by
    simpa [Module.finrank_pi] using (orthogonalSpace A hF hT ht z (L+1)).finrank_le
  exact RankEstimates.nonneg hF ht hz (of_projections hL hT hr hp)

end FloorProduct.Rank
