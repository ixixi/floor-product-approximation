module

public import FloorProduct.Comparison

/-! Local calculations on the exterior product in Proposition 4.1.
The scalar is common to all the normalizations. The order estimate,
degree estimate and the recovery of all but one unit of order per lost
dimension are consequences of the pivot data below. -/
@[expose] public section
noncomputable section
namespace FloorProduct
open Finset Module

variable {K : Type*} [Field K] {h r ℓ : ℕ} {D : Connection K (Fin h → K)}
  {C : K} {v : K → ℝ} {c : Fin h → ℝ} {q m p : ℝ}

/-- A single nonzero component of the tensor of primitive minors
after normalizing the input on a pivot minor. The top rows may be
corrected by subtracting multiples of the lower ones. -/
def Pivot (D : Connection K (Fin h → K)) (C : K) (v : K → ℝ)
    (r ℓ : ℕ) (c : Fin h → ℝ) (q m p : ℝ) : Prop :=
  OrderLaws v ∧ ∃ (u : Fin r → Fin h → K) (s : Fin r → ℝ)
    (a : Fin r → K) (f : (Fin r ⊕ Fin r) → Fin h ⊕ Fin h) (P L R : K),
    (univ.filter fun j ↦ (f j).isRight).card = r + ℓ ∧
    (∀ i j, u i j ≠ 0 → s i - c j ≤ v (u i j)) ∧
    (∀ i j, (D.act (u i) - a i • u i) j ≠ 0 →
      s i - c j - q ≤ v ((D.act (u i) - a i • u i) j)) ∧
    C * (L * R) ≠ 0 ∧ C * (L * R) = P ^ 2 * (D.stack u f).det ∧
    m = v P + ∑ i, s i ∧
    p = v L + v R + ∑ j, Sum.elim c c (f j)

/-- Restore the pivot factor in the determinant estimate. -/
theorem Pivot.bound (hp : Pivot D C v r ℓ c q m p) :
    2 * m - ℓ * q ≤ v C + p := by
  obtain ⟨hv, u, s, a, f, P, L, R, hf, hu, hd, hn, he, hm, hp⟩ := hp
  have hC := left_ne_zero_of_mul hn
  have hlr := right_ne_zero_of_mul hn
  have hn' := hn
  rw [he] at hn'
  have hP := left_ne_zero_of_mul hn'
  have hP' : P ≠ 0 := by rintro rfl; simp at hP
  have hdet := right_ne_zero_of_mul hn'
  have hstack : (stacked u (fun i ↦ D.act (u i) - a i • u i) f).det ≠ 0 := by
    rw [stacked_correct]
    exact hdet
  have hb := stacked_bound hv u _ f s c q ℓ (by simpa using hf) hu hd hstack
  rw [stacked_correct] at hb
  have he' := congrArg v he
  rw [hv.mul _ _ hC hlr, hv.mul _ _ (left_ne_zero_of_mul hlr) (right_ne_zero_of_mul hlr),
    hv.mul _ _ hP hdet, sq, hv.mul _ _ hP' hP'] at he'
  unfold Connection.stack at he'
  linarith

namespace MinorSystem

variable (M : MinorSystem K h) {V : Submodule K (Fin h → K)} {ν : ℕ}

/-- The degree valuation is minus the weighted degree. The last condition
is the polynomial inequality obtained by stripping off all powers of
the earlier variables. The proof in Pivots estimates their valuations
using the corrected rows at each earlier pivot. -/
def ExteriorData (c : Fin h → ℝ) (V : Submodule K (Fin h → K))
    (D : Connection K (Fin h → K)) (ν : ℕ) : Prop :=
  ∃ (C : K) (deg ord : K → ℝ) (π : ℕ → K → ℝ),
    Pivot D C deg (finrank K V) (D.loss V) 0 0 (-M.degree V)
      (-M.degree (D.lower V) - M.degree (D.upper V)) ∧
    Pivot D C ord (finrank K V) (D.loss V) c ((3 : ℝ)^ν) (M.weight c V)
      (M.weight c (D.lower V) + M.weight c (D.upper V)) ∧
    (∀ j < ν, Pivot D C (π j) (finrank K V) (D.loss V) 0 (-2) 0 0) ∧
    (∑ j ∈ range ν, 3^j * π j C) ≤ -deg C - ord C

private theorem geom (ν : ℕ) : 2 * (∑ j ∈ range ν, (3 : ℝ)^j) = 3^ν - 1 := by
  induction ν with
  | zero => simp
  | succ ν ih =>
    rw [sum_range_succ, pow_succ]
    linarith

theorem differential_of_exterior (he : M.ExteriorData c V D ν) :
    M.DifferentialData c V D ((3 : ℝ)^ν) := by
  obtain ⟨C, deg, ord, π, hd, ho, hu, h⟩ := he
  refine ⟨-deg C, ord C, ?_, ?_, ?_⟩
  · linarith [hd.bound]
  · rw [← geom]
    refine le_trans ?_ h
    rw [← mul_assoc, mul_sum]
    refine sum_le_sum fun j hj ↦ ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [(hu j (mem_range.mp hj)).bound]
  · linarith [ho.bound]

open Submodule

/-- At the point with all variables one, the distinguished column
is replaced by the sum of the columns. -/
def sumColumn {W : Type*} [AddCommGroup W] (v : Fin h → W) (i₀ : Fin h) (i : Fin h) :=
  if i = i₀ then ∑ j, v j else v i

private theorem extend {W : Type*} [AddCommGroup W] [Module ℚ W]
    {v : Fin h → W} {i₀ : Fin h} (hv : v i₀ ≠ 0) :
    ∃ I, ColumnBasis v univ I ∧ i₀ ∈ I := by
  classical
  obtain ⟨b, _, hb, hs, hi⟩ := exists_linearIndepOn_extension
    ((linearIndepOn_singleton_iff ℚ).mpr hv : LinearIndepOn ℚ v {i₀})
    (Set.subset_univ {i₀})
  refine ⟨(Set.toFinite b).toFinset, ⟨subset_univ _, ?_, ?_⟩, ?_⟩
  · simpa
  · rw [Set.Finite.coe_toFinset, coe_univ]
    exact le_antisymm (span_mono (Set.image_mono (Set.subset_univ _))) (span_le.mpr hs)
  · simpa using hb (Set.mem_singleton i₀)

private theorem sumColumn_basis {W : Type*} [AddCommGroup W] [Module ℚ W]
    {v : Fin h → W} {i₀ : Fin h} {I : Finset (Fin h)} (hv : ∑ i, v i = 0)
    (hI : ColumnBasis v univ I) (hi : i₀ ∉ I) :
    ColumnBasis (sumColumn v i₀) univ I := by
  have he (i) (h : i ∈ (I : Set (Fin h))) : v i = sumColumn v i₀ i := by
    simp [sumColumn, show i ≠ i₀ by rintro rfl; contradiction]
  refine ⟨hI.1, hI.2.1.congr (fun _ ha ↦ he _ ha),
    le_antisymm (span_mono (Set.image_mono (coe_subset.mpr hI.1))) ?_⟩
  rw [← Set.image_congr he, hI.2.2]
  refine span_le.mpr ?_
  rintro _ ⟨j, hj, rfl⟩
  by_cases h : j = i₀
  · simp [sumColumn, h, hv]
  · rw [sumColumn, ite_eq_right h]
    exact subset_span (Set.mem_image_of_mem v hj)

/-- Constant row matrix, specialization of its minors, and the last
variable exponents in the primitive minors. The same shift applies
to all bases because clearing the monomial gcd is simultaneous. -/
def ConstantData (e : Fin h → ℤ) (i₀ : Fin h) (Q : ℝ)
    (V : Submodule K (Fin h → K)) : Prop :=
  0 ≤ M.degree V ∧ ∃ (v : Fin h → Fin (finrank K V) → ℚ) (shift : ℝ),
    (∀ I, ColumnBasis (sumColumn v i₀) univ I → I ∈ M.supp V ∧ M.ord V I = 0) ∧
    (∀ I, ColumnBasis v univ I →
      0 ≤ shift - ∑ i ∈ I, (e i : ℝ)) ∧
    (∀ I, ColumnBasis v univ I →
      Q * (shift - ∑ i ∈ I, (e i : ℝ)) ≤ M.degree V)

theorem invariant_of_constant {e : Fin h → ℤ} {i₀ : Fin h} {Q : ℝ} (hq : 0 ≤ Q)
    (hc : M.ConstantData e i₀ Q V) : M.InvariantData e i₀ Q V := by
  obtain ⟨hd, v, s, he, hu, hm⟩ := hc
  by_cases hv : ∑ i, v i = 0
  · right
    refine ⟨v, hv, fun I hI hi ↦ he I (sumColumn_basis hv hI hi), ?_⟩
    intro I J hI hJ
    apply le_trans _ (hm J hJ)
    exact mul_le_mul_of_nonneg_left (by linarith only [hu I hI]) hq
  · left
    obtain ⟨I, hI, hi⟩ := extend (show sumColumn v i₀ i₀ ≠ 0 by simpa [sumColumn] using hv)
    obtain ⟨h, ho⟩ := he I hI
    exact ⟨I, h, hi, ho.le.trans hd⟩

end MinorSystem

end FloorProduct
