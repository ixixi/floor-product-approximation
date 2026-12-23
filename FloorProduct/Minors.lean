module

public import FloorProduct.Dimension
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Determinants in the change of dimension. We allow arbitrary ordered
selections of columns, so the left and right coordinate sets need not agree. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace FloorProduct

variable {K ι κ : Type*} [Field K] [Fintype κ] [DecidableEq κ]

/-- A maximal minor of the stacked matrix, with columns selected by f. -/
def stacked (u du : κ → ι → K) (f : (κ ⊕ κ) → ι ⊕ ι) :
    Matrix (κ ⊕ κ) (κ ⊕ κ) K :=
  Matrix.of fun i j ↦ Sum.elim (fun r ↦ Sum.elim (u r) (du r) (f j))
    (fun r ↦ Sum.elim (fun _ ↦ 0) (u r) (f j)) i

namespace Connection

variable (D : Connection K (ι → K))

abbrev stack (u : κ → ι → K) := stacked u (fun i ↦ D.act (u i))

omit [Fintype κ] in
private theorem act_sum (s : Finset κ) (a : κ → K) (u : κ → ι → K) :
    D.act (∑ i ∈ s, a i • u i) =
    (∑ i ∈ s, a i • D.act (u i)) + ∑ i ∈ s, D.deriv (a i) • u i := by
  induction s using Finset.induction_on with
  | empty =>
    have hz := D.add 0 0
    rw [zero_add] at hz
    simp only [sum_empty, zero_add]
    exact (add_eq_left.mp hz.symm)
  | @insert j s hj ih =>
    simp only [sum_insert hj, D.add, ih, D.leibniz]
    abel

theorem stack_change (S : Matrix κ κ K) (u : κ → ι → K) (f : (κ ⊕ κ) → ι ⊕ ι) :
    D.stack (fun i ↦ ∑ j, S i j • u j) f =
      Matrix.fromBlocks S (S.map D.deriv) 0 S * D.stack u f := by
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, stack, stacked, of_apply]
  cases i <;> cases h : f j <;>
    simp [D.act_sum, Finset.sum_apply]

/-- The derivative of the change-of-basis matrix is confined to the
off-diagonal block. Every minor acquires exactly the square factor. -/
theorem stack_det_change (S : Matrix κ κ K) (u : κ → ι → K) (f : (κ ⊕ κ) → ι ⊕ ι) :
    (D.stack (fun i ↦ ∑ j, S i j • u j) f).det =
      S.det ^ 2 * (D.stack u f).det := by
  rw [stack_change, det_mul, det_fromBlocks_zero₂₁, sq]

end Connection

/-- Finite-value laws shared by the order at a point, prime valuations,
and the negative of the degree. No value at zero is needed. -/
structure OrderLaws (v : K → ℝ) : Prop where
  mul : ∀ x y, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y
  add : ∀ x y, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → min (v x) (v y) ≤ v (x + y)

namespace OrderLaws

variable {v : K → ℝ}

theorem one (hv : OrderLaws v) : v 1 = 0 := by
  have h := hv.mul 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at h
  linarith

theorem neg (hv : OrderLaws v) (x : K) (hx : x ≠ 0) : v (-x) = v x := by
  have h := hv.mul (-x) (-x) (neg_ne_zero.mpr hx) (neg_ne_zero.mpr hx)
  rw [neg_mul_neg, hv.mul x x hx hx] at h
  linarith

omit [Fintype κ] [DecidableEq κ] in
theorem prod (hv : OrderLaws v) (s : Finset κ) (a : κ → K)
    (ha : ∏ i ∈ s, a i ≠ 0) : v (∏ i ∈ s, a i) = ∑ i ∈ s, v (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hv.one]
  | @insert j s hj ih =>
    rw [prod_insert hj] at ha ⊢
    rw [hv.mul _ _ (left_ne_zero_of_mul ha) (right_ne_zero_of_mul ha), sum_insert hj,
      ih (right_ne_zero_of_mul ha)]

omit [Fintype κ] [DecidableEq κ] in
theorem sum (hv : OrderLaws v) (s : Finset κ) (a : κ → K) (t : ℝ)
    (ha : ∀ i ∈ s, a i ≠ 0 → t ≤ v (a i))
    (hs : ∑ i ∈ s, a i ≠ 0) : t ≤ v (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert j s hj ih =>
    rw [sum_insert hj] at hs ⊢
    have hj' := ha j (mem_insert_self j _)
    have hi := ih (fun i h ↦ ha i (mem_insert_of_mem h))
    by_cases h : a j = 0
    · rw [h, zero_add] at hs ⊢
      exact hi hs
    by_cases h' : ∑ i ∈ s, a i = 0
    · rw [h', add_zero]
      exact hj' h
    exact (le_min (hj' h) (hi h')).trans (hv.add _ _ h h' hs)

theorem det (hv : OrderLaws v) {M : Matrix κ κ K} (hn : M.det ≠ 0)
    (s t : κ → ℝ) (h : ∀ i j, M i j ≠ 0 → s i - t j ≤ v (M i j)) :
    (∑ i, s i) - ∑ j, t j ≤ v M.det := by
  rw [det_apply'] at hn ⊢
  refine hv.sum _ _ _ ?_ hn
  intro σ _ hσ
  have hp := right_ne_zero_of_mul hσ
  have hprod : (∑ i, s i) - ∑ j, t j ≤ v (∏ i, M (σ i) i) := by
    rw [hv.prod _ _ hp, ← Equiv.sum_comp σ s, ← sum_sub_distrib]
    exact sum_le_sum fun j hj ↦ h _ _ ((prod_ne_zero_iff.mp hp) j hj)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · simpa [hs] using hprod
  · simpa [hs, hv.neg _ hp] using hprod

end OrderLaws

/-- Subtracting a scalar multiple of each lower row removes the
corresponding pivot from its derivative without altering the determinant. -/
theorem stacked_correct (u du : κ → ι → K) (f : (κ ⊕ κ) → ι ⊕ ι) (a : κ → K) :
    (stacked u (fun i ↦ du i - a i • u i) f).det = (stacked u du f).det := by
  have he : stacked u (fun i ↦ du i - a i • u i) f =
      Matrix.fromBlocks 1 (diagonal (fun i ↦ -a i)) 0 1 * stacked u du f := by
    ext i j
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, stacked, of_apply]
    cases i <;> cases h : f j <;>
      simp [Matrix.one_apply, diagonal_apply, ite_mul, sub_eq_add_neg]
  rw [he, det_mul, det_fromBlocks_zero₂₁, det_one, one_mul, one_mul]

/-- The order loss applies only to the ℓ extra right columns. This also
handles the divisibility calculation by taking q negative. -/
theorem stacked_bound {v : K → ℝ} (hv : OrderLaws v)
    (u du : κ → ι → K) (f : (κ ⊕ κ) → ι ⊕ ι) (r : κ → ℝ) (c : ι → ℝ)
    (q : ℝ) (ℓ : ℕ) (hr : (univ.filter fun j ↦ (f j).isRight).card = Fintype.card κ + ℓ)
    (hu : ∀ i j, u i j ≠ 0 → r i - c j ≤ v (u i j))
    (hd : ∀ i j, du i j ≠ 0 → r i - c j - q ≤ v (du i j))
    (hn : (stacked u du f).det ≠ 0) :
    2 * (∑ i, r i) - (∑ j, Sum.elim c c (f j)) - ℓ * q ≤ v (stacked u du f).det := by
  let s := Sum.elim r (fun i ↦ r i + q)
  let t := fun j ↦ Sum.elim c c (f j) + if (f j).isRight then q else 0
  have hb : ∀ i j, stacked u du f i j ≠ 0 → s i - t j ≤ v (stacked u du f i j) := by
    intro i j
    cases i <;> cases h : f j <;> simp [s, t, stacked, h]
    · intro h'; exact sub_le_iff_le_add.mp (hu _ _ h')
    · intro h'
      rw [← sub_le_iff_le_add, ← sub_sub]
      exact hd _ _ h'
    · intro h'; exact sub_le_iff_le_add.mp (hu _ _ h')
  apply le_trans _ (hv.det hn s t hb)
  have hs : (∑ i, s i) = (∑ i, r i) + ((∑ i, r i) + Fintype.card κ * q) := by
    simp [s, Fintype.sum_sum_type, sum_add_distrib]
  have ht : (∑ j, t j) = (∑ j, Sum.elim c c (f j)) + (Fintype.card κ + ℓ : ℝ) * q := by
    unfold t
    rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, hr, Nat.cast_add]
  rw [hs, ht]
  exact le_of_eq (by ring)

end FloorProduct
