module

public import FloorProduct.VaryingTransfer

/-! Clearing all coordinates with one denominator. Its cost is uniform in
the block length and the varying exponents, including negative ones. -/

@[expose] public section
noncomputable section
namespace FloorProduct.Varying
open Filter Finset

variable {a b E h L : ℕ} {T : ℕ → ℕ} {u : Fin h → ℕ → ℤ} {v : ℕ → ℤ}

/-- Clear both the numerator and denominator of each factor to the E-th power. -/
def common (a b : ℕ) (T : ℕ → ℕ) (E n : ℕ) :=
  ∏ j ∈ range n, (T j * b ^ exponent j * a ^ exponent j) ^ E

def numerator (a b : ℕ) (T : ℕ → ℕ) (E n : ℕ) (v : ℕ → ℤ) :=
  ∏ j ∈ range n, (T j * b ^ exponent j) ^ ((E:ℤ) + v j).toNat *
    (a ^ exponent j) ^ ((E:ℤ) - v j).toNat

theorem numerator_pos (ha : 0 < a) (hb : 0 < b) (hT : ∀ n, 0 < T n)
    (E n : ℕ) (v : ℕ → ℤ) : 0 < numerator a b T E n v :=
  prod_pos fun j _ ↦ Nat.mul_pos (pow_pos (Nat.mul_pos (hT j) (pow_pos hb _)) _)
    (pow_pos (pow_pos ha _) _)

theorem numerator_eq (ha : 0 < a) (hb : 0 < b) (hT : ∀ n, 0 < T n)
    (hv : ∀ j, (v j).natAbs ≤ E) (n : ℕ) :
    (numerator a b T E n v : ℝ) =
      common a b T E n * partialProd ((a:ℝ)/b) T v n := by
  have haux (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (w : ℤ) (hw : w.natAbs ≤ E) :
      x ^ ((E:ℤ) + w).toNat * y ^ ((E:ℤ) - w).toNat =
        (x * y) ^ E * (x / y) ^ w := by
    rw [← zpow_natCast x, ← zpow_natCast y,
      Int.toNat_of_nonneg (show 0 ≤ (E:ℤ) + w by omega),
      Int.toNat_of_nonneg (show 0 ≤ (E:ℤ) - w by omega),
      zpow_add₀ hx.ne', zpow_sub₀ hy.ne', zpow_natCast, zpow_natCast, mul_pow, div_zpow]
    ring
  rw [numerator, common, partialProd, Nat.cast_prod, Nat.cast_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  have hp := hT j
  simp only [Nat.cast_mul, Nat.cast_pow, factor, target, div_pow, div_div_eq_mul_div]
  exact haux _ _ (by positivity) (by positivity) _ (hv j)

/-- Comparison with the unweighted denominator already bounded in Block.lean. -/
theorem numerator_le (ha : 0 < a) (hb : 0 < b) (hT : ∀ n, 0 < T n)
    (hv : ∀ j, (v j).natAbs ≤ E) (n : ℕ) :
    numerator a b T E n v ≤ clearPower a b T (2*E) n 0 := by
  have hs : ∑ j ∈ range n, exponent j ≤ exponent n := by have := geometricSum n; omega
  have hl : (∏ j ∈ range n, T j * b ^ exponent j) ≤ initialDen b T n := by
    rw [prod_mul_distrib, prod_pow_eq_pow_sum, mul_comm, initialDen]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hb hs) (Nat.le_self_pow (by decide) _)
  have hr : (∏ j ∈ range n, a ^ exponent j) ≤ a ^ exponent n := by
    rw [prod_pow_eq_pow_sum]
    exact Nat.pow_le_pow_right ha hs
  simp only [clearPower,add_zero,sub_zero,Int.toNat_natCast]
  rw [mul_comm ((a ^ exponent n) ^ (2*E))]
  apply le_trans _ (Nat.mul_le_mul (Nat.pow_le_pow_left hl (2*E)) (Nat.pow_le_pow_left hr (2*E)))
  rw [← prod_pow, ← prod_pow, ← prod_mul_distrib]
  apply Finset.prod_le_prod
  intro j _
  have := hv j
  exact Nat.mul_le_mul
    (Nat.pow_le_pow_right (Nat.mul_pos (hT j) (pow_pos hb _)) (by omega))
    (Nat.pow_le_pow_right (pow_pos ha _) (by omega))

theorem numerator_bound (ha : 0 < a) (hb : 0 < b) (hA : 1 < (a:ℝ)/b)
    (hT : ∀ n, 0 < T n) (ht : SmallError ((a:ℝ)/b) T) (E : ℕ) :
    ∃ K : ℕ, ∀ᶠ n in atTop, ∀ v : ℕ → ℤ, (∀ j, (v j).natAbs ≤ E) →
      (numerator a b T E n v : ℝ) ≤ target ((a:ℝ)/b) n ^ K := by
  obtain ⟨K,hK⟩ := clearPower_bound (e := fun _ : Fin 1 ↦ 0) (E := 2*E)
    ha hb hA hT ht (by simp)
  refine ⟨K,?_⟩
  filter_upwards [hK] with n hn
  exact fun _ hv ↦ (Nat.cast_le.mpr (numerator_le ha hb hT hv n)).trans (hn 0)

/-- L+1 consecutive exponents for each of the h coordinates. -/
def window (u : Fin h → ℕ → ℤ) (L n : ℕ) (i : Fin h) (j : Fin (L+1)) := u i (n+j.val)

def monomial (A : ℝ) (T : ℕ → ℕ) (w : Fin h → Fin (L+1) → ℤ) (n : ℕ) (i : Fin h) :=
  ∏ j, factor A T (n+j.val) ^ w i j

theorem split_product (A : ℝ) (T : ℕ → ℕ) (u : Fin h → ℕ → ℤ)
    (L n : ℕ) (i : Fin h) :
    partialProd A T (u i) (n+(L+1)) =
      partialProd A T (u i) n * monomial A T (window u L n) n i := by
  unfold partialProd monomial window
  rw [prod_range_add, Fin.prod_univ_eq_prod_range
    (fun j ↦ factor A T (n+j) ^ u i (n+j)) (L+1)]

theorem cleared_linear (ha : 0 < a) (hb : 0 < b) (hT : ∀ n, 0 < T n)
    (hu : ∀ i j, (u i j).natAbs ≤ E) (x : Fin h → ℤ) (L n : ℕ) :
    linear (fun i ↦ (numerator a b T E n (u i) : ℤ) * x i)
      (monomial ((a:ℝ)/b) T (window u L n) n) =
    (common a b T E n : ℝ) *
      linear x (fun i ↦ partialProd ((a:ℝ)/b) T (u i) (n+(L+1))) := by
  rw [linear,linear,mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Int.cast_mul, Int.cast_natCast, numerator_eq ha hb hT (hu i), split_product]
  ring

end FloorProduct.Varying
