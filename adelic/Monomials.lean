module

public import Threshold

/-! Finite-place monomial columns of Proposition 3.2. The growth and
integrality bounds hold for the actual perturbed integer sequence. -/
@[expose] public section
noncomputable section
namespace FloorProduct
open Filter Finset Module Submodule Real Height Topology
open FloorRigidity FloorRigidity.Adelic

def scale (n : ℕ) : ℝ := exponent n

theorem scale_grows : Tendsto scale atTop atTop :=
  tendsto_natCast_atTop_atTop.comp
    ((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (3 : ℕ))).comp
      (tendsto_add_atTop_nat 1))

def FiniteColumn (A : Base) (F : Ultrafilter ℕ) (x : ℕ → ℚ) (d : ℕ) : Prop :=
  (∃ H : ℝ, 0 < H ∧ ∀ᶠ n in F.toFilter, logHeight₁ (x n) ≤ H * scale n) ∧
  (∀ n, SIntegral A.primes (x n)) ∧
  ∀ p, SlopeBound F scale (some p) x (d * A.slope (some p))

namespace FiniteColumn
variable {A : Base} {F : Ultrafilter ℕ} {d e : ℕ} {x y : ℕ → ℚ}

theorem mul (hx : FiniteColumn A F x d) (hy : FiniteColumn A F y e) :
    FiniteColumn A F (fun n ↦ x n * y n) (d + e) := by
  obtain ⟨⟨H, hp, hx⟩, hi, hs⟩ := hx
  obtain ⟨⟨J, hq, hy⟩, hj, ht⟩ := hy
  refine ⟨⟨H+J, add_pos hp hq, ?_⟩, fun n ↦ (hi n).mul (hj n), fun p ↦ ?_⟩
  · filter_upwards [hx, hy] with n hn hm
    rw [add_mul]
    exact (logHeight₁_mul_le _ _).trans (add_le_add hn hm)
  · rw [Nat.cast_add, add_mul]
    exact (hs p).mul (ht p)

theorem integer {z : ℕ → ℤ} {H : ℝ} (hH : 0 < H)
    (hz : ∀ᶠ n in F.toFilter, |(z n : ℝ)| ≤ exp (H * scale n)) :
    FiniteColumn A F (fun n ↦ (z n : ℚ)) 0 := by
  refine ⟨⟨H, hH, ?_⟩, fun _ ↦ int_integral _ _, fun p δ hδ ↦ ?_⟩
  · filter_upwards [hz] with n hn
    rw [Rat.logHeight₁_eq_log_max, Rat.num_intCast, Rat.den_intCast]
    have hh : 0 ≤ H * scale n := mul_nonneg hH.le (Nat.cast_nonneg _)
    refine (log_le_log (Nat.cast_pos.mpr (Nat.zero_lt_one.trans_le (le_max_right _ _))) ?_).trans (log_exp _).le
    simpa using max_le hn (one_le_exp hh)
  · filter_upwards with n
    intro _
    rw [Nat.cast_zero, zero_mul, zero_add]
    exact (log_nonpos ((av _).nonneg _) (int_integral ∅ _ p (by simp))).trans
      (mul_nonneg hδ.le (Nat.cast_nonneg _))

theorem one : FiniteColumn A F (fun _ ↦ 1) 0 := by
  simpa using integer (A := A) (F := F) (z := fun _ ↦ 1) zero_lt_one
    (Eventually.of_forall fun n ↦ by simpa using one_le_exp (show 0 ≤ scale n from Nat.cast_nonneg _))

theorem pow (hx : FiniteColumn A F x d) (r : ℕ) :
    FiniteColumn A F (fun n ↦ x n ^ r) (r * d) := by
  induction r with
  | zero => simpa using (one (A := A) (F := F))
  | succ r hr =>
    simp only [pow_succ, Nat.succ_mul]
    exact hr.mul hx

theorem prod {ι : Type} [Fintype ι] {u : ι → ℕ → ℚ} {w : ι → ℕ}
    (hu : ∀ i, FiniteColumn A F (u i) (w i)) :
    FiniteColumn A F (fun n ↦ ∏ i, u i n) (∑ i, w i) := by
  classical
  generalize (univ : Finset ι) = S
  induction S using Finset.induction_on with
  | empty => simpa using (one (A := A) (F := F))
  | @insert i S hi ih =>
    simp only [prod_insert hi, sum_insert hi]
    exact (hu i).mul ih

theorem inverse (A : Base) (F : Ultrafilter ℕ) (d : ℕ) :
    FiniteColumn A F (fun n ↦ (A.X (d * exponent n))⁻¹) d := by
  let H := d * logHeight₁ ((A.a : ℚ) / A.b)
  refine ⟨⟨|H|+1, by positivity, Eventually.of_forall fun n ↦ ?_⟩, fun n ↦ ?_, fun p δ hδ ↦ ?_⟩
  · rw [logHeight₁_inv, Base.X, logHeight₁_pow, Nat.cast_mul, mul_right_comm]
    exact mul_le_mul_of_nonneg_right ((le_abs_self H).trans (le_add_of_nonneg_right zero_le_one))
      (Nat.cast_nonneg _)
  · have ha := (A.b_pos.trans A.larger).ne'
    apply away_integral ha A.left_primes
    change (A.X (d * exponent n))⁻¹ ∈ away A.a
    rw [Base.X, ← inv_pow, inv_div]
    exact rationalPower_mem _ ha _
  · filter_upwards with n
    intro _
    rw [Base.X, ← inv_pow, map_pow, log_pow, Nat.cast_mul, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hδ.le) (Nat.cast_nonneg _)

end FiniteColumn

open FiniteColumn

variable {L h : ℕ} (A : Base) {F : Ultrafilter ℕ} (hF : F.toFilter ≤ atTop)
  {T : ℕ → ℕ} (ht : SmallError ((A.a : ℝ) / A.b) T)

private theorem exp_index (i j : ℕ) : exponent (i+j) = 3^j * exponent i := by
  rw [exponent, exponent, show i+j+1 = j+(i+1) by omega, pow_add]

include hF ht in
theorem finite_point (j : Fin L) :
    FiniteColumn A F (fun n ↦ blockPoint A T L n j) (3^j.val) := by
  let a := (A.a : ℝ) / A.b
  have ha : 1 < a := (one_lt_div (by exact_mod_cast A.b_pos : (0 : ℝ) < A.b)).mpr
    (by exact_mod_cast A.larger)
  let d : ℝ := (3 : ℝ)^j.val
  have hd : 0 < d := by unfold d; positivity
  have hu : ∀ᶠ n in F.toFilter, |(((T (n + j.val) : ℤ)) : ℝ)| ≤
      exp ((d * log a + log 2) * scale n) := by
    have hc := ((factor_tendsto ha ht).comp (tendsto_add_atTop_nat j.val)).mono_left hF
    filter_upwards [hc.eventually_lt_const (by norm_num : (1 : ℝ) < 2)] with n hn
    simp only [Int.cast_natCast, Nat.abs_cast]
    have hx := zero_lt_one.trans_le (target_one ha (n + j.val))
    have h₁ : 1 ≤ scale n := by
      unfold scale
      exact_mod_cast (show 1 ≤ exponent n from one_le_pow₀ (by decide : 1 ≤ (3 : ℕ)))
    apply ((div_le_iff₀ hx).mp hn.le).trans
    rw [← log_le_iff_le_exp (mul_pos (by norm_num : (0 : ℝ) < 2) hx), log_mul
      (by norm_num) hx.ne', target, log_pow, exp_index, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    change log 2 + d * scale n * log a ≤ _
    linarith only [mul_le_mul_of_nonneg_left h₁ (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
  have h := (integer (A := A) (z := fun n ↦ T (n + j.val))
    (add_pos (mul_pos hd (log_pos ha)) (log_pos (by norm_num))) hu).mul
    (FiniteColumn.inverse A F (3^j.val))
  simpa [blockPoint, exp_index, div_eq_mul_inv] using h

def monomialDegree (γ : Fin L → ℕ) := ∑ j, γ j * 3^j.val

def monomialColumn (A : Base) (T : ℕ → ℕ) (z : ℕ → Fin h → ℤ)
    (i : Fin h) (γ : Fin L → ℕ) (n : ℕ) : ℚ :=
  (z n i : ℚ) * ∏ j, (blockPoint A T L n j) ^ γ j

include hF ht in
theorem finite_monomial {z : ℕ → Fin h → ℤ} {e : Profile h} {c : Fin h → ℤ} {i₀ : Fin h} {B : ℝ}
    (hz : ∀ᶠ n in F.toFilter, integerBounds A T L e i₀ c B n (z n))
    (i : Fin h) (γ : Fin (L+1) → ℕ) :
    FiniteColumn A F (monomialColumn A T z i γ) (monomialDegree γ) := by
  let s := B * log ((A.a : ℝ) / A.b)
  have hu : ∀ᶠ n in F.toFilter, |(z n i : ℝ)| ≤ exp ((|s|+1) * scale n) := by
    filter_upwards [hz] with n hn
    apply (hn.2.1 i).trans
    have ha := (show (0 : ℝ) < A.a / (A.b : ℝ) from
      div_pos (by exact_mod_cast A.b_pos.trans A.larger) (by exact_mod_cast A.b_pos))
    rw [target, Real.rpow_def_of_pos (pow_pos ha _), log_pow, exp_le_exp]
    calc
      _ = s * scale n := by unfold s scale; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((le_abs_self s).trans (le_add_of_nonneg_right zero_le_one)) (Nat.cast_nonneg _)
  have hm := FiniteColumn.prod
    (u := fun j n ↦ (blockPoint A T (L+1) n j)^γ j)
    (w := fun j ↦ γ j * 3^j.val) (fun j ↦ (finite_point A hF ht j).pow (γ j))
  unfold monomialColumn
  simpa [monomialDegree] using
    (integer (A := A) (z := fun n ↦ z n i) (by positivity) hu).mul hm

end FloorProduct
