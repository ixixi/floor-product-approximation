module

public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

/-! Index `n` represents stage `j = n + 1`. In particular the first denominator is 1. -/

@[expose] public section
noncomputable section
open Finset Filter Topology
namespace FloorProduct

def exponent (n : ℕ) : ℕ := 3 ^ (n + 1)
def target (A : ℝ) (n : ℕ) : ℝ := A ^ exponent n
def floors (A : ℝ) (n : ℕ) : ℕ := ⌊target A n⌋₊
def factor (A : ℝ) (T : ℕ → ℕ) (n : ℕ) : ℝ := T n / target A n
def denomProd (T : ℕ → ℕ) (n : ℕ) : ℝ := ∏ i ∈ range n, (T i : ℝ)
def stage (T : ℕ → ℕ) (n : ℕ) : ℝ := T n / denomProd T n ^ 2
def limit (A : ℝ) (T : ℕ → ℕ) : ℝ := A ^ 3 / (∏' n, factor A T n) ^ 2

theorem geometricSum (n : ℕ) : 2 * (∑ i ∈ range n, exponent i) + 3 = exponent n := by
  induction n with
  | zero => norm_num [exponent]
  | succ n ih =>
    rw [sum_range_succ, show exponent (n+1) = exponent n * 3 by simp [exponent, pow_succ]]
    omega

theorem target_cube (A : ℝ) (n : ℕ) : target A (n + 1) = target A n ^ 3 := by
  unfold target exponent
  rw [pow_succ 3 (n + 1), pow_mul]

variable {A : ℝ} {T : ℕ → ℕ}

theorem target_one (hA : 1 < A) (n : ℕ) : 1 ≤ target A n :=
  one_le_pow₀ hA.le

theorem target_top (hA : 1 < A) : Tendsto (target A) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt hA).comp
    ((tendsto_pow_atTop_atTop_of_one_lt (show 1 < (3 : ℕ) by decide)).comp
      (tendsto_add_atTop_nat 1))

theorem floors_one (hA : 1 < A) (n : ℕ) : 1 ≤ floors A n :=
  Nat.le_floor (by simpa using target_one hA n)

theorem floors_top (hA : 1 < A) : Tendsto (fun n ↦ (floors A n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp (target_top hA))

theorem denomProd_pos (hT : ∀ n, 0 < T n) (n : ℕ) : 0 < denomProd T n :=
  prod_pos fun i _ ↦ Nat.cast_pos.mpr (hT i)

theorem stage_eq (hA : 1 < A) (T : ℕ → ℕ) (n : ℕ) :
    stage T n = A ^ 3 * factor A T n / (∏ i ∈ range n, factor A T i) ^ 2 := by
  have h : 0 < A := by linarith
  have hx : target A n = (∏ i ∈ range n, target A i) ^ 2 * A ^ 3 := by
    unfold target
    rw [prod_pow_eq_pow_sum, ← pow_mul, ← pow_add, Nat.mul_comm _ 2, geometricSum]
  unfold stage denomProd factor
  rw [prod_div_distrib, hx]
  have hp : 0 < ∏ i ∈ range n, target A i :=
    prod_pos fun i _ ↦ lt_of_lt_of_le zero_lt_one (target_one hA i)
  rw [div_pow, div_div_eq_mul_div, ← mul_div_assoc]
  field_simp

/-- A two-term obstruction at the endpoint, including negative exponents. -/
theorem boundary (hT : ∀ n, 0 < T n) (n k : ℕ) (e : ℤ) :
    denomProd T n ^ (2*k) * stage T n ^ (e + k) = (T n : ℝ) ^ k * stage T n ^ e := by
  have hp := denomProd_pos hT n
  have hs : 0 < stage T n := div_pos (Nat.cast_pos.mpr (hT n)) (by positivity)
  rw [zpow_add₀ hs.ne', zpow_natCast, pow_mul]
  calc
    _ = (denomProd T n ^ 2 * stage T n) ^ k * stage T n ^ e := by rw [mul_pow]; ring
    _ = _ := by rw [show denomProd T n ^ 2 * stage T n = T n by unfold stage; field_simp]

end FloorProduct
