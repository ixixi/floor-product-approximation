module

public import FloorProduct.Basic

/-! Absolute convergence and the limit formula. The base can be real in this part. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace FloorProduct

/-- The upper bound formulation of log(1 + |T - X|) = o(3^j). -/
def SmallError (A : ℝ) (T : ℕ → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
    Real.log (1 + |(T n : ℝ) - target A n|) ≤ exponent n * δ

def Decay (A : ℝ) (T : ℕ → ℕ) (R : ℝ) : Prop :=
  ∀ᶠ n in atTop, |factor A T n - 1| ≤ (target R n)⁻¹

variable {A R : ℝ} {T : ℕ → ℕ}

theorem factor_error (hA : 1 < A) (T : ℕ → ℕ) (n : ℕ) :
    |factor A T n - 1| = |(T n : ℝ) - target A n| / target A n := by
  have hx : 0 < target A n := zero_lt_one.trans_le (target_one hA n)
  rw [factor, div_sub_one hx.ne', abs_div, abs_of_pos hx]

theorem SmallError.decay (ht : SmallError A T) (hr : 1 < R) (hra : R < A) :
    Decay A T R := by
  have hr0 : 0 < R := by linarith
  have ha0 : 0 < A := by linarith
  filter_upwards [ht _ (sub_pos.mpr (Real.log_lt_log hr0 hra))] with n hn
  rw [factor_error (hr.trans hra)]
  have hb := (Real.log_le_iff_le_exp (by positivity)).mp hn
  rw [mul_sub, Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log ha0, Real.exp_log hr0] at hb
  have hx : 0 < target A n := by unfold target; positivity
  rw [div_le_iff₀ hx, inv_mul_eq_div]
  unfold target at hb ⊢
  linarith

theorem floor_decay (hA : 1 < A) : Decay A (floors A) A := by
  filter_upwards with n
  have hx : 0 < target A n := zero_lt_one.trans_le (target_one hA n)
  rw [factor_error hA, abs_sub_comm, floors, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hx.le)),
    ← one_div]
  exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one (target A n)]) hx.le

theorem Decay.summable (hd : Decay A T R) (hr : 1 < R) :
    Summable (fun n ↦ factor A T n - 1) := by
  have hr0 : 0 < R := by linarith
  apply (summable_geometric_of_lt_one (inv_nonneg.mpr hr0.le)
    (inv_lt_one_of_one_lt₀ hr)).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hd] with n hn
  have he : n ≤ exponent n := by
    apply (Nat.lt_two_pow_self (n := n)).le.trans
    exact (Nat.pow_le_pow_left (by decide : 2 ≤ 3) n).trans
      (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_succ n))
  rw [Real.norm_eq_abs, inv_pow]
  apply hn.trans
  simpa only [target, one_div] using one_div_le_one_div_of_le (pow_pos hr0 n) (pow_le_pow_right₀ hr.le he)

theorem Decay.logs (hd : Decay A T R) (hr : 1 < R) :
    Summable (fun n ↦ Real.log (factor A T n)) := by
  simpa only [add_sub_cancel] using Real.summable_log_one_add_of_summable (hd.summable hr)

theorem factor_pos (hA : 1 < A) (hT : ∀ n, 0 < T n) (n : ℕ) :
    0 < factor A T n :=
  div_pos (Nat.cast_pos.mpr (hT n)) (zero_lt_one.trans_le (target_one hA n))

theorem Decay.product (hd : Decay A T R) (hr : 1 < R) (hA : 1 < A)
    (hT : ∀ n, 0 < T n) :
    HasProd (factor A T) (∏' n, factor A T n) ∧ 0 < ∏' n, factor A T n := by
  have hp := Real.hasProd_of_hasSum_log (factor_pos hA hT) (hd.logs hr).hasSum
  exact ⟨hp.multipliable.hasProd, hp.tprod_eq.symm ▸ Real.exp_pos _⟩

theorem Decay.stage_limit (hd : Decay A T R) (hr : 1 < R) (hA : 1 < A)
    (hT : ∀ n, 0 < T n) :
    Tendsto (stage T) atTop (𝓝 (limit A T)) ∧ 0 < limit A T := by
  obtain ⟨hp, hp0⟩ := hd.product hr hA hT
  have ha : 0 < A := by linarith
  have hu : Tendsto (factor A T) atTop (𝓝 1) := by
    simpa using (hd.summable hr).tendsto_atTop_zero.add_const 1
  refine ⟨?_, by unfold limit; positivity⟩
  simp_rw [funext (stage_eq hA T)]
  simpa [limit, Pi.div_def] using (hu.const_mul (A ^ 3)).div (hp.tendsto_prod_nat.pow 2) (by positivity)

theorem product_limit (hA : 1 < A) (hT : ∀ n, 0 < T n) (ht : SmallError A T) :
    Summable (fun n ↦ |Real.log (factor A T n)|) ∧
    HasProd (factor A T) (∏' n, factor A T n) ∧ 0 < (∏' n, factor A T n) ∧
    Tendsto (stage T) atTop (𝓝 (limit A T)) ∧ 0 < limit A T := by
  obtain ⟨R, hr, hra⟩ := exists_between hA
  have hd := ht.decay hr hra
  obtain ⟨hp, hp0⟩ := hd.product hr hA hT
  exact ⟨(hd.logs hr).abs, hp, hp0, hd.stage_limit hr hA hT⟩

end FloorProduct
