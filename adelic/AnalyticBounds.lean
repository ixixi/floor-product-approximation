module

public import FloorProduct.VaryingTransfer

/-! The two-sided comparisons used in §§2 and 5. The weight retains
the product of the coefficient sizes before bounding it by H^h. -/
@[expose] public noncomputable section
namespace FloorProduct
open Filter Finset

variable {h : ℕ} {T : ℕ → ℕ} {a R : ℝ}

/-- The final comparison of Lemma 2.1, for any real base. -/
theorem denom_comparable (ha : 1 < a) (hT : ∀ n, 0 < T n) (ht : SmallError a T) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᶠ n in atTop,
      b * T n ≤ denomProd T n ^ 2 ∧ denomProd T n ^ 2 ≤ B * T n := by
  obtain ⟨_, _, _, h, hp⟩ := product_limit ha hT ht
  have hl : 0 < limit a T / 2 := by positivity
  have hu : 0 < 2 * limit a T := by positivity
  refine ⟨(2 * limit a T)⁻¹, (limit a T / 2)⁻¹, inv_pos.mpr hu, inv_pos.mpr hl, ?_⟩
  filter_upwards [h.eventually_const_lt (show limit a T / 2 < limit a T by linarith),
    h.eventually_lt_const (show limit a T < 2 * limit a T by linarith)] with n hn hm
  have hn' := sq_pos_of_pos (denomProd_pos hT n)
  exact ⟨(inv_mul_le_iff₀ hu).mpr ((div_le_iff₀ hn').mp hm.le),
    (le_inv_mul_iff₀ hl).mpr ((le_div_iff₀ hn').mp hn.le)⟩

/-- A simultaneous coordinate estimate gives an error proportional to
the product of the coefficient sizes, uniformly in the vector. -/
theorem weight_error_of_coordinates {y u c : Fin h → ℝ} {Y : ℝ} (hY : 0 < Y)
    (he : ∀ i, |y i - u i| ≤ c i / Y) (x : Fin h → ℤ) (hx : 1 ≤ height x) :
    |Varying.weight x y - Varying.weight x u| ≤ (∑ i, c i) * box x / Y := by
  have hx0 := zero_lt_one.trans_le hx
  have hf : |Varying.linear x y - Varying.linear x u| ≤
      ∑ i, height x * (c i / Y) := by
    unfold Varying.linear
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul (coeff_le x i) (he i) (abs_nonneg _) hx0.le
  rw [← mul_sum, ← sum_div] at hf
  have hb := div_nonneg (box_pos x).le hx0.le
  unfold Varying.weight
  rw [← mul_sub, abs_mul, abs_of_nonneg hb]
  refine (mul_le_mul_of_nonneg_left ((abs_abs_sub_abs_le_abs_sub _ _).trans hf) hb).trans_eq ?_
  field_simp

/-- The absolute error in the proof of Theorem 1.2, including signed powers. -/
theorem abs_weighted_error (hd : Decay a T R) (hr : 1 < R) (ha : 1 < a)
    (hT : ∀ n, 0 < T n) (e : Fin h → ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ x : Fin h → ℤ, 1 ≤ height x →
      |weighted e x (stage T n) - weighted e x (limit a T)| ≤ C * box x / target R n := by
  obtain ⟨hu, hp⟩ := hd.stage_limit hr ha hT
  obtain ⟨D, hD, hErr⟩ := hd.error hr ha hT
  choose c hc he using fun i ↦ local_bound
    (differentiableAt_zpow.mpr (Or.inl hp.ne' : limit a T ≠ 0 ∨ 0 ≤ e i)) hu
  refine ⟨∑ i, c i * D, sum_nonneg fun i _ ↦ mul_nonneg (hc i).le hD.le, ?_⟩
  filter_upwards [hErr, eventually_all.mpr he] with n hn h
  refine weight_error_of_coordinates (y := fun i ↦ stage T n ^ e i)
    (u := fun i ↦ limit a T ^ e i) (c := fun i ↦ c i * D)
    (zero_lt_one.trans_le (target_one hr n)) ?_
  intro i
  rw [mul_div_assoc]
  exact (h i).trans (mul_le_mul_of_nonneg_left hn (hc i).le)

/-- The absolute truncation error in Theorem 5.1. The prefix ends
immediately before factor n, so the denominator uses the next factor. -/
theorem Varying.abs_weighted_error {u : Fin h → ℕ → ℤ} (hd : Decay a T R)
    (hr : 1 < R) (ha : 1 < a) (hT : ∀ n, 0 < T n) (hu : Varying.Bounded u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ x : Fin h → ℤ, 1 ≤ height x →
      |Varying.weight x (fun i ↦ Varying.partialProd a T (u i) n) -
        Varying.weight x (fun i ↦ Varying.coord a T (u i))| ≤ C * box x / target R n := by
  obtain ⟨E, hE⟩ := hu
  choose c hc he using fun i ↦ Varying.coordinate_error hd hr ha hT (hE i)
  refine ⟨∑ i, c i, sum_nonneg fun i _ ↦ (hc i).le, ?_⟩
  filter_upwards [eventually_all.mpr he] with n hn
  exact weight_error_of_coordinates (zero_lt_one.trans_le (target_one hr n)) hn

end FloorProduct
