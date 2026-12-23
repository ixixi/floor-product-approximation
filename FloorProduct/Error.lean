module

public import FloorProduct.ProductLimit

/-! A tail estimate by telescoping. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace FloorProduct

theorem local_bound {f : ℝ → ℝ} {x : ℝ} {u : ℕ → ℝ}
    (hf : DifferentiableAt ℝ f x) (hu : Tendsto u atTop (𝓝 x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, |f (u n) - f x| ≤ C * |u n - x| := by
  obtain ⟨C, hc, h⟩ := hf.isBigO_sub.exists_pos
  exact ⟨C, hc, hu.eventually (by simpa only [Real.norm_eq_abs] using h.bound)⟩

variable {A R : ℝ} {T : ℕ → ℕ}

/-- A step bounded by C/X_n costs at most 2C/X_n over the whole remaining tail. -/
theorem tail_bound {u : ℕ → ℝ} {x C : ℝ} (hr : 1 < R) (hc : 0 < C)
    (hu : Tendsto u atTop (𝓝 x))
    (hs : ∀ᶠ n in atTop, |u (n+1) - u n| ≤ C / target R n) :
    ∀ᶠ n in atTop, |u n - x| ≤ 2*C / target R n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hs.and (tendsto_atTop.1 (target_top hr) 2))
  filter_upwards [eventually_ge_atTop N] with n hn
  apply le_of_tendsto (tendsto_const_nhds.sub hu).abs
  filter_upwards [eventually_ge_atTop n] with m hm
  have h : |u n - u m| + 2*C / target R m ≤ 2*C / target R n := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      obtain ⟨hs', h2⟩ := hN m (hn.trans hm)
      have hx : 0 < target R m := by linarith
      have hd : 2*C / target R (m+1) ≤ C / target R m := by
        rw [target_cube]
        field_simp
        nlinarith
      rw [abs_sub_comm] at hs'
      simp only [div_eq_mul_inv] at ih hs' hd ⊢
      linarith [abs_sub_le (u n) (u m) (u (m+1))]
  exact (le_add_of_nonneg_right (div_nonneg (by positivity)
    (zero_le_one.trans (target_one hr m)))).trans h

theorem Decay.error (hd : Decay A T R) (hr : 1 < R) (hA : 1 < A)
    (hT : ∀ n, 0 < T n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, |stage T n - limit A T| ≤ C / target R n := by
  obtain ⟨hp, hp0⟩ := hd.product hr hA hT
  let q (n : ℕ) := ∏ i ∈ range n, factor A T i
  let b := ∏' i, factor A T i
  have hq : Tendsto q atTop (𝓝 b) := hp.tendsto_prod_nat
  have hb : 0 < b := hp0
  let f (x : ℝ) := A ^ 3 / x ^ 2
  have hf : DifferentiableAt ℝ f b :=
    (differentiableAt_const _).div (differentiableAt_id.pow 2) (by simp; positivity)
  obtain ⟨C, hc, hC⟩ := local_bound hf hq
  have hstep : ∀ᶠ n in atTop, |q (n+1) - q n| ≤ (|b|+1) / target R n := by
    filter_upwards [hd, hq.abs.eventually (gt_mem_nhds (by linarith : |b| < |b|+1))] with n hn hqn
    rw [show q (n+1) - q n = q n * (factor A T n - 1) by
      simp only [q, prod_range_succ]; ring, abs_mul, div_eq_mul_inv]
    exact mul_le_mul hqn.le hn (abs_nonneg _) (by positivity)
  have htail := tail_bound hr (by positivity) hq hstep
  have hfn : Tendsto (fun n ↦ f (q n)) atTop (𝓝 (f b)) := hf.continuousAt.tendsto.comp hq
  refine ⟨(|f b| + 1) + C * (2*(|b|+1)), by positivity, ?_⟩
  filter_upwards [hd, htail, hC,
    hfn.abs.eventually (gt_mem_nhds (by linarith : |f b| < |f b|+1))] with n hn ht hcn hfn'
  have he : stage T n = f (q n) * factor A T n := by
    rw [stage_eq hA]
    unfold f q
    ring
  rw [he, add_div, mul_div_assoc]
  refine (abs_sub_le _ (f (q n)) _).trans (add_le_add ?_ (hcn.trans
    (mul_le_mul_of_nonneg_left ht hc.le)))
  rw [← mul_sub_one, abs_mul, div_eq_mul_inv]
  exact mul_le_mul hfn'.le hn (abs_nonneg _) (by positivity)

/-- MF1. No rationality, primality or coprimality is required. -/
theorem floor_limit (hA : 1 < A) :
    Tendsto (stage (floors A)) atTop (𝓝 (limit A (floors A))) ∧
    0 < limit A (floors A) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      |stage (floors A) n - limit A (floors A)| ≤ C / floors A n := by
  obtain ⟨ht, hp⟩ := (floor_decay hA).stage_limit hA hA (floors_one hA)
  obtain ⟨C, hc, h⟩ := (floor_decay hA).error hA hA (floors_one hA)
  refine ⟨ht, hp, C, hc, ?_⟩
  filter_upwards [h] with n hn
  exact hn.trans (div_le_div_of_nonneg_left hc.le (Nat.cast_pos.mpr (floors_one hA n))
    (Nat.floor_le (zero_le_one.trans (target_one hA n))))

end FloorProduct
