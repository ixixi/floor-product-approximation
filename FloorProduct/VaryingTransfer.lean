module

public import FloorProduct.Block

/-! Bounded varying powers. At stage n the prefix stops just before n.
A coefficient width μ in the normalization of its last factor therefore
gives width μ/3 at the scale X_n. The relative order of the coordinates
may vary from factor to factor. -/

@[expose] public section
noncomputable section
namespace FloorProduct.Varying
open Finset Filter Real Topology

variable {A R : ℝ} {T : ℕ → ℕ} {h E : ℕ} {v : ℕ → ℤ} {u : Fin h → ℕ → ℤ}

/-- Uniform bound, including the finitely many unconstrained initial powers. -/
def Bounded (u : Fin h → ℕ → ℤ) : Prop := ∃ E : ℕ, ∀ i j, (u i j).natAbs ≤ E

/-- Only eventual pairwise separation is needed. -/
def Gaps (u : Fin h → ℕ → ℤ) : Prop :=
  ∀ᶠ j in atTop, ∀ i k : Fin h, i ≠ k → 2 ≤ |u i j - u k j|

def partialProd (A : ℝ) (T : ℕ → ℕ) (v : ℕ → ℤ) (n : ℕ) :=
  ∏ j ∈ range n, factor A T j ^ v j

def coord (A : ℝ) (T : ℕ → ℕ) (v : ℕ → ℤ) :=
  ∏' j, factor A T j ^ v j

def linear (x : Fin h → ℤ) (y : Fin h → ℝ) := ∑ i, (x i : ℝ) * y i

def weight (x : Fin h → ℤ) (y : Fin h → ℝ) := box x / height x * |linear x y|

/-- A fixed box is tested at every sufficiently late stage whose last
exponent column satisfies the strict region condition for that box. -/
def BoxEstimate (A : ℝ) (T : ℕ → ℕ) (u : Fin h → ℕ → ℤ) : Prop :=
  ∀ μ : Fin h → ℝ, (∀ i, 0 ≤ μ i) → ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
    Region (fun i ↦ u i (n-1)) μ → ∀ x : Fin h → ℤ, 1 ≤ height x →
      (∀ i, |(x i : ℝ)| ≤ target A n ^ (μ i / 3)) →
      target A n ^ (-η) ≤ weight x (fun i ↦ partialProd A T (u i) n)

/-- The common width implied by pairwise separation of at least two. -/
def FiniteEstimate (A : ℝ) (T : ℕ → ℕ) (u : Fin h → ℕ → ℤ) : Prop :=
  ∀ ε η : ℝ, 0 < ε → 0 < η → ∀ᶠ n in atTop, ∀ x : Fin h → ℤ,
    1 ≤ height x → height x ≤ target A n ^ (2/3 - ε) →
    target A n ^ (-η) ≤ weight x (fun i ↦ partialProd A T (u i) n)

/-- The minimum gap in the current column is attained, independently
of the ordering of that column. -/
theorem column_gap (hh : 2 ≤ h) {e : Fin h → ℤ}
    (hg : ∀ i j, i ≠ j → 2 ≤ |e i - e j|) : ∃ k, 2 ≤ k ∧ MinGap e k := by
  let S := (univ : Finset (Fin h × Fin h)).filter fun a ↦ a.1 ≠ a.2
  have hn : S.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [S]⟩
  obtain ⟨⟨i,j⟩,hij,hmin⟩ := S.exists_min_image (fun a ↦ (e a.1 - e a.2).natAbs) hn
  have hne : i ≠ j := (mem_filter.mp hij).2
  have hgap : 2 ≤ (e i - e j).natAbs := by
    have h := hg i j hne
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  refine ⟨_, hgap, by omega, ?_, i, j, hne, rfl⟩
  exact fun a b hab ↦ hmin (a,b) (mem_filter.mpr ⟨mem_univ _,hab⟩)

/-- Apply the sharp region to the last column, using its full span on
every subset of coordinates. -/
theorem BoxEstimate.finite (hb : BoxEstimate A T u) (hA : 1 < A)
    (hh : 2 ≤ h) (hg : Gaps u) : FiniteEstimate A T u := by
  intro ε η hε hη
  let m := max 0 (2 - 3*ε)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hg
  filter_upwards [hb (fun _ ↦ m) (fun _ ↦ le_max_left _ _) η hη,
    eventually_ge_atTop (N+1)] with n hn hn'
  obtain ⟨k,hk,he⟩ := column_gap (e := fun i ↦ u i (n-1)) hh (hN _ (by omega))
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hm : m < k := max_lt (by linarith) (by linarith)
  intro x hx hb'
  refine hn (he.region hm) x hx fun i ↦ (coeff_le x i).trans (hb'.trans ?_)
  apply Real.rpow_le_rpow_of_exponent_le (target_one hA n)
  linarith [show 2 - 3*ε ≤ m from le_max_right _ _]

def LimitEstimate (A : ℝ) (T : ℕ → ℕ) (u : Fin h → ℕ → ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ H₀ : ℝ, ∀ x : Fin h → ℤ,
    H₀ ≤ height x → height x ^ (-ε) ≤ weight x (fun i ↦ coord A T (u i))

private theorem abs_cast_le {z : ℤ} (hz : z.natAbs ≤ E) : |(z : ℝ)| ≤ E := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact_mod_cast hz

theorem positive (hA : 1 < A) (hT : ∀ n, 0 < T n) (v : ℕ → ℤ) (n : ℕ) :
    0 < partialProd A T v n :=
  prod_pos fun i _ ↦ zpow_pos (factor_pos hA hT i) _

private theorem logs (hd : Decay A T R) (hr : 1 < R) (hv : ∀ j, (v j).natAbs ≤ E) :
    Summable (fun j ↦ log (factor A T j ^ v j)) := by
  apply ((hd.logs hr).abs.mul_left (E : ℝ)).of_norm_bounded
  intro j
  rw [log_zpow, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_cast_le (hv j)) (abs_nonneg _)

/-- Absolute convergence of the logarithms and a positive infinite product. -/
theorem product (hA : 1 < A) (hT : ∀ n, 0 < T n) (ht : SmallError A T)
    (hv : ∀ j, (v j).natAbs ≤ E) :
    Summable (fun j ↦ |log (factor A T j ^ v j)|) ∧
    HasProd (fun j ↦ factor A T j ^ v j) (coord A T v) ∧ 0 < coord A T v := by
  obtain ⟨R,hr,hra⟩ := exists_between hA
  have hs := logs (ht.decay hr hra) hr hv
  have hp := Real.hasProd_of_hasSum_log
    (fun j ↦ zpow_pos (factor_pos hA hT j) (v j)) hs.hasSum
  exact ⟨hs.abs,hp.multipliable.hasProd,by rw [coord,hp.tprod_eq]; exact exp_pos _⟩

theorem coordinate_error (hd : Decay A T R) (hr : 1 < R) (hA : 1 < A)
    (hT : ∀ n, 0 < T n) (hv : ∀ j, (v j).natAbs ≤ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, |partialProd A T v n - coord A T v| ≤ C / target R n := by
  have ht : Tendsto (factor A T) atTop (𝓝 1) := by
    simpa using (hd.summable hr).tendsto_atTop_zero.add_const 1
  obtain ⟨D,hD,hlog⟩ := local_bound (Real.differentiableAt_log one_ne_zero) ht
  let f := fun j ↦ log (factor A T j ^ v j)
  let s := fun n ↦ ∑ j ∈ range n, f j
  have hstep : ∀ᶠ n in atTop, |s (n+1) - s n| ≤ ((E:ℝ)+1) * D / target R n := by
    filter_upwards [hd,hlog] with n hn hln
    rw [log_one, sub_zero] at hln
    simp only [s, f, sum_range_succ, add_sub_cancel_left, log_zpow, abs_mul, div_eq_mul_inv,
      mul_assoc]
    exact mul_le_mul ((abs_cast_le (hv n)).trans (by linarith))
      (hln.trans (mul_le_mul_of_nonneg_left hn hD.le)) (abs_nonneg _) (by positivity)
  have hs : Tendsto s atTop (𝓝 (∑' j, f j)) := (logs hd hr hv).hasSum.tendsto_sum_nat
  have htail := tail_bound hr (by positivity) hs hstep
  obtain ⟨C,hC,herr⟩ := local_bound Real.differentiableAt_exp hs
  have hp := Real.hasProd_of_hasSum_log
    (fun j ↦ zpow_pos (factor_pos hA hT j) (v j)) (logs hd hr hv).hasSum
  refine ⟨C * (2 * (((E:ℝ)+1) * D)),by positivity,?_⟩
  filter_upwards [htail,herr] with n hn he
  have heq : partialProd A T v n = exp (s n) := by
    unfold s f partialProd
    rw [exp_sum]
    exact prod_congr rfl fun j _ ↦ (exp_log (zpow_pos (factor_pos hA hT j) _)).symm
  rw [heq, coord, hp.tprod_eq, mul_div_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left hn hC.le)

theorem weighted_error (hd : Decay A T R) (hr : 1 < R) (hA : 1 < A)
    (hT : ∀ n, 0 < T n) (hu : Bounded u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ x : Fin h → ℤ, 1 ≤ height x →
      weight x (fun i ↦ partialProd A T (u i) n) - weight x (fun i ↦ coord A T (u i)) ≤
        C * height x ^ h / target R n := by
  obtain ⟨E,hE⟩ := hu
  choose c hc h using fun i ↦ coordinate_error hd hr hA hT (hE i)
  have hsum : 0 ≤ ∑ i, c i := sum_nonneg fun i _ ↦ (hc i).le
  refine ⟨∑ i, c i, hsum, ?_⟩
  filter_upwards [eventually_all.mpr h] with n hn
  intro x hx
  have hx0 := zero_lt_one.trans_le hx
  have hR := zero_lt_one.trans_le (target_one hr n)
  have hf : |linear x (fun i ↦ partialProd A T (u i) n) - linear x (fun i ↦ coord A T (u i))| ≤
      ∑ i, height x * (c i / target R n) := by
    unfold linear
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul (coeff_le x i) (hn i) (abs_nonneg _) hx0.le
  rw [← mul_sum, ← sum_div] at hf
  unfold weight
  rw [← mul_sub]
  calc
    _ ≤ box x / height x * (height x * ((∑ i, c i) / target R n)) :=
      mul_le_mul_of_nonneg_left ((abs_sub_abs_le_abs_sub _ _).trans hf)
        (div_nonneg (box_pos x).le hx0.le)
    _ = (∑ i, c i) * box x / target R n := by field_simp
    _ ≤ _ := by gcongr; exact box_le hx

/-- The analytic transfer does not need separation of the powers. -/
theorem transfer (hA : 1 < A) (hT : ∀ n, 0 < T n) (ht : SmallError A T)
    (hu : Bounded u) (hfin : FiniteEstimate A T u) :
    LimitEstimate A T u := by
  intro ε he
  let R := (A+1)/2
  have hr : 1 < R := by unfold R; linarith
  have hra : R < A := by unfold R; linarith
  have har : A ≤ R ^ 2 := by unfold R; nlinarith [sq_nonneg (A-1)]
  obtain ⟨C,hc,hErr⟩ := weighted_error (ht.decay hr hra) hr hA hT hu
  let d := 2*h+2
  obtain ⟨η,hη,ha⟩ := absorb_error (d*3*2) (by unfold d; omega) h hc he
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hfin (1/6) η (by norm_num) hη).and hErr)
  obtain ⟨H₀,hH⟩ := eventually_atTop.mp (((eventually_ge_atTop (1:ℝ)).and ha).and
    ((tendsto_pow_atTop (show d ≠ 0 by unfold d; omega)).eventually
      (eventually_gt_atTop (target R N))))
  refine ⟨H₀,?_⟩
  intro x hx
  obtain ⟨⟨hx1,hab⟩,hbig⟩ := hH _ hx
  obtain ⟨n,hn,hlo,hhi⟩ := first_stage hr N hbig
  have hX : target R n ≤ target A n := pow_le_pow_left₀ (by linarith) hra.le _
  have hY : target A n ≤ height x ^ (d*3*2) := by
    have h₂ : target A n ≤ target R n ^ 2 := by
      unfold target
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by linarith) har _
    rw [pow_mul, pow_mul]
    exact h₂.trans (pow_le_pow_left₀ (zero_le_one.trans (target_one hr n)) hhi _)
  have hh : height x ≤ target A n ^ (2/3 - (1/6:ℝ)) := by
    rw [show 2/3 - (1/6:ℝ) = 1/2 by norm_num, ← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le
      ((pow_le_pow_right₀ hx1 (show 2 ≤ d by unfold d; omega)).trans (hlo.trans hX))
  have h₁ := (hN n hn).1 x hx1 hh
  have h₂ := (hN n hn).2 x hx1
  have h₃ := hab (target A n) (target R n)
    ((pow_le_pow_right₀ hx1 (show 2 ≤ d by unfold d; omega)).trans (hlo.trans hX)) hY
    ((pow_le_pow_right₀ hx1 (show h+2 ≤ d by unfold d; omega)).trans hlo)
  linarith

end FloorProduct.Varying
