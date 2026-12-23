module

public import FloorProduct.Assembly

/-! Clearing the initial product and moving the fixed costs to a block
of adjacent variables. All constants used for clearing are chosen before
the length of the block. -/
@[expose] public section
noncomputable section
open Filter Finset Topology
namespace FloorProduct

variable {a b h : ℕ} {T : ℕ → ℕ} {A : ℝ} {e : Fin h → ℤ}

def initial (A : ℝ) (T : ℕ → ℕ) (n : ℕ) := target A n / denomProd T n ^ 2

def block (A : ℝ) (T : ℕ → ℕ) (L n : ℕ) :=
  factor A T (n + L) / (∏ j ∈ range L, factor A T (n + j)) ^ 2

def initialDen (b : ℕ) (T : ℕ → ℕ) (n : ℕ) :=
  b ^ exponent n * (∏ i ∈ range n, T i) ^ 2

def clearFactor (a b : ℕ) (T : ℕ → ℕ) (E n : ℕ) :=
  (a ^ exponent n * initialDen b T n) ^ E

def clearPower (a b : ℕ) (T : ℕ → ℕ) (E n : ℕ) (v : ℤ) :=
  (a ^ exponent n) ^ ((E : ℤ) + v).toNat * initialDen b T n ^ ((E : ℤ) - v).toNat

theorem initial_eq (hA : 1 < A) (hT : ∀ n, 0 < T n) (n : ℕ) :
    initial A T n = stage T n / factor A T n := by
  have hx := zero_lt_one.trans_le (target_one hA n)
  have hp : 0 < (T n : ℝ) := Nat.cast_pos.mpr (hT n)
  have hq := denomProd_pos hT n
  unfold initial stage factor
  field_simp

theorem stage_block (hA : 1 < A) (hT : ∀ n, 0 < T n) (L n : ℕ) :
    stage T (n + L) = initial A T n * block A T L n := by
  have h₁ := factor_pos hA hT n
  rw [initial_eq hA hT, stage_eq hA, stage_eq hA, prod_range_add, block]
  have hu := prod_pos (s := range n) fun i _ ↦ factor_pos hA hT i
  have hw := prod_pos (s := range L) fun i _ ↦ factor_pos hA hT (n + i)
  field_simp

theorem clearPower_eq (ha : 0 < a) (hb : 0 < b) (hT : ∀ n, 0 < T n)
    {E : ℕ} {v : ℤ} (hv : v.natAbs ≤ E) (n : ℕ) :
    (clearPower a b T E n v : ℝ) =
      (clearFactor a b T E n : ℝ) * initial ((a : ℝ) / b) T n ^ v := by
  have he : initial ((a : ℝ) / b) T n =
      ((a ^ exponent n : ℕ) : ℝ) / (initialDen b T n : ℝ) := by
    simp only [initial, initialDen, denomProd, target, div_pow, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_prod, div_div]
  have hu : 0 < ((a ^ exponent n : ℕ) : ℝ) := by positivity
  have hw : 0 < (initialDen b T n : ℝ) := Nat.cast_pos.mpr
    (Nat.mul_pos (pow_pos hb _) (pow_pos (prod_pos fun i _ ↦ hT i) _))
  have haux (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      x ^ ((E : ℤ) + v).toNat * y ^ ((E : ℤ) - v).toNat =
        (x * y) ^ E * (x / y) ^ v := by
    rw [← zpow_natCast x, ← zpow_natCast y,
      Int.toNat_of_nonneg (show 0 ≤ (E : ℤ) + v by omega),
      Int.toNat_of_nonneg (show 0 ≤ (E : ℤ) - v by omega),
      zpow_add₀ hx.ne', zpow_sub₀ hy.ne', zpow_natCast, zpow_natCast, mul_pow, div_zpow]
    ring
  rw [he]
  simpa only [clearPower, clearFactor, Nat.cast_mul, Nat.cast_pow] using haux _ _ hu hw

theorem factor_tendsto (hA : 1 < A) (ht : SmallError A T) :
    Tendsto (factor A T) atTop (𝓝 1) := by
  obtain ⟨R, hr, hra⟩ := exists_between hA
  simpa using ((ht.decay hr hra).summable hr).tendsto_atTop_zero.add_const 1

theorem initial_tendsto (hA : 1 < A) (hT : ∀ n, 0 < T n) (ht : SmallError A T) :
    Tendsto (initial A T) atTop (𝓝 (limit A T)) := by
  simp_rw [funext (initial_eq hA hT)]
  simpa [Pi.div_def] using ((product_limit hA hT ht).2.2.2.1.div
    (factor_tendsto hA ht) one_ne_zero)

private theorem eventual_power (hA : 1 < A) (ht : SmallError A T)
    (L : ℕ) (w : ℝ) :
    ∀ᶠ n in atTop, (T (n + L) : ℝ) ^ (w / (3 : ℝ) ^ L) ≤ target A n ^ (w + 1) := by
  have h := ((factor_tendsto hA ht).comp (tendsto_add_atTop_nat L)).rpow_const
    (p := w / (3 : ℝ) ^ L) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at h
  filter_upwards [h.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
    (target_top hA).eventually (eventually_ge_atTop 2)] with n hu hn
  have hx := zero_lt_one.trans_le (target_one hA n)
  have hpow : target A (n + L) = target A n ^ (3 ^ L : ℕ) := by
    rw [target, target, ← pow_mul, exponent, exponent, ← pow_add,
      show n + L + 1 = n + 1 + L by omega]
  have he : (T (n + L) : ℝ) = factor A T (n + L) * target A (n + L) :=
    (div_mul_cancel₀ _ (zero_lt_one.trans_le (target_one hA _)).ne').symm
  rw [he, hpow, Real.mul_rpow (show 0 ≤ factor A T (n + L) from
    div_nonneg (Nat.cast_nonneg _) (zero_lt_one.trans_le (target_one hA _)).le) (by positivity),
    ← Real.rpow_natCast_mul hx.le, Nat.cast_pow, Nat.cast_ofNat,
    mul_div_cancel₀ _ (by positivity : (3 : ℝ) ^ L ≠ 0), Real.rpow_add hx,
    Real.rpow_one, mul_comm]
  exact mul_le_mul_of_nonneg_left (hu.le.trans hn) (Real.rpow_pos_of_pos hx _).le

/-- The fixed multiplier is bounded uniformly in the block length. -/
theorem clearPower_bound (ha : 0 < a) (hb : 0 < b) (hA : 1 < (a : ℝ) / b)
    (hT : ∀ n, 0 < T n) (ht : SmallError ((a : ℝ) / b) T)
    {E : ℕ} (hv : ∀ i, (e i).natAbs ≤ E) :
    ∃ K : ℕ, ∀ᶠ n in atTop, ∀ i, (clearPower a b T E n (e i) : ℝ) ≤
      target ((a : ℝ) / b) n ^ K := by
  let A := (a : ℝ) / b
  obtain ⟨K, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hA).eventually
    (eventually_ge_atTop ((a : ℝ) ^ (2 * E)))).exists
  refine ⟨K + 1, eventually_all.mpr fun i ↦ ?_⟩
  have h₀ := (product_limit hA hT ht).2.2.2.2
  have hlim := (differentiableAt_zpow.mpr (Or.inl h₀.ne' :
    limit A T ≠ 0 ∨ 0 ≤ e i - (E : ℤ))).continuousAt.tendsto.comp (initial_tendsto hA hT ht)
  obtain ⟨B, hB⟩ := hlim.bddAbove_range
  filter_upwards [(target_top hA).eventually (eventually_ge_atTop B)] with n hn
  have hu' : ((a : ℝ) ^ exponent n) ^ (2 * E) ≤ target A n ^ K := by
    rw [pow_right_comm, target, pow_right_comm A]
    exact pow_le_pow_left₀ (by positivity) hk _
  have hi : 0 < initial A T n := div_pos (zero_lt_one.trans_le (target_one hA n))
    (pow_pos (denomProd_pos hT n) _)
  have hw : initial A T n ^ (e i - (E : ℤ)) ≤ target A n := (hB ⟨n, rfl⟩).trans hn
  have hd : 0 < (initialDen b T n : ℝ) := Nat.cast_pos.mpr
    (Nat.mul_pos (pow_pos hb _) (pow_pos (prod_pos fun i _ ↦ hT i) _))
  have he : initial A T n = (a : ℝ) ^ exponent n / (initialDen b T n : ℝ) := by
    simp only [initial, initialDen, denomProd, target, A, div_pow, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_prod, div_div]
  apply le_trans _ (show ((a : ℝ) ^ exponent n) ^ (2 * E) * initial A T n ^ (e i - (E : ℤ))
    ≤ target A n ^ (K + 1) by
      rw [pow_succ]
      exact mul_le_mul hu' hw (by positivity) (pow_pos (zero_lt_one.trans_le (target_one hA n)) _).le)
  apply le_of_eq
  rw [clearPower_eq ha hb hT (hv i), zpow_sub₀ hi.ne', zpow_natCast,
    clearFactor, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, pow_mul, ← mul_div_assoc,
    eq_div_iff (pow_pos hi _).ne', he]
  rw [div_pow, mul_pow, pow_right_comm]
  have hap : 0 < (a : ℝ) := by exact_mod_cast ha
  field_simp
  ring

/-- Exact equality after clearing the common denominator, valid for signed powers. -/
theorem cleared_form (ha : 0 < a) (hb : 0 < b) (hA : 1 < (a : ℝ) / b)
    (hT : ∀ n, 0 < T n) {E : ℕ} (hv : ∀ i, (e i).natAbs ≤ E)
    (n L : ℕ) (x : Fin h → ℤ) :
    form e (fun i ↦ (clearPower a b T E n (e i) : ℤ) * x i)
      (block ((a : ℝ) / b) T L n) =
      (clearFactor a b T E n : ℝ) * form e x (stage T (n + L)) := by
  rw [stage_block hA hT, form, form, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Int.cast_mul, Int.cast_natCast, clearPower_eq ha hb hT (hv i), mul_zpow]
  ring

/-- The hypotheses on the integer vector in Proposition 3.2, in exponential
form. In this indexing the block contains L+1 variables, and Q = 3^L. -/
def BlockSolution (A : ℝ) (T : ℕ → ℕ) (e : Fin h → ℤ) (L : ℕ)
    (i₀ : Fin h) (c : Fin h → ℤ) : Prop :=
  ∃ B : ℝ, ∃ᶠ n in atTop, ∃ z : Fin h → ℤ, z ≠ 0 ∧
    (∀ i, |(z i : ℝ)| ≤ target A n ^ B) ∧
    |form e z (block A T L n) / block A T L n ^ e i₀| ≤ target A n ^ c i₀ ∧
    ∀ i, i ≠ i₀ → |(z i : ℝ)| ≤ target A n ^ c i

private theorem power_absorb {X u v : ℝ} {K : ℕ} {d : ℤ} (hx : 1 ≤ X)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u ≤ X ^ K * X)
    (hv' : v ≤ X ^ ((d : ℝ) - ((K + 2 : ℕ) : ℝ) + 1)) :
    u * v ≤ X ^ d := by
  refine le_trans (mul_le_mul h hv' hv (hu.trans h)) ?_
  rw [← pow_succ, ← Real.rpow_natCast, ← Real.rpow_add (zero_lt_one.trans_le hx),
    ← Real.rpow_intCast]
  push_cast
  apply Real.rpow_le_rpow_of_exponent_le hx
  linarith

private theorem make_block (ha : 0 < a) (hb : 0 < b) (hA : 1 < (a : ℝ) / b)
    (hT : ∀ n, 0 < T n) (ht : SmallError ((a : ℝ) / b) T)
    {E K L : ℕ} (hv : ∀ i, (e i).natAbs ≤ E)
    (hk : ∀ᶠ n in atTop, ∀ i, (clearPower a b T E n (e i) : ℝ) ≤
      target ((a : ℝ) / b) n ^ K)
    {D : ℝ} {i₀ : Fin h} {c : Fin h → ℤ}
    (hf : ∃ᶠ n in atTop, SmallForm e (stage T n) (T n) ((3 : ℝ)^L) D i₀ (K+2) c) :
    BlockSolution ((a : ℝ) / b) T e L i₀ c := by
  let A := (a : ℝ) / b
  have hp : ∃ᶠ n in atTop, SmallForm e (stage T (n+L)) (T (n+L)) ((3 : ℝ)^L) D i₀ (K+2) c := by
    apply frequently_atTop.mpr
    intro N
    obtain ⟨m, hm, h⟩ := frequently_atTop.mp hf (N + L)
    exact ⟨m - L, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩
  have h₀ := (product_limit hA hT ht).2.2.2
  have hlim := (differentiableAt_zpow.mpr (Or.inl h₀.2.ne' :
    limit A T ≠ 0 ∨ 0 ≤ -e i₀)).continuousAt.tendsto.comp
    (h₀.1.comp (tendsto_add_atTop_nat L))
  obtain ⟨B, hB⟩ := hlim.bddAbove_range
  have hb' := (target_top hA).eventually (eventually_ge_atTop B)
  have hc := eventually_all.mpr fun i ↦ eventual_power hA ht L ((c i : ℝ) - ((K+2 : ℕ) : ℝ))
  have hd := eventual_power hA ht L (D * (3 : ℝ) ^ L)
  simp only [mul_div_cancel_right₀ _ (by positivity : (3 : ℝ) ^ L ≠ 0)] at hd
  refine ⟨(K : ℝ) + (D * (3 : ℝ)^L + 1), ?_⟩
  refine (hp.and_eventually (hk.and (hb'.and (hc.and hd)))).mono ?_
  rintro n ⟨⟨x, hx, hxD, hx₀, hxi⟩, hkn, hbn, hcn, hdn⟩
  let z := fun i ↦ (clearPower a b T E n (e i) : ℤ) * x i
  have hX := target_one hA n
  have hX₀ := zero_lt_one.trans_le hX
  have hz (i) : |(z i : ℝ)| = (clearPower a b T E n (e i) : ℝ) * |(x i : ℝ)| := by
    simp only [z, Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast]
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨j, hj⟩ := height_witness x i₀.pos
    have hxp : 0 < |(x j : ℝ)| := (zero_lt_one.trans_le hx).trans_eq hj
    have hvp : 0 < initialDen b T n := Nat.mul_pos (pow_pos hb _)
      (pow_pos (prod_pos fun i _ ↦ hT i) _)
    have hzp : 0 < |(z j : ℝ)| := by
      rw [hz]
      exact mul_pos (Nat.cast_pos.mpr (Nat.mul_pos
        (pow_pos (pow_pos ha _) _) (pow_pos hvp _))) hxp
    simp [h] at hzp
  · intro i
    rw [hz, Real.rpow_add hX₀, Real.rpow_natCast]
    exact mul_le_mul (hkn i) ((coeff_le x i).trans (hxD.trans hdn)) (abs_nonneg _) (by positivity)
  · have hs : 0 < stage T (n + L) := div_pos (Nat.cast_pos.mpr (hT _))
      (pow_pos (denomProd_pos hT _) _)
    have hi : 0 < initial A T n := div_pos hX₀ (pow_pos (denomProd_pos hT n) _)
    have hst : stage T (n+L) ^ (-e i₀) ≤ target A n := (hB ⟨n, rfl⟩).trans hbn
    have he : form e z (block A T L n) / block A T L n ^ e i₀ =
        (clearPower a b T E n (e i₀) : ℝ) * stage T (n + L) ^ (-e i₀) *
          form e x (stage T (n+L)) := by
      rw [cleared_form ha hb hA hT hv, clearPower_eq ha hb hT (hv i₀),
        zpow_neg, stage_block hA hT, mul_zpow]
      rw [mul_inv, ← mul_assoc, mul_assoc _ (initial A T n ^ e i₀),
        mul_inv_cancel₀ (zpow_ne_zero _ hi.ne')]
      ring
    rw [he, abs_mul, abs_of_nonneg (show 0 ≤ (clearPower a b T E n (e i₀) : ℝ) *
      stage T (n + L) ^ (-e i₀) by positivity)]
    exact power_absorb hX (by positivity) (abs_nonneg _)
      (mul_le_mul (hkn i₀) hst (by positivity) (by positivity)) (hx₀.trans (hcn i₀))
  · intro i hne
    rw [hz]
    exact power_absorb hX (Nat.cast_nonneg _) (abs_nonneg _)
      ((hkn i).trans (le_mul_of_one_le_right (by positivity) hX))
      ((hxi i hne).trans (hcn i))

/-- The reduction in §5. A counterexample gives a positive-height integer
block problem with fixed costs for every sufficiently large block length. -/
theorem failing_block (ha : 0 < a) (hb : 0 < b) (hA : 1 < (a : ℝ) / b)
    (hT : ∀ n, 0 < T n) (ht : SmallError ((a : ℝ) / b) T)
    (hh : 0 < h) (hf : ¬ BoxEstimate T e) :
    ∀ᶠ L : ℕ in atTop, ∃ (i₀ : Fin h) (c : Fin h → ℤ),
      (∑ i, ((c i : ℝ) + h + 1)) = 0 ∧ (∀ i, i ≠ i₀ → 0 ≤ c i) ∧
      BlockCosts e (fun i ↦ (c i : ℝ) + h + 1) i₀ ((3 : ℝ)^L) ∧
      BlockSolution ((a : ℝ) / b) T e L i₀ c := by
  let E := univ.sup fun i ↦ (e i).natAbs
  have hv (i) : (e i).natAbs ≤ E := le_sup (f := fun j ↦ (e j).natAbs) (mem_univ i)
  obtain ⟨K, hk⟩ := clearPower_bound ha hb hA hT ht hv
  have htop : Tendsto (fun n ↦ (T n : ℝ)) atTop atTop := by
    have h := (factor_tendsto hA ht).pos_mul_atTop zero_lt_one (target_top hA)
    refine h.congr fun n ↦ ?_
    exact div_mul_cancel₀ _ (zero_lt_one.trans_le (target_one hA n)).ne'
  obtain ⟨D, hD⟩ := failing_costs hh htop hf (K+2)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 3 by norm_num)).eventually hD]
    with L hL
  obtain ⟨i₀, c, hsum, hpos, hcost, hsmall⟩ := hL
  exact ⟨i₀, c, hsum, hpos, hcost, make_block ha hb hA hT ht hv hk hsmall⟩

end FloorProduct
