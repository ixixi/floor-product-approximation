module

public import FloorProduct.Forms

/-! Transfer from a uniform finite-stage estimate to the limiting real number. -/
@[expose] public section
noncomputable section
open Filter Topology
namespace FloorProduct

variable {A R : ℝ} {T : ℕ → ℕ} {h k : ℕ} {e : Fin h → ℤ}

theorem first_stage (hr : 1 < R) (N : ℕ) {Y : ℝ} (hy : target R N < Y) :
    ∃ n ≥ N, Y ≤ target R n ∧ target R n ≤ Y ^ 3 := by
  have hex : ∃ n, N ≤ n ∧ Y ≤ target R n :=
    ((eventually_ge_atTop N).and (tendsto_atTop.1 (target_top hr) Y)).exists
  obtain ⟨hn, hl⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, hn, hl, ?_⟩
  have hlt : N < Nat.find hex := hn.lt_of_ne (by intro he; rw [he] at hy; exact hy.not_ge hl)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hex ≠ 0 by omega)
  have hp : target R m < Y := by
    by_contra! h
    exact Nat.find_min hex (show m < Nat.find hex by omega) ⟨by omega, h⟩
  rw [hm, target_cube]
  exact pow_le_pow_left₀ (zero_le_one.trans (target_one hr m)) hp.le _

/-- The upper exponent is intentionally coarse so that a perturbed sequence works too. -/
theorem stage_window (hd : Decay A T R) (hr : 1 < R) (hra : R ≤ A)
    (har : A ≤ R ^ 2) (d N : ℕ) (hdim : 3 ≤ d) :
    ∀ᶠ H : ℝ in atTop, ∃ n ≥ N, H ^ d ≤ target R n ∧
      H ^ 2 ≤ (T n : ℝ) ∧ (T n : ℝ) ≤ H ^ (d * 3 * 2 + 1) := by
  have hu : Tendsto (factor A T) atTop (𝓝 1) := by
    simpa using (hd.summable hr).tendsto_atTop_zero.add_const 1
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((eventually_ge_atTop N).and
    (hu.eventually (Ioo_mem_nhds (by norm_num : (1:ℝ)/2 < 1) (by norm_num : (1:ℝ) < 2))))
  filter_upwards [eventually_ge_atTop (2:ℝ),
    (tendsto_pow_atTop (show d ≠ 0 by omega)).eventually
      (eventually_gt_atTop (target R M))] with H hH hbig
  obtain ⟨n, hn, hlo, hhi⟩ := first_stage hr M hbig
  obtain ⟨hnN, hf, hg⟩ := hM n hn
  have hx := zero_lt_one.trans_le (target_one (hr.trans_le hra) n)
  have hr0 : 0 < R := by linarith
  have hH1 : 1 ≤ H := by linarith
  have h1 : target R n ≤ target A n := pow_le_pow_left₀ hr0.le hra _
  have h2 : target A n ≤ target R n ^ 2 := by
    unfold target
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by linarith) har _
  refine ⟨n, hnN, hlo, ?_, ?_⟩
  · have ha := (lt_div_iff₀ hx).mp hf
    have hb := (pow_le_pow_right₀ hH1 hdim).trans (hlo.trans h1)
    nlinarith [mul_le_mul_of_nonneg_left hH (sq_nonneg H)]
  · have ha := (div_lt_iff₀ hx).mp hg
    rw [pow_succ, pow_mul, pow_mul, mul_comm]
    exact ha.le.trans (mul_le_mul hH (h2.trans (pow_le_pow_left₀
      (zero_le_one.trans (target_one hr n)) hhi 2)) hx.le (by linarith))

theorem height_in_range {p H : ℝ} (hk : 1 ≤ k) (hh : 1 ≤ H) (hl : H ^ 2 ≤ p) :
    H ≤ p ^ ((k : ℝ) - 1/2) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hp := (one_le_pow₀ hh).trans hl
  have hh0 := zero_le_one.trans hh
  calc
    H = (H ^ 2) ^ ((1:ℝ)/2) := by
      rw [← Real.rpow_natCast_mul hh0]
      norm_num
    _ ≤ p ^ ((1:ℝ)/2) := Real.rpow_le_rpow (sq_nonneg _) hl (by norm_num)
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hp (by linarith)

/-- Choose a single loss at the finite stages to cover both the desired power
and the perturbation term. -/
theorem absorb_error (D : ℕ) (hd : 0 < D) (h : ℕ) {C ε : ℝ} (hc : 0 ≤ C) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ H : ℝ in atTop, ∀ p X : ℝ, H ^ 2 ≤ p → p ≤ H ^ D →
      H ^ (h+2) ≤ X → H ^ (-ε) + C * H ^ h / X ≤ p ^ (-η) := by
  let δ := min (ε/2) 1
  have hd0 : (0:ℝ) < D := by positivity
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  have hδε : 0 < ε - δ := by
    have : δ ≤ ε/2 := min_le_left _ _
    linarith
  refine ⟨δ / D, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (2*C),
    tendsto_atTop.1 (tendsto_rpow_atTop hδε) 2] with H hH hC hpow
  intro p X hp hup hX
  have hh := zero_lt_one.trans_le hH
  have hp0 := (pow_pos hh _).trans_le hp
  have hmain : 2 * H ^ (-ε) ≤ H ^ (-δ) := by
    convert mul_le_mul_of_nonneg_right hpow (Real.rpow_pos_of_pos hh (-ε)).le using 1
    rw [← Real.rpow_add hh]
    congr 1
    ring
  have herr : 2 * (C * H ^ h / X) ≤ H ^ (-δ) := by
    calc
      _ ≤ 2 * (C * H ^ h / H ^ (h+2)) := by gcongr
      _ ≤ H ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, pow_add]
        field_simp
        exact hC
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hH (neg_le_neg (min_le_right _ _))
  calc
    _ ≤ H ^ (-δ) := by linarith
    _ = (H ^ D) ^ (-(δ / D)) := by
      rw [← Real.rpow_natCast_mul hh.le]
      congr 1
      field_simp
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos hp0 hup (by simp [hδ.le, hd0.le, div_nonneg])

theorem transfer (hd : Decay A T R) (hr : 1 < R) (hra : R ≤ A)
    (har : A ≤ R ^ 2) (hT : ∀ n, 0 < T n) (hh : 2 ≤ h)
    (hk : MinGap e k) (hfin : FiniteEstimate T e k) :
    LimitEstimate (limit A T) e := by
  intro ε he
  obtain ⟨C, hc, hErr⟩ := weighted_error hd hr (hr.trans_le hra) hT e
  obtain ⟨η, hη, ha⟩ := absorb_error ((h+2)*3*2+1) (by omega) h hc he
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hfin (1/2) η (by norm_num) hη).and hErr)
  obtain ⟨H₀, hH⟩ := eventually_atTop.1 ((eventually_ge_atTop (1:ℝ)).and
    (ha.and (stage_window hd hr hra har (h+2) N (by omega))))
  refine ⟨H₀, ?_⟩
  intro x hx
  obtain ⟨hx1, hab, n, hn, hX, hlo, hhi⟩ := hH (height x) hx
  have h1 := (hN n hn).1 x hx1 (height_in_range hk.1 hx1 hlo)
  have h2 := (hN n hn).2 x hx1
  linarith [hab _ _ hlo hhi hX]

/-- The transfer for floors. The arithmetic finite-stage bound is an explicit input. -/
theorem floor_transfer (hA : 1 < A) (hh : 2 ≤ h) (hk : MinGap e k)
    (hfin : FiniteEstimate (floors A) e k) :
    LimitEstimate (limit A (floors A)) e :=
  transfer (floor_decay hA) hA le_rfl (by nlinarith) (floors_one hA) hh hk hfin

/-- For a perturbed sequence the finite-stage assumption must concern that same sequence. -/
theorem perturbation_transfer (hA : 1 < A) (hT : ∀ n, 0 < T n)
    (ht : SmallError A T) (hh : 2 ≤ h) (hk : MinGap e k)
    (hfin : FiniteEstimate T e k) :
    LimitEstimate (limit A T) e := by
  have hr : 1 < (A+1)/2 := by linarith
  have hra : (A+1)/2 < A := by linarith
  exact transfer (ht.decay hr hra) hr hra.le (by nlinarith [sq_nonneg (A-1)]) hT hh hk hfin

end FloorProduct
