module

public import FloorProduct.BoxCounts

/-! Uniform discrepancy for separated rotations with a common asymptotic scale. -/
@[expose] public section
noncomputable section
open Filter Finset Real
namespace FloorProduct

variable {s K k N : ℕ} {η σ p : ℝ} {α : Fin s → ℝ}

def spacingConstant (s : ℕ) : ℝ := 2 * 4^s * 4^s * (2+2*(s:ℝ))

theorem spacingFactor_le (s : ℕ) (hK : 1 ≤ K) :
    spacingFactor s K ≤ spacingConstant s * log (2*K)^(s+1) := by
  have hK' : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hl : 1 ≤ 2 * log 2 := by
    have h := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [log_inv] at h
    linarith
  have hp := log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ 2*K by linarith)
  have hlog : 0 ≤ log (2*K) := by linarith
  have hx : (Nat.log 2 K : ℝ) + 1 ≤ 4 * log (2*K) := by
    have ha : (2:ℝ) ^ Nat.log 2 K ≤ K :=
      by exact_mod_cast Nat.pow_log_le_self 2 (show K ≠ 0 by omega)
    have ht := log_le_log (by positivity) (ha.trans (show (K:ℝ) ≤ 2*K by linarith))
    rw [log_pow] at ht
    linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (Nat.log 2 K))]
  have hy : 1 + s * log (2*K+1) ≤ (2+2*(s:ℝ)) * log (2*K) := by
    have ht := log_le_log (by positivity) (show 2*(K:ℝ)+1 ≤ (2*K)^2 by nlinarith)
    rw [log_pow, Nat.cast_ofNat] at ht
    linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) s)]
  calc
    _ ≤ 2 * (4 * log (2*K))^s * 4^s * ((2 + 2*(s:ℝ)) * log (2*K)) := by
      unfold spacingFactor
      exact mul_le_mul (by gcongr) hy
        (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _)
          (log_nonneg (by linarith)))) (by positivity)
    _ = _ := by unfold spacingConstant; rw [pow_succ, mul_pow]; ring

/-- In particular this gives the logarithmic form of Lemma 6.1. -/
theorem spacing_log {l : ℝ} (hK : 1 ≤ K) (hl : 0 < l) (hs : Separated α (2*K) l) :
    ∑ b ∈ (frequencies s K).erase 0, 1 / (box b * distance (phase α b)) ≤
      spacingConstant s * log (2*K)^(s+1) / l :=
  (spacing hl hs).trans (div_le_div_of_nonneg_right (spacingFactor_le s hK) hl.le)

private theorem spectral_scale (s k : ℕ) (hσ : 0 < σ) :
    ∀ᶠ p : ℝ in atTop, ∀ K : ℕ, 1 ≤ K → 2*(K:ℝ) ≤ p ^ k →
      spacingFactor s K / p ^ (-σ) ≤
        (spacingConstant s * (k:ℝ)^(s+1)) * p ^ (2*σ) := by
  have hlog := (isLittleO_log_rpow_rpow_atTop ((s+1 : ℕ) : ℝ) hσ).bound one_pos
  filter_upwards [hlog, eventually_ge_atTop (1:ℝ)] with p hp hp₁
  intro K hK hk
  have hp₀ : 0 < p := zero_lt_one.trans_le hp₁
  have hlogp : 0 ≤ log p := log_nonneg hp₁
  have hK' : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hlogK := log_nonneg (show (1:ℝ) ≤ 2*K by linarith)
  rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), one_mul] at hp
  have ht := log_le_log (by positivity) hk
  rw [log_pow] at ht
  have hc : 0 ≤ spacingConstant s := by unfold spacingConstant; positivity
  rw [Real.rpow_neg hp₀.le, div_inv_eq_mul]
  calc
    _ ≤ spacingConstant s * ((k:ℝ) * log p)^(s+1) * p^σ := by
      exact mul_le_mul_of_nonneg_right ((spacingFactor_le s hK).trans (by gcongr))
        (by positivity)
    _ = spacingConstant s * (k:ℝ)^(s+1) * log p^(s+1) * p^σ := by
      rw [mul_pow, ← mul_assoc]
    _ ≤ spacingConstant s * (k:ℝ)^(s+1) * p^σ * p^σ := by gcongr
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hp₀, two_mul]

private theorem cutoff (k : ℕ) (hσ : σ < k) :
    ∀ᶠ p : ℝ in atTop, ∃ K : ℕ, 1 ≤ K ∧
      2*(K:ℝ) ≤ p^((k:ℝ)-σ) ∧ p^((k:ℝ)-σ) ≤ 4*K := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hσ)).eventually
    (eventually_ge_atTop 4)] with p hp
  let X := p^((k:ℝ)-σ) / 2
  have hx : 2 ≤ X := by unfold X; linarith
  refine ⟨⌊X⌋₊, Nat.le_floor (by push_cast; linarith), ?_, ?_⟩
  · have h := Nat.floor_le (show 0 ≤ X by linarith)
    unfold X at h ⊢
    linarith
  · have h := Nat.lt_floor_add_one X
    unfold X at h ⊢
    linarith

private theorem smoothing_scale (hp : 1 ≤ p) (hσ : 0 < σ) (hK : 1 ≤ K)
    (hk : p^((k:ℝ)-σ) ≤ 4*K) (hN : (N:ℝ) ≤ p^k)
    {m : ℕ} (hm : (k:ℝ) ≤ σ * (2*m : ℕ)) (s : ℕ) :
    (N:ℝ) * (s * (3 * (p^σ / K) + smoothingConstant m / (K * (p^σ / K))^(2*m))) ≤
      (s * (12 + smoothingConstant m)) * p ^ (2*σ) := by
  have hp₀ := zero_lt_one.trans_le hp
  have hK₀ : (0:ℝ) < K := by positivity
  have hpk := Real.rpow_pos_of_pos hp₀ σ
  have hn : (N:ℝ) ≤ 4*K*p^σ := by
    rw [Real.rpow_sub hp₀, Real.rpow_natCast] at hk
    exact hN.trans ((div_le_iff₀ hpk).mp hk)
  have ha : (N:ℝ) * (p^σ / K) ≤ 4 * p^(2*σ) := by
    refine (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ p^σ / K)).trans_eq ?_
    rw [two_mul, Real.rpow_add hp₀]
    field_simp
  have hb : (N:ℝ) ≤ (p^σ)^(2*m) := by
    rw [← Real.rpow_mul_natCast hp₀.le]
    exact hN.trans (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hp hm)
  have hc := smoothingConstant_pos m
  have hc' : (N:ℝ) * (smoothingConstant m / (p^σ)^(2*m)) ≤
      smoothingConstant m * p^(2*σ) := by
    calc
      _ ≤ ((p^σ)^(2*m)) * (smoothingConstant m / (p^σ)^(2*m)) := by gcongr
      _ = smoothingConstant m := mul_div_cancel₀ _ (by positivity)
      _ ≤ _ := le_mul_of_one_le_right hc.le (Real.one_le_rpow hp (by positivity))
  rw [mul_div_cancel₀ _ hK₀.ne', mul_left_comm, mul_assoc (s:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg s)

/-- Use the same cutoff at finite and infinite stages. The scale p is real
and the start, length and half-open rectangle are chosen after the constants. -/
theorem discrepancy_scale (s : ℕ) (hk : 1 ≤ k) (hη : 0 < η) :
    ∃ σ C : ℝ, 0 < σ ∧ σ < k ∧ 0 < C ∧
      ∀ᶠ p : ℝ in atTop, ∀ α : Fin s → ℝ, Separated α (p^((k:ℝ)-σ)) (p^(-σ)) →
        ∀ (z : ℤ) (N : ℕ), (N:ℝ) ≤ p^k → ∀ J : Rectangle s,
          |discrepancy α z N J| ≤ C * p^η := by
  let σ := min (η/2) ((k:ℝ)/2)
  have hk' : 0 < (k:ℝ) := by positivity
  have hσ : 0 < σ := by unfold σ; positivity
  have hs : σ < k := (min_le_right _ _).trans_lt (by linarith)
  have he : 2*σ ≤ η := by linarith [show σ ≤ η/2 from min_le_left _ _]
  obtain ⟨m,hm⟩ := exists_nat_gt ((k:ℝ) / σ)
  have hm' : (k:ℝ) ≤ σ * (2*m : ℕ) := by
    have h := (div_lt_iff₀ hσ).mp hm
    push_cast
    linarith
  let C₁ := (s:ℝ) * (12 + smoothingConstant m)
  let C₂ := spacingConstant s * (k:ℝ)^(s+1)
  have hc : 0 < C₁+C₂ := by unfold C₁ C₂ spacingConstant smoothingConstant; positivity
  refine ⟨σ,C₁+C₂,hσ,hs,hc,?_⟩
  filter_upwards [cutoff k hs, spectral_scale s k hσ, eventually_ge_atTop (1:ℝ)]
    with p hp hsp hp₁
  intro α hα z N hn J
  obtain ⟨K,hK,hlo,hhi⟩ := hp
  have hp₀ := zero_lt_one.trans_le hp₁
  have hK₀ : 0 < (K:ℝ) := by positivity
  have hsep : Separated α (2*K) (p^(-σ)) :=
    fun b hb hb' ↦ hα b hb (hb'.trans hlo)
  have hlo' : 2*(K:ℝ) ≤ p^k := hlo.trans (by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hp₁ (by linarith))
  have hku : 1 ≤ K * (p^σ / K) := by
    rw [mul_div_cancel₀ _ hK₀.ne']; exact Real.one_le_rpow hp₁ hσ.le
  refine (discrepancy_le (by positivity) hsep z N J m hK (by positivity) hku).trans ?_
  refine (add_le_add (smoothing_scale hp₁ hσ hK hhi hn hm' s) (hsp K hK hlo')).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp₁ he) hc.le

end FloorProduct
