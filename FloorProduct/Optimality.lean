module

public import FloorProduct.Consequences

/-! Sharpness of the exponent for a fixed support. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace FloorProduct

variable {h : ℕ} {e : Fin h → ℤ} {t w : ℝ}

/-- Arbitrarily large heights are equivalent to infinitely many distinct
coefficient vectors since a bounded integer box is finite. -/
def Attainable (t : ℝ) (e : Fin h → ℤ) (w : ℝ) : Prop :=
  ∀ H : ℝ, ∃ x : Fin h → ℤ, H ≤ height x ∧
    0 < |form e x t| ∧ |form e x t| < height x ^ (-w)

theorem finite_height (H : ℝ) : {x : Fin h → ℤ | height x < H}.Finite := by
  obtain ⟨m, hm⟩ := exists_nat_gt H
  apply (Set.Finite.pi (fun _ : Fin h ↦ Set.finite_Icc (-(m:ℤ)) (m:ℤ))).subset
  intro x hx i _
  have hi := (coeff_le x i).trans (show height x < H from hx).le
  have ha : |x i| ≤ (m:ℤ) := by exact_mod_cast hi.trans hm.le
  exact abs_le.mp ha

/-- Pigeonhole in m^h bins, with a bin width of m^(-w). -/
theorem small_form (ht : LimitEstimate t e) (hh : 2 ≤ h) {m : ℕ} (hm : 0 < m)
    (hb : 2 * (∑ i, |t ^ e i|) < (m:ℝ) ^ ((h:ℝ) - 1 - w)) :
    ∃ x : Fin h → ℤ, height x ≤ m ∧ 0 < |form e x t| ∧
      |form e x t| < (m:ℝ) ^ (-w) := by
  let S := ∑ i, |t ^ e i|
  let V := Fin h → Fin (m+1)
  let f (v : V) := ∑ i, (v i).val * t ^ e i
  have hm0 : (0:ℝ) < m := by positivity
  have hw := Real.rpow_pos_of_pos hm0 w
  have hf (v : V) : |f v| ≤ m * S := by
    unfold f S
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ (v i).isLt)) (abs_nonneg _)
  let a (v : V) := (f v + m * S) * (m:ℝ) ^ w
  have ha (v : V) : 0 ≤ a v :=
    mul_nonneg (by linarith [(abs_le.mp (hf v)).1]) hw.le
  have hu (v : V) : a v < (m:ℝ) ^ h := by
    have hb' : 2*S < (m:ℝ)^h / m / (m:ℝ)^w := by
      rw [Real.rpow_sub hm0, Real.rpow_sub hm0, Real.rpow_one, Real.rpow_natCast] at hb
      exact hb
    have h1 := (lt_div_iff₀ hm0).mp ((lt_div_iff₀ hw).mp hb')
    exact (mul_le_mul_of_nonneg_right (show f v + m * S ≤ 2*S*m by
      linarith [(abs_le.mp (hf v)).2]) hw.le).trans_lt (by linarith)
  let bin (v : V) : Fin (m^h) := ⟨⌊a v⌋₊, (Nat.floor_lt (ha v)).mpr (by simpa using hu v)⟩
  have hcard : Fintype.card (Fin (m^h)) < Fintype.card V := by
    simp only [V, Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_lt_pow_left (Nat.lt_succ_self m) (by omega)
  obtain ⟨u, v, huv, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt bin hcard
  let x (i : Fin h) : ℤ := (u i).val - (v i).val
  have hx : height x ≤ m := by
    apply Nat.cast_le.mpr
    refine Finset.sup_le fun i _ ↦ ?_
    unfold x
    have := (u i).isLt
    have := (v i).isLt
    omega
  have hne : ∃ i, x i ≠ 0 := by
    by_contra! he
    apply huv
    funext i
    apply Fin.ext
    have := he i
    unfold x at this
    omega
  obtain ⟨i, hi⟩ := hne
  refine ⟨x, hx, abs_pos.mpr (ht.nonzero x i hi), ?_⟩
  have hfloor : ⌊a u⌋₊ = ⌊a v⌋₊ := congrArg Fin.val heq
  have hc : |a u - a v| < 1 := by
    have h₁ := Nat.floor_le (ha u)
    have h₂ := Nat.lt_floor_add_one (a u)
    rw [hfloor] at h₁ h₂
    exact abs_lt.mpr ⟨by linarith [Nat.lt_floor_add_one (a v)],
      by linarith [Nat.floor_le (ha v)]⟩
  have hform : form e x t = f u - f v := by
    simp only [form, x, f, Int.cast_sub, Int.cast_natCast, sub_mul, sum_sub_distrib]
  rw [show a u - a v = (f u - f v) * (m:ℝ)^w by unfold a; ring,
    abs_mul, abs_of_pos hw] at hc
  rw [hform, Real.rpow_neg hm0.le, ← one_div]
  exact (lt_div_iff₀ hw).mpr hc

theorem LimitEstimate.attainable (ht : LimitEstimate t e) (hh : 2 ≤ h)
    (hw : 0 < w) (hb : w < (h:ℝ)-1) : Attainable t e w := by
  intro H
  have he : ∀ᶠ m : ℕ in atTop, ∀ x : Fin h → ℤ, height x < H →
      0 < |form e x t| → (m:ℝ)^(-w) < |form e x t| := by
    apply (finite_height (h := h) H).eventually_all.mpr
    intro x _
    by_cases hx : 0 < |form e x t|
    · exact ((tendsto_rpow_neg_atTop hw).comp tendsto_natCast_atTop_atTop).eventually
        ((gt_mem_nhds hx).mono fun _ ha _ ↦ ha)
    · exact Eventually.of_forall fun _ hn ↦ (hx hn).elim
  have hm := (tendsto_rpow_atTop (sub_pos.mpr hb)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨m, hm0, hbound, hex⟩ := ((eventually_gt_atTop 0).and
    ((hm.eventually (eventually_gt_atTop (2 * ∑ i, |t ^ e i|))).and he)).exists
  obtain ⟨x, hx, hp, hl⟩ := small_form ht hh hm0 hbound
  have hlarge : H ≤ height x := by
    by_contra! h
    exact hl.not_ge (hex x h hp).le
  have hx0 : 0 < height x := by
    by_contra! hzero
    have hz (i : Fin h) : (x i : ℝ) = 0 := abs_nonpos_iff.mp ((coeff_le x i).trans hzero)
    simp [form, hz] at hp
  exact ⟨x, hlarge, hp, hl.trans_le (Real.rpow_le_rpow_of_nonpos hx0 hx (neg_nonpos.mpr hw.le))⟩

theorem LimitEstimate.optimal (ht : LimitEstimate t e) (hh : 2 ≤ h) :
    IsLUB {w : ℝ | Attainable t e w} ((h:ℝ) - 1) := by
  constructor
  · intro w hw
    by_contra! hlt
    obtain ⟨H, hH⟩ := ht.sparse _ (sub_pos.mpr hlt)
    obtain ⟨x, hx, _, hx'⟩ := hw H
    have hb := hH x hx
    rw [show (1:ℝ) - h - (w - (h - 1)) = -w by ring] at hb
    exact hx'.not_ge hb
  · intro b hb
    by_contra! hlt
    have hh' : (2:ℝ) ≤ h := by exact_mod_cast hh
    obtain ⟨w, hw, hw'⟩ := exists_between (max_lt hlt (by linarith : (0:ℝ) < h - 1))
    exact (max_lt_iff.mp hw).1.not_ge (hb (ht.attainable hh (max_lt_iff.mp hw).2 hw'))

/-- The classical exponent w_d in the coefficient-vector presentation. -/
theorem floor_exponent {A : ℝ} (hA : 1 < A) {d : ℕ} (hd : 1 ≤ d)
    (hfin : FiniteEstimate (floors A) (consecutive (d+1)) 1) :
    IsLUB {w : ℝ | Attainable (limit A (floors A)) (consecutive (d+1)) w} (d:ℝ) := by
  have hh : 2 ≤ d + 1 := by omega
  simpa using (floor_transfer hA hh (consecutive_gap hh) hfin).optimal hh

end FloorProduct
