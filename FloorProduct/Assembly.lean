module

public import FloorProduct.Invariant
public import FloorProduct.Separation

/-! Selection of a fixed integer cost vector for a failing coefficient box.
Round the actual coefficient sizes at a fixed scale. Taking the recurring
value of this finite tuple avoids extracting a limit of logarithms and
allows vanishing coordinates throughout. -/

@[expose] public section
noncomputable section
open Filter Finset Real
namespace FloorProduct

variable {h : ℕ} {e x : Fin h → ℤ} {μ : Fin h → ℝ} {T : ℕ → ℕ}
  {p Q η t : ℝ} {i₀ : Fin h}

/-- Integer cost of each coefficient, rounded up. -/
def levels (Q p : ℝ) (x : Fin h → ℤ) (i : Fin h) :=
  ⌈Q * log (max 1 |(x i : ℝ)|) / log p⌉₊

theorem levels_le (hQ : 0 < Q) (hp : 1 < p) (hm : ∀ i, 0 ≤ μ i)
    (hb : ∀ i, |(x i : ℝ)| ≤ p ^ μ i) (i : Fin h) :
    (levels Q p x i : ℝ) ≤ Q * μ i + 1 := by
  have h1 := le_max_left (1 : ℝ) |(x i : ℝ)|
  have h2 := log_pos hp
  refine (Nat.ceil_lt_add_one
    (div_nonneg (mul_nonneg hQ.le (log_nonneg h1)) h2.le)).le.trans ?_
  apply add_le_add_left
  rw [div_le_iff₀ h2, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hQ.le
  rw [← log_rpow (zero_lt_one.trans hp)]
  exact log_le_log (zero_lt_one.trans_le h1)
    (max_le (Real.one_le_rpow hp.le (hm i)) (hb i))

theorem levels_max (hQ : 0 < Q) (hp : 1 < p) (hi : height x = |(x i₀ : ℝ)|)
    (i : Fin h) : levels Q p x i ≤ levels Q p x i₀ := by
  apply Nat.ceil_mono
  have h1 := le_max_left (1 : ℝ) |(x i : ℝ)|
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (log_le_log (zero_lt_one.trans_le h1) (max_le_max le_rfl ((coeff_le x i).trans hi.le)))
    hQ.le) (log_pos hp).le

theorem levels_bound (hQ : 0 < Q) (hp : 1 < p) (x : Fin h → ℤ) (i : Fin h) :
    |(x i : ℝ)| ≤ p ^ ((levels Q p x i : ℝ) / Q) := by
  have h1 := le_max_left (1 : ℝ) |(x i : ℝ)|
  have h2 := zero_lt_one.trans hp
  refine (le_max_right 1 _).trans ?_
  rw [← log_le_log_iff (zero_lt_one.trans_le h1) (rpow_pos_of_pos h2 _), log_rpow h2,
    div_mul_eq_mul_div, le_div_iff₀ hQ, mul_comm _ Q]
  exact (div_le_iff₀ (log_pos hp)).mp (Nat.le_ceil _)

/-- The maximum index is removed exactly once, as required by the factor B/H. -/
theorem levels_product (hQ : 0 < Q) (hp : 1 < p)
    (hx : 1 ≤ height x) (hi : height x = |(x i₀ : ℝ)|) :
    p ^ (((∑ i ∈ univ.erase i₀, (levels Q p x i : ℝ)) - h) / Q) ≤ box x / height x := by
  have h1 := zero_lt_one.trans hp
  have h2 : (0 : ℝ) < height x := zero_lt_one.trans_le hx
  have hprod : box x / height x = ∏ i ∈ univ.erase i₀, max 1 |(x i : ℝ)| := by
    rw [box, ← prod_erase_mul _ _ (mem_univ i₀), ← hi, max_eq_right hx,
      mul_div_cancel_right₀ _ h2.ne']
  rw [hprod, ← log_le_log_iff (rpow_pos_of_pos h1 _)
    (prod_pos fun i _ ↦ zero_lt_one.trans_le (le_max_left _ _)), log_rpow h1,
    log_prod (fun _ _ ↦ (zero_lt_one.trans_le (le_max_left _ _)).ne'),
    div_mul_eq_mul_div, div_le_iff₀ hQ]
  have hcard : ((univ.erase i₀).card : ℝ) ≤ h := by
    exact_mod_cast (card_le_univ (univ.erase i₀)).trans (Fintype.card_fin h).le
  have hc : ((univ.erase i₀).card : ℝ) = ∑ _i ∈ univ.erase i₀, (1 : ℝ) := by simp
  refine (mul_le_mul_of_nonneg_right (sub_le_sub_left hcard _) (log_pos hp).le).trans ?_
  rw [hc, ← sum_sub_distrib, sum_mul, sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  rw [mul_comm _ Q]
  have h0 : 0 ≤ log (max 1 |(x i : ℝ)|) := log_nonneg (le_max_left _ _)
  apply (le_div_iff₀ (log_pos hp)).mp
  exact (sub_le_iff_le_add.mpr
    (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hQ.le h0) (log_pos hp).le)).le)

/-- The first coordinate is a transformed linear form. Other coordinates
keep their rounded costs. The reserve C is available for clearing denominators. -/
def costs (w : Fin h → ℕ) (i₀ : Fin h) (C : ℕ) (i : Fin h) : ℤ :=
  (C : ℤ) + if i = i₀ then
    -(∑ j ∈ univ.erase i₀, (w j : ℤ)) - (h : ℤ) * (C + (h : ℤ) + 1)
  else (w i : ℤ)

theorem costs_sum (w : Fin h → ℕ) (i₀ : Fin h) (C : ℕ) :
    ∑ i, ((costs w i₀ C i : ℝ) + (h : ℝ) + 1) = 0 := by
  have h' : 0 < h := i₀.pos
  rw [← sum_erase_add _ _ (mem_univ i₀)]
  have he : ∀ i ∈ univ.erase i₀,
      (costs w i₀ C i : ℝ) + (h : ℝ) + 1 = (w i : ℝ) + (C + h + 1 : ℝ) := by
    intro i hi
    simp only [costs, ite_eq_right (mem_erase.mp hi).1, Int.cast_add, Int.cast_natCast]
    ring
  rw [sum_congr rfl he, sum_add_distrib, sum_const, nsmul_eq_mul,
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.cast_sub h']
  simp only [costs, ite_true, Int.cast_add, Int.cast_natCast, Int.cast_sub, Int.cast_mul,
    Int.cast_neg, Int.cast_sum, Int.cast_one, Nat.cast_one]
  ring

theorem levels_form (hQ : 0 < Q) (hp : 1 < p) (hx : 1 ≤ height x)
    (hi : height x = |(x i₀ : ℝ)|) (C : ℕ)
    (hη : (h : ℝ) * (C + h + 2 : ℝ) ≤ Q * η)
    (hf : weighted e x t < p ^ (-η)) :
    |form e x t| ≤ p ^ (((costs (levels Q p x) i₀ C i₀ : ℝ) - C) / Q) := by
  have h1 := zero_lt_one.trans hp
  have hu := (mul_le_mul_of_nonneg_right (levels_product hQ hp hx hi)
    (abs_nonneg (form e x t))).trans hf.le
  rw [mul_comm, ← le_div_iff₀ (rpow_pos_of_pos h1 _), ← rpow_sub h1] at hu
  refine hu.trans (rpow_le_rpow_of_exponent_le hp.le ?_)
  simp only [costs, ite_true, Int.cast_add, Int.cast_natCast, Int.cast_sub, Int.cast_mul,
    Int.cast_neg, Int.cast_sum, Int.cast_one]
  rw [sub_div' hQ.ne', div_le_div_iff_of_pos_right hQ]
  linarith

/-- Uniformity before selecting a recurring tuple of widths. -/
theorem Region.rounded (hreg : Region e μ) (hh : 0 < h) (C : ℕ) :
    ∀ᶠ Q : ℝ in atTop, ∀ (w : Fin h → ℕ) (i₀ : Fin h),
      (∀ i, (w i : ℝ) ≤ Q * μ i + 1) → (∀ i, w i ≤ w i₀) →
      BlockCosts e (fun i ↦ (costs w i₀ C i : ℝ) + h + 1) i₀ Q := by
  obtain ⟨j, _, hj⟩ := univ.exists_max_image μ
    (show (univ : Finset (Fin h)).Nonempty from ⟨⟨0, hh⟩, mem_univ _⟩)
  filter_upwards [hreg.shift (fun _ ↦ le_rfl) j (fun i ↦ hj i (mem_univ i))
    ((C : ℝ) + h + 2)] with Q hQ
  intro w i₀ hw hmax J hJ
  obtain ⟨k, hk, _, a, ha, b, hb, hu⟩ := hQ J hJ
  let j' := if i₀ ∈ J then i₀ else k
  have hj' : j' ∈ J := by unfold j'; split <;> assumption
  have hj₀ : i₀ ∈ J → j' = i₀ := by intro hi; simp [j', hi]
  refine ⟨j', hj', hj₀, a, ha, b, hb, ?_⟩
  let f := fun i ↦ (w i : ℝ) + C + h + 1
  have hf (i) (hi : i ∈ J.erase j') : (costs w i₀ C i : ℝ) + h + 1 = f i := by
    have hne : i ≠ i₀ := by
      intro h
      subst i
      exact (mem_erase.mp hi).1 (hj₀ (mem_erase.mp hi).2).symm
    simp only [costs, f, ite_eq_right hne, Int.cast_add, Int.cast_natCast]
    ring
  rw [sum_congr rfl hf]
  refine le_trans (b := ∑ i ∈ J.erase k, f i) ?_ (le_trans ?_ hu.le)
  · have hk' : w k ≤ w j' := by unfold j'; split; exact hmax k; exact le_rfl
    rw [sum_erase_eq_sub hj', sum_erase_eq_sub hk]
    exact sub_le_sub_left (by unfold f; gcongr) _
  · exact sum_le_sum fun i _ ↦ by unfold f; linarith [hw i]

/-- A transformed first coordinate and all remaining coordinates have a
common power saving, available for clearing the initial product. -/
def SmallForm (e : Fin h → ℤ) (t p Q D : ℝ) (i₀ : Fin h) (C : ℕ)
    (c : Fin h → ℤ) : Prop :=
  ∃ x : Fin h → ℤ, 1 ≤ height x ∧ height x ≤ p ^ D ∧
    |form e x t| ≤ p ^ (((c i₀ : ℝ) - C) / Q) ∧
    ∀ i, i ≠ i₀ → |(x i : ℝ)| ≤ p ^ (((c i : ℝ) - C) / Q)

/-- An infinite family of failures supplies a *fixed* distinguished index
and integer costs on every sufficiently long fixed block. -/
theorem failing_costs (hh : 0 < h) (hT : Tendsto (fun n ↦ (T n : ℝ)) atTop atTop)
    (hf : ¬ BoxEstimate T e) (C : ℕ) :
    ∃ D : ℝ, ∀ᶠ Q : ℝ in atTop, ∃ (i₀ : Fin h) (c : Fin h → ℤ),
      (∑ i, ((c i : ℝ) + h + 1)) = 0 ∧ (∀ i, i ≠ i₀ → 0 ≤ c i) ∧
      BlockCosts e (fun i ↦ (c i : ℝ) + h + 1) i₀ Q ∧
      ∃ᶠ n in atTop, SmallForm e (stage T n) (T n) Q D i₀ C c := by
  unfold BoxEstimate at hf
  push Not at hf
  obtain ⟨μ, hm, hreg, η, hη, hfail⟩ := hf
  obtain ⟨j, _, hj⟩ := univ.exists_max_image μ
    (show (univ : Finset (Fin h)).Nonempty from ⟨⟨0, hh⟩, mem_univ _⟩)
  let D := μ j
  refine ⟨D, ?_⟩
  filter_upwards [hreg.rounded hh C, eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop ((h : ℝ) * (C + h + 2 : ℝ) / η)] with Q hu hQ hbig
  have hη' := (div_le_iff₀ hη).mp hbig
  let S : Set (Fin h → ℕ) := {w | ∀ i, (w i : ℝ) ≤ Q * μ i + 1}
  have hS : S.Finite := by
    apply (Set.Finite.pi (fun i : Fin h ↦ Set.finite_Iic ⌈Q * μ i + 1⌉₊)).subset
    intro w hw i _
    exact Nat.cast_le.mp ((hw i).trans (Nat.le_ceil _))
  have hrec : ∃ᶠ n in atTop, ∃ i₀ : Fin h, ∃ w ∈ S, (∀ i, w i ≤ w i₀) ∧
      SmallForm e (stage T n) (T n) Q D i₀ C (costs w i₀ C) := by
    refine (hfail.and_eventually (hT.eventually (eventually_gt_atTop 1))).mono ?_
    rintro n ⟨⟨x, hx, hb, hl⟩, hp⟩
    obtain ⟨i₀, hi⟩ := height_witness x hh
    refine ⟨i₀, levels Q (T n) x, levels_le hQ hp hm hb, levels_max hQ hp hi,
      x, hx, hi.le.trans ((hb i₀).trans (Real.rpow_le_rpow_of_exponent_le hp.le
        (hj i₀ (mem_univ _)))), levels_form hQ hp hx hi C hη' hl, ?_⟩
    intro i hi'
    simp only [costs, ite_eq_right hi', Int.cast_add, Int.cast_natCast, add_sub_cancel_left]
    exact levels_bound hQ hp x i
  obtain ⟨i₀, hi⟩ := frequently_exists.mp hrec
  obtain ⟨w, hw, hr⟩ := hS.frequently_exists.mp hi
  have hmax := hr.exists.choose_spec.1
  refine ⟨i₀, costs w i₀ C, costs_sum w i₀ C, ?_, hu w i₀ hw hmax, hr.mono fun _ h ↦ h.2⟩
  intro i hi
  simp only [costs, ite_eq_right hi]
  positivity

end FloorProduct
