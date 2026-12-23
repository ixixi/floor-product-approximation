module

public import FloorProduct.Optimality

/-! Frequency separation for the box-counting problem. -/
@[expose] public section
noncomputable section
open Filter Finset Topology
namespace FloorProduct

variable {d k : ℕ} {r : Fin d → ℤ} {t : ℝ}

def withZero (r : Fin d → ℤ) : Fin (d+1) → ℤ := Fin.cons 0 r

def augment (r b : Fin d → ℤ) (t : ℝ) : Fin (d+1) → ℤ :=
  Fin.cons (-round (form r b t)) b

def distance (y : ℝ) : ℝ := |y - (round y : ℝ)|

theorem augmented_form (r b : Fin d → ℤ) (t : ℝ) :
    |form (withZero r) (augment r b t) t| = distance (form r b t) := by
  rw [form, Fin.sum_univ_succ]
  simp only [withZero, augment, Fin.cons_zero, Fin.cons_succ, zpow_zero, mul_one, Int.cast_neg]
  rw [add_comm, ← sub_eq_add_neg]
  rfl

theorem height_witness {h : ℕ} (x : Fin h → ℤ) (hx : 0 < h) :
    ∃ i, height x = |(x i : ℝ)| := by
  obtain ⟨i, _, hi⟩ := univ.exists_mem_eq_sup (show (univ : Finset (Fin h)).Nonempty from
    ⟨⟨0, hx⟩, mem_univ _⟩) (fun j ↦ (x j).natAbs)
  exact ⟨i, by rw [height, hi, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]⟩

theorem augmented_height {b : Fin d → ℤ} (hb : 1 ≤ height b) (r : Fin d → ℤ) (t : ℝ) :
    1 ≤ height (augment r b t) ∧
      height (augment r b t) ≤ (1 + ∑ i, |t ^ r i|) * height b := by
  have hd : 0 < d := by
    by_contra! h
    obtain rfl : d = 0 := by omega
    norm_num [height] at hb
  obtain ⟨i, hi⟩ := height_witness b hd
  constructor
  · have hl := coeff_le (augment r b t) i.succ
    simp only [augment, Fin.cons_succ] at hl
    exact hb.trans (hi.le.trans hl)
  have hb0 := zero_le_one.trans hb
  have hf : |form r b t| ≤ (∑ i, |t ^ r i|) * height b := by
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (coeff_le b j) (abs_nonneg _)
  obtain ⟨j, hj⟩ := height_witness (augment r b t) (by omega)
  rw [hj, add_mul, one_mul]
  refine Fin.cases ?_ (fun l ↦ ?_) j
  · simp only [augment, Fin.cons_zero, Int.cast_neg, abs_neg]
    have hround := abs_sub_abs_le_abs_sub (round (form r b t) : ℝ) (form r b t)
    rw [abs_sub_comm] at hround
    linarith [abs_sub_round (form r b t)]
  · simp only [augment, Fin.cons_succ]
    exact (coeff_le b l).trans (le_add_of_nonneg_right (by positivity))

theorem augmented_weight {b : Fin d → ℤ} (hb : 1 ≤ height b) (r : Fin d → ℤ) (t : ℝ) :
    weighted (withZero r) (augment r b t) t ≤ box b * distance (form r b t) := by
  have hh := (augmented_height hb r t).1
  rw [weighted, augmented_form]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply (div_le_iff₀ (zero_lt_one.trans_le hh)).mpr
  rw [box, Fin.prod_univ_succ, mul_comm]
  exact mul_le_mul_of_nonneg_left (max_le hh (coeff_le (augment r b t) 0)) (box_pos b).le

/-- MF9. The same conclusion applies to a nonzero difference of frequencies
when its height lies in the displayed range. -/
theorem floor_separation {A : ℝ} (hA : 1 < A)
    (hfin : FiniteEstimate (floors A) (withZero r) k)
    {σ γ : ℝ} (hs : 0 < σ) (hg : 0 < γ) :
    ∀ᶠ n in atTop, ∀ b : Fin d → ℤ, 1 ≤ height b →
      height b ≤ (floors A n : ℝ) ^ ((k:ℝ) - σ) →
      (floors A n : ℝ) ^ (-γ) ≤ box b * distance (form r b (stage (floors A) n)) := by
  obtain ⟨hu, ht, _⟩ := floor_limit hA
  have hv : Tendsto (fun n ↦ ∑ i, |stage (floors A) n ^ r i|) atTop
      (𝓝 (∑ i, |limit A (floors A) ^ r i|)) := by
    apply tendsto_finsetSum
    intro i _
    exact ((differentiableAt_zpow.mpr (Or.inl ht.ne' :
      limit A (floors A) ≠ 0 ∨ 0 ≤ r i)).continuousAt.tendsto.comp hu).abs
  have hs2 : 0 < σ/2 := by positivity
  obtain ⟨C, hC⟩ := hv.bddAbove_range
  filter_upwards [hfin (σ/2) γ hs2 hg, tendsto_atTop.1
    ((tendsto_rpow_atTop hs2).comp (floors_top hA)) (1+C)] with n hn hp
  intro b hb hb'
  apply le_trans _ (augmented_weight hb _ _)
  obtain ⟨h1, h2⟩ := augmented_height hb r (stage (floors A) n)
  apply hn _ h1
  apply h2.trans
  have hp0 : 0 < (floors A n : ℝ) := Nat.cast_pos.mpr (floors_one hA n)
  rw [show (k:ℝ) - σ/2 = σ/2 + (k - σ : ℝ) by ring, Real.rpow_add hp0]
  exact mul_le_mul ((add_le_add_right (hC ⟨n, rfl⟩) 1).trans hp) hb'
    (zero_le_one.trans hb) (by positivity)

/-- A uniform version of MF10 on an entire box, including small heights. -/
theorem LimitEstimate.uniform {h : ℕ} {e : Fin h → ℤ} (ht : LimitEstimate t e)
    {γ : ℝ} (hg : 0 < γ) :
    ∀ᶠ U : ℝ in atTop, ∀ x : Fin h → ℤ, 1 ≤ height x → height x ≤ U →
      U ^ (-γ) ≤ weighted e x t := by
  obtain ⟨H, hH⟩ := ht γ hg
  have hs : ∀ᶠ U : ℝ in atTop, ∀ x : Fin h → ℤ, height x < H →
      1 ≤ height x → U ^ (-γ) ≤ weighted e x t := by
    apply (finite_height (h := h) H).eventually_all.mpr
    intro x _
    by_cases hx : 1 ≤ height x
    · have hh : 0 < h := by
        by_contra! hn
        obtain rfl : h = 0 := by omega
        norm_num [height] at hx
      obtain ⟨i, hi⟩ := height_witness x hh
      have hx0 := zero_lt_one.trans_le hx
      have hxi : x i ≠ 0 := by intro hz; simp [hz] at hi; linarith
      have hp : 0 < weighted e x t :=
        mul_pos (div_pos (box_pos x) hx0) (abs_pos.mpr (ht.nonzero x i hxi))
      filter_upwards [(tendsto_rpow_neg_atTop hg).eventually (gt_mem_nhds hp)] with U hu
      exact fun _ ↦ hu.le
    · exact Eventually.of_forall fun _ hn ↦ (hx hn).elim
  filter_upwards [hs] with U hu
  intro x hx hx'
  rcases lt_or_ge (height x) H with hsmall | hlarge
  · exact hu x hsmall hx
  · exact (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx) hx'
      (neg_nonpos.mpr hg.le)).trans (hH x hlarge)

theorem limit_separation (ht : LimitEstimate t (withZero r))
    {γ : ℝ} (hg : 0 < γ) :
    ∀ᶠ U : ℝ in atTop, ∀ b : Fin d → ℤ, 1 ≤ height b → height b ≤ U →
      U ^ (-γ) ≤ box b * distance (form r b t) := by
  have hg2 : 0 < γ/2 := by positivity
  filter_upwards [(tendsto_pow_atTop (by decide : 2 ≠ 0)).eventually (ht.uniform hg2),
    eventually_ge_atTop (1 + ∑ i, |t ^ r i|)] with U hu hU
  intro b hb hb'
  obtain ⟨h1, h2⟩ := augmented_height hb r t
  have hU0 := (zero_le_one.trans hb).trans hb'
  have h3 : height (augment r b t) ≤ U ^ 2 := by
    rw [sq]
    exact h2.trans (mul_le_mul hU hb' (zero_le_one.trans hb) hU0)
  rw [show -γ = (↑(2:ℕ) : ℝ) * (-(γ/2)) by norm_num; ring, Real.rpow_natCast_mul hU0]
  exact (hu _ h1 h3).trans (augmented_weight hb r t)

end FloorProduct
