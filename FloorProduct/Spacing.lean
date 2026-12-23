module

public import FloorProduct.Separation

/-! A finite dyadic partition and a packing estimate for all rotation vectors. -/
@[expose] public section
noncomputable section
open Finset
namespace FloorProduct
variable {s K : ℕ} {α : Fin s → ℝ} {l : ℝ}

def phase (α : Fin s → ℝ) (b : Fin s → ℤ) : ℝ := ∑ i, (b i : ℝ) * α i

def band (K : ℕ) := Icc (-(K:ℤ)) K
def frequencies (s K : ℕ) := Fintype.piFinset (fun _ : Fin s ↦ band K)

def Separated (α : Fin s → ℝ) (U l : ℝ) : Prop :=
  ∀ b : Fin s → ℤ, 1 ≤ height b → height b ≤ U → l ≤ box b * distance (phase α b)

theorem mem_frequencies {b : Fin s → ℤ} :
    b ∈ frequencies s K ↔ ∀ i, |(b i : ℝ)| ≤ K := by
  simp only [frequencies, Fintype.mem_piFinset, band, mem_Icc, ← abs_le]
  constructor <;> intro h i <;> exact_mod_cast h i

theorem zero_mem_frequencies : (0 : Fin s → ℤ) ∈ frequencies s K :=
  mem_frequencies.mpr fun i ↦ by simp

theorem card_frequencies :
    ((frequencies s K).card : ℝ) = (2*(K:ℝ)+1)^s := by
  have hc : (band K).card = 2*K+1 := by rw [band, Int.card_Icc]; omega
  simp [frequencies, Fintype.card_piFinset, hc]

private theorem height_pos' {x : Fin s → ℤ} (hx : x ≠ 0) : 1 ≤ height x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  refine le_trans ?_ (coeff_le x i)
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact_mod_cast (show 1 ≤ (x i).natAbs from Int.natAbs_pos.mpr hi)

private theorem height_upper {x : Fin s → ℤ} {U : ℝ} (hu : 0 ≤ U)
    (hx : ∀ i, |(x i : ℝ)| ≤ U) : height x ≤ U := by
  by_cases hs : 0 < s
  · obtain ⟨i, hi⟩ := height_witness x hs
    exact hi.le.trans (hx i)
  · obtain rfl : s = 0 := by omega
    simpa [height] using hu

/-- Remove the largest point first. The gap condition forces the last point
to be at least the cardinality times the gap, even for a singleton. -/
private theorem packed {ι : Type} [DecidableEq ι] (S : Finset ι) (x : ι → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (h₀ : ∀ i ∈ S, δ ≤ x i)
    (h₁ : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |x i - x j|) :
    (∀ U : ℝ, (∀ i ∈ S, x i ≤ U) → 0 ≤ U → S.card * δ ≤ U) ∧
      ∑ i ∈ S, δ / x i ≤ 1 + Real.log S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he | hn
    · subst S; simp
    obtain ⟨a, ha, hmax⟩ := S.exists_max_image x hn
    let R := S.erase a
    have hR : R ⊆ S := erase_subset _ _
    obtain ⟨hr, hsum⟩ := ih R (erase_ssubset ha)
      (fun i hi ↦ h₀ i (hR hi)) (fun i hi j hj ↦ h₁ i (hR hi) j (hR hj))
    have hcard : (S.card:ℝ) = R.card + (1:ℝ) := by
      exact_mod_cast (card_erase_add_one ha).symm
    have hmax' : (S.card:ℝ) * δ ≤ x a := by
      have hm (i) (hi : i ∈ R) : x i ≤ x a - δ := by
        have h := h₁ i (hR hi) a ha (mem_erase.mp hi).1
        rw [abs_of_nonpos (sub_nonpos.mpr (hmax i (hR hi)))] at h
        linarith
      rw [hcard]
      linarith [hr _ hm (sub_nonneg.mpr (h₀ a ha))]
    refine ⟨fun U hU _ ↦ hmax'.trans (hU a ha), ?_⟩
    rw [← sum_erase_add _ _ ha]
    have hs : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hn
    have hb : δ / x a ≤ 1 / S.card :=
      (div_le_div_iff₀ (hδ.trans_le (h₀ a ha)) hs).mpr (by linarith)
    rcases R.eq_empty_or_nonempty with h | h
    · change ∑ i ∈ R, δ / x i + δ / x a ≤ _
      rw [h, sum_empty, zero_add]
      rw [h, card_empty, Nat.cast_zero, zero_add] at hcard
      simpa [hcard] using hb
    have hr' : 0 < (R.card:ℝ) := by exact_mod_cast card_pos.mpr h
    have hl := Real.log_le_sub_one_of_pos (div_pos hr' hs)
    rw [Real.log_div hr'.ne' hs.ne', show (R.card:ℝ) / S.card - 1 = -(1 / S.card) by
      field_simp; linarith] at hl
    exact (add_le_add hsum hb).trans (by linarith)

private def dyadic (b : Fin s → ℤ) (i : Fin s) := Nat.log 2 (b i).natAbs

private theorem dyadic_range (z : ℤ) :
    (2:ℝ) ^ Nat.log 2 z.natAbs ≤ max 1 |(z:ℝ)| ∧
    |(z:ℝ)| ≤ 2 * 2 ^ Nat.log 2 z.natAbs := by
  by_cases hz : z = 0
  · simp [hz]
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  refine ⟨le_trans ?_ (le_max_right _ _), ?_⟩
  · exact_mod_cast Nat.pow_log_le_self 2 (Int.natAbs_ne_zero.mpr hz)
  · have h := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) z.natAbs).le
    rw [pow_succ'] at h
    exact_mod_cast h

private def side (x : ℝ) : Bool := decide (0 ≤ x - (round x : ℝ))

private theorem distance_difference {x y : ℝ} (he : side x = side y) :
    distance (x-y) ≤ |distance x - distance y| := by
  refine (round_le (x-y) (round x - round y)).trans ?_
  unfold side at he
  rw [Int.cast_sub, show x-y-((round x:ℝ)-round y) =
    (x-round x)-(y-round y) by ring]
  unfold distance
  by_cases hx : 0 ≤ x - (round x : ℝ)
  · have hy : 0 ≤ y - (round y : ℝ) := by simpa [hx] using he.symm
    rw [abs_of_nonneg hx, abs_of_nonneg hy]
  · have hy : ¬ 0 ≤ y - (round y : ℝ) := by simpa [hx] using he.symm
    rw [abs_of_neg (lt_of_not_ge hx), abs_of_neg (lt_of_not_ge hy),
      neg_sub_neg, abs_sub_comm]

private theorem spacing_block (hl : 0 < l) (hs : Separated α (2*K) l)
    (S : Finset (Fin s → ℤ)) (hS : S ⊆ (frequencies s K).erase 0)
    (q : Fin s → ℕ) (u : Bool)
    (he : ∀ b ∈ S, dyadic b = q ∧ side (phase α b) = u) :
    ∑ b ∈ S, 1 / (box b * distance (phase α b)) ≤
      4 ^ s / l * (1 + s * Real.log (2*K+1)) := by
  let B (i : Fin s) := (2:ℝ) ^ q i
  let P := ∏ i, B i
  let δ := l / (4 ^ s * P)
  let x (b : Fin s → ℤ) := distance (phase α b)
  have hp : 0 < P := prod_pos fun i _ ↦ by unfold B; positivity
  have hd : 0 < δ := by unfold δ; positivity
  have hf (b) (hb : b ∈ S) := mem_frequencies.mp (mem_erase.mp (hS hb)).2
  have hsize (b) (hb : b ∈ S) (i) :
      B i ≤ max 1 |(b i : ℝ)| ∧ |(b i : ℝ)| ≤ 2 * B i := by
    unfold B
    rw [← (he b hb).1]
    exact dyadic_range _
  have hsep (b : Fin s → ℤ) (hne : b ≠ 0) (hb : ∀ i, |(b i : ℝ)| ≤ 2*K)
      (hBi : ∀ i, |(b i : ℝ)| ≤ 4 * B i) : δ ≤ x b := by
    have hbp : box b ≤ 4 ^ s * P := by
      calc
        _ ≤ ∏ i, 4 * B i := by
          refine prod_le_prod₀ (fun i _ ↦ le_trans zero_le_one (le_max_left _ _))
            fun i _ ↦ max_le ?_ (hBi i)
          exact one_le_mul_of_one_le_of_one_le (by norm_num)
            (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
        _ = _ := by simp [prod_mul_distrib, P]
    unfold δ
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (hs b (height_pos' hne) (height_upper (by positivity) hb)).trans
      (mul_le_mul_of_nonneg_right hbp (abs_nonneg _))
  have h₀ (b) (hb : b ∈ S) : δ ≤ x b := by
    refine hsep b (mem_erase.mp (hS hb)).1 (fun i ↦ (hf b hb i).trans (by linarith)) ?_
    exact fun i ↦ (hsize b hb i).2.trans (by unfold B; gcongr; norm_num)
  have h₁ (b) (hb : b ∈ S) (c) (hc : c ∈ S) (hne : b ≠ c) :
      δ ≤ |x b - x c| := by
    have h := distance_difference ((he b hb).2.trans (he c hc).2.symm)
    rw [show phase α b - phase α c = phase α (b-c) by
      simp only [phase, Pi.sub_apply, Int.cast_sub, sub_mul, sum_sub_distrib]] at h
    refine le_trans (hsep _ (sub_ne_zero.mpr hne) ?_ ?_) h
    · intro i
      rw [Pi.sub_apply, Int.cast_sub]
      exact (abs_sub _ _).trans (by linarith [hf b hb i, hf c hc i])
    · intro i
      rw [Pi.sub_apply, Int.cast_sub]
      exact (abs_sub _ _).trans (by linarith [(hsize b hb i).2, (hsize c hc i).2])
  have hx := (packed S x hd h₀ h₁).2
  have hlc : Real.log S.card ≤ s * Real.log (2*K+1) := by
    rw [← Real.log_pow]
    rcases S.eq_empty_or_nonempty with h | h
    · simp only [h, card_empty, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (one_le_pow₀ (by linarith))
    apply Real.log_le_log (by exact_mod_cast card_pos.mpr h)
    rw [← card_frequencies]
    exact Nat.cast_le.mpr (card_le_card (hS.trans (erase_subset _ _)))
  calc
    _ ≤ ∑ b ∈ S, (4^s / l) * (δ / x b) := by
      refine sum_le_sum fun b hb ↦ ?_
      have hxb := hd.trans_le (h₀ b hb)
      have hb' : P ≤ box b :=
        prod_le_prod₀ (fun i _ ↦ by unfold B; positivity) fun i _ ↦ (hsize b hb i).1
      change 1 / (box b * x b) ≤ _
      refine (one_div_le_one_div_of_le (mul_pos hp hxb)
        (mul_le_mul_of_nonneg_right hb' hxb.le)).trans_eq ?_
      unfold δ
      field_simp
    _ ≤ _ := by rw [← mul_sum]; gcongr; exact hx.trans (by gcongr)

theorem Separated.positive (hl : 0 < l) (hs : Separated α (2*K) l)
    {b : Fin s → ℤ} (hb : b ∈ (frequencies s K).erase 0) : 0 < distance (phase α b) := by
  obtain ⟨hn,hb'⟩ := mem_erase.mp hb
  have hp := hl.trans_le (hs b (height_pos' hn) (height_upper (by positivity)
    fun i ↦ (mem_frequencies.mp hb' i).trans (by linarith)))
  exact pos_of_mul_pos_right hp (box_pos b).le

/-- The explicit dyadic and harmonic factors from Lemma 6.1. -/
def spacingFactor (s K : ℕ) : ℝ :=
  2 * ((Nat.log 2 K : ℝ)+1)^s * 4^s * (1 + s * Real.log (2*K+1))

theorem spacing (hl : 0 < l) (hs : Separated α (2*K) l) :
    ∑ b ∈ (frequencies s K).erase 0, 1 / (box b * distance (phase α b)) ≤
      spacingFactor s K / l := by
  let key (b : Fin s → ℤ) := (dyadic b, side (phase α b))
  let keys := Fintype.piFinset (fun _ : Fin s ↦ range (Nat.log 2 K + 1)) ×ˢ
    (univ : Finset Bool)
  have hkey (b) (hb : b ∈ (frequencies s K).erase 0) : key b ∈ keys := by
    refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ mem_range.mpr
      (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) (n := (b i).natAbs) (m := K) ?_)), mem_univ _⟩
    have h := mem_frequencies.mp (mem_erase.mp hb).2 i
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at h
    exact_mod_cast h
  rw [← sum_fiberwise_of_maps_to hkey]
  refine (sum_le_card_nsmul _ _ _ (fun a _ ↦ spacing_block hl hs _
    (filter_subset _ _) a.1 a.2 (fun b hb ↦ Prod.mk.inj (mem_filter.mp hb).2))).trans_eq ?_
  simp only [keys, card_product, Fintype.card_piFinset, card_range, prod_const,
    card_univ, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, spacingFactor]
  ring

end FloorProduct
