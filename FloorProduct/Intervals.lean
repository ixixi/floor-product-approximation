module

public import FloorProduct.Kernel

/-! Pointwise brackets for half-open intervals, including intervals against 0 and 1. -/
@[expose] public section
noncomputable section
open Finset Complex
namespace FloorProduct.Fourier
variable {K H D m L : ℕ} {u : ℝ}

structure Trig (K : ℕ) where
  val : ℝ → ℝ
  mean : ℝ
  coeff : ℤ → ℂ
  val_mem : ∀ x, val x ∈ Set.Icc (0:ℝ) 1
  mean_mem : mean ∈ Set.Icc (0:ℝ) 1
  expansion : ∀ x, (val x : ℂ) = ∑ n ∈ band K, coeff n * E (n*x)
  constant : coeff 0 = mean
  decay : ∀ n ∈ band K, ‖coeff n‖ ≤ 1 / max 1 |(n:ℝ)|

def tail (H D m : ℕ) (u : ℝ) := (H:ℝ) / D * (1 / (D*u))^(2*m)

private theorem geom_decay (hH : 2*K < H) (hL : L ≤ H)
    {n : ℤ} (hn : n ∈ band K) :
    ‖geom L (-(n:ℝ)/H)‖ ≤ (H:ℝ) / max 1 |(n:ℝ)| := by
  by_cases h : n = 0
  · simpa [h] using hL
  have hH₀ : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hn₀ : 1 ≤ |(n:ℝ)| := by
    have h' : 1 ≤ |n| := by rw [le_abs]; omega
    exact_mod_cast h'
  have hz : distance (-(n:ℝ)/H) = |(n:ℝ)| / H := by
    have h₁ : |n| ≤ (K:ℤ) := by rw [abs_le]; exact mem_Icc.mp hn
    have h₂ : |(n:ℝ)| / H < 1/2 := by
      rw [div_lt_div_iff₀ hH₀ (by norm_num)]
      linarith [show |(n:ℝ)| ≤ K by exact_mod_cast h₁,
        show 2*(K:ℝ) < H by exact_mod_cast hH]
    have hb : |-(n:ℝ)/H| < 1/2 := by rw [abs_div, abs_neg, abs_of_pos hH₀]; exact h₂
    obtain ⟨h₃,h₄⟩ := abs_lt.mp hb
    rw [distance, round_eq_zero_iff.mpr ⟨h₃.le,h₄⟩, Int.cast_zero, sub_zero,
      abs_div, abs_neg, abs_of_pos hH₀]
  have hp : 0 < distance (-(n:ℝ)/H) := hz.symm ▸ div_pos (zero_lt_one.trans_le hn₀) hH₀
  exact (geom_bound L hp).trans_eq (by rw [hz, max_eq_right hn₀, one_div_div])

private theorem grid_interval (hH : 2*K < H) (hd : (m+1)*(D-1) ≤ K)
    (hD : 1 ≤ D) (hdH : D ≤ H) (hL : L ≤ H) (hu : 0 < u) (a : ℝ) :
    ∃ f : Trig K, f.mean = L / (H:ℝ) ∧
      (∀ x, (∀ j ∈ Ico L H, u ≤ distance (Int.fract x - a - j/(H:ℝ))) →
        1 ≤ f.val x + tail H D m u) ∧
      (∀ x, (∀ j ∈ range L, u ≤ distance (Int.fract x - a - j/(H:ℝ))) →
        f.val x ≤ tail H D m u) := by
  obtain ⟨c,A,hA,ha,hpoly,hmass,hc,hbound⟩ := grid_normalization hH hd hD
  let g (x : ℝ) (j : ℕ) := kernel D (m+1) (Int.fract x - a - j/(H:ℝ)) / A
  let f (x : ℝ) := ∑ j ∈ range L, g x j
  let b (n : ℤ) := c n * E (-(n:ℝ)*a) * geom L (-(n:ℝ)/H) / A
  have hH₀ : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hb (n) (hn : n ∈ band K) : ‖b n‖ ≤ 1 / max 1 |(n:ℝ)| := by
    unfold b
    rw [norm_div, norm_mul, norm_mul, norm_E, mul_one,
      norm_real, Real.norm_eq_abs, abs_of_pos hA]
    apply (div_le_iff₀ hA).mpr
    calc
      _ ≤ ‖c n‖ * ((H:ℝ) / max 1 |(n:ℝ)|) :=
        mul_le_mul_of_nonneg_left (geom_decay hH hL hn) (norm_nonneg _)
      _ = 1 / max 1 |(n:ℝ)| * (‖c n‖ * H) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hbound n hn) (by positivity)
  have h₀ : b 0 = ((L / (H:ℝ) : ℝ) : ℂ) := by
    have hH' : (H:ℂ) ≠ 0 := by exact_mod_cast hH₀.ne'
    have ha' : (A:ℂ) ≠ 0 := ofReal_ne_zero.mpr hA.ne'
    simp only [b, Int.cast_zero, neg_zero, zero_mul, E_zero, mul_one, zero_div,
      geom_zero, ofReal_div, ofReal_natCast]
    rw [div_eq_div_iff ha' hH', mul_right_comm, hc, mul_comm]
  have hpoly' (x : ℝ) :
      (f x : ℂ) = ∑ n ∈ band K, b n * E (n*x) := by
    simp only [f,g,ofReal_sum,ofReal_div,hpoly,sum_div]
    rw [sum_comm]
    refine sum_congr rfl fun n _ ↦ ?_
    simp only [b, geom, mul_sum, sum_div, sum_mul]
    refine sum_congr rfl fun j _ ↦ ?_
    have hh : E (n * (Int.fract x - a - j/(H:ℝ))) =
        E (-(n:ℝ)*a) * E (j * (-(n:ℝ)/H)) * E (n*x) := by
      rw [← E_add, ← E_add, Int.fract,
        show (n:ℝ)*(x-⌊x⌋-a-j/(H:ℝ)) =
          -(n:ℝ)*a + j*(-(n:ℝ)/H) + n*x - ↑(n*⌊x⌋:ℤ) by push_cast; ring, E_sub_int]
    rw [hh]; ring
  have hmass' (x) : f x + ∑ j ∈ Ico L H, g x j = 1 := by
    unfold f
    rw [sum_range_add_sum_Ico _ hL]
    unfold g
    rw [← sum_div, hmass, div_self hA.ne']
  have hmem (x) : f x ∈ Set.Icc (0:ℝ) 1 := by
    have hpos (j) : 0 ≤ g x j := by unfold g kernel; positivity
    exact ⟨sum_nonneg fun j _ ↦ hpos j, (le_add_of_nonneg_right
      (sum_nonneg fun j _ ↦ hpos j)).trans_eq (hmass' x)⟩
  have hmean : L/(H:ℝ) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one hH₀).mpr (by exact_mod_cast hL)⟩
  refine ⟨⟨f,_,b,hmem,hmean,hpoly',h₀,hb⟩, rfl, fun x hx ↦ ?_, fun x hx ↦
    grid_tail hD hdH hu ha _ (range_mono hL) hx⟩
  exact (hmass' x).symm.le.trans (add_le_add le_rfl (grid_tail hD hdH hu ha _
    (fun j hj ↦ mem_range.mpr (mem_Ico.mp hj).2) hx))

def indicator (a b x : ℝ) : ℝ :=
  if a ≤ Int.fract x ∧ Int.fract x < b then 1 else 0

theorem indicator_mem (a b x : ℝ) : indicator a b x ∈ Set.Icc (0:ℝ) 1 := by
  unfold indicator; split <;> simp

private theorem dist_left {x : ℝ} (hx : -1+u ≤ x) (hx' : x ≤ -u) :
    u ≤ distance x := by
  rcases le_or_gt 0 (round x) with h | h
  · exact le_trans (by linarith [show (0:ℝ) ≤ round x by exact_mod_cast h])
      (neg_le_abs (x - (round x:ℝ)))
  · have : (round x:ℝ) ≤ -1 := by exact_mod_cast (show round x ≤ -1 by omega)
    exact le_trans (by linarith) (le_abs_self (x - (round x:ℝ)))

private theorem dist_right {x : ℝ} (hx : u ≤ x) (hx' : x ≤ 1-u) :
    u ≤ distance x := by
  rcases le_or_gt (round x) 0 with h | h
  · exact le_trans (by linarith [show (round x:ℝ) ≤ 0 by exact_mod_cast h])
      (le_abs_self (x - (round x:ℝ)))
  · have : (1:ℝ) ≤ round x := by exact_mod_cast (show 1 ≤ round x by omega)
    exact le_trans (by linarith) (neg_le_abs (x - (round x:ℝ)))

theorem interval_upper (hH : 2*K < H) (hd : (m+1)*(D-1) ≤ K)
    (hD : 1 ≤ D) (hdH : D ≤ H) (hu : 0 < u) (hu' : 1 ≤ H*u)
    {a b : ℝ} (hab : a ≤ b) :
    ∃ f : Trig K, f.mean ≤ (b-a)+3*u ∧
      ∀ x, indicator a b x ≤ f.val x + tail H D m u := by
  let L := min H ⌈(b-a+2*u)*H⌉₊
  have hH₀ : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  obtain ⟨f,hf,hf',_⟩ := grid_interval hH hd hD hdH (show L ≤ H from min_le_left _ _) hu (a-u)
  refine ⟨f, ?_, fun x ↦ ?_⟩
  · rw [hf, div_le_iff₀ hH₀]
    have h := (Nat.cast_le (α := ℝ)).mpr (show L ≤ ⌈(b-a+2*u)*H⌉₊ from min_le_right _ _)
    linarith [h.trans (Nat.ceil_lt_add_one (show 0 ≤ (b-a+2*u)*H from
      mul_nonneg (by linarith) hH₀.le)).le]
  unfold indicator
  split
  next h =>
    apply hf'
    intro j hj
    obtain ⟨hj₀,hj₁⟩ := mem_Ico.mp hj
    have hj₂ : ⌈(b-a+2*u)*H⌉₊ ≤ j :=
      (min_le_iff.mp hj₀).resolve_left (not_le.mpr hj₁)
    have hlow : b-a+2*u ≤ j/(H:ℝ) :=
      (le_div_iff₀ hH₀).mpr (Nat.ceil_le.mp hj₂)
    have hhigh : j/(H:ℝ) < 1 := (div_lt_one hH₀).mpr (by exact_mod_cast hj₁)
    exact dist_left (by linarith [h.1]) (by linarith [h.2])
  next =>
    exact add_nonneg (f.val_mem x).1 (by unfold tail; positivity)

theorem interval_lower (hH : 2*K < H) (hd : (m+1)*(D-1) ≤ K)
    (hD : 1 ≤ D) (hdH : D ≤ H) (hu : 0 < u)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    ∃ f : Trig K, b-a ≤ f.mean+3*u ∧
      ∀ x, f.val x ≤ indicator a b x + tail H D m u := by
  let L := ⌈(b-a-2*u)*H⌉₊
  have hH₀ : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hL : L ≤ H := Nat.ceil_le.mpr (mul_le_of_le_one_left hH₀.le (by linarith))
  obtain ⟨f,hf,_,hf'⟩ := grid_interval hH hd hD hdH hL hu (a+u)
  refine ⟨f, ?_, fun x ↦ ?_⟩
  · rw [hf]
    have h : b-a-2*u ≤ L/(H:ℝ) := (le_div_iff₀ hH₀).mpr (Nat.le_ceil _)
    linarith
  unfold indicator
  split
  next => exact (f.val_mem x).2.trans (le_add_of_nonneg_right (by unfold tail; positivity))
  next h =>
    rw [zero_add]
    apply hf'
    intro j hj
    have hlow : 0 ≤ j/(H:ℝ) := by positivity
    have hhigh : j/(H:ℝ) < b-a-2*u :=
      (div_lt_iff₀ hH₀).mpr (Nat.lt_ceil.mp (mem_range.mp hj))
    rcases lt_or_ge (Int.fract x) a with hx | hx
    · exact dist_left (by linarith [Int.fract_nonneg x]) (by linarith)
    · have hx' : b ≤ Int.fract x := le_of_not_gt fun h' ↦ h ⟨hx,h'⟩
      exact dist_right (by linarith) (by linarith [Int.fract_lt_one x])

end FloorProduct.Fourier
