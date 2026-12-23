module

public import FloorProduct.Intervals

/-! Finite Fourier estimates for the actual cardinality of a half-open box. -/
@[expose] public section
noncomputable section
open Finset Complex
namespace FloorProduct
variable {s K N H D m : ℕ} {α : Fin s → ℝ} {u l : ℝ}

structure Rectangle (s : ℕ) where
  lo : Fin s → ℝ
  hi : Fin s → ℝ
  left : ∀ i, 0 ≤ lo i
  ordered : ∀ i, lo i ≤ hi i
  right : ∀ i, hi i ≤ 1

def Rectangle.volume (J : Rectangle s) := ∏ i, (J.hi i - J.lo i)

def orbit (α : Fin s → ℝ) (z : ℤ) (j : ℕ) (i : Fin s) := (z + (j:ℝ)) * α i

/-- Signed count minus volume times length. The initial integer may be negative. -/
def discrepancy (α : Fin s → ℝ) (z : ℤ) (N : ℕ) (J : Rectangle s) : ℝ :=
  ((range N).filter fun j ↦ ∀ i, J.lo i ≤ Int.fract (orbit α z j i) ∧
    Int.fract (orbit α z j i) < J.hi i).card - N * J.volume

/-- This convention includes resonant frequencies at finite stages. -/
def cap (N : ℕ) (x : ℝ) : ℝ :=
  if distance x = 0 then N else min (N:ℝ) (1 / distance x)

def spectralError (K N : ℕ) (α : Fin s → ℝ) :=
  ∑ b ∈ (frequencies s K).erase 0, cap N (phase α b) / box b

private theorem prod_bracket {x y : Fin s → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (hy : ∀ i, y i ∈ Set.Icc (0:ℝ) 1) (hu : 0 ≤ u) (h : ∀ i, x i ≤ y i + u) :
    ∏ i, x i ≤ (∏ i, y i) + s*u := by
  suffices ∀ S : Finset (Fin s), ∏ i ∈ S, x i ≤ (∏ i ∈ S, y i) + S.card*u by
    simpa using this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [prod_insert ha, prod_insert ha, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    have hS : 0 ≤ ∏ i ∈ S, x i := prod_nonneg fun i _ ↦ (hx i).1
    have hS' : ∏ i ∈ S, x i ≤ 1 := prod_le_one₀ (fun i _ ↦ (hx i).1) fun i _ ↦ (hx i).2
    have h₁ := mul_le_mul_of_nonneg_right (h a) hS
    have h₂ := mul_le_mul_of_nonneg_left ih (hy a).1
    have h₃ := mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg S.card) hu) (hy a).2
    linarith [mul_le_of_le_one_right hu hS']

private theorem prod_bounds (x : Fin s → ℝ) (h : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) :
    (∏ i, x i) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨prod_nonneg fun i _ ↦ (h i).1, prod_le_one₀ (fun i _ ↦ (h i).1) fun i _ ↦ (h i).2⟩

private theorem length_mem (J : Rectangle s) (i : Fin s) :
    J.hi i - J.lo i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (J.ordered i), by linarith [J.left i, J.right i]⟩

theorem discrepancy_trivial (α : Fin s → ℝ) (z : ℤ) (N : ℕ) (J : Rectangle s) :
    |discrepancy α z N J| ≤ N := by
  have hv : J.volume ∈ Set.Icc (0:ℝ) 1 := prod_bounds _ (length_mem J)
  have hN : 0 ≤ (N:ℝ) := by positivity
  unfold discrepancy
  apply abs_sub_le_iff.mpr
  constructor
  · exact (sub_le_self _ (mul_nonneg hN hv.1)).trans (Nat.cast_le.mpr
      ((card_filter_le _ _).trans_eq (card_range _)))
  · exact (sub_le_self _ (by positivity)).trans (mul_le_of_le_one_right hN hv.2)

namespace Fourier

private theorem indicator_sum (α : Fin s → ℝ) (z : ℤ) (N : ℕ) (J : Rectangle s) :
    ∑ j ∈ range N, ∏ i, indicator (J.lo i) (J.hi i) (orbit α z j i) =
      discrepancy α z N J + N * J.volume := by
  rw [discrepancy, sub_add_cancel, ← sum_boole]
  refine sum_congr rfl fun j _ ↦ ?_
  split
  next h => exact prod_eq_one fun i _ ↦ ite_eq_left (h i)
  next h =>
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

private theorem cap_bound (x : ℝ) : ‖geom N x‖ ≤ cap N x := by
  unfold cap
  split
  · exact geom_trivial _ _
  next h => exact le_min (geom_trivial _ _) (geom_bound _ (lt_of_le_of_ne
    (abs_nonneg _) (Ne.symm h)))

private theorem expansion (α : Fin s → ℝ) (z : ℤ) (N : ℕ) (f : Fin s → Trig K) :
    ((∑ j ∈ range N, ∏ i, (f i).val (orbit α z j i) : ℝ) : ℂ) =
      ∑ b ∈ frequencies s K, (∏ i, (f i).coeff (b i)) *
        (E (z * phase α b) * geom N (phase α b)) := by
  simp only [ofReal_sum, ofReal_prod, Trig.expansion, prod_univ_sum, prod_mul_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [geom, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← E_sum, ← E_add]
  congr 2
  simp only [orbit, phase, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by ring

theorem trig_error (α : Fin s → ℝ) (z : ℤ) (N : ℕ) (f : Fin s → Trig K) :
    |(∑ j ∈ range N, ∏ i, (f i).val (orbit α z j i)) -
      N * ∏ i, (f i).mean| ≤ spectralError K N α := by
  rw [← Real.norm_eq_abs, ← norm_real, ofReal_sub, expansion, ofReal_mul,
    ofReal_natCast, ofReal_prod, ← sum_erase_add _ _ zero_mem_frequencies]
  have h₀ : phase α 0 = 0 := by simp [phase]
  simp only [Pi.zero_apply, Trig.constant, h₀, mul_zero, E_zero, geom_zero, one_mul]
  rw [mul_comm _ (N:ℂ), add_sub_cancel_right]
  refine (norm_sum_le _ _).trans (sum_le_sum fun b hb ↦ ?_)
  rw [norm_mul, norm_prod, norm_mul, norm_E, one_mul]
  have h := Fintype.mem_piFinset.mp (mem_erase.mp hb).2
  refine (mul_le_mul (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦
    (f i).decay (b i) (h i))) (cap_bound _) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [prod_div_distrib, prod_const_one, one_div, inv_mul_eq_div]
  rfl

end Fourier
open Fourier

theorem grid_smoothing (α : Fin s → ℝ) (z : ℤ) (N : ℕ) (J : Rectangle s)
    (hH : 2*K < H) (hd : (m+1)*(D-1) ≤ K) (hD : 1 ≤ D) (hdH : D ≤ H)
    (hu : 0 < u) (hu' : 1 ≤ H*u) :
    |discrepancy α z N J| ≤ N * (s * (3*u + tail H D m u)) + spectralError K N α := by
  let T := tail H D m u
  have ht : 0 ≤ T := by unfold T tail; positivity
  let X (j : ℕ) (i : Fin s) := indicator (J.lo i) (J.hi i) (orbit α z j i)
  have hx (j i) : X j i ∈ Set.Icc (0:ℝ) 1 := indicator_mem _ _ _
  have hsum : ∑ j ∈ range N, ∏ i, X j i = discrepancy α z N J + N * J.volume :=
    indicator_sum α z N J
  apply abs_le.mpr
  constructor
  · choose f hf hval using fun i ↦ interval_lower hH hd hD hdH hu (J.left i) (J.right i)
    have hm : J.volume ≤ (∏ i, (f i).mean) + s*(3*u) :=
      prod_bracket (length_mem J) (fun i ↦ (f i).mean_mem) (by positivity) hf
    have h := sum_le_sum (s := range N) fun j _ ↦ prod_bracket
      (fun i ↦ (f i).val_mem (orbit α z j i)) (hx j) ht (fun i ↦ hval i _)
    rw [sum_add_distrib, hsum, sum_const, card_range, nsmul_eq_mul] at h
    linarith only [h, (abs_le.mp (trig_error α z N f)).1,
      mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg N)]
  · choose f hf hval using fun i ↦ interval_upper hH hd hD hdH hu hu' (J.ordered i)
    have hm : (∏ i, (f i).mean) ≤ J.volume + s*(3*u) :=
      prod_bracket (fun i ↦ (f i).mean_mem) (length_mem J) (by positivity) hf
    have h := sum_le_sum (s := range N) fun j _ ↦ prod_bracket
      (hx j) (fun i ↦ (f i).val_mem (orbit α z j i)) ht (fun i ↦ hval i _)
    rw [sum_add_distrib, hsum, sum_const, card_range, nsmul_eq_mul] at h
    linarith only [h, (abs_le.mp (trig_error α z N f)).2,
      mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg N)]

def smoothingConstant (m : ℕ) : ℝ := 3 * ((m:ℝ)+1) * ((m:ℝ)+1)^(2*m)

theorem smoothingConstant_pos (m : ℕ) : 0 < smoothingConstant m := by
  unfold smoothingConstant; positivity

/-- Lemma 6.2. One of the m+1 quadratic
factors can be summed exactly, so there is no loss of a power in the tail. -/
theorem smoothing (α : Fin s → ℝ) (z : ℤ) (N : ℕ) (J : Rectangle s)
    (m : ℕ) (hK : 1 ≤ K) (hu : 0 < u) (hu' : 1 ≤ K*u) :
    |discrepancy α z N J| ≤
      N * (s * (3*u + smoothingConstant m / (K*u)^(2*m))) + spectralError K N α := by
  let D := K / (m+1) + 1
  let H := 2*K+1
  have hd : (m+1)*(D-1) ≤ K := by
    unfold D
    simpa using Nat.mul_div_le K (m+1)
  have hD : 1 ≤ D := Nat.succ_pos _
  have hH : 2*K < H := by unfold H; omega
  have hdH : D ≤ H := by unfold D; have := Nat.div_le_self K (m+1); omega
  have hk : K ≤ H := by omega
  have hhu : 1 ≤ H*u := hu'.trans (by gcongr)
  have hmain := grid_smoothing α z N J hH hd hD hdH hu hhu
  have hkD : (K:ℝ) ≤ ((m:ℝ)+1) * D := by
    have h : K < (m+1)*D := by
      unfold D
      rw [mul_add, mul_one]
      have h₁ := Nat.mod_add_div K (m+1)
      have h₂ := Nat.mod_lt K (show 0 < m+1 by omega)
      omega
    exact_mod_cast h.le
  have hD₀ : (0:ℝ) < D := by positivity
  have hK₀ : (0:ℝ) < K := by positivity
  have h₁ : (H:ℝ)/D ≤ 3*((m:ℝ)+1) := by
    rw [div_le_iff₀ hD₀]
    have h : (H:ℝ) ≤ 3*K := by exact_mod_cast (show H ≤ 3*K by omega)
    linarith
  have h₂ : 1 / (D*u) ≤ ((m:ℝ)+1) / (K*u) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hkD hu.le
  refine hmain.trans ?_
  have htail : tail H D m u ≤ smoothingConstant m / (K*u)^(2*m) := by
    rw [tail, smoothingConstant, mul_div_assoc, ← div_pow]
    gcongr
  gcongr

theorem spectralError_le (hl : 0 < l) (hs : Separated α (2*K) l) (N : ℕ) :
    spectralError K N α ≤ spacingFactor s K / l := by
  refine (sum_le_sum fun b hb ↦ ?_).trans (spacing hl hs)
  have h := Separated.positive hl hs hb
  rw [cap, ite_eq_right h.ne']
  exact (div_le_div_of_nonneg_right (min_le_right _ _) (box_pos b).le).trans_eq
    (by ring)

/-- An explicit common bound for rational and irrational rotations. -/
theorem discrepancy_le (hl : 0 < l) (hs : Separated α (2*K) l)
    (z : ℤ) (N : ℕ) (J : Rectangle s) (m : ℕ) (hK : 1 ≤ K) (hu : 0 < u)
    (hu' : 1 ≤ K*u) :
    |discrepancy α z N J| ≤
      N * (s * (3*u + smoothingConstant m / (K*u)^(2*m))) + spacingFactor s K / l :=
  (smoothing α z N J m hK hu hu').trans (add_le_add le_rfl (spectralError_le hl hs N))

end FloorProduct
