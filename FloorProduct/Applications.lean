module

public import FloorProduct.PolynomialExponent
public import FloorProduct.Discrepancy

/-! Applications of the finite-stage estimate to Theorems 1.2 and 1.3. -/
@[expose] public section
noncomputable section
open Filter Finset
namespace FloorProduct

variable {s k d : ℕ} {r : Fin s → ℤ} {A t η : ℝ} {T : ℕ → ℕ}

def rotation (r : Fin s → ℤ) (t : ℝ) (i : Fin s) : ℝ := t ^ r i

private theorem extend_bound (p : ℕ → ℝ) (α : ℕ → Fin s → ℝ) (hη : 0 < η)
    {C : ℝ} (hC : 0 < C)
    (he : ∀ᶠ n in atTop, ∀ (z : ℤ) (N : ℕ), (N:ℝ) ≤ (p n)^k → ∀ J : Rectangle s,
      |discrepancy (α n) z N J| ≤ C * (p n)^η) :
    ∃ D : ℝ, 0 < D ∧ ∀ n, 1 ≤ p n → ∀ (z : ℤ) (N : ℕ), (N:ℝ) ≤ (p n)^k →
      ∀ J : Rectangle s, |discrepancy (α n) z N J| ≤ D * (p n)^η := by
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp he
  obtain ⟨B,hB⟩ := ((Set.finite_Iio n₀).image fun n ↦ (p n)^k).bddAbove
  refine ⟨max C B,hC.trans_le (le_max_left _ _),fun n hp z N hn J ↦ ?_⟩
  have h₁ := Real.one_le_rpow hp hη.le
  rcases lt_or_ge n n₀ with h | h
  · exact (discrepancy_trivial _ _ _ _).trans (hn.trans
      (((show (p n)^k ≤ B from hB ⟨n,h,rfl⟩).trans (le_max_right _ _)).trans
        (le_mul_of_one_le_right (hC.le.trans (le_max_left _ _)) h₁)))
  exact (hn₀ n h z N hn J).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (zero_le_one.trans h₁))

theorem finite_discrepancy (hA : 1 < A) (hT : ∀ n, 0 < T n) (ht : SmallError A T)
    (hk : 1 ≤ k) (hf : FiniteEstimate T (withZero r) k) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (z : ℤ) (N : ℕ), (N:ℝ) ≤ (T n:ℝ)^k →
      ∀ J : Rectangle s,
        |discrepancy (rotation r (stage T n)) z N J| ≤ C * (T n:ℝ)^η := by
  obtain ⟨σ,C,hσ,_,hC,he⟩ := discrepancy_scale s hk hη
  have hb : ∀ᶠ n in atTop, ∀ (z : ℤ) (N : ℕ), (N:ℝ) ≤ (T n:ℝ)^k →
      ∀ J : Rectangle s,
        |discrepancy (rotation r (stage T n)) z N J| ≤ C * (T n:ℝ)^η := by
    filter_upwards [(ht.tendsto_atTop hA).eventually he,
      perturbation_separation hA hT ht hf hσ hσ] with n hn hsep
    exact hn _ hsep
  obtain ⟨D,hD,h⟩ := extend_bound (fun n ↦ (T n:ℝ)) (fun n ↦ rotation r (stage T n)) hη hC hb
  exact ⟨D,hD,fun n ↦ h n (by exact_mod_cast (show 1 ≤ T n from hT n))⟩

theorem limit_discrepancy (ht : LimitEstimate t (withZero r)) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℤ) (N : ℕ), 1 ≤ N → ∀ J : Rectangle s,
      |discrepancy (rotation r t) z N J| ≤ C * (N:ℝ)^η := by
  obtain ⟨σ,C,hσ,_,hC,he⟩ := discrepancy_scale s (show 1 ≤ (1:ℕ) from le_rfl) hη
  have hb : ∀ᶠ n : ℕ in atTop, ∀ (z : ℤ) (N : ℕ), (N:ℝ) ≤ (n:ℝ)^1 →
      ∀ J : Rectangle s, |discrepancy (rotation r t) z N J| ≤ C * (n:ℝ)^η := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually he,
        tendsto_natCast_atTop_atTop.eventually (limit_separation ht hσ),
        eventually_ge_atTop 1] with n hn hsep hn₁
    apply hn
    intro b hb hb'
    apply hsep b hb
    exact hb'.trans (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (show (1:ℝ) ≤ n by exact_mod_cast hn₁) (show ((1:ℕ):ℝ) - σ ≤ 1 by
          push_cast; linarith))
  obtain ⟨D,hD,h⟩ := extend_bound (fun n ↦ (n:ℝ)) (fun _ ↦ rotation r t) hη hC hb
  exact ⟨D,hD,fun z N hN ↦ h N (by exact_mod_cast hN) z N (by simp)⟩

/-- The two uniform absolute errors of Theorem 1.3, with one common constant. -/
def DiscrepancyEstimates (A : ℝ) (T : ℕ → ℕ) (r : Fin s → ℤ) (k : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧
    (∀ (n : ℕ) (z : ℤ) (N : ℕ), (N:ℝ) ≤ (T n:ℝ)^k → ∀ J : Rectangle s,
      |discrepancy (rotation r (stage T n)) z N J| ≤ C * (T n:ℝ)^η) ∧
    ∀ (z : ℤ) (N : ℕ), 1 ≤ N → ∀ J : Rectangle s,
      |discrepancy (rotation r (limit A T)) z N J| ≤ C * (N:ℝ)^η

theorem perturbation_discrepancy (hA : 1 < A) (hT : ∀ n, 0 < T n) (ht : SmallError A T)
    (hs : 1 ≤ s) (hk : MinGap (withZero r) k) (hf : FiniteEstimate T (withZero r) k) :
    DiscrepancyEstimates A T r k := by
  intro ε hε
  obtain ⟨C,hC,hfin⟩ := finite_discrepancy hA hT ht hk.1 hf hε
  obtain ⟨D,_,hinf⟩ := limit_discrepancy
    (perturbation_transfer hA hT ht (by omega) hk hf) hε
  exact ⟨max C D, hC.trans_le (le_max_left _ _),
    fun n z N hn J ↦ (hfin n z N hn J).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    fun z N hn J ↦ (hinf z N hn J).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

theorem BoxEstimate.discrepancy (hb : BoxEstimate T (withZero r))
    (hA : 1 < A) (hT : ∀ n, 0 < T n) (ht : SmallError A T)
    (hs : 1 ≤ s) (hk : MinGap (withZero r) k) :
    DiscrepancyEstimates A T r k :=
  perturbation_discrepancy hA hT ht hs hk (hb.finite hT hk)

theorem BoxEstimate.polynomial_exponent (hb : BoxEstimate T (consecutive (d+1)))
    (hA : 1 < A) (hT : ∀ n, 0 < T n) (ht : SmallError A T) (hd : 1 ≤ d) :
    IsLUB {w : ℝ | PolynomialAttainable (limit A T) d w} (d:ℝ) :=
  perturbation_exponent hA hT ht hd (hb.finite hT (consecutive_gap (by omega)))

theorem transcendental_of_box_estimates (hA : 1 < A) (hT : ∀ n, 0 < T n)
    (ht : SmallError A T) (hb : ∀ h, 2 ≤ h → BoxEstimate T (consecutive h)) :
    Transcendental ℤ (limit A T) :=
  perturbation_transcendental hA hT ht
    (fun h hh ↦ (hb h hh).finite hT (consecutive_gap hh))

theorem floors_small_error (hA : 1 < A) : SmallError A (floors A) := by
  intro δ hδ
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (Real.log 2 / δ))] with n hn
  have h : n ≤ exponent n := by
    apply (Nat.lt_two_pow_self (n := n)).le.trans
    exact (Nat.pow_le_pow_left (by decide : 2 ≤ 3) n).trans
      (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_succ n))
  have hx : 0 ≤ target A n := zero_le_one.trans (target_one hA n)
  have hb : 1 + |(floors A n : ℝ) - target A n| ≤ 2 := by
    rw [floors, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hx))]
    linarith [Nat.lt_floor_add_one (target A n)]
  exact (Real.log_le_log (by positivity) hb).trans ((div_le_iff₀ hδ).mp
    (le_trans hn (Nat.cast_le.mpr h)))

theorem floor_discrepancy (hA : 1 < A) (hs : 1 ≤ s) (hk : MinGap (withZero r) k)
    (hf : FiniteEstimate (floors A) (withZero r) k) :
    DiscrepancyEstimates A (floors A) r k :=
  perturbation_discrepancy hA (floors_one hA) (floors_small_error hA) hs hk hf

/-- The multiplicative type-one bound mentioned after (6.2). Scaling the
cutoff by a constant also handles all the small frequencies. -/
theorem LimitEstimate.type_one (ht : LimitEstimate t (withZero r)) (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ b : Fin s → ℤ, b ≠ 0 →
      c ≤ distance (form r b t) * box b ^ (1+η) := by
  obtain ⟨U,hU⟩ := eventually_atTop.mp (limit_separation ht hη)
  let C := max 1 U
  have hC : 1 ≤ C := le_max_left _ _
  have hC₀ := zero_lt_one.trans_le hC
  refine ⟨C ^ (-η), by positivity, ?_⟩
  intro b hb
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hb
  have h₁ : 1 ≤ height b := by
    refine le_trans ?_ (coeff_le b i)
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast (show 1 ≤ (b i).natAbs from Int.natAbs_pos.mpr hi)
  have h₂ : height b ≤ box b := by
    obtain ⟨j,hj⟩ := height_witness b (Nat.zero_lt_of_lt i.isLt)
    rw [hj]
    refine (le_max_right 1 _).trans ?_
    rw [box, ← prod_erase_mul _ _ (mem_univ j)]
    exact le_mul_of_one_le_left (by positivity) (one_le_prod₀ fun _ _ ↦ le_max_left _ _)
  have h₃ : U ≤ C * box b :=
    (le_max_right _ _).trans (le_mul_of_one_le_right hC₀.le (h₁.trans h₂))
  have h₄ := hU _ h₃ b h₁ (h₂.trans (le_mul_of_one_le_left (box_pos b).le hC))
  rw [Real.mul_rpow hC₀.le (box_pos b).le, Real.rpow_neg (box_pos b).le, ← div_eq_mul_inv,
    div_le_iff₀ (Real.rpow_pos_of_pos (box_pos b) _)] at h₄
  rw [Real.rpow_add (box_pos b), Real.rpow_one]
  exact h₄.trans_eq (by ring)

/-- Every finite distinct support of size at least two has a positive, attained gap. -/
theorem exists_min_gap {h : ℕ} {e : Fin h → ℤ} (hh : 2 ≤ h) (he : Function.Injective e) :
    ∃ k, MinGap e k := by
  let S := (univ : Finset (Fin h × Fin h)).filter fun a ↦ a.1 ≠ a.2
  have hn : S.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [S]⟩
  obtain ⟨⟨i,j⟩,hij,hmin⟩ := S.exists_min_image (fun a ↦ (e a.1 - e a.2).natAbs) hn
  have hne : i ≠ j := (mem_filter.mp hij).2
  refine ⟨_, Int.natAbs_pos.mpr (sub_ne_zero.mpr (he.ne hne)), ?_, i, j, hne, rfl⟩
  exact fun a b hab ↦ hmin (a,b) (mem_filter.mpr ⟨mem_univ _,hab⟩)

theorem withZero_injective (hr : Function.Injective r) (h₀ : ∀ i, r i ≠ 0) :
    Function.Injective (withZero r) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [withZero, h₀, Ne.symm (h₀ _), hr.eq_iff]

/-- Joint statement of Theorem 1.2 with the forward assertion of Theorem 1.1
as the only arithmetic input. -/
theorem limit_of_box_estimates (hA : 1 < A) (hT : ∀ n, 0 < T n) (ht : SmallError A T)
    (hb : ∀ h, 2 ≤ h → ∀ e : Fin h → ℤ, Function.Injective e → BoxEstimate T e)
    (hs : 2 ≤ s) (hr : Function.Injective r) :
    LimitEstimate (limit A T) r ∧
    (∀ ε : ℝ, 0 < ε → ∃ H₀ : ℝ, ∀ x : Fin s → ℤ, H₀ ≤ height x →
      height x ^ (1 - (s:ℝ) - ε) ≤ |form r x (limit A T)|) ∧
    IsLUB {w : ℝ | Attainable (limit A T) r w} ((s:ℝ)-1) ∧
    Transcendental ℤ (limit A T) ∧
    ∀ d : ℕ, 1 ≤ d →
      IsLUB {w : ℝ | PolynomialAttainable (limit A T) d w} (d:ℝ) := by
  obtain ⟨k,hk⟩ := exists_min_gap hs hr
  have hu := perturbation_transfer hA hT ht hs hk ((hb s hs r hr).finite hT hk)
  have hc (h : ℕ) (hh : 2 ≤ h) : BoxEstimate T (consecutive h) :=
    hb h hh _ (fun _ _ he ↦ Fin.ext (Int.ofNat_inj.mp he))
  exact ⟨hu, hu.sparse, hu.optimal hs, transcendental_of_box_estimates hA hT ht hc,
    fun d hd ↦ (hc (d+1) (by omega)).polynomial_exponent hA hT ht hd⟩

/-- Theorem 1.3 starting only with the distinct nonzero exponents.
The minimum gap and the estimates for that gap are obtained together. -/
theorem discrepancy_of_box_estimates
    (hA : 1 < A) (hT : ∀ n, 0 < T n) (ht : SmallError A T)
    (hb : ∀ h, 2 ≤ h → ∀ e : Fin h → ℤ, Function.Injective e → BoxEstimate T e)
    (hs : 1 ≤ s) (hr : Function.Injective r) (h₀ : ∀ i, r i ≠ 0) :
    ∃ k, MinGap (withZero r) k ∧ DiscrepancyEstimates A T r k := by
  have hh : 2 ≤ s+1 := by omega
  have he := withZero_injective hr h₀
  obtain ⟨k,hk⟩ := exists_min_gap hh he
  exact ⟨k, hk, (hb _ hh _ he).discrepancy hA hT ht hs hk⟩

end FloorProduct
