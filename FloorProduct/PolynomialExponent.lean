module

public import FloorProduct.Separation
public import FloorProduct.Region
public import Mathlib.Algebra.Polynomial.OfFn

/-! The polynomial exponent and frequency bounds for all admissible perturbations. -/
@[expose] public section
noncomputable section
open Filter Finset Polynomial Topology
namespace FloorProduct

variable {d k : ℕ} {r : Fin d → ℤ} {A t w : ℝ} {T : ℕ → ℕ}

/-- Maximum absolute coefficient, padded with zeroes to degree d. -/
def polynomialHeight (d : ℕ) (p : ℤ[X]) : ℝ := height (toFn (d+1) p)

theorem polynomialHeight_isGreatest {p : ℤ[X]} (hp : p.natDegree ≤ d) :
    IsGreatest (Set.range fun i ↦ |(p.coeff i : ℝ)|) (polynomialHeight d p) := by
  obtain ⟨i,hi⟩ := height_witness (toFn (d+1) p) (Nat.succ_pos d)
  refine ⟨⟨i.val, hi.symm⟩, ?_⟩
  rintro _ ⟨j,rfl⟩
  by_cases hj : j ≤ d
  · exact coeff_le (toFn (d+1) p) ⟨j,Nat.lt_succ_of_le hj⟩
  change |(p.coeff j : ℝ)| ≤ polynomialHeight d p
  rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt (lt_of_not_ge hj)), Int.cast_zero, abs_zero]
  exact (abs_nonneg _).trans_eq hi.symm

/-- All exponents strictly below the optimum work, even nonpositive ones. -/
theorem LimitEstimate.attainable_below (ht : LimitEstimate t r) (hd : 2 ≤ d)
    (hw : w < (d:ℝ)-1) : Attainable t r w := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨v,hv,hv'⟩ := exists_between (max_lt hw (by linarith : (0:ℝ) < d-1))
  obtain ⟨hwv,hv₀⟩ := max_lt_iff.mp hv
  intro H
  obtain ⟨x,hx,hx₀,hx'⟩ := ht.attainable hd hv₀ hv' (max H 1)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hx
  exact ⟨x,h₁,hx₀,hx'.trans_le (Real.rpow_le_rpow_of_exponent_le h₂ (by linarith))⟩

/-- The strict inequalities and the infinitude of *distinct polynomials* in Theorem 1.2. -/
def PolynomialAttainable (t : ℝ) (d : ℕ) (w : ℝ) : Prop :=
  {p : ℤ[X] | p.natDegree ≤ d ∧ 0 < |aeval t p| ∧
    |aeval t p| < polynomialHeight d p ^ (-w)}.Infinite

theorem polynomialAttainable_iff :
    PolynomialAttainable t d w ↔ Attainable t (consecutive (d+1)) w := by
  constructor
  · intro h H
    obtain ⟨p, ⟨hp, hp₀, hp₁⟩, hn⟩ :=
      h.exists_notMem_finite ((finite_height (h := d+1) H).image (ofFn (d+1)))
    have hp' : p.natDegree < d + 1 := Nat.lt_succ_of_le hp
    refine ⟨toFn (d+1) p, le_of_not_gt (fun hlt ↦
      hn ⟨_, hlt, ofFn_comp_toFn_eq_id_of_natDegree_lt hp'⟩), ?_⟩
    have hf : form (consecutive (d+1)) (toFn (d+1) p) t = aeval t p := form_coeff p hp' t
    rw [hf]
    exact ⟨hp₀, hp₁⟩
  · intro h hf
    obtain ⟨H, hH⟩ := (hf.image (polynomialHeight d)).bddAbove
    obtain ⟨x, hx, hx₀, hx₁⟩ := h (H+1)
    let p := ofFn (d+1) x
    have hp : p.natDegree < d+1 := ofFn_natDegree_lt (Nat.succ_pos _) _
    have he : toFn (d+1) p = x := toFn_comp_ofFn_eq_id _ _
    have hv : form (consecutive (d+1)) (toFn (d+1) p) t = aeval t p := form_coeff p hp t
    rw [he] at hv
    have hb : polynomialHeight d p = height x := congrArg height he
    have hm : polynomialHeight d p ≤ H := hH ⟨p, ⟨Nat.le_of_lt_succ hp,
      hv ▸ hx₀, by rw [hb, ← hv]; exact hx₁⟩, rfl⟩
    linarith

theorem LimitEstimate.polynomial_exponent (hd : 1 ≤ d)
    (h : LimitEstimate t (consecutive (d+1))) :
    IsLUB {w : ℝ | PolynomialAttainable t d w} (d : ℝ) := by
  simpa only [polynomialAttainable_iff, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    using h.optimal (by omega)

/-- The sharp exponent for the original polynomial convention, with arbitrary T. -/
theorem perturbation_exponent (hA : 1 < A) (hT : ∀ n, 0 < T n)
    (ht : SmallError A T) (hd : 1 ≤ d) (hf : FiniteEstimate T (consecutive (d+1)) 1) :
    IsLUB {w : ℝ | PolynomialAttainable (limit A T) d w} (d : ℝ) := by
  have hh : 2 ≤ d+1 := by omega
  exact LimitEstimate.polynomial_exponent hd
    (perturbation_transfer hA hT ht hh (consecutive_gap hh) hf)

theorem perturbation_transcendental (hA : 1 < A) (hT : ∀ n, 0 < T n)
    (ht : SmallError A T) (hf : ∀ h, 2 ≤ h → FiniteEstimate T (consecutive h) 1) :
    Transcendental ℤ (limit A T) :=
  transcendental_of_estimates fun h hh ↦
    perturbation_transfer hA hT ht hh (consecutive_gap hh) (hf h hh)

theorem SmallError.tendsto_atTop (ht : SmallError A T) (hA : 1 < A) :
    Tendsto (fun n ↦ (T n : ℝ)) atTop atTop := by
  have hr : 1 < (1+A)/2 := by linarith
  have hu : Tendsto (factor A T) atTop (𝓝 1) := by
    simpa using ((ht.decay hr (by linarith)).summable hr).tendsto_atTop_zero.add_const 1
  apply (hu.pos_mul_atTop zero_lt_one (target_top hA)).congr
  exact fun n ↦ div_mul_cancel₀ _ (zero_lt_one.trans_le (target_one hA n)).ne'

/-- Separation up to the finite-stage cutoff, also for non-floor sequences. -/
theorem perturbation_separation (hA : 1 < A) (hT : ∀ n, 0 < T n)
    (ht : SmallError A T) (hfin : FiniteEstimate T (withZero r) k)
    {σ γ : ℝ} (hs : 0 < σ) (hg : 0 < γ) :
    ∀ᶠ n in atTop, ∀ b : Fin d → ℤ, 1 ≤ height b →
      height b ≤ (T n : ℝ) ^ ((k:ℝ) - σ) →
      (T n : ℝ) ^ (-γ) ≤ box b * distance (form r b (stage T n)) := by
  have hr : 1 < (1+A)/2 := by linarith
  obtain ⟨hu, hu₀⟩ := (ht.decay hr (by linarith)).stage_limit hr hA hT
  have hv : Tendsto (fun n ↦ ∑ i, |stage T n ^ r i|) atTop
      (𝓝 (∑ i, |limit A T ^ r i|)) := by
    apply tendsto_finsetSum
    intro i _
    exact ((differentiableAt_zpow.mpr (Or.inl hu₀.ne' :
      limit A T ≠ 0 ∨ 0 ≤ r i)).continuousAt.tendsto.comp hu).abs
  have hs2 : 0 < σ/2 := by positivity
  obtain ⟨C, hC⟩ := hv.bddAbove_range
  filter_upwards [hfin (σ/2) γ hs2 hg, tendsto_atTop.1
    ((tendsto_rpow_atTop hs2).comp (ht.tendsto_atTop hA)) (1+C)] with n hn hp
  intro b hb hb'
  apply le_trans _ (augmented_weight hb _ _)
  obtain ⟨h1, h2⟩ := augmented_height hb r (stage T n)
  apply hn _ h1
  apply h2.trans
  have hp0 : 0 < (T n : ℝ) := Nat.cast_pos.mpr (hT n)
  rw [show (k:ℝ) - σ/2 = σ/2 + (k - σ : ℝ) by ring, Real.rpow_add hp0]
  exact mul_le_mul ((add_le_add_right (hC ⟨n, rfl⟩) 1).trans hp) hb'
    (zero_le_one.trans hb) (by positivity)

end FloorProduct
