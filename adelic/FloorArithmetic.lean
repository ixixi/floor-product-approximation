module

public import FloorProduct.ProductLimit
public import FloorRigidity.GeneralBox
public import FloorRigidity.LocalSize

/-! Fixed-block arithmetic for integer perturbations. The coefficient test
uses germs along each ultrafilter at infinity and the proved rational
Subspace Theorem via FloorRigidity. -/
@[expose] public section
noncomputable section
namespace FloorProduct

open Filter Topology Height Real Finset FloorRigidity FloorRigidity.Adelic
open scoped Classical
attribute [local instance] Base.germAlgebra

variable (A : Base)

/-- Finite places with one common choice of retained weights. -/
theorem finite_weight_sum {ι : Type} (B : Finset ι) (d : ι → ℝ) :
    (∑ p ∈ A.primes, ∑ i ∈ B, d i * A.slope (some p)) =
      (∑ i ∈ B, d i) * log ((A.a : ℝ) / A.b) := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, Base.primes, sum_union A.disjoint_primes,
    A.slope_left, A.slope_right, add_neg_cancel_right, sum_mul]

variable {F : Ultrafilter ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
  {n : σ → ℕ → ℕ} {r : σ → ℝ} {T : σ → ℕ → ℕ}

/-- Independence of a whole box of monomials in normalized integers.
The numerators may vary with the coordinate and the stage. -/
theorem perturbed_box (hF : F.toFilter ≤ atTop)
    (hn : ∀ j, Tendsto (fun m ↦ (n j m : ℝ) / m) F.toFilter (𝓝 (r j)))
    (hi : Function.Injective r) (hr : ∀ j, 0 < r j)
    (hc : ∀ j, Controlled F A.primes (fun m ↦ (T j m : ℚ)))
    (he : ∀ j, SlopeBound F (fun m ↦ m) none
      (fun m ↦ (T j m : ℚ) - A.X (n j m)) 0) (D : ℕ) :
    LinearIndependent ℚ (columns F (fun α : Filtration.Box σ D ↦ fun m ↦
      ∏ j, ((T j m : ℚ) / A.X (n j m)) ^ (α j : ℕ))) := by
  let G : Unit → ℕ → ℚ := fun _ _ ↦ 1
  let V := fun j m ↦ (T j m : ℚ) / A.X (n j m)
  let W := fun j m ↦ V j m - 1
  let d : Unit → ℝ := fun _ ↦ 0
  let w := Filtration.weight D d r
  have hctrl (i : Unit × Filtration.Box σ D) :
      Controlled F A.primes (Base.box D G V i) := by
    have h (j : σ) : Controlled F A.primes (V j) := by
      simp only [V, div_eq_mul_inv]
      exact (hc j).mul (Controlled.invX A hF (hn j))
    exact Controlled.one.mul (Controlled.prod fun j ↦ (h j).pow (i.2 j : ℕ))
  have hf (t : ℝ) : Filtration.lowerSpan (columns F (Base.box D G V)) w t =
      Filtration.lowerSpan (columns F (Base.box D G W)) w t := by
    rw [Base.box_columns, Base.box_columns]
    exact Filtration.lowerSpan_shift hr (columns F G) (columns F V) d D t
  have hu (v : Option Nat.Primes) (i : Unit) :
      SlopeBound F (fun m ↦ m) v (G i) (d i * A.slope v) := by
    rw [show d i = 0 by rfl, zero_mul]
    exact SlopeBound.zero hF (fun _ ↦ by simp [G])
  have hv (p : Nat.Primes) (j : σ) :
      SlopeBound F (fun m ↦ m) (some p) (V j) (r j * A.slope (some p)) := by
    have ht := SlopeBound.zero (x := fun m ↦ (T j m : ℚ)) (v := some p) hF
      (fun m ↦ SIntegral.nat ∅ _ p (by simp))
    simpa only [V, zero_add, div_eq_mul_inv] using ht.mul (A.invX_bound (some p) hF (hn j))
  have hw (j : σ) : SlopeBound F (fun m ↦ m) none (W j) (r j * A.slope none) := by
    have h := (he j).mul (A.invX_bound none hF (hn j))
    simpa only [W, V, zero_add, sub_mul, mul_inv_cancel₀ (A.X_pos _).ne', div_eq_mul_inv]
      using h
  have hs := A.split_columns (d := w) hF hctrl
    (fun p ↦ A.box_bound (V := V) D hF (hu (some p)) (hv p))
    (A.box_bound (V := W) D hF (hu none) hw) hf
  rw [Base.box_columns, Base.box_columns] at hs
  have hg : LinearIndependent ℚ (columns F G) := by
    rw [linearIndependent_unique_iff]
    exact one_ne_zero
  have hl := Filtration.linearIndependent_of_splits (V := columns F V) (d := d)
    hg hr hi hs.1 hs.2
  rw [← Base.box_columns] at hl
  have hh := hl.comp (fun α : Filtration.Box σ D ↦ ((), α)) (fun _ _ h ↦ (Prod.mk.inj h).2)
  have heq : (columns F (Base.box D G V) ∘ (fun α : Filtration.Box σ D ↦ ((), α))) =
      columns F (fun α : Filtration.Box σ D ↦ fun m ↦
        ∏ j, ((T j m : ℚ) / A.X (n j m)) ^ (α j : ℕ)) := by
    funext α
    change ((Base.box D G V ((), α) : ℕ → ℚ) : Germ F.toFilter ℚ) =
      ((fun m ↦ ∏ j, ((T j m : ℚ) / A.X (n j m)) ^ (α j : ℕ) : ℕ → ℚ) : Germ F.toFilter ℚ)
    exact Germ.coe_eq.mpr (Eventually.of_forall fun m ↦ by simp [Base.box, G, V])
  rw [heq] at hh
  exact hh

omit [DecidableEq σ] in
private theorem eval_ne_zero {V : σ → ℕ → ℚ} {P : MvPolynomial σ ℚ} (hp : P ≠ 0)
    (hl : LinearIndependent ℚ (columns F (fun α : Filtration.Box σ P.totalDegree ↦
      fun m ↦ ∏ j, V j m ^ (α j : ℕ)))) :
    ∀ᶠ m in F.toFilter, MvPolynomial.eval (fun j ↦ V j m) P ≠ 0 := by
  let c : Filtration.Box σ P.totalDegree → ℚ := fun α ↦ P.coeff (General.exponent α)
  apply Ultrafilter.frequently_iff_eventually.mp
  intro h
  have he : ((fun m ↦ ∑ α, c α * ∏ j, V j m ^ (α j : ℕ) : ℕ → ℚ) :
      Germ F.toFilter ℚ) = 0 := by
    apply Germ.coe_eq.mpr
    filter_upwards [h] with m hm
    change (∑ α : Filtration.Box σ P.totalDegree, P.coeff (General.exponent α) *
      ∏ j, V j m ^ (α j : ℕ)) = (0 : ℚ)
    rw [← General.eval_in_box _ (le_refl P.totalDegree)]
    exact not_not.mp hm
  rw [combination_germ] at he
  obtain ⟨ν, hν⟩ := MvPolynomial.support_nonempty.mpr hp
  obtain ⟨α, _, rfl⟩ := mem_image.mp (General.support_in_box (le_refl P.totalDegree) hν)
  exact (MvPolynomial.mem_support_iff.mp hν) (Fintype.linearIndependent_iff.mp hl c he α)

private theorem exponent_mul (i j : ℕ) : exponent (i + j) = 3 ^ j * exponent i := by
  rw [exponent, exponent, ← pow_add, show i + j + 1 = j + (i + 1) by omega]

/-- Lemma 3.1 for every fixed length, with the same SmallError hypothesis
as in the analytic argument. The index zero again denotes the first stage. -/
theorem block_nonvanishing {L : ℕ} {t : ℕ → ℕ} (ht : ∀ i, 0 < t i)
    (herr : SmallError ((A.a : ℝ) / A.b) t) {P : MvPolynomial (Fin L) ℚ} (hp : P ≠ 0) :
    ∀ᶠ i in atTop, MvPolynomial.eval
      (fun j : Fin L ↦ (t (i + j.val) : ℚ) / A.X (exponent (i + j.val))) P ≠ 0 := by
  apply Filter.mem_iff_ultrafilter.mpr
  intro U hU
  let F := U.map exponent
  have hF : F.toFilter ≤ atTop := by
    have htop : Tendsto exponent atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (3 : ℕ) by decide)).comp
        (tendsto_add_atTop_nat 1)
    exact htop.mono_left hU
  let n := fun (j : Fin L) (m : ℕ) ↦ 3 ^ j.val * m
  let r := fun j : Fin L ↦ (3 : ℝ) ^ j.val
  let T := fun j : Fin L ↦ Function.extend exponent (fun i ↦ t (i + j.val)) (fun _ ↦ 1)
  have he : Function.Injective exponent := fun _ _ h ↦ Nat.succ.inj
    ((pow_right_strictMono₀ (by decide : 1 < (3 : ℕ))).injective h)
  have hT (j : Fin L) (i : ℕ) : T j (exponent i) = t (i + j.val) :=
    he.extend_apply _ _ _
  have hn (j : Fin L) : Tendsto (fun m ↦ (n j m : ℝ) / m) F.toFilter (𝓝 (r j)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hF (eventually_gt_atTop 0)] with m hm
    simp [r, n, mul_div_cancel_right₀, hm.ne']
  have hi : Function.Injective r := fun _ _ h ↦ Fin.ext
    ((pow_right_strictMono₀ (by norm_num : 1 < (3 : ℝ))).injective h)
  have hr (j : Fin L) : 0 < r j := by unfold r; positivity
  let a := (A.a : ℝ) / A.b
  have ha : 1 < a := (one_lt_div (by exact_mod_cast A.b_pos : (0 : ℝ) < A.b)).mpr
    (by exact_mod_cast A.larger)
  have htarget (j : Fin L) (i : ℕ) :
      (A.X (n j (exponent i)) : ℝ) = target a (i + j.val) := by
    simp [Base.X, n, target, a, exponent_mul]
  have hc (j : Fin L) : Controlled F A.primes (fun m ↦ (T j m : ℚ)) := by
    refine Controlled.of_integral (H := r j * (log a + log 2))
      (mul_pos (hr j) (add_pos (log_pos ha) (log_pos (by norm_num)))) ?_
      (Eventually.of_forall fun _ ↦ SIntegral.nat _ _)
    obtain ⟨R, hR, hRa⟩ := exists_between ha
    change ∀ᶠ i in U.toFilter, logHeight₁ (T j (exponent i) : ℚ) ≤
      r j * (log a + log 2) * exponent i
    filter_upwards [((tendsto_add_atTop_nat j.val).eventually
      (herr.decay hR hRa)).filter_mono hU] with i h
    rw [hT, Rat.logHeight₁_eq_log_max]
    have ht' := ht (i + j.val)
    simp only [Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast, max_eq_left (show 1 ≤ t (i + j.val) from ht')]
    have hx := zero_lt_one.trans_le (target_one ha (i + j.val))
    change |factor a t (i + j.val) - 1| ≤ (target R (i + j.val))⁻¹ at h
    have hu := (le_abs_self _).trans (h.trans (inv_le_one_of_one_le₀ (target_one hR _)))
    have hb : (t (i + j.val) : ℝ) ≤ 2 * target a (i + j.val) :=
      (div_le_iff₀ hx).mp (by unfold factor at hu; linarith)
    apply (log_le_log (Nat.cast_pos.mpr ht') hb).trans
    rw [log_mul (by norm_num) hx.ne', target, log_pow, exponent_mul, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ j.val * (exponent i : ℝ) := by
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (by exact_mod_cast (show 1 ≤ exponent i by unfold exponent; exact one_le_pow₀ (by decide)))
    unfold r
    linarith only [mul_le_mul_of_nonneg_right h1 (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
  have hs (j : Fin L) : SlopeBound F (fun m ↦ m) none
      (fun m ↦ (T j m : ℚ) - A.X (n j m)) 0 := by
    intro δ hδ
    change ∀ᶠ i in U.toFilter, (T j (exponent i) : ℚ) - A.X (n j (exponent i)) ≠ 0 →
      log (av none ((T j (exponent i) : ℚ) - A.X (n j (exponent i)))) ≤ (0 + δ) * exponent i
    filter_upwards [((tendsto_add_atTop_nat j.val).eventually
      (herr _ (div_pos hδ (hr j)))).filter_mono hU] with i h
    intro hne
    rw [hT] at hne ⊢
    rw [av_none, Rat.cast_sub, Rat.cast_natCast, htarget, zero_add]
    have hpos : 0 < |(t (i + j.val) : ℝ) - target a (i + j.val)| := by
      rw [← htarget]
      exact abs_pos.mpr (by exact_mod_cast hne)
    apply (log_le_log hpos (le_add_of_nonneg_left zero_le_one)).trans
    apply h.trans
    rw [exponent_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    unfold r
    exact le_of_eq (by field_simp)
  have ht' := eval_ne_zero (V := fun j m ↦ (T j m : ℚ) / A.X (n j m)) hp
    (perturbed_box A hF hn hi hr hc hs _)
  change ∀ᶠ i in U.toFilter, MvPolynomial.eval
    (fun j ↦ (T j (exponent i) : ℚ) / A.X (n j (exponent i))) P ≠ 0 at ht'
  change ∀ᶠ i in U.toFilter, MvPolynomial.eval
    (fun j : Fin L ↦ (t (i + j.val) : ℚ) / A.X (exponent (i + j.val))) P ≠ 0
  simpa only [hT, n, exponent_mul] using ht'

end FloorProduct
