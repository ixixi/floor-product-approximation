module

public import Monomials

/-! Archimedean size of the columns in Proposition 3.2. A fixed common
monomial can clear the Laurent ratios in the first row. It has rate zero
at infinity and is a unit at the expansion point. -/
@[expose] public section
noncomputable section
namespace FloorProduct
open Filter Finset Real Topology
open FloorRigidity FloorRigidity.Adelic

variable {A : Base} {F : Ultrafilter ℕ} {T : ℕ → ℕ} {h L : ℕ}

def rate (A : Base) := log ((A.a : ℝ) / A.b)

def RealRate (A : Base) (F : Ultrafilter ℕ) (x : ℕ → ℚ) (s : ℝ) :=
  SlopeBound F scale none x (s * rate A)

namespace RealRate
variable {x y : ℕ → ℚ} {s t : ℝ}

theorem mono (hx : RealRate A F x s) (h : s ≤ t) : RealRate A F x t := by
  intro δ hδ
  filter_upwards [hx δ hδ] with n hn
  intro hne
  exact (hn hne).trans (mul_le_mul_of_nonneg_right
    (add_le_add_left (mul_le_mul_of_nonneg_right h A.rate_pos.le) _) (Nat.cast_nonneg _))

theorem mul (hx : RealRate A F x s) (hy : RealRate A F y t) :
    RealRate A F (fun n ↦ x n * y n) (s + t) := by
  unfold RealRate at *
  rw [add_mul]
  exact hx.mul hy

theorem one : RealRate A F (fun _ ↦ 1) 0 := by
  intro δ hδ
  filter_upwards with n
  intro _
  simpa using mul_nonneg hδ.le (show 0 ≤ scale n from Nat.cast_nonneg _)

theorem pow (hx : RealRate A F x s) (d : ℕ) :
    RealRate A F (fun n ↦ x n ^ d) (d * s) := by
  induction d with
  | zero => simpa using (one (A := A) (F := F))
  | succ d ih =>
    simp only [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx

theorem prod {ι : Type} [Fintype ι] {u : ι → ℕ → ℚ} {w : ι → ℝ}
    (hu : ∀ i, RealRate A F (u i) (w i)) :
    RealRate A F (fun n ↦ ∏ i, u i n) (∑ i, w i) := by
  classical
  generalize (univ : Finset ι) = S
  induction S using Finset.induction_on with
  | empty => simpa using (one (A := A) (F := F))
  | @insert i S hi ih =>
    simp only [prod_insert hi, sum_insert hi]
    exact (hu i).mul ih

theorem of_bound (hb : ∀ᶠ n in F.toFilter,
    |(x n : ℝ)| ≤ target ((A.a : ℝ) / A.b) n ^ s) : RealRate A F x s := by
  have ha : (0 : ℝ) < A.a / (A.b : ℝ) :=
    div_pos (by exact_mod_cast A.b_pos.trans A.larger) (by exact_mod_cast A.b_pos)
  intro δ hδ
  filter_upwards [hb] with n hn
  intro hne
  rw [av_none]
  apply (log_le_log (abs_pos.mpr (by exact_mod_cast hne)) hn).trans
  rw [target, log_rpow (pow_pos ha _), log_pow, ← mul_assoc, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hδ.le) (Nat.cast_nonneg _)

end RealRate

private theorem point_cast (A : Base) (T : ℕ → ℕ) (j : Fin L) (n : ℕ) :
    (blockPoint A T L n j : ℝ) = factor ((A.a : ℝ) / A.b) T (n + j.val) := by
  simp [blockPoint, Base.X, factor, target]

variable (A) (hF : F.toFilter ≤ atTop) (ht : SmallError ((A.a : ℝ) / A.b) T)

include hF ht in
theorem real_point (j : Fin L) :
    RealRate A F (fun n ↦ blockPoint A T L n j) 0 := by
  have ha : 1 < (A.a : ℝ) / A.b :=
    (one_lt_div (by exact_mod_cast A.b_pos : (0 : ℝ) < A.b)).mpr (by exact_mod_cast A.larger)
  have hc := ((factor_tendsto ha ht).comp (tendsto_add_atTop_nat j.val)).mono_left hF
  intro δ hδ
  filter_upwards [hc.abs.eventually_lt_const (by norm_num : |(1 : ℝ)| < 2),
    (scale_grows.mono_left hF).eventually (eventually_ge_atTop (log 2 / δ))] with n hn he
  intro hne
  rw [av_none, point_cast, zero_mul, zero_add, mul_comm]
  apply (log_le_log (abs_pos.mpr ?_) hn.le).trans ((div_le_iff₀ hδ).mp he)
  rw [Function.comp_apply, ← point_cast A T j n]
  exact_mod_cast hne

include hF ht in
theorem real_centered (j : Fin L) :
    RealRate A F (fun n ↦ blockPoint A T L n j - 1) (-(3 : ℝ)^j.val) := by
  have ha : (0 : ℝ) < A.a / (A.b : ℝ) :=
    div_pos (by exact_mod_cast A.b_pos.trans A.larger) (by exact_mod_cast A.b_pos)
  intro δ hδ
  have hd : 0 < (3 : ℝ)^j.val := by positivity
  filter_upwards [((tendsto_add_atTop_nat j.val).eventually
    (ht _ (div_pos hδ hd))).filter_mono hF] with n hn
  intro hne
  let X := target ((A.a : ℝ) / A.b) (n + j.val)
  have hx : 0 < X := pow_pos ha _
  have he : av none (blockPoint A T L n j - 1) = |(T (n+j.val) : ℝ) - X| / X := by
    rw [av_none, Rat.cast_sub, Rat.cast_one, point_cast, factor]
    change |(T (n+j.val) : ℝ) / X - 1| = _
    rw [div_sub_one hx.ne',
      abs_div, abs_of_pos hx]
  have hp : 0 < |(T (n+j.val) : ℝ) - X| := by
    have h := (av none).pos hne
    rw [he] at h
    simpa using (lt_div_iff₀ hx).mp h
  rw [he, log_div hp.ne' hx.ne']
  have hu := (log_le_log hp (le_add_of_nonneg_left zero_le_one)).trans hn
  have he' : exponent (n+j.val) = 3^j.val * exponent n := by
    rw [exponent, exponent, show n+j.val+1 = j.val+(n+1) by omega, pow_add]
  unfold X at *
  rw [he', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    show (3 : ℝ)^j.val * exponent n * (δ / 3^j.val) = δ * exponent n by field_simp] at hu
  rw [target, log_pow, he', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  unfold rate scale
  rw [target, he'] at hu
  linarith only [hu]

def normalizedProduct (A : Base) (T : ℕ → ℕ) (L n : ℕ) : ℚ :=
  let u := fun j ↦ (T (n+j) : ℚ) / A.X (exponent (n+j))
  u L / (∏ j ∈ range L, u j) ^ 2

theorem normalizedProduct_cast (n : ℕ) :
    (normalizedProduct A T L n : ℝ) = block ((A.a : ℝ) / A.b) T L n := by
  simp [normalizedProduct, Base.X, factor, target, block]

def rationalMonomial (A : Base) (T : ℕ → ℕ) (L n : ℕ) (e : Profile h) (i : Fin h) :=
  ∏ j : Fin (L+1), blockPoint A T (L+1) n j ^ e L j.val i

def transformed (A : Base) (T : ℕ → ℕ) (L : ℕ)
    (z : ℕ → Fin h → ℤ) (e : Profile h) (i₀ : Fin h) (n : ℕ) : ℚ :=
  (∑ i, (z n i : ℚ) * rationalMonomial A T L n e i) / rationalMonomial A T L n e i₀

theorem transformed_cast (z : ℕ → Fin h → ℤ) (e : Profile h) (i₀ : Fin h) (n : ℕ) :
    (transformed A T L z e i₀ n : ℝ) =
      let u := realValue ((A.a : ℝ) / A.b) T L n e
      Varying.linear (z n) u / u i₀ := by
  simp [transformed, Varying.linear, rationalMonomial, realValue, blockPoint, Base.X, factor, target]

def realMonomial (A : Base) (T : ℕ → ℕ) (u : ℕ → ℚ) (γ β : Fin L → ℕ) (n : ℕ) :=
  u n * (∏ j, blockPoint A T L n j ^ β j) *
    ∏ j, (blockPoint A T L n j - 1) ^ γ j

include hF ht in
theorem real_monomial {x : ℕ → ℚ} {s : ℝ} (hx : RealRate A F x s) (γ β : Fin L → ℕ) :
    RealRate A F (realMonomial A T x γ β) (s - monomialDegree γ) := by
  have hy := RealRate.prod
    (u := fun j n ↦ (blockPoint A T L n j) ^ β j)
    (w := fun j ↦ (β j : ℝ) * 0)
    (fun j ↦ (real_point A hF ht j).pow (β j))
  have hw := RealRate.prod
    (u := fun j n ↦ (blockPoint A T L n j - 1) ^ γ j)
    (w := fun j ↦ (γ j : ℝ) * -(3 : ℝ)^j.val)
    (fun j ↦ (real_centered A hF ht j).pow (γ j))
  unfold realMonomial
  simpa [monomialDegree, sub_eq_add_neg, Finset.sum_neg_distrib] using (hx.mul hy).mul hw

variable {z : ℕ → Fin h → ℤ} {e : Profile h} {c : Fin h → ℤ} {i₀ : Fin h} {B : ℝ}

/-- Type of the unweighted row used at infinity. The untouched top
part of the distinguished column uses the global height bound. -/
inductive Row (h : ℕ)
  | first
  | coordinate (i : Fin h)

def Row.value (r : Row h) (A : Base) (T : ℕ → ℕ) (L : ℕ)
    (z : ℕ → Fin h → ℤ) (e : Profile h) (i₀ : Fin h) : ℕ → ℚ :=
  match r with
  | first => transformed A T L z e i₀
  | coordinate i => fun n ↦ (z n i : ℚ)

def Row.cost (r : Row h) (c : Fin h → ℤ) (i₀ : Fin h) (B : ℝ) : ℝ :=
  match r with
  | first => (c i₀ : ℝ)
  | coordinate i => if i = i₀ then B else c i

theorem Row.bound (r : Row h)
    (hz : ∀ᶠ n in F.toFilter, integerBounds A T L e i₀ c B n (z n)) :
    RealRate A F (r.value A T L z e i₀) (r.cost c i₀ B) := by
  refine RealRate.of_bound ?_
  filter_upwards [hz] with n hn
  cases r with
  | first =>
    rw [value, transformed_cast, cost, Real.rpow_intCast]
    exact hn.2.2.1
  | coordinate i =>
    rw [value, cost, Rat.cast_intCast]
    by_cases hi : i = i₀
    · rw [ite_eq_left hi]
      exact hn.2.1 i
    · rw [ite_eq_right hi, Real.rpow_intCast]
      exact hn.2.2.2 i hi

/-- Acceptable shape and weight of a real column. The extra monomial
can be chosen separately for each row. At the top of the cutoff, one
can leave the original distinguished coordinate in place. -/
def RealColumn (A : Base) (T : ℕ → ℕ) (L : ℕ) (z : ℕ → Fin h → ℤ)
    (e : Profile h) (i₀ : Fin h) (c : Fin h → ℤ) (B N₀ : ℝ) (y : ℕ → ℚ) (w : ℕ) :=
  ∃ (r : Row h) (γ β : Fin (L+1) → ℕ),
    y = realMonomial A T (r.value A T L z e i₀) γ β ∧
    r.cost c i₀ B - monomialDegree γ ≤ N₀ - w

include hF ht in
theorem real_column_bound {N₀ : ℝ} {y : ℕ → ℚ} {w : ℕ}
    (hz : ∀ᶠ n in F.toFilter, integerBounds A T L e i₀ c B n (z n))
    (hy : RealColumn A T L z e i₀ c B N₀ y w) :
    SlopeBound F scale none y ((N₀ - w) * rate A) := by
  obtain ⟨r, γ, β, rfl, h⟩ := hy
  exact (real_monomial A hF ht (r.bound A hz) γ β).mono h

end FloorProduct
