module

public import RankReal
import all Filtrations

/-! Proposition 3.2 with asymptotic inequalities. The logarithmic
height is O(M), where M = scale n * rate A. The local error in each
row may be o(M) and need not have a common sign. -/
@[expose] public noncomputable section
namespace FloorProduct
open Filter Finset Module Submodule Real Topology Asymptotics
open FloorRigidity FloorRigidity.Adelic

variable {L h : ℕ} {A : Base} {F : Ultrafilter ℕ} {T : ℕ → ℕ} {z : ℕ → Fin h → ℤ}
  {e : Profile h} {c : Fin h → ℤ} {i₀ : Fin h} {B : ℝ}

/-- A global logarithmic height bound controls the untransformed rows. -/
theorem rates_of_height
    (hh : (fun n ↦ log (height (z n))) =O[F.toFilter] (fun n ↦ scale n * rate A)) :
    ∃ B : ℝ, ∀ i, RealRate A F (fun n ↦ (z n i : ℚ)) B := by
  obtain ⟨B,hB⟩ := hh.bound
  refine ⟨B,fun i δ hδ ↦ ?_⟩
  filter_upwards [hB] with n hn
  intro hne
  have hp : 0 < |(z n i : ℝ)| := abs_pos.mpr (by exact_mod_cast hne)
  have hm : 0 ≤ scale n := Nat.cast_nonneg _
  have hr : 0 < rate A := A.rate_pos
  simp only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hm hr.le)] at hn
  rw [av_none,Rat.cast_intCast]
  refine (Real.log_le_log hp (coeff_le (z n) i)).trans
    ((le_abs_self _).trans (hn.trans ?_))
  rw [mul_comm (scale n),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hδ.le) hm

/-- Only the untransformed coordinate rates enter the finite columns. -/
theorem finite_of_rates (hF : F.toFilter ≤ atTop) (ht : SmallError ((A.a : ℝ) / A.b) T)
    (hz : ∀ i, RealRate A F (fun n ↦ (z n i : ℚ)) B) (i : Fin h) (γ : Fin L → ℕ) :
    FiniteColumn A F (monomialColumn A T z i γ) (monomialDegree γ) := by
  let s := B * rate A
  have hu : ∀ᶠ n in F.toFilter, |(z n i : ℝ)| ≤ exp ((|s|+1) * scale n) := by
    filter_upwards [hz i 1 zero_lt_one] with n hn
    by_cases he : z n i = 0
    · rw [he,Int.cast_zero,abs_zero]
      exact (exp_pos _).le
    have hx := hn (by exact_mod_cast he)
    rw [av_none,Rat.cast_intCast] at hx
    rw [← log_le_iff_le_exp (abs_pos.mpr (by exact_mod_cast he))]
    exact hx.trans (mul_le_mul_of_nonneg_right
      (add_le_add_left (le_abs_self s) _) (Nat.cast_nonneg _))
  have hm := FiniteColumn.prod
    (u := fun j n ↦ (blockPoint A T L n j)^γ j)
    (w := fun j ↦ γ j * 3^j.val) (fun j ↦ (finite_point A hF ht j).pow (γ j))
  unfold monomialColumn
  simpa [monomialDegree] using
    (FiniteColumn.integer (A := A) (z := fun n ↦ z n i) (by positivity) hu).mul hm

theorem Row.bound_of_rates (r : Row h)
    (hz : ∀ i, RealRate A F (fun n ↦ (z n i : ℚ)) B)
    (hf : RealRate A F (transformed A T L z e i₀) (c i₀))
    (ho : ∀ i, i ≠ i₀ → RealRate A F (fun n ↦ (z n i : ℚ)) (c i)) :
    RealRate A F (r.value A T L z e i₀) (r.cost c i₀ B) := by
  cases r with
  | first => exact hf
  | coordinate i =>
    rw [value,cost]
    split
    · exact hz i
    next h => exact ho i h

theorem PolynomialTest.comparison_of_rates {N₀ : ℝ} (P : PolynomialTest A F T z L e i₀ c B N₀)
    (hF : F.toFilter ≤ atTop) (ht : SmallError ((A.a : ℝ) / A.b) T)
    (hz : ∀ i, RealRate A F (fun n ↦ (z n i : ℚ)) B)
    (hf : RealRate A F (transformed A T L z e i₀) (c i₀))
    (ho : ∀ i, i ≠ i₀ → RealRate A F (fun n ↦ (z n i : ℚ)) (c i)) :
    P.excess ≤ P.dim * N₀ := by
  let := P.finite
  have hx (j) : FiniteColumn A F (P.x j) (monomialDegree (P.γ j)) :=
    finite_of_rates hF ht hz _ _
  obtain ⟨H,hp,hh⟩ := height_bound hx
  have hb (j) : RealRate A F (P.y j) (N₀ - P.w j) := by
    obtain ⟨r,γ,β,hy,hw⟩ := P.shape j
    rw [hy]
    exact (real_monomial A hF ht (r.bound_of_rates hz hf ho) γ β).mono hw
  let Q : QuotientTest A F N₀ :=
    { ι := P.ι
      x := P.x
      y := P.y
      d := fun j ↦ monomialDegree (P.γ j)
      w := P.w
      k := P.k
      hd := P.hd
      hw := P.hw
      scale := scale
      grows := scale_grows.mono_left hF
      same := P.same
      H := H
      pos := hp
      height := hh
      integral := Eventually.of_forall fun n j ↦ (hx j).2.1 n
      finiteBound := fun p _ j ↦ (hx j).2.2 p
      realBound := hb }
  exact Q.comparison

theorem RankEstimates.nonneg_of_rates (hF : F.toFilter ≤ atTop)
    (ht : SmallError ((A.a : ℝ) / A.b) T)
    (hz : ∀ i, RealRate A F (fun n ↦ (z n i : ℚ)) B)
    (hf : RealRate A F (transformed A T L z e i₀) (c i₀))
    (ho : ∀ i, i ≠ i₀ → RealRate A F (fun n ↦ (z n i : ℚ)) (c i))
    {r : ℕ} {gap : ℝ} (hr : RankEstimates A F T z L e i₀ c B r gap) : 0 ≤ gap := by
  obtain ⟨N₀,P,b,hb,hd,he⟩ := hr
  by_contra! hneg
  have hne := he (-gap / 2) (by linarith)
  have hh := (hd.mul_const N₀).eventually_lt_const
    (show (r : ℝ) * N₀ < r * N₀ - gap - -gap / 2 by linarith)
  obtain ⟨n,hn,hl,hu⟩ := (hb.and (hne.and hh)).exists
  have hc := div_le_div_of_nonneg_right ((P n).comparison_of_rates hF ht hz hf ho) hn.le
  rw [mul_div_right_comm] at hc
  exact hu.not_ge (hl.trans hc)

/-- The orthogonal space of the selected block has positive rank and
nonnegative gap, allowing an o(M) error in each of the real rows. -/
theorem Rank.asymptotic_block_bound (hL : 1 ≤ L) (hF : F.toFilter ≤ atTop)
    (hT : ∀ n, 0 < T n) (ht : SmallError ((A.a : ℝ)/A.b) T)
    (hne : ∀ᶠ n in F.toFilter, z n ≠ 0)
    (hh : (fun n ↦ log (height (z n))) =O[F.toFilter] (fun n ↦ scale n * rate A))
    (hf : RealRate A F (transformed A T L z e i₀) (c i₀))
    (ho : ∀ i, i ≠ i₀ → RealRate A F (fun n ↦ (z n i : ℚ)) (c i)) :
    let V := orthogonalSpace A hF hT ht z (L+1)
    1 ≤ finrank (Functions (L+1)) V ∧
      0 ≤ (Geometry.system e L i₀).gap (fun i ↦ (c i : ℝ)) V := by
  obtain ⟨B,hz⟩ := rates_of_height hh
  exact ⟨Submodule.one_le_finrank_iff.mpr (orthogonalSpace_nonzero A hF hT ht z _ hne),
    RankEstimates.nonneg_of_rates hF ht hz hf ho (Rank.estimates hL hF hT ht)⟩

end FloorProduct
