module

public import RealColumns
public import FloorProduct.Exterior

/-! Reduction of the arithmetic input in the finite-stage theorem to
rank estimates on filtered spaces of evaluated columns. -/
@[expose] public section
noncomputable section
namespace FloorProduct
open Filter Finset Module Submodule Real Height Topology
open FloorRigidity FloorRigidity.Adelic MinorSystem

variable {L h : ℕ} {A : Base} {F : Ultrafilter ℕ} {T : ℕ → ℕ} {z : ℕ → Fin h → ℤ}
  {e : Profile h} {c : Fin h → ℤ} {i₀ : Fin h} {B : ℝ}

private theorem height_bound {ι : Type} [Fintype ι] {x : ι → ℕ → ℚ} {d : ι → ℕ}
    (hx : ∀ i, FiniteColumn A F (x i) (d i)) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ n in F.toFilter, ∀ i, logHeight₁ (x i n) ≤ H * scale n := by
  choose H hH hi using fun i ↦ (hx i).1
  have hs : 0 ≤ ∑ i, H i := sum_nonneg fun i _ ↦ (hH i).le
  refine ⟨(∑ i, H i) + 1, by positivity, eventually_all.mpr fun i ↦ ?_⟩
  filter_upwards [hi i] with n hn
  exact hn.trans (mul_le_mul_of_nonneg_right
    ((single_le_sum (f := H) (fun j _ ↦ (hH j).le) (mem_univ i)).trans
      (le_add_of_nonneg_right zero_le_one)) (Nat.cast_nonneg _))

/-- One cutoff of the polynomial module. The finite columns are specified
by their exponent vectors and the original coordinates of the linear form.
At infinity the basis change must preserve the span and the weights
must satisfy the prescribed numerical bounds. No basis of the quotient needs to be supplied. -/
structure PolynomialTest (A : Base) (F : Ultrafilter ℕ) (T : ℕ → ℕ)
    (z : ℕ → Fin h → ℤ) (L : ℕ) (e : Profile h) (i₀ : Fin h) (c : Fin h → ℤ)
    (B N₀ : ℝ) where
  ι : Type
  [finite : Fintype ι]
  i : ι → Fin h
  γ : ι → Fin (L+1) → ℕ
  y : ι → ℕ → ℚ
  w : ι → ℕ
  k : ℕ
  hd : ∀ j, monomialDegree (γ j) ≤ k
  hw : ∀ j, w j ≤ k
  same : span ℚ (Set.range (columns F y)) = span ℚ (Set.range
    (columns F (fun j ↦ monomialColumn A T z (i j) (γ j))))
  shape : ∀ j, RealColumn A T L z e i₀ c B N₀ (y j) (w j)

namespace PolynomialTest

variable {N₀ : ℝ} (P : PolynomialTest A F T z L e i₀ c B N₀)

def x (j : P.ι) := monomialColumn A T z (P.i j) (P.γ j)

def dim := finrank ℚ (span ℚ (Set.range (columns F P.x)))

def low (t : ℕ) :=
  finrank ℚ (span ℚ (columns F P.x '' {j | monomialDegree (P.γ j) ≤ t}))

def high (t : ℕ) :=
  finrank ℚ (span ℚ (columns F P.y '' {j | t < P.w j}))

def excess := ∑ t ∈ range P.k, ((P.high t : ℝ) + P.low t - P.dim)

theorem comparison (hF : F.toFilter ≤ atTop) (ht : SmallError ((A.a : ℝ) / A.b) T)
    (hz : ∀ᶠ n in F.toFilter, integerBounds A T L e i₀ c B n (z n)) :
    P.excess ≤ P.dim * N₀ := by
  let := P.finite
  have hx (j) : FiniteColumn A F (P.x j) (monomialDegree (P.γ j)) :=
    finite_monomial A hF ht hz _ _
  obtain ⟨H, hp, hh⟩ := height_bound hx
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
      realBound := fun j ↦ real_column_bound A hF ht hz (P.shape j) }
  exact Q.comparison

end PolynomialTest

/-- The two remaining estimates on filtered ranks in Proposition 3.2.
The normalizing sequence b is the dimension of the ambient scalar
polynomials at the cutoff. Only the lower estimate on the sum is needed. -/
def RankEstimates (A : Base) (F : Ultrafilter ℕ) (T : ℕ → ℕ) (z : ℕ → Fin h → ℤ)
    (L : ℕ) (e : Profile h) (i₀ : Fin h) (c : Fin h → ℤ) (B : ℝ) (r : ℕ) (gap : ℝ) : Prop :=
  ∃ (N₀ : ℝ) (P : ℕ → PolynomialTest A F T z L e i₀ c B N₀) (b : ℕ → ℝ),
    (∀ᶠ n in atTop, 0 < b n) ∧
    Tendsto (fun n ↦ ((P n).dim : ℝ) / b n) atTop (𝓝 (r : ℝ)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, r * N₀ - gap - ε ≤ (P n).excess / b n

theorem RankEstimates.nonneg (hF : F.toFilter ≤ atTop)
    (ht : SmallError ((A.a : ℝ) / A.b) T)
    (hz : ∀ᶠ n in F.toFilter, integerBounds A T L e i₀ c B n (z n))
    {r : ℕ} {gap : ℝ} (hr : RankEstimates A F T z L e i₀ c B r gap) : 0 ≤ gap := by
  obtain ⟨N₀, P, b, hb, hd, he⟩ := hr
  by_contra! hneg
  have hne := he (-gap / 2) (by linarith)
  have hh := (hd.mul_const N₀).eventually_lt_const
    (show (r : ℝ) * N₀ < r * N₀ - gap - -gap / 2 by linarith)
  obtain ⟨n, hn, hl, hu⟩ := (hb.and (hne.and hh)).exists
  have hc := div_le_div_of_nonneg_right ((P n).comparison hF ht hz) hn.le
  rw [mul_div_right_comm] at hc
  exact hu.not_ge (hl.trans hc)

/-- The analytical, arithmetic and differential reductions composed.
In the arithmetic input only the filtered-rank calculations and the
construction of the real columns remain. -/
theorem finite_of_filtrations {e : Fin h → ℤ} (A : Base) (hT : ∀ n, 0 < T n)
    (ht : SmallError ((A.a : ℝ) / A.b) T) {k : ℕ}
    (hh : 2 ≤ h) (hk : MinGap e k)
    (M : ∀ L, Fin h → MinorSystem (Functions (L+1)) h)
    (D : ∀ L, Fin (L+1) → Connection (Functions (L+1)) (Fin h → Functions (L+1)))
    (hrank : ∀ L ≥ 1, ∀ i₀ c (U : Ultrafilter ℕ) (hu : U.toFilter ≤ atTop)
      (B : ℝ) (w : ℕ → Fin h → ℤ),
      (∀ᶠ n in U.toFilter, integerBounds A T L (regular e) i₀ c B n (w n)) →
      let V := orthogonalSpace A hu hT ht w (L+1)
      RankEstimates A U T w L (regular e) i₀ c B (finrank (Functions (L+1)) V)
        ((M L i₀).gap (fun i ↦ (c i : ℝ)) V))
    (hinv : ∀ L ≥ 1, ∀ i₀ V, (∀ j, Stable (D L j) V) →
      (M L i₀).ConstantData e i₀ ((3 : ℝ)^L) V)
    (hdiff : ∀ L ≥ 1, ∀ i₀ c V j, ¬ Stable (D L j) V → (∀ l < j, Stable (D L l) V) →
      (M L i₀).ExteriorData c V (D L j) j.val) :
    BoxEstimate T e ∧ FiniteEstimate T e k :=
  finite_of_comparison A hT ht hh hk M D (fun L hL i₀ c U hu B w hw ↦
    RankEstimates.nonneg hu ht hw (hrank L hL i₀ c U hu B w hw))
    (fun L hL i₀ V hv ↦ (M L i₀).invariant_of_constant (by positivity) (hinv L hL i₀ V hv))
    (fun L hL i₀ c V j hn hp ↦
      (M L i₀).differential_of_exterior (hdiff L hL i₀ c V j hn hp))

end FloorProduct
