module

public import FloorArithmetic
public import FloorProduct.Comparison
public import FloorProduct.Varying
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Evaluation in an ultrafilter and the saturated space of polynomial
relations in Proposition 3.2. -/
@[expose] public section
noncomputable section
namespace FloorProduct
open Filter Finset Module
open scoped nonZeroDivisors

abbrev Polys (L : ℕ) := MvPolynomial (Fin L) ℚ
abbrev Functions (L : ℕ) := FractionRing (Polys L)

variable {L h : ℕ} (A : FloorRigidity.Base) {T : ℕ → ℕ}
  {F : Ultrafilter ℕ} (hF : F.toFilter ≤ atTop)
  (hT : ∀ n, 0 < T n) (ht : SmallError ((A.a : ℝ) / A.b) T)

def blockPoint (A : FloorRigidity.Base) (T : ℕ → ℕ) (L n : ℕ) (j : Fin L) :=
  (T (n + j.val) : ℚ) / A.X (exponent (n + j.val))

def evaluate (A : FloorRigidity.Base) (T : ℕ → ℕ) (L : ℕ) (F : Ultrafilter ℕ) :
    Polys L →+* Germ F.toFilter ℚ :=
  (Germ.coeRingHom F.toFilter).comp (RingHom.pi fun n ↦ MvPolynomial.eval (blockPoint A T L n))

include hF hT ht in
theorem evaluate_injective (L : ℕ) : Function.Injective (evaluate A T L F) := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro g hg
  by_contra hne
  have hz : ∀ᶠ n in F.toFilter, MvPolynomial.eval (blockPoint A T L n) g = 0 :=
    Germ.coe_eq.mp hg
  obtain ⟨n, hn, hne'⟩ := (hz.and ((block_nonvanishing A hT ht hne).filter_mono hF)).exists
  exact hne' hn

/-- Every rational function embeds because a nonzero polynomial evaluates
to a nonzero germ, even after passing to the selected ultrafilter. -/
def rationalEval (L : ℕ) : Functions L →+* Germ F.toFilter ℚ :=
  IsFractionRing.lift (evaluate_injective A hF hT ht L)

variable (z : ℕ → Fin h → ℤ)

/-- The kernel of the pairing with the integer sequence. -/
def relations (L : ℕ) : Submodule (Functions L) (Fin h → Functions L) where
  carrier := {g | ∑ i, rationalEval A hF hT ht L (g i) *
    ((fun n ↦ (z n i : ℚ) : ℕ → ℚ) : Germ F.toFilter ℚ) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro g k hg hk
    simp only [Set.mem_ofPred, Pi.add_apply, map_add, add_mul, sum_add_distrib] at *
    rw [hg, hk, add_zero]
  smul_mem' := by
    intro a g hg
    simp only [Set.mem_ofPred, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← mul_sum] at *
    rw [hg, mul_zero]

def polynomialRelation (A : FloorRigidity.Base) (T : ℕ → ℕ) (F : Ultrafilter ℕ)
    (z : ℕ → Fin h → ℤ) (g : Fin h → Polys L) : Prop :=
  ∀ᶠ n in F.toFilter, ∑ i, MvPolynomial.eval (blockPoint A T L n) (g i) * z n i = 0

def vectorCast (g : Fin h → Polys L) := fun i ↦ algebraMap (Polys L) (Functions L) (g i)

theorem mem_relations (g : Fin h → Polys L) :
    vectorCast g ∈ relations A hF hT ht z L ↔ polynomialRelation A T F z g := by
  change (∑ i, rationalEval A hF hT ht L (vectorCast g i) *
    ((fun n ↦ (z n i : ℚ) : ℕ → ℚ) : Germ F.toFilter ℚ)) = 0 ↔ _
  let f := fun i n ↦ MvPolynomial.eval (blockPoint A T L n) (g i) * (z n i : ℚ)
  have he (i) : rationalEval A hF hT ht L (vectorCast g i) *
      ((fun n ↦ (z n i : ℚ) : ℕ → ℚ) : Germ F.toFilter ℚ) = Germ.coeRingHom F.toFilter (f i) := by
    rw [rationalEval, vectorCast, IsFractionRing.lift_algebraMap]
    rfl
  rw [sum_congr rfl (fun i _ ↦ he i), ← map_sum]
  change ((∑ i, f i : ℕ → ℚ) : Germ F.toFilter ℚ) =
    ((0 : ℕ → ℚ) : Germ F.toFilter ℚ) ↔ _
  simp only [Germ.coe_eq, Filter.EventuallyEq, polynomialRelation, Finset.sum_apply,
    f, Pi.zero_apply]

/-- The polynomial relations span the kernel over the function field.
The reverse containment after contraction is mem_relations. -/
theorem span_relations (L : ℕ) :
    Submodule.span (Functions L) (vectorCast '' {g : Fin h → Polys L |
      polynomialRelation A T F z g}) = relations A hF hT ht z L := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨g, hg, rfl⟩
    exact (mem_relations A hF hT ht z g).mpr hg
  intro g hg
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (Polys L)⁰ univ g
  have hm (i : Fin h) : ∃ x : Polys L, algebraMap _ (Functions L) x = b.val • g i :=
    hb i (mem_univ _)
  choose P hP using hm
  let u := algebraMap (Polys L) (Functions L) b.val
  have hu : u ≠ 0 := mt IsFractionRing.to_map_eq_zero_iff.mp
    (nonZeroDivisors.ne_zero b.property)
  have he : vectorCast P = u • g := by
    funext i
    rw [vectorCast, hP, Algebra.smul_def, Pi.smul_apply, smul_eq_mul]
  apply (Submodule.smul_mem_iff _ hu).mp
  refine Submodule.subset_span ⟨P, ?_, he⟩
  apply (mem_relations A hF hT ht z P).mp
  rw [he]
  exact Submodule.smul_mem _ _ hg

theorem annihilator_positive (L : ℕ) (hz : ∀ᶠ n in F.toFilter, z n ≠ 0) :
    1 ≤ finrank (Functions L) (relations A hF hT ht z L).dualAnnihilator := by
  rw [Submodule.one_le_finrank_iff, Ne, Submodule.dualAnnihilator_eq_bot_iff]
  intro htop
  have he (i : Fin h) : ∀ᶠ n in F.toFilter, z n i = 0 := by
    let g : Fin h → Polys L := Pi.single i (1 : Polys L)
    have hm : vectorCast g ∈ relations A hF hT ht z L := by rw [htop]; trivial
    have h := (mem_relations A hF hT ht z g).mp hm
    filter_upwards [h] with n hn
    rw [sum_eq_single i] at hn
    · simpa [g] using hn
    · intro j _ hji
      simp [g, hji]
    · simp
  obtain ⟨n, hn, hz'⟩ := (hz.and (eventually_all.mpr he)).exists
  exact hn (funext hz')


/-- Coordinates of the annihilator with respect to the dual of the
standard basis. -/
def orthogonalSpace (L : ℕ) : Submodule (Functions L) (Fin h → Functions L) :=
  (relations A hF hT ht z L).dualAnnihilator.map
    (Pi.basisFun (Functions L) (Fin h)).dualBasis.equivFun.toLinearMap

theorem orthogonalSpace_nonzero (L : ℕ) (hz : ∀ᶠ n in F.toFilter, z n ≠ 0) :
    orthogonalSpace A hF hT ht z L ≠ ⊥ := by
  rw [← Submodule.one_le_finrank_iff, orthogonalSpace, LinearEquiv.finrank_map_eq]
  exact annihilator_positive A hF hT ht z L hz

/-- The exponent of coordinate i in column j of a block of length L+1. -/
abbrev Profile (h : ℕ) := ℕ → ℕ → Fin h → ℤ

def regular (e : Fin h → ℤ) : Profile h :=
  fun L j i ↦ if j = L then e i else -2 * e i

def Varying.profile (w : Fin h → Fin (L+1) → ℤ) : Profile h :=
  fun _ j i ↦ if hj : j < L+1 then w i ⟨j,hj⟩ else 0

def realValue (a : ℝ) (T : ℕ → ℕ) (L n : ℕ) (e : Profile h) (i : Fin h) :=
  ∏ j : Fin (L+1), factor a T (n+j.val) ^ e L j.val i

theorem regular_value (a : ℝ) (T : ℕ → ℕ) (L n : ℕ) (e : Fin h → ℤ) (i : Fin h) :
    realValue a T L n (regular e) i = block a T L n ^ e i := by
  rw [realValue, Fin.prod_univ_castSucc]
  simp only [regular, Fin.val_castSucc, Fin.val_last, ite_true]
  have hx (j : Fin L) : j.val ≠ L := j.isLt.ne
  simp only [hx, ite_false]
  rw [Finset.prod_zpow, Fin.prod_univ_eq_prod_range (fun j ↦ factor a T (n+j)) L,
    block, div_zpow, neg_mul, zpow_neg, zpow_mul, zpow_two, div_eq_mul_inv, mul_comm, pow_two]

theorem varying_value (a : ℝ) (T : ℕ → ℕ) (L n : ℕ) (w : Fin h → Fin (L+1) → ℤ) :
    realValue a T L n (Varying.profile w) = Varying.monomial a T w n := by
  funext i
  simp only [realValue, Varying.profile, Varying.monomial, Fin.isLt, dite_true]

def integerBounds (A : FloorRigidity.Base) (T : ℕ → ℕ) (L : ℕ)
    (e : Profile h) (i₀ : Fin h) (c : Fin h → ℤ) (B : ℝ) (n : ℕ) (w : Fin h → ℤ) : Prop :=
  let a := (A.a : ℝ) / A.b
  w ≠ 0 ∧ (∀ i, |(w i : ℝ)| ≤ target a n ^ B) ∧
    |Varying.linear w (realValue a T L n e) / realValue a T L n e i₀| ≤ target a n ^ c i₀ ∧
    ∀ i, i ≠ i₀ → |(w i : ℝ)| ≤ target a n ^ c i

theorem select_block {e c : Fin h → ℤ} {i₀ : Fin h}
    (hs : BlockSolution ((A.a : ℝ) / A.b) T e L i₀ c) :
    ∃ (U : Ultrafilter ℕ), U.toFilter ≤ atTop ∧
      ∃ (B : ℝ) (w : ℕ → Fin h → ℤ), ∀ᶠ n in U.toFilter,
        integerBounds A T L (regular e) i₀ c B n (w n) := by
  classical
  obtain ⟨B, hb⟩ := hs
  let p := integerBounds A T L (regular e) i₀ c B
  have he : ∃ᶠ n in atTop, ∃ x, p n x := by
    simpa only [p, integerBounds, Varying.linear, regular_value, form] using hb
  have := frequently_iff_neBot.mp he
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (atTop ⊓ 𝓟 {n | ∃ x, p n x})
  have hu : ∀ᶠ n in U.toFilter, ∃ x, p n x := (hU.trans inf_le_right) (by simp)
  let w := fun n ↦ if h : ∃ x, p n x then h.choose else 0
  refine ⟨U, hU.trans inf_le_left, B, w, ?_⟩
  filter_upwards [hu] with n hn
  rw [show w n = hn.choose from dite_eq_left hn]
  exact hn.choose_spec

theorem Varying.select_block {e : Fin h → Fin (L+1) → ℤ} {c : Fin h → ℤ} {i₀ : Fin h}
    (hs : Varying.BlockSolution ((A.a : ℝ) / A.b) T e i₀ c) :
    ∃ (U : Ultrafilter ℕ), U.toFilter ≤ atTop ∧
      ∃ (B : ℝ) (w : ℕ → Fin h → ℤ), ∀ᶠ n in U.toFilter,
        integerBounds A T L (Varying.profile e) i₀ c B n (w n) := by
  classical
  obtain ⟨B, hb⟩ := hs
  let p := integerBounds A T L (Varying.profile e) i₀ c B
  have he : ∃ᶠ n in atTop, ∃ x, p n x := by
    simpa only [p, integerBounds, varying_value] using hb
  have := frequently_iff_neBot.mp he
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (atTop ⊓ 𝓟 {n | ∃ x, p n x})
  have hu : ∀ᶠ n in U.toFilter, ∃ x, p n x := (hU.trans inf_le_right) (by simp)
  let w := fun n ↦ if h : ∃ x, p n x then h.choose else 0
  refine ⟨U, hU.trans inf_le_left, B, w, ?_⟩
  filter_upwards [hu] with n hn
  rw [show w n = hn.choose from dite_eq_left hn]
  exact hn.choose_spec

open MinorSystem

include hT ht in
/-- Reduction to the remaining minor estimates on a specified field of
rational functions. The arithmetic input is only needed on the annihilator
of the actual relations. -/
theorem finite_of_comparison {e : Fin h → ℤ} {k : ℕ}
    (hh : 2 ≤ h) (hk : MinGap e k)
    (M : ∀ L, Fin h → MinorSystem (Functions (L+1)) h)
    (D : ∀ L, Fin (L+1) → Connection (Functions (L+1)) (Fin h → Functions (L+1)))
    (hlow : ∀ L ≥ 1, ∀ i₀ c (U : Ultrafilter ℕ) (hu : U.toFilter ≤ atTop)
      (B : ℝ) (w : ℕ → Fin h → ℤ),
      (∀ᶠ n in U.toFilter, integerBounds A T L (regular e) i₀ c B n (w n)) →
      0 ≤ (M L i₀).gap (fun i ↦ (c i : ℝ)) (orthogonalSpace A hu hT ht w (L+1)))
    (hinv : ∀ L ≥ 1, ∀ i₀ V, (∀ j, Stable (D L j) V) →
      (M L i₀).InvariantData e i₀ ((3 : ℝ)^L) V)
    (hdiff : ∀ L ≥ 1, ∀ i₀ c V j, ¬ Stable (D L j) V → (∀ l < j, Stable (D L l) V) →
      (M L i₀).DifferentialData c V (D L j) ((3 : ℝ)^j.val)) :
    BoxEstimate T e ∧ FiniteEstimate T e k := by
  have ha : 1 < (A.a : ℝ) / A.b :=
    (one_lt_div (by exact_mod_cast A.b_pos : (0 : ℝ) < A.b)).mpr (by exact_mod_cast A.larger)
  have hbox : BoxEstimate T e := by
    refine box_of_minor_estimates (A.b_pos.trans A.larger) A.b_pos ha hT ht hh M D ?_ hinv hdiff
    intro L hL i₀ c hs
    obtain ⟨U, hu, B, w, hw⟩ := select_block A hs
    exact ⟨_, orthogonalSpace_nonzero A hu hT ht w _ (hw.mono fun _ h ↦ h.1),
      hlow L hL i₀ c U hu B w hw⟩
  exact ⟨hbox, hbox.finite hT hk⟩


open FloorRigidity FloorRigidity.Adelic FloorRigidity.Filtration
open Submodule Real Height Topology

/-- Subspace comparison for the quotient in Proposition 3.2. All finite
places use B, while C is the retained family at infinity. The two weight
functions can differ on every label, including the upper boundary strip. -/
theorem retained_weight_bound {ι : Type} {N : ℕ → ℝ}
    {x y : ι → ℕ → ℚ} {B C : Finset ι} {d w : ι → ℝ} {H N₀ : ℝ}
    (hN : Tendsto N F.toFilter atTop)
    (hB : Extracted (columns F x) B) (hC : Extracted (columns F y) C)
    (hspan : span ℚ (Set.range (columns F y)) = span ℚ (Set.range (columns F x)))
    (hH : 0 < H) (hh : ∀ᶠ n in F.toFilter, ∀ i ∈ B, logHeight₁ (x i n) ≤ H * N n)
    (hint : ∀ᶠ n in F.toFilter, ∀ i ∈ B, SIntegral A.primes (x i n))
    (hx : ∀ p ∈ A.primes, ∀ i ∈ B, SlopeBound F N (some p) (x i) (d i * A.slope (some p)))
    (hy : ∀ i ∈ C, SlopeBound F N none (y i)
      ((N₀ - w i) * log ((A.a : ℝ) / A.b))) :
    ∑ i ∈ C, w i ≤ C.card * N₀ + ∑ i ∈ B, d i := by
  let z := fun v : Option Nat.Primes ↦ v.elim y (fun _ ↦ x)
  let J := fun v : Option Nat.Primes ↦ v.elim C (fun _ ↦ B)
  let s := fun v : Option Nat.Primes ↦ v.elim
    (fun i ↦ (N₀ - w i) * log ((A.a : ℝ) / A.b))
    (fun p i ↦ d i * A.slope (some p))
  have hj (v) (_ : v ∈ places A.primes) : Extracted (columns F (z v)) (J v) := by
    cases v
    · exact hC
    · exact hB
  have hs (v) (_ : v ∈ places A.primes) :
      span ℚ (Set.range (columns F (z v))) = span ℚ (Set.range (columns F x)) := by
    cases v
    · exact hspan
    · rfl
  have hloc : ∀ v ∈ places A.primes, ∀ i ∈ J v, SlopeBound F N v (z v i) (s v i) := by
    rintro (_ | p) hv
    · exact hy
    · exact hx p (some_mem_places.mp hv)
  have h := sum_slopes_nonneg hN A.primes hB hj hs hH hh (Q := fun _ ↦ 1)
    (Eventually.of_forall fun _ ↦ Nat.one_pos) (by simp) (by simpa using hint) hloc
  rw [places, sum_insert (by simp), sum_image (fun _ _ _ _ h ↦ Option.some.inj h)] at h
  change 0 ≤ (∑ i ∈ C, (N₀ - w i) * log ((A.a : ℝ) / A.b)) +
    (∑ p ∈ A.primes, ∑ i ∈ B, d i * A.slope (some p)) at h
  rw [finite_weight_sum, ← sum_mul, ← add_mul, sum_sub_distrib, sum_const, nsmul_eq_mul] at h
  linarith [nonneg_of_mul_nonneg_left h A.rate_pos]

end FloorProduct
