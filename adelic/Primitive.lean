module

public import WeightedArc
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.Algebra.GCDMonoid.Finset

/-! Primitive Plücker coordinates. We index maximal minors by all ordered
column selections. Repetitions give zero, and including every permutation
does not require a choice of orientation of the support. -/
@[expose] public section
noncomputable section
namespace FloorProduct.Geometry
open Matrix Module Submodule Finset
open scoped nonZeroDivisors

variable {K : Type} [Field K] {h r L : ℕ}

def rows (V : Submodule K (Fin h → K)) (i : Fin (finrank K V)) : Fin h → K :=
  finBasis K V i

theorem rows_independent (V : Submodule K (Fin h → K)) :
    LinearIndependent K (rows V) :=
  (finBasis K V).linearIndependent.map' V.subtype (Submodule.ker_subtype _)

def selected (u : Fin r → Fin h → K) (a : Fin r → Fin h) : Matrix (Fin r) (Fin r) K :=
  Matrix.of (fun i j ↦ u i (a j))

def minor (u : Fin r → Fin h → K) (a : Fin r → Fin h) := (selected u a).det

def labels (a : Fin r → Fin h) := univ.image a

theorem minor_injective {u : Fin r → Fin h → K} {a : Fin r → Fin h}
    (h : minor u a ≠ 0) : Function.Injective a := by
  intro i j he
  apply (Matrix.linearIndependent_cols_of_det_ne_zero (A := selected u a) h).injective
  funext k
  change u k (a i) = u k (a j)
  rw [he]

theorem labels_size {u : Fin r → Fin h → K} {a : Fin r → Fin h}
    (h : minor u a ≠ 0) : (labels a).card = r := by
  rw [labels, card_image_of_injective _ (minor_injective h), card_univ, Fintype.card_fin]

theorem exists_minor {u : Fin r → Fin h → K} (hu : LinearIndependent K u) :
    ∃ a, minor u a ≠ 0 := by
  classical
  let B : Matrix (Fin r) (Fin h) K := Matrix.of u
  have hrow : LinearIndependent K B.row := hu
  have hr := hrow.rank_matrix
  rw [Matrix.rank_eq_finrank_span_cols, Fintype.card_fin] at hr
  obtain ⟨s, _, _, hs, hi⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty K B.col) (Set.empty_subset Set.univ)
  rw [Set.image_univ] at hs
  have he : span K (B.col '' s) = span K (Set.range B.col) :=
    le_antisymm (span_mono (Set.image_subset_range _ _)) (span_le.mpr hs)
  rw [← he, Set.image_eq_range, finrank_span_eq_card hi] at hr
  let f := (Fintype.equivFinOfCardEq hr).symm
  refine ⟨fun j ↦ (f j).val, Matrix.nonsingular_iff_det_ne_zero.mp
    (Matrix.linearIndependent_col_iff.mp ?_)⟩
  exact hi.comp f f.injective

theorem primitive_exists {ι : Type} [Finite ι] (x : ι → Functions L) (hn : ∃ i, x i ≠ 0) :
    ∃ (a : Functions L) (p : ι → Polys L), a ≠ 0 ∧ (∀ i, inc (p i) = a * x i) ∧
      ∀ d : Polys L, (∀ i, d ∣ p i) → IsUnit d := by
  classical
  let := Fintype.ofFinite ι
  let : NormalizedGCDMonoid (Polys L) := Classical.arbitrary _
  obtain ⟨i, hi⟩ := hn
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (Polys L)⁰ x
  choose f hf using hb
  have hb' := inc_ne (mem_nonZeroDivisors_iff_ne_zero.mp b.property)
  have he (j) : inc (f j) = inc b * x j := by
    rw [← Algebra.smul_def]
    exact hf j
  obtain ⟨p, hp, hp'⟩ := Finset.extract_gcd f
    (show (univ : Finset ι).Nonempty from ⟨i, mem_univ i⟩)
  have hg : univ.gcd f ≠ 0 := gcd_ne_zero_iff.mpr ⟨i, mem_univ i, by
    intro h
    have := he i
    rw [h, map_zero] at this
    exact mul_ne_zero hb' hi this.symm⟩
  refine ⟨inc b / inc (univ.gcd f), p, div_ne_zero hb' (inc_ne hg), ?_, ?_⟩
  · intro j
    have hh := he j
    rw [hp j (mem_univ j), map_mul] at hh
    rw [div_mul_eq_mul_div, eq_div_iff (inc_ne hg), mul_comm]
    exact hh
  · intro d hd
    have hh : d ∣ univ.gcd p := dvd_gcd fun i _ ↦ hd i
    rw [hp'] at hh
    exact isUnit_of_dvd_one hh


variable (V : Submodule (Functions L) (Fin h → Functions L))

/-- Common scalar clearing denominators and the common gcd only once. -/
def normalizer : Functions L :=
  (primitive_exists (minor (rows V)) (exists_minor (rows_independent V))).choose

def primitive : (Fin (finrank (Functions L) V) → Fin h) → Polys L :=
  (primitive_exists (minor (rows V)) (exists_minor (rows_independent V))).choose_spec.choose

theorem normalizer_ne : normalizer V ≠ 0 :=
  (primitive_exists (minor (rows V)) (exists_minor (rows_independent V))).choose_spec.choose_spec.1

theorem primitive_eq (a) : inc (primitive V a) = normalizer V * minor (rows V) a :=
  (primitive_exists (minor (rows V)) (exists_minor (rows_independent V))).choose_spec.choose_spec.2.1 a

theorem primitive_gcd (d : Polys L) (hd : ∀ i, d ∣ primitive V i) : IsUnit d :=
  (primitive_exists (minor (rows V)) (exists_minor (rows_independent V))).choose_spec.choose_spec.2.2 d hd

theorem primitive_ne {a} (ha : minor (rows V) a ≠ 0) : primitive V a ≠ 0 := by
  intro h
  have he := primitive_eq V a
  rw [h, map_zero] at he
  exact mul_ne_zero (normalizer_ne V) ha he.symm

def arrayDegree : ℝ := (univ.sup fun i ↦ (arc (primitive V i)).natDegree : ℕ)

theorem primitive_degree_le (a) : polyDegree (primitive V a) ≤ arrayDegree V :=
  Nat.cast_le.mpr (Finset.le_sup (f := fun i ↦ (arc (primitive V i)).natDegree) (mem_univ a))

theorem primitive_order_le {a} (ha : minor (rows V) a ≠ 0) :
    order (normalizer V * minor (rows V) a) ≤ arrayDegree V := by
  rw [← primitive_eq, order_inc (primitive_ne V ha)]
  exact (polyOrder_le_degree _).trans (primitive_degree_le V a)

end FloorProduct.Geometry
