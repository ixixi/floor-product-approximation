module

import Concrete
import Euler
import ConstantMatrix
import MonomialOrder
import StableArray
import DifferentialOrder
import StackFactor
import Normalized
import PrimeOrder
import Tensor
import Cramer
import Coordinates
import Earlier
import Pivots
import Geometric
import RankCleared

open FloorProduct

-- The block exponents specialize to both product families.
#print Profile
#print regular
#print Varying.profile

-- LogConnection.lean
#print Geometry.inc
#check Geometry.inc_injective
#print axioms Geometry.inc_injective
#check Geometry.inc_ne
#print axioms Geometry.inc_ne
#print Geometry.numerator
#print Geometry.denominator
#check Geometry.denominator_ne
#print axioms Geometry.denominator_ne
#check Geometry.fraction_eq
#print axioms Geometry.fraction_eq
#print Geometry.pDiff
#check Geometry.pDiff_add
#print axioms Geometry.pDiff_add
#check Geometry.pDiff_mul
#print axioms Geometry.pDiff_mul
#print Geometry.logDeriv
#check Geometry.derivative_relation
#print axioms Geometry.derivative_relation
#check Geometry.logDeriv_inc
#print axioms Geometry.logDeriv_inc
#check Geometry.logDeriv_add
#print axioms Geometry.logDeriv_add
#check Geometry.logDeriv_mul
#print axioms Geometry.logDeriv_mul
#print Geometry.exponentColumn
#print Geometry.connection
#check Geometry.logDeriv_zero
#print axioms Geometry.logDeriv_zero
#check Geometry.logDeriv_one
#print axioms Geometry.logDeriv_one
#check Geometry.logDeriv_sum
#print axioms Geometry.logDeriv_sum
#check Geometry.logDeriv_zpow
#print axioms Geometry.logDeriv_zpow
#print Geometry.variableY
#check Geometry.variableY_ne
#print axioms Geometry.variableY_ne
#check Geometry.logDeriv_variableY
#print axioms Geometry.logDeriv_variableY
#print Geometry.laurent
#check Geometry.laurent_ne
#print axioms Geometry.laurent_ne
#check Geometry.logDeriv_laurent
#print axioms Geometry.logDeriv_laurent
#print Geometry.multiplier
#check Geometry.multiplier_ne
#print axioms Geometry.multiplier_ne
#check Geometry.logDeriv_multiplier
#print axioms Geometry.logDeriv_multiplier
#print Geometry.shear
#check Geometry.connection_shear
#print axioms Geometry.connection_shear

-- WeightedArc.lean
#print Geometry.arc
#check Geometry.arc_X
#print axioms Geometry.arc_X
#check Geometry.arc_injective
#print axioms Geometry.arc_injective
#check Geometry.arc_ne
#print axioms Geometry.arc_ne
#print Geometry.polyDegree
#print Geometry.polyOrder
#check Geometry.polyDegree_nonneg
#print axioms Geometry.polyDegree_nonneg
#check Geometry.polyOrder_le_degree
#print axioms Geometry.polyOrder_le_degree
#check Geometry.polyDegree_mul
#print axioms Geometry.polyDegree_mul
#check Geometry.polyOrder_mul
#print axioms Geometry.polyOrder_mul
#check Geometry.polyOrder_add
#print axioms Geometry.polyOrder_add
#print Geometry.order
#print Geometry.degree
#check Geometry.numerator_ne
#print axioms Geometry.numerator_ne
#check Geometry.order_eq
#print axioms Geometry.order_eq
#check Geometry.degree_eq
#print axioms Geometry.degree_eq
#check Geometry.order_inc
#print axioms Geometry.order_inc
#check Geometry.degree_inc
#print axioms Geometry.degree_inc
#check Geometry.order_laws
#print axioms Geometry.order_laws
#check Geometry.degree_laws
#print axioms Geometry.degree_laws
#check Geometry.order_variableY
#print axioms Geometry.order_variableY

-- Primitive.lean
#print Geometry.rows
#check Geometry.rows_independent
#print axioms Geometry.rows_independent
#print Geometry.selected
#print Geometry.minor
#print Geometry.labels
#check Geometry.minor_injective
#print axioms Geometry.minor_injective
#check Geometry.labels_size
#print axioms Geometry.labels_size
#check Geometry.exists_minor
#print axioms Geometry.exists_minor
#check Geometry.primitive_exists
#print axioms Geometry.primitive_exists
#print Geometry.normalizer
#print Geometry.primitive
#check Geometry.normalizer_ne
#print axioms Geometry.normalizer_ne
#check Geometry.primitive_eq
#print axioms Geometry.primitive_eq
#check Geometry.primitive_gcd
#print axioms Geometry.primitive_gcd
#check Geometry.primitive_ne
#print axioms Geometry.primitive_ne
#print Geometry.arrayDegree
#check Geometry.primitive_degree_le
#print axioms Geometry.primitive_degree_le
#check Geometry.primitive_order_le
#print axioms Geometry.primitive_order_le

-- Plucker.lean
#check Geometry.minor_away
#print axioms Geometry.minor_away
#check Geometry.minor_shear
#print axioms Geometry.minor_shear
#check Geometry.unchanged_minor
#print axioms Geometry.unchanged_minor
#print Geometry.transformedMinor
#print Geometry.words
#check Geometry.mem_words
#print axioms Geometry.mem_words
#print Geometry.support
#print Geometry.orderAt
#check Geometry.support_size
#print axioms Geometry.support_size
#check Geometry.orderAt_le
#print axioms Geometry.orderAt_le
#check Geometry.degree_pivot
#print axioms Geometry.degree_pivot
#print Geometry.system

-- Euler.lean
#print Geometry.euler
#check Geometry.coeff_euler
#print axioms Geometry.coeff_euler
#check Geometry.euler_degree
#print axioms Geometry.euler_degree
#check Geometry.euler_eigenvalue
#print axioms Geometry.euler_eigenvalue
#check Geometry.eigen_monomial
#print axioms Geometry.eigen_monomial
#print Geometry.scalar
#check Geometry.scalar_injective
#print axioms Geometry.scalar_injective
#check Geometry.scalar_constant
#print axioms Geometry.scalar_constant
#check Geometry.constant_field
#print axioms Geometry.constant_field
#check Geometry.inc_scalar_int
#print axioms Geometry.inc_scalar_int
#check Geometry.shifted_exponents
#print axioms Geometry.shifted_exponents

-- ConstantMatrix.lean
#check Geometry.zero_of_pivot
#print axioms Geometry.zero_of_pivot
#check Geometry.weighted_minor
#print axioms Geometry.weighted_minor
#check Geometry.constant_matrix
#print axioms Geometry.constant_matrix
#print Geometry.rationalMinor
#check Geometry.weighted_identity
#print axioms Geometry.weighted_identity
#check Geometry.weighted_shear
#print axioms Geometry.weighted_shear
#check Geometry.column_word
#print axioms Geometry.column_word

-- MonomialOrder.lean
#check Geometry.value_zpow
#print axioms Geometry.value_zpow
#check Geometry.order_laurent
#print axioms Geometry.order_laurent
#check Geometry.degree_variableY
#print axioms Geometry.degree_variableY
#check Geometry.scalar_ne
#print axioms Geometry.scalar_ne
#check Geometry.scalar_order
#print axioms Geometry.scalar_order
#check Geometry.scalar_degree
#print axioms Geometry.scalar_degree
#check Geometry.monomial_value
#print axioms Geometry.monomial_value
#check Geometry.monomial_order
#print axioms Geometry.monomial_order
#check Geometry.monomial_degree
#print axioms Geometry.monomial_degree

-- StableArray.lean
#print Geometry.multiplierProduct
#check Geometry.multiplierProduct_ne
#print axioms Geometry.multiplierProduct_ne
#check Geometry.multiplierProduct_order
#print axioms Geometry.multiplierProduct_order
#print Geometry.offset
#check Geometry.logDeriv_product
#print axioms Geometry.logDeriv_product
#check Geometry.stable_arrays
#print axioms Geometry.stable_arrays
#check Geometry.stable_exponents
#print axioms Geometry.stable_exponents
#check Geometry.stable_monomials
#print axioms Geometry.stable_monomials
#check Geometry.stable_common_order
#print axioms Geometry.stable_common_order
#check Geometry.stable_order
#print axioms Geometry.stable_order
#check Geometry.stable_bound
#print axioms Geometry.stable_bound
#check Geometry.constant_data
#print axioms Geometry.constant_data
#check Geometry.invariant_case
#print axioms Geometry.invariant_case

-- Concrete.lean
#check finite_of_plucker
#print axioms finite_of_plucker

-- DifferentialOrder.lean
#print Geometry.coeffDeriv
#check Geometry.coeff_coeffDeriv
#print axioms Geometry.coeff_coeffDeriv
#check Geometry.coeffDeriv_add
#print axioms Geometry.coeffDeriv_add
#check Geometry.coeffDeriv_mul
#print axioms Geometry.coeffDeriv_mul
#check Geometry.coeffDeriv_C
#print axioms Geometry.coeffDeriv_C
#check Geometry.coeffDeriv_X_pow
#print axioms Geometry.coeffDeriv_X_pow
#check Geometry.arc_derivative
#print axioms Geometry.arc_derivative
#check Geometry.polynomial_derivative_bounds
#print axioms Geometry.polynomial_derivative_bounds
#check Geometry.sum_bound
#print axioms Geometry.sum_bound
#check Geometry.order_logDeriv
#print axioms Geometry.order_logDeriv
#check Geometry.degree_logDeriv
#print axioms Geometry.degree_logDeriv

-- StackFactor.lean
#print Geometry.leftRows
#print Geometry.rightRows
#check Geometry.pair_expansion
#print axioms Geometry.pair_expansion
#check Geometry.stack_equiv
#print axioms Geometry.stack_equiv
#print Geometry.Face
#print Geometry.Pair
#print Geometry.combined
#check Geometry.adapted
#print axioms Geometry.adapted
#print Geometry.EndMap
#print Geometry.pairSelected
#check Geometry.pair_factor
#print axioms Geometry.pair_factor

-- Normalized.lean
#print Geometry.normalizeRows
#check Geometry.normalize_pivot
#print axioms Geometry.normalize_pivot
#check Geometry.normalize_det
#print axioms Geometry.normalize_det
#check Geometry.normalized_entry
#print axioms Geometry.normalized_entry
#check Geometry.normalized_bound
#print axioms Geometry.normalized_bound
#check Geometry.order_minimum
#print axioms Geometry.order_minimum
#check Geometry.order_lower
#print axioms Geometry.order_lower

-- PrimeOrder.lean
#print Geometry.primeOrder
#check Geometry.primeOrder_laws
#print axioms Geometry.primeOrder_laws
#check Geometry.primeOrder_inc
#print axioms Geometry.primeOrder_inc
#check Geometry.primeOrder_nonneg
#print axioms Geometry.primeOrder_nonneg
#check Geometry.denominator_unit
#print axioms Geometry.denominator_unit
#check Geometry.primeOrder_logDeriv
#print axioms Geometry.primeOrder_logDeriv
#check Geometry.primeOrder_int
#print axioms Geometry.primeOrder_int
#check Geometry.unit_word
#print axioms Geometry.unit_word
#check Geometry.is_polynomial
#print axioms Geometry.is_polynomial

-- Tensor.lean
#check Geometry.normalize_stack
#print axioms Geometry.normalize_stack
#check Geometry.combined_card
#print axioms Geometry.combined_card
#check Geometry.combined_cost
#print axioms Geometry.combined_cost
#print Geometry.linearShear
#print Geometry.imageMinor
#check Geometry.imageMinor_id
#print axioms Geometry.imageMinor_id
#check Geometry.primitive_tensor
#print axioms Geometry.primitive_tensor

-- Cramer.lean
#check Geometry.cofactor_identity
#print axioms Geometry.cofactor_identity

-- Coordinates.lean
#check Geometry.monomial_divides
#print axioms Geometry.monomial_divides
#check Geometry.coordinate_divides
#print axioms Geometry.coordinate_divides
#check Geometry.coordinate_bound
#print axioms Geometry.coordinate_bound
#print Geometry.earlierOrder
#check Geometry.earlier_bound
#print axioms Geometry.earlier_bound

-- Earlier.lean
#check Geometry.order_shift
#print axioms Geometry.order_shift
#check Geometry.coordinate_logDeriv
#print axioms Geometry.coordinate_logDeriv
#check Geometry.eigen_order
#print axioms Geometry.eigen_order
#check Geometry.eigen_double
#print axioms Geometry.eigen_double
#check Geometry.normalized_eigen
#print axioms Geometry.normalized_eigen
#check Geometry.corrected_double
#print axioms Geometry.corrected_double

-- Pivots.lean
#check Geometry.degree_maximum
#print axioms Geometry.degree_maximum
#check Geometry.regular_gap
#print axioms Geometry.regular_gap
#check Geometry.varying_gap
#print axioms Geometry.varying_gap
#check Geometry.exterior_data
#print axioms Geometry.exterior_data

-- Geometric.lean
#check finite_of_real_estimate
#print axioms finite_of_real_estimate

-- RankCleared.lean
#print Rank.realRows
#check Rank.cleared_array
#print axioms Rank.cleared_array


-- The geometric estimates require only earlier-column separation.
open FloorProduct.Geometry FloorProduct.MinorSystem in
example {h L : ℕ} (w : Fin h → Fin (L+1) → ℤ) (hw : Varying.Separated w)
    (i₀ : Fin h) (c : Fin h → ℝ)
    (V : Submodule (Functions (L+1)) (Fin h → Functions (L+1)))
    (j : Fin (L+1)) (hs : ∀ l < j, Stable (connection (Varying.profile w) L l) V) :
    (system (Varying.profile w) L i₀).ExteriorData c V
      (connection (Varying.profile w) L j) j.val :=
  exterior_data V i₀ c j (varying_gap hw j) hs

-- The constant-data comparison retains the last exponent column.
open FloorProduct.Geometry FloorProduct.MinorSystem in
example {h L : ℕ} (w : Fin h → Fin (L+1) → ℤ)
    (i₀ : Fin h) (V : Submodule (Functions (L+1)) (Fin h → Functions (L+1)))
    (hs : ∀ j, Stable (connection (Varying.profile w) L j) V) :
    (system (Varying.profile w) L i₀).ConstantData (Varying.last w) i₀ ((3:ℝ)^L) V := by
  have hl : Varying.profile w L L = Varying.last w := by
    funext i
    simp [Varying.profile, Varying.last, Fin.last]
  rw [← hl]
  exact constant_data (Varying.profile w) L V i₀ hs
