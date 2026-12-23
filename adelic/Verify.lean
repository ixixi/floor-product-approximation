module

import Filtrations

open FloorProduct
#print FloorRigidity.Base
#print SmallError
#print FloorRigidity.Adelic.SlopeBound
#check finite_weight_sum
#print axioms finite_weight_sum
#check perturbed_box
#print axioms perturbed_box
#check block_nonvanishing
#print axioms block_nonvanishing

-- adelic/Relations.lean
#print Polys
#print Functions
#print blockPoint
#print evaluate
#check evaluate_injective
#print axioms evaluate_injective
#print rationalEval
#print relations
#print polynomialRelation
#print vectorCast
#check mem_relations
#print axioms mem_relations
#check span_relations
#print axioms span_relations
#check annihilator_positive
#print axioms annihilator_positive
#print orthogonalSpace
#check orthogonalSpace_nonzero
#print axioms orthogonalSpace_nonzero
#print integerBounds
#check select_block
#print axioms select_block
#check finite_of_comparison
#print axioms finite_of_comparison
#check retained_weight_bound
#print axioms retained_weight_bound

-- Threshold.lean
#check rank_at_threshold
#print axioms rank_at_threshold
#check sum_thresholds
#print axioms sum_thresholds
#print QuotientTest
#print QuotientTest.dim
#print QuotientTest.low
#print QuotientTest.high
#print QuotientTest.excess
#check QuotientTest.comparison
#print axioms QuotientTest.comparison

-- Monomials.lean
#print scale
#check scale_grows
#print axioms scale_grows
#print FiniteColumn
#check FiniteColumn.mul
#print axioms FiniteColumn.mul
#check FiniteColumn.integer
#print axioms FiniteColumn.integer
#check FiniteColumn.one
#print axioms FiniteColumn.one
#check FiniteColumn.pow
#print axioms FiniteColumn.pow
#check FiniteColumn.prod
#print axioms FiniteColumn.prod
#check FiniteColumn.inverse
#print axioms FiniteColumn.inverse
#check finite_point
#print axioms finite_point
#print monomialDegree
#print monomialColumn
#check finite_monomial
#print axioms finite_monomial

-- RealColumns.lean
#print rate
#print RealRate
#check RealRate.mono
#print axioms RealRate.mono
#check RealRate.mul
#print axioms RealRate.mul
#check RealRate.one
#print axioms RealRate.one
#check RealRate.pow
#print axioms RealRate.pow
#check RealRate.prod
#print axioms RealRate.prod
#check RealRate.of_bound
#print axioms RealRate.of_bound
#check real_point
#print axioms real_point
#check real_centered
#print axioms real_centered
#print normalizedProduct
#check normalizedProduct_cast
#print axioms normalizedProduct_cast
#print transformed
#check transformed_cast
#print axioms transformed_cast
#print realMonomial
#check real_monomial
#print axioms real_monomial
#print Row
#print Row.value
#print Row.cost
#check Row.bound
#print axioms Row.bound
#print RealColumn
#check real_column_bound
#print axioms real_column_bound

-- Filtrations.lean
#print PolynomialTest
#print PolynomialTest.x
#print PolynomialTest.dim
#print PolynomialTest.low
#print PolynomialTest.high
#print PolynomialTest.excess
#check PolynomialTest.comparison
#print axioms PolynomialTest.comparison
#print RankEstimates
#check RankEstimates.nonneg
#print axioms RankEstimates.nonneg
#check finite_of_filtrations
#print axioms finite_of_filtrations
