module

import Subsequence
import AnalyticBounds

open FloorProduct

#print height
#print RealRate
#print FloorRigidity.Adelic.SlopeBound
#print transformed
#check rates_of_height
#print axioms rates_of_height
#check finite_of_rates
#print axioms finite_of_rates
#check Row.bound_of_rates
#print axioms Row.bound_of_rates
#check PolynomialTest.comparison_of_rates
#print axioms PolynomialTest.comparison_of_rates
#check RankEstimates.nonneg_of_rates
#print axioms RankEstimates.nonneg_of_rates
#check Rank.asymptotic_block_bound
#print axioms Rank.asymptotic_block_bound

-- The final comparison of Lemma 2.1.
#check denom_comparable
#print axioms denom_comparable

-- The two-sided error estimates in the proofs of Theorems 1.2 and 5.1.
#check weight_error_of_coordinates
#print axioms weight_error_of_coordinates
#check abs_weighted_error
#print axioms abs_weighted_error
#check Varying.abs_weighted_error
#print axioms Varying.abs_weighted_error

-- Proposition 3.2 on ordinary subsequences, including the selection.
#print jointPoint
#print Selected
#print eventualRows
#print selectedSpace
#print scale
#print rate
#print rowBound
#print blockRow
#check select_tests
#print axioms select_tests
#check exists_selected
#print axioms exists_selected
#check Selected.mem_iff
#print axioms Selected.mem_iff
#check Selected.saturated
#print axioms Selected.saturated
#check Selected.space_eq
#print axioms Selected.space_eq
#check rowBound.realRate
#print axioms rowBound.realRate
#check Rank.selected_block_bound
#print axioms Rank.selected_block_bound
#check Rank.subsequence_block_bound
#print axioms Rank.subsequence_block_bound
