module

import FloorProduct

open FloorProduct
set_option pp.funBinderTypes true

#print exponent
#print target
#print floors
#print factor
#print denomProd
#print stage
#print limit
#print SmallError
#print Decay
#print height
#print box
#print form
#print weighted
#print MinGap
#print FiniteEstimate
#print LimitEstimate
#print consecutive
#print Attainable
#print withZero
#print augment
#print distance
#print RankStep
#print Region
#print BoxEstimate

#check geometricSum
#print axioms geometricSum

#check target_cube
#print axioms target_cube

#check floors_one
#print axioms floors_one

#check stage_eq
#print axioms stage_eq

#check boundary
#print axioms boundary

#check product_limit
#print axioms product_limit

#check Decay.error
#print axioms Decay.error

#check floor_limit
#print axioms floor_limit

#check weighted_error
#print axioms weighted_error

#check stage_window
#print axioms stage_window

#check absorb_error
#print axioms absorb_error

#check transfer
#print axioms transfer

#check floor_transfer
#print axioms floor_transfer

#check perturbation_transfer
#print axioms perturbation_transfer

#check LimitEstimate.sparse
#print axioms LimitEstimate.sparse

#check LimitEstimate.nonzero
#print axioms LimitEstimate.nonzero

#check form_coeff
#print axioms form_coeff

#check floor_transcendental
#print axioms floor_transcendental

#check small_form
#print axioms small_form

#check LimitEstimate.optimal
#print axioms LimitEstimate.optimal

#check floor_exponent
#print axioms floor_exponent

#check floor_separation
#print axioms floor_separation

#check LimitEstimate.uniform
#print axioms LimitEstimate.uniform

#check limit_separation
#print axioms limit_separation

#check differential_loss
#print axioms differential_loss

#check rank_bound
#print axioms rank_bound

#check shift_contradiction
#print axioms shift_contradiction

#check MinGap.span
#print axioms MinGap.span

#check MinGap.region
#print axioms MinGap.region

#check Region.mono
#print axioms Region.mono

#check BoxEstimate.finite
#print axioms BoxEstimate.finite

#check Region.shift
#print axioms Region.shift

-- FloorProduct/Converse.lean
#print BoxRelation
#check box_converse
#print axioms box_converse
#check relation_of_not_region
#print axioms relation_of_not_region

-- FloorProduct/Invariant.lean
#print BlockCosts
#print ColumnBasis
#check invariant_bases
#print axioms invariant_bases

-- FloorProduct/Assembly.lean
#print levels
#check levels_le
#print axioms levels_le
#check levels_max
#print axioms levels_max
#check levels_bound
#print axioms levels_bound
#check levels_product
#print axioms levels_product
#print costs
#check costs_sum
#print axioms costs_sum
#check levels_form
#print axioms levels_form
#check Region.rounded
#print axioms Region.rounded
#print SmallForm
#check failing_costs
#print axioms failing_costs

-- FloorProduct/Block.lean
#print initial
#print block
#print initialDen
#print clearFactor
#print clearPower
#check initial_eq
#print axioms initial_eq
#check stage_block
#print axioms stage_block
#check clearPower_eq
#print axioms clearPower_eq
#check factor_tendsto
#print axioms factor_tendsto
#check initial_tendsto
#print axioms initial_tendsto
#check clearPower_bound
#print axioms clearPower_bound
#check cleared_form
#print axioms cleared_form
#print BlockSolution
#check failing_block
#print axioms failing_block

-- FloorProduct/Dimension.lean
#print Connection
#print Connection.obstruction
#print Connection.lower
#print Connection.upper
#print Connection.loss
#check Connection.mem_lower
#print axioms Connection.mem_lower
#check Connection.mem_upper
#print axioms Connection.mem_upper
#check Connection.le_upper
#print axioms Connection.le_upper
#check Connection.loss_pos
#print axioms Connection.loss_pos
#check Connection.dim_lower
#print axioms Connection.dim_lower
#check Connection.dim_upper
#print axioms Connection.dim_upper

-- FloorProduct/Minors.lean
#print stacked
#print Connection.stack
#check Connection.stack_change
#print axioms Connection.stack_change
#check Connection.stack_det_change
#print axioms Connection.stack_det_change
#print OrderLaws
#check OrderLaws.one
#print axioms OrderLaws.one
#check OrderLaws.neg
#print axioms OrderLaws.neg
#check OrderLaws.prod
#print axioms OrderLaws.prod
#check OrderLaws.sum
#print axioms OrderLaws.sum
#check OrderLaws.det
#print axioms OrderLaws.det
#check stacked_correct
#print axioms stacked_correct
#check stacked_bound
#print axioms stacked_bound

-- FloorProduct/Comparison.lean
#print MinorSystem
#check MinorSystem.nonempty
#print axioms MinorSystem.nonempty
#print MinorSystem.weight
#print MinorSystem.gap
#check MinorSystem.shift
#print axioms MinorSystem.shift
#check MinorSystem.bounded
#print axioms MinorSystem.bounded
#print MinorSystem.InvariantData
#check MinorSystem.invariant_bound
#print axioms MinorSystem.invariant_bound
#print MinorSystem.DifferentialData
#print MinorSystem.Stable
#check MinorSystem.rank_step
#print axioms MinorSystem.rank_step
#check box_of_minor_estimates
#print axioms box_of_minor_estimates

-- FloorProduct/Exterior.lean
#print Pivot
#check Pivot.bound
#print axioms Pivot.bound
#print MinorSystem.ExteriorData
#check MinorSystem.differential_of_exterior
#print axioms MinorSystem.differential_of_exterior
#print MinorSystem.sumColumn
#print MinorSystem.ConstantData
#check MinorSystem.invariant_of_constant
#print axioms MinorSystem.invariant_of_constant

-- FloorProduct/SharpRegion.lean
#print NoRelation
#print Admissible
#check floor_denom_le
#print axioms floor_denom_le
#check floor_pair_relation
#print axioms floor_pair_relation
#check floor_common_boundary
#print axioms floor_common_boundary
#check region_iff_intervals
#print axioms region_iff_intervals
#check isOpen_region
#print axioms isOpen_region
#check Admissible.free
#print axioms Admissible.free
#check region_of_free_nhds
#print axioms region_of_free_nhds
#check interior_criterion
#print axioms interior_criterion
#print WeakRegion
#check isClosed_weakRegion
#print axioms isClosed_weakRegion
#check WeakRegion.shrink
#print axioms WeakRegion.shrink
#check closure_region
#print axioms closure_region

-- FloorProduct/Varying.lean
#print Varying.Bounded
#print Varying.Gaps
#print Varying.coord
#print Varying.LimitEstimate
#print Varying.BlockSolution
#check Varying.limit_of_minor_estimates
#print axioms Varying.limit_of_minor_estimates
#print Varying.partialProd
#print Varying.linear
#print Varying.weight
#print Varying.BoxEstimate
#print Varying.FiniteEstimate
#check Varying.column_gap
#print axioms Varying.column_gap
#check Varying.BoxEstimate.finite
#print axioms Varying.BoxEstimate.finite
#check Varying.BoxEstimate.last_scale
#print axioms Varying.BoxEstimate.last_scale
#check Varying.BoxEstimate.current_gap
#print axioms Varying.BoxEstimate.current_gap
#check Varying.positive
#print axioms Varying.positive
#check Varying.product
#print axioms Varying.product
#check Varying.coordinate_error
#print axioms Varying.coordinate_error
#check Varying.weighted_error
#print axioms Varying.weighted_error
#check Varying.transfer
#print axioms Varying.transfer
#print Varying.common
#print Varying.numerator
#check Varying.numerator_pos
#print axioms Varying.numerator_pos
#check Varying.numerator_eq
#print axioms Varying.numerator_eq
#check Varying.numerator_le
#print axioms Varying.numerator_le
#check Varying.numerator_bound
#print axioms Varying.numerator_bound
#print Varying.window
#print Varying.monomial
#check Varying.split_product
#print axioms Varying.split_product
#check Varying.cleared_linear
#print axioms Varying.cleared_linear
#print Varying.Separated
#print Varying.last
#check Varying.separated_windows
#print axioms Varying.separated_windows
#check Varying.block_costs
#print axioms Varying.block_costs
#check Varying.failing_block
#print axioms Varying.failing_block

-- Supporting analytic and geometric lemmas
#check FloorProduct.target_one
#print axioms FloorProduct.target_one
#check FloorProduct.target_top
#print axioms FloorProduct.target_top
#check FloorProduct.floors_top
#print axioms FloorProduct.floors_top
#check FloorProduct.denomProd_pos
#print axioms FloorProduct.denomProd_pos
#check FloorProduct.factor_error
#print axioms FloorProduct.factor_error
#check FloorProduct.SmallError.decay
#print axioms FloorProduct.SmallError.decay
#check FloorProduct.floor_decay
#print axioms FloorProduct.floor_decay
#check FloorProduct.Decay.summable
#print axioms FloorProduct.Decay.summable
#check FloorProduct.Decay.logs
#print axioms FloorProduct.Decay.logs
#check FloorProduct.factor_pos
#print axioms FloorProduct.factor_pos
#check FloorProduct.Decay.product
#print axioms FloorProduct.Decay.product
#check FloorProduct.Decay.stage_limit
#print axioms FloorProduct.Decay.stage_limit
#check FloorProduct.local_bound
#print axioms FloorProduct.local_bound
#check FloorProduct.tail_bound
#print axioms FloorProduct.tail_bound
#check FloorProduct.coeff_le
#print axioms FloorProduct.coeff_le
#check FloorProduct.box_le
#print axioms FloorProduct.box_le
#check FloorProduct.box_pos
#print axioms FloorProduct.box_pos
#check FloorProduct.first_stage
#print axioms FloorProduct.first_stage
#check FloorProduct.height_in_range
#print axioms FloorProduct.height_in_range
#check FloorProduct.consecutive_gap
#print axioms FloorProduct.consecutive_gap
#check FloorProduct.transcendental_of_estimates
#print axioms FloorProduct.transcendental_of_estimates
#check FloorProduct.finite_height
#print axioms FloorProduct.finite_height
#check FloorProduct.LimitEstimate.attainable
#print axioms FloorProduct.LimitEstimate.attainable
#check FloorProduct.augmented_form
#print axioms FloorProduct.augmented_form
#check FloorProduct.height_witness
#print axioms FloorProduct.height_witness
#check FloorProduct.augmented_height
#print axioms FloorProduct.augmented_height
#check FloorProduct.augmented_weight
#print axioms FloorProduct.augmented_weight
