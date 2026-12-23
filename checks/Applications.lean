module

import FloorProduct.Applications

/-! Boundary cases and an independent public-declaration audit for the applications. -/
open FloorProduct Finset Polynomial
noncomputable section

private def leftHalf : Rectangle 1 :=
  ⟨fun _ ↦ 0, fun _ ↦ 1/2, by simp, by norm_num, by norm_num⟩

private def rightHalf : Rectangle 1 :=
  ⟨fun _ ↦ 1/2, fun _ ↦ 1, by norm_num, by norm_num, by simp⟩

private theorem fract_neg_half : Int.fract (-(1/2:ℝ)) = 1/2 := by
  have h : ⌊-(1/2:ℝ)⌋ = -1 := Int.floor_eq_iff.mpr (by norm_num)
  rw [Int.fract, h]; norm_num

-- Starting at -1 puts the first point at the common boundary.
example : discrepancy (fun _ ↦ 1/2) (-1) 1 leftHalf = -(1/2) := by
  rw [discrepancy, range_one, filter_singleton]
  norm_num [Rectangle.volume, orbit, leftHalf, fract_neg_half]

example : discrepancy (fun _ ↦ 1/2) (-1) 1 rightHalf = 1/2 := by
  rw [discrepancy, range_one, filter_singleton]
  norm_num [Rectangle.volume, orbit, rightHalf, fract_neg_half]

example (N : ℕ) : discrepancy (fun _ ↦ 0) 0 N leftHalf = N/2 := by
  norm_num [discrepancy, Rectangle.volume, orbit, leftHalf]
  ring

example (N : ℕ) : cap N 0 = N := by simp [cap, distance]

example (n : ℤ) : Fourier.E n = 1 := Fourier.E_int n

example : polynomialHeight 2 (ofFn 3 ![-4, 0, 3]) = 4 := by
  rw [polynomialHeight, toFn_comp_ofFn_eq_id, height]
  exact_mod_cast (show univ.sup (fun i : Fin 3 ↦ (![-4, 0, 3] i : ℤ).natAbs) = 4 by decide)

example (t : ℝ) (w : ℝ) : PolynomialAttainable t 1 w ↔ Attainable t (consecutive 2) w :=
  polynomialAttainable_iff

example (r : Fin 2 → ℤ) (hr : Function.Injective r) (h₀ : ∀ i, r i ≠ 0) :
    ∃ k, MinGap (withZero r) k :=
  exists_min_gap (by decide) (withZero_injective hr h₀)

set_option pp.funBinderTypes true
#print polynomialHeight
#print PolynomialAttainable
#print phase
#print Separated
#print frequencies
#print Fourier.kernel
#print Fourier.indicator
#print Rectangle
#print Rectangle.volume
#print orbit
#print discrepancy
#print cap
#print spectralError
#print spacingFactor
#print smoothingConstant
#print rotation
#print DiscrepancyEstimates

#check FloorProduct.polynomialHeight_isGreatest
#print axioms FloorProduct.polynomialHeight_isGreatest

#check FloorProduct.LimitEstimate.attainable_below
#print axioms FloorProduct.LimitEstimate.attainable_below

#check FloorProduct.polynomialAttainable_iff
#print axioms FloorProduct.polynomialAttainable_iff

#check FloorProduct.LimitEstimate.polynomial_exponent
#print axioms FloorProduct.LimitEstimate.polynomial_exponent

#check FloorProduct.perturbation_exponent
#print axioms FloorProduct.perturbation_exponent

#check FloorProduct.perturbation_transcendental
#print axioms FloorProduct.perturbation_transcendental

#check FloorProduct.SmallError.tendsto_atTop
#print axioms FloorProduct.SmallError.tendsto_atTop

#check FloorProduct.perturbation_separation
#print axioms FloorProduct.perturbation_separation

#check FloorProduct.mem_frequencies
#print axioms FloorProduct.mem_frequencies

#check FloorProduct.zero_mem_frequencies
#print axioms FloorProduct.zero_mem_frequencies

#check FloorProduct.card_frequencies
#print axioms FloorProduct.card_frequencies

#check FloorProduct.Separated.positive
#print axioms FloorProduct.Separated.positive

#check FloorProduct.spacing
#print axioms FloorProduct.spacing

#check FloorProduct.Fourier.E_add
#print axioms FloorProduct.Fourier.E_add

#check FloorProduct.Fourier.E_sum
#print axioms FloorProduct.Fourier.E_sum

#check FloorProduct.Fourier.E_zero
#print axioms FloorProduct.Fourier.E_zero

#check FloorProduct.Fourier.E_int
#print axioms FloorProduct.Fourier.E_int

#check FloorProduct.Fourier.norm_E
#print axioms FloorProduct.Fourier.norm_E

#check FloorProduct.Fourier.E_neg
#print axioms FloorProduct.Fourier.E_neg

#check FloorProduct.Fourier.E_sub_int
#print axioms FloorProduct.Fourier.E_sub_int

#check FloorProduct.Fourier.E_lower
#print axioms FloorProduct.Fourier.E_lower

#check FloorProduct.Fourier.geom_zero
#print axioms FloorProduct.Fourier.geom_zero

#check FloorProduct.Fourier.geom_identity
#print axioms FloorProduct.Fourier.geom_identity

#check FloorProduct.Fourier.geom_trivial
#print axioms FloorProduct.Fourier.geom_trivial

#check FloorProduct.Fourier.geom_bound
#print axioms FloorProduct.Fourier.geom_bound

#check FloorProduct.Fourier.geom_grid
#print axioms FloorProduct.Fourier.geom_grid

#check FloorProduct.Fourier.square_mass
#print axioms FloorProduct.Fourier.square_mass

#check FloorProduct.Fourier.kernel_poly
#print axioms FloorProduct.Fourier.kernel_poly

#check FloorProduct.Fourier.grid_spectrum
#print axioms FloorProduct.Fourier.grid_spectrum

#check FloorProduct.Fourier.grid_normalization
#print axioms FloorProduct.Fourier.grid_normalization

#check FloorProduct.Fourier.grid_tail
#print axioms FloorProduct.Fourier.grid_tail

#check FloorProduct.Fourier.indicator_mem
#print axioms FloorProduct.Fourier.indicator_mem

#check FloorProduct.Fourier.interval_upper
#print axioms FloorProduct.Fourier.interval_upper

#check FloorProduct.Fourier.interval_lower
#print axioms FloorProduct.Fourier.interval_lower

#check FloorProduct.discrepancy_trivial
#print axioms FloorProduct.discrepancy_trivial

#check FloorProduct.Fourier.trig_error
#print axioms FloorProduct.Fourier.trig_error

#check FloorProduct.grid_smoothing
#print axioms FloorProduct.grid_smoothing

#check FloorProduct.smoothingConstant_pos
#print axioms FloorProduct.smoothingConstant_pos

#check FloorProduct.smoothing
#print axioms FloorProduct.smoothing

#check FloorProduct.spectralError_le
#print axioms FloorProduct.spectralError_le

#check FloorProduct.discrepancy_le
#print axioms FloorProduct.discrepancy_le

#check FloorProduct.spacingFactor_le
#print axioms FloorProduct.spacingFactor_le

#check FloorProduct.spacing_log
#print axioms FloorProduct.spacing_log

#check FloorProduct.discrepancy_scale
#print axioms FloorProduct.discrepancy_scale

#check FloorProduct.finite_discrepancy
#print axioms FloorProduct.finite_discrepancy

#check FloorProduct.limit_discrepancy
#print axioms FloorProduct.limit_discrepancy

#check FloorProduct.perturbation_discrepancy
#print axioms FloorProduct.perturbation_discrepancy

#check FloorProduct.BoxEstimate.discrepancy
#print axioms FloorProduct.BoxEstimate.discrepancy

#check FloorProduct.BoxEstimate.polynomial_exponent
#print axioms FloorProduct.BoxEstimate.polynomial_exponent

#check FloorProduct.transcendental_of_box_estimates
#print axioms FloorProduct.transcendental_of_box_estimates

#check FloorProduct.floors_small_error
#print axioms FloorProduct.floors_small_error

#check FloorProduct.floor_discrepancy
#print axioms FloorProduct.floor_discrepancy

#check FloorProduct.LimitEstimate.type_one
#print axioms FloorProduct.LimitEstimate.type_one

#check FloorProduct.exists_min_gap
#print axioms FloorProduct.exists_min_gap

#check FloorProduct.withZero_injective
#print axioms FloorProduct.withZero_injective

#check FloorProduct.limit_of_box_estimates
#print axioms FloorProduct.limit_of_box_estimates

#check FloorProduct.discrepancy_of_box_estimates
#print axioms FloorProduct.discrepancy_of_box_estimates
