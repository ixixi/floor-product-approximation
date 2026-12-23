module

import VaryingResult

open FloorProduct
#print Varying.Gaps
#print Varying.Separated
#print Varying.BoxEstimate
#print Varying.FiniteEstimate
#print Varying.LimitEstimate
#check Varying.estimates
#print axioms Varying.estimates
#print axioms Varying.select_block
#print axioms regular_value
#print axioms varying_value
#check Varying.all_estimates
#print axioms Varying.all_estimates
#check Varying.box_estimates
#print axioms Varying.box_estimates
#check Varying.last_box
#print axioms Varying.last_box
#check Varying.last_gap
#print axioms Varying.last_gap

-- A genuine change of order at every successive factor.
example (A : FloorRigidity.Base) {T : ℕ → ℕ}
    (hT : ∀ n, 0 < T n) (ht : SmallError ((A.a : ℝ) / A.b) T) :
    let u := fun (i : Fin 2) (n : ℕ) ↦ if n % 2 = 0 then 2 * (i.val : ℤ) else -2 * i.val
    Varying.BoxEstimate ((A.a : ℝ) / A.b) T u := by
  dsimp only
  refine Varying.box_estimates A hT ht le_rfl ?_ ?_
  · refine ⟨2, fun i n ↦ ?_⟩
    dsimp only
    split <;> omega
  · apply Filter.Eventually.of_forall
    intro n i j h
    dsimp only
    split
    · have hu := le_abs_self (2 * (i.val : ℤ) - 2 * j.val)
      have hv := neg_le_abs (2 * (i.val : ℤ) - 2 * j.val)
      omega
    · have hu := le_abs_self (-2 * (i.val : ℤ) - -2 * j.val)
      have hv := neg_le_abs (-2 * (i.val : ℤ) - -2 * j.val)
      omega
