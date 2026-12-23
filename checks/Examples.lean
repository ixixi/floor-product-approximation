module

import FloorProduct

open FloorProduct Finset

-- The first three exact stages for A = 3/2. The first denominator is empty.
private theorem p0 : floors (3/2) 0 = 3 := by
  rw [floors, Nat.floor_eq_iff (by norm_num [target, exponent])]
  norm_num [target, exponent]

private theorem p1 : floors (3/2) 1 = 38 := by
  rw [floors, Nat.floor_eq_iff (by norm_num [target, exponent])]
  norm_num [target, exponent]

private theorem p2 : floors (3/2) 2 = 56815 := by
  rw [floors, Nat.floor_eq_iff (by norm_num [target, exponent])]
  norm_num [target, exponent]

example : stage (floors (3/2)) 0 = 3 := by
  norm_num [stage, denomProd, p0]

example : stage (floors (3/2)) 1 = 38 / 9 := by
  norm_num [stage, denomProd, p0, p1]

example : stage (floors (3/2)) 2 = 56815 / 12996 := by
  norm_num [stage, denomProd, prod_range_succ, p0, p1, p2]

-- The boundary relation at stage 2 and the distinct height and product weights.
example : form ![0,1] ![-38,9] (stage (floors (3/2)) 1) = 0 := by
  norm_num [form, Fin.sum_univ_succ, stage, denomProd, p0, p1]

example : MinGap ![-1,0,8] 1 := by unfold MinGap; decide

example : height ![-4,0,3] = 4 ∧ box ![-4,0,3] = 12 := by
  constructor
  · unfold height
    exact_mod_cast (show (univ.sup fun i ↦ (![-4,0,3] i : ℤ).natAbs) = 4 by decide)
  · norm_num [box, Fin.prod_univ_succ]

example : form ![-1,0,8] ![-4,0,3] 2 = 766 := by
  norm_num [form, Fin.sum_univ_succ]
