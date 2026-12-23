module

import ProfileBound

open FloorProduct

-- The actual cost, order and degree in Proposition 4.1.
#print Profile
#print BlockCosts
#print Geometry.system
#print Geometry.arrayDegree
#print Geometry.orderAt
#print MinorSystem.weight
#print MinorSystem.gap

#check Geometry.profile_bound
#print axioms Geometry.profile_bound

-- Specializations for both products.
#print regular
#check Geometry.regular_bound
#print axioms Geometry.regular_bound

#print Varying.profile
#print Varying.Separated
#check Geometry.varying_bound
#print axioms Geometry.varying_bound
