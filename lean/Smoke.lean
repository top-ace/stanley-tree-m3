import Mathlib
open Polynomial
example : (X : Polynomial ℚ).Monic := monic_X
example : (X : Polynomial ℚ).natDegree = 1 := natDegree_X
#print axioms Polynomial.monic_X
