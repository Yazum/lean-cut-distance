import Papers.CutDistanceRounding.Blowup
import Papers.CutDistanceRounding.DualMaxima
import Papers.CutDistanceRounding.MatrixFactor
import Papers.CutDistanceRounding.MomentBound
import Papers.CutDistanceRounding.RationalGuarantee
import Papers.CutDistanceRounding.RowTheorem
import Papers.CutDistanceRounding.SharpLower

/-!
# Fractional and Permutation Cut Distances

The main results and the principal intermediate statements are inspected
here. The executable selector uses finite enumeration. No complexity
statement is made in this development.
-/

open CutDistanceRounding

#check CutDistanceRounding.Algorithm.weighted
#print axioms CutDistanceRounding.Algorithm.weighted
#check CutDistanceRounding.given_coupling
#print axioms CutDistanceRounding.given_coupling
#check CutDistanceRounding.zero_cost
#print axioms CutDistanceRounding.zero_cost
#check CutDistanceRounding.simple_step_comparison
#print axioms CutDistanceRounding.simple_step_comparison
#check CutDistanceRounding.fr_blowups
#print axioms CutDistanceRounding.fr_blowups
#check CutDistanceRounding.electrical_pairing
#print axioms CutDistanceRounding.electrical_pairing
#check CutDistanceRounding.Pairing.energy_iff
#print axioms CutDistanceRounding.Pairing.energy_iff
#check CutDistanceRounding.optimal_constants
#print axioms CutDistanceRounding.optimal_constants
#check CutDistanceRounding.simple_supremum
#print axioms CutDistanceRounding.simple_supremum
#check CutDistanceRounding.above
#print axioms CutDistanceRounding.above
#check CutDistanceRounding.Algorithm.deterministic
#print axioms CutDistanceRounding.Algorithm.deterministic
#check CutDistanceRounding.Network.dual_maxima
#print axioms CutDistanceRounding.Network.dual_maxima
#check CutDistanceRounding.stable_capacity
#print axioms CutDistanceRounding.stable_capacity
#check CutDistanceRounding.resistance_bound
#print axioms CutDistanceRounding.resistance_bound
#check CutDistanceRounding.VectorSystem.barrier
#print axioms CutDistanceRounding.VectorSystem.barrier
#check CutDistanceRounding.SameSupport.strong
#print axioms CutDistanceRounding.SameSupport.strong
#check CutDistanceRounding.matrix_factor
#print axioms CutDistanceRounding.matrix_factor
#check CutDistanceRounding.row_matching
#print axioms CutDistanceRounding.row_matching
#check CutDistanceRounding.Network.binary_cuts
#print axioms CutDistanceRounding.Network.binary_cuts
#check CutDistanceRounding.Binary.compare_moments
#print axioms CutDistanceRounding.Binary.compare_moments
#check CutDistanceRounding.Pairing.reverse
#print axioms CutDistanceRounding.Pairing.reverse
#check CutDistanceRounding.Triple.family
#print axioms CutDistanceRounding.Triple.family
#check CutDistanceRounding.SDP.cube_weights
#print axioms CutDistanceRounding.SDP.cube_weights
