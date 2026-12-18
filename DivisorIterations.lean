import DivisorIterations.Reduction
import DivisorIterations.Sieve
import DivisorIterations.Heavy

/-! Review entry points. The mean results explicitly require LocalDistribution. -/
#print EK.LocalDistribution
#print EK.MeanConjecture
#check EK.mean_of_local
#check EK.real_mean_error_of_local
#check EK.real_mean_of_local
#check EK.moments_of_local

#print axioms EK.first_hit
#print axioms EK.K_two_steps
#print axioms EK.pair_identity
#print axioms EK.square_split
#print axioms EK.L_spec
#print axioms EK.sieve_inversion
#print axioms EK.sieveWeight_bound
#print axioms EK.sieve_main_term
#print axioms EK.cover_push
#print axioms EK.pair_contraction
#print axioms EK.worst_uniform
#print axioms EK.omega_window
#print axioms EK.large_square_bound
#print axioms EK.final_scale
#print axioms EK.iterate_excess
#print axioms EK.moments_of_local
#print axioms EK.mean_of_local
#print axioms EK.real_mean_error_of_local
#print axioms EK.real_mean_of_local
#print axioms EK.split_preimage
#print axioms EK.inverse_count
#print axioms EK.heavy_preimage
#print axioms EK.perturbed_lower
#print axioms EK.perturbed_upper
#print axioms EK.choose_peak
