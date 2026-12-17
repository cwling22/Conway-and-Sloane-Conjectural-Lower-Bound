import P285Conclusion
import P285Thinning
import P285Reward
import P285Rays
import P285Witness

/-! Inspect the unconditional lemmas and the two separate inputs to the
    strict three-dimensional comparison. -/

open ConwaySloane ConwaySloane.Paper285

#check benchmark_bounds
#check kernel_energy
#check local_to_uniform
#print GeometricEstimate
#print RegionalData
#print RadialGrid
#print Radial.Piece.Valid
#check coefficient_of_estimates
#check strict_of_estimates
#check assignment_of_estimates

example (geo : GeometricEstimate) (grid : RadialGrid paperProfile) :
    lowerBound 3 < G 3 := by
  obtain ⟨hl, hr⟩ := strict_of_estimates geo grid
  linarith

#print axioms benchmark_bounds
#print axioms G_eq_iInf_periodicQ
#print axioms Knots.certificate
#print axioms profile_bounds
#print axioms volume_lens
#print axioms sum_radial_short_volume_le
#print axioms exists_thinning
#print axioms Thinning.periodic_witness
#print axioms Radial.reward_eq
#print axioms F_pos_iff
#print axioms g_split
#print axioms short_ray_average
#print axioms witness_short_excess
#print axioms packing_six
#print axioms ShortBand.pair_integral
#print axioms sum_shortCharge_le
#print axioms sum_radial_short_le
#print axioms shifted_region_saving_pe
#print axioms interpolate_side_bound
#print axioms Qk_succ
#print axioms Q_pos
#print axioms P_neg
#print axioms radial_comparison
#print axioms f_schwartz
#print axioms fourier_f
#print axioms fhat_positive
#print axioms schwartz_poisson
#print axioms kernel_poisson
#print axioms kernel_energy
#print axioms density_bound
#print axioms uniform_bound
#print axioms local_to_uniform
#print axioms coefficient_of_estimates
#print axioms strict_of_estimates
#print axioms conjectureThree_of_estimates
#print axioms budget_of_estimates
#print axioms assignment_of_estimates
