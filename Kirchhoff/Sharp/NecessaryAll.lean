module

public import Kirchhoff.Sharp.NecessaryClipped
public import Kirchhoff.Sharp.NecessaryDerivative
public import Kirchhoff.Sharp.NecessaryDistortion
public import Kirchhoff.Sharp.NecessaryGaps
public import Kirchhoff.Sharp.NecessarySpectrum
public import Kirchhoff.Sharp.NecessaryVirialExcursion

/-!
# Necessary rates, spectral restrictions and terminal behavior

This module gathers the general spectral clocks, the power-logarithmic
rates, the bounds using the energy defect, the transfer of radii, the
stiffness estimates and the endpoint displacement derivative.
-/

namespace Kirchhoff.Sharp

#print axioms envelope_clock
#print axioms necessary_rates
#print axioms TracePair.critical_rates
#print axioms critical_integral_escape
#print axioms support_radius
#print axioms gaps_force_growth
#print axioms TracePair.radius_transfer
#print axioms TracePair.critical_mean_oscillation
#print axioms TracePair.radius_transfer_mean
#print axioms TracePair.virial_uniform
#print axioms TracePair.virial_average
#print axioms TracePair.initial_crossings
#print axioms TracePair.strong_left_derivative

end Kirchhoff.Sharp
