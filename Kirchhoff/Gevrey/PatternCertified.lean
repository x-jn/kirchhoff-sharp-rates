module

public import Kirchhoff.Gevrey.PatternExist
public import Kirchhoff.CertifiedConnections

@[expose] public section

/-!
# The certified four-edge pattern at the fixed energy
-/

noncomputable section
namespace Kirchhoff.Gevrey

open Set

theorem supply : Supply (1/2000) (1001/2000) := by
  obtain ⟨_, _, h⟩ := Slow.Chain.Pattern.certified_connections
  obtain ⟨ε, _, _, _, D, _, _, M, N, _, _, _, hf, _⟩ := h.exists
  exact supply_of_nominal D.choices.below (by norm_num [Set.mem_Ioc]) (by norm_num [Set.mem_Ioc])
    D.choices.grows one_pos (by norm_num) M.returnsOn N hf M.isOpen
    D.choices.endpoint_nonzero (M.endpoint_block D)

end Kirchhoff.Gevrey
