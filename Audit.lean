import XorDiamonds

/-! A fresh consumer of the built library, with the original statement,
its witness term, the composition milestones and the dependency audit. -/
open XorDiamonds

#print XorDiamonds.ComponentSubstitution
#print XorDiamonds.component_substitution
#print XorDiamonds.exact_substitution
#check (XorDiamonds.component_substitution : XorDiamonds.ComponentSubstitution)

#print axioms XorDiamonds.leastScale
#print axioms XorDiamonds.Scale.order
#print axioms XorDiamonds.Patch.rectangle_check
#print axioms XorDiamonds.Patch.extra_representatives
#print axioms XorDiamonds.Patch.extra_corrections
#print axioms XorDiamonds.Patch.no_merger
#print axioms XorDiamonds.Patch.inherited_exact
#print axioms XorDiamonds.Patch.pixel_owner
#print axioms XorDiamonds.Patch.edge_owner
#print axioms XorDiamonds.Patch.square_owner
#print axioms XorDiamonds.Patch.pixel_partition
#print axioms XorDiamonds.Patch.edge_partition
#print axioms XorDiamonds.Patch.square_partition
#print axioms XorDiamonds.Patch.incidence_totals
#print axioms XorDiamonds.Patch.inherited_balance
#print axioms XorDiamonds.Patch.inherited_counts
#print axioms XorDiamonds.compose_counts
#print axioms XorDiamonds.exact_substitution
#print axioms XorDiamonds.component_substitution
