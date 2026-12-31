import G29TrimControls

namespace P30.G29Trim
open SimpleGraph MulAction Orbit

#check recovery
#print axioms recovery
#print equations stage
#print axioms stage.eq_1
#print axioms stage.eq_2
#print stage
#print Trace
#check live_iff
#check step
#check terminates
#check last_edge
#check appendix
#check Controls.three
#check Controls.two
#print axioms stage
#print axioms Trace
#print axioms live_iff
#print axioms step
#print axioms terminates
#print axioms last_edge
#print axioms appendix
#print axioms Controls.three
#print axioms Controls.two

#check central_parent_eq
#check tree_eq_of_parent_eq
#check edgeCode_card
#check centre_count
#check unrooted_power
end P30.G29Trim
