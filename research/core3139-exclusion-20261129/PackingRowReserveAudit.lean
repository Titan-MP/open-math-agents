import PackingRowReserve
import AstraLowHeightThree
open Core3139PackingRow Core3139LowFrontier
#print axioms raised_model
#print axioms small_donor_root
#print axioms heavy_floor
#print axioms heavy_small_donor
#print axioms heavy_donor
#print axioms reserved_family
#print axioms heavy_reserved_packing
example : heavyPath ∈ height3with31Paths := by decide +kernel
