import FibRun.Hamilton.CutOrder
import FibRun.Hamilton.BOrder

namespace FibRun.Hamilton.Schedule

/-- Every cut in the abstract connected splice is an actual edge of the literal
BKV list, with the orientation and complete order prescribed by the splice. -/
theorem spatial_in_Z (q : ℕ) :
    ((spatial q).map (Prod.map (word q) (word q))).Sublist
      ((Z (15+3*q)).zip (Z (15+3*q)).tail) :=
  CutBlocks.assemble_order q (CutBlocks.b_asc_occurs q) (CutBlocks.b_desc_occurs q)

end FibRun.Hamilton.Schedule
