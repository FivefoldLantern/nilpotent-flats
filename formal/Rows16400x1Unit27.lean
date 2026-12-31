import OffsetCore
import Dir16400x1

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part16400x1b38 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b38 : table 16400 (((values j16400x1).drop 304).take 8) = part16400x1b38 := by decide +kernel
#print axioms check_part16400x1b38
def part16400x1b39 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b39 : table 16400 (((values j16400x1).drop 312).take 8) = part16400x1b39 := by decide +kernel
#print axioms check_part16400x1b39
def part16400x1b40 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b40 : table 16400 (((values j16400x1).drop 320).take 8) = part16400x1b40 := by decide +kernel
#print axioms check_part16400x1b40
def part16400x1b41 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b41 : table 16400 (((values j16400x1).drop 328).take 8) = part16400x1b41 := by decide +kernel
#print axioms check_part16400x1b41
end Five.Test.Offsets
