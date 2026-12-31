import OffsetCore
import Dir16400x1

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part16400x1b1 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b1 : table 16400 (((values j16400x1).drop 8).take 8) = part16400x1b1 := by decide +kernel
#print axioms check_part16400x1b1
def part16400x1b2 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b2 : table 16400 (((values j16400x1).drop 16).take 8) = part16400x1b2 := by decide +kernel
#print axioms check_part16400x1b2
def part16400x1b3 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b3 : table 16400 (((values j16400x1).drop 24).take 8) = part16400x1b3 := by decide +kernel
#print axioms check_part16400x1b3
def part16400x1b4 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b4 : table 16400 (((values j16400x1).drop 32).take 8) = part16400x1b4 := by decide +kernel
#print axioms check_part16400x1b4
end Five.Test.Offsets
