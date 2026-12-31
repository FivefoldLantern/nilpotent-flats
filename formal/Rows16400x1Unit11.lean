import OffsetCore
import Dir16400x1

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part16400x1b9 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b9 : table 16400 (((values j16400x1).drop 72).take 8) = part16400x1b9 := by decide +kernel
#print axioms check_part16400x1b9
def part16400x1b10 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b10 : table 16400 (((values j16400x1).drop 80).take 8) = part16400x1b10 := by decide +kernel
#print axioms check_part16400x1b10
def part16400x1b11 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b11 : table 16400 (((values j16400x1).drop 88).take 8) = part16400x1b11 := by decide +kernel
#print axioms check_part16400x1b11
def part16400x1b12 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b12 : table 16400 (((values j16400x1).drop 96).take 8) = part16400x1b12 := by decide +kernel
#print axioms check_part16400x1b12
end Five.Test.Offsets
