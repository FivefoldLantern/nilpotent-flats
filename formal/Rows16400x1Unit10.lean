import OffsetCore
import Dir16400x1

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part16400x1b5 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b5 : table 16400 (((values j16400x1).drop 40).take 8) = part16400x1b5 := by decide +kernel
#print axioms check_part16400x1b5
def part16400x1b6 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b6 : table 16400 (((values j16400x1).drop 48).take 8) = part16400x1b6 := by decide +kernel
#print axioms check_part16400x1b6
def part16400x1b7 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b7 : table 16400 (((values j16400x1).drop 56).take 8) = part16400x1b7 := by decide +kernel
#print axioms check_part16400x1b7
def part16400x1b8 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b8 : table 16400 (((values j16400x1).drop 64).take 8) = part16400x1b8 := by decide +kernel
#print axioms check_part16400x1b8
end Five.Test.Offsets
