import OffsetCore
import Dir16400x1

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part16400x1b13 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b13 : table 16400 (((values j16400x1).drop 104).take 8) = part16400x1b13 := by decide +kernel
#print axioms check_part16400x1b13
def part16400x1b14 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b14 : table 16400 (((values j16400x1).drop 112).take 8) = part16400x1b14 := by decide +kernel
#print axioms check_part16400x1b14
def part16400x1b15 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b15 : table 16400 (((values j16400x1).drop 120).take 8) = part16400x1b15 := by decide +kernel
#print axioms check_part16400x1b15
def part16400x1b16 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b16 : table 16400 (((values j16400x1).drop 128).take 8) = part16400x1b16 := by decide +kernel
#print axioms check_part16400x1b16
end Five.Test.Offsets
