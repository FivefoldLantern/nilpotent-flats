import OffsetCore
import Dir16400x1

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part16400x1b30 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b30 : table 16400 (((values j16400x1).drop 240).take 8) = part16400x1b30 := by decide +kernel
#print axioms check_part16400x1b30
def part16400x1b31 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b31 : table 16400 (((values j16400x1).drop 248).take 8) = part16400x1b31 := by decide +kernel
#print axioms check_part16400x1b31
def part16400x1b32 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b32 : table 16400 (((values j16400x1).drop 256).take 8) = part16400x1b32 := by decide +kernel
#print axioms check_part16400x1b32
def part16400x1b33 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b33 : table 16400 (((values j16400x1).drop 264).take 8) = part16400x1b33 := by decide +kernel
#print axioms check_part16400x1b33
end Five.Test.Offsets
