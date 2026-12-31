import OffsetCore
import Dir16400x1

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part16400x1b22 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b22 : table 16400 (((values j16400x1).drop 176).take 8) = part16400x1b22 := by decide +kernel
#print axioms check_part16400x1b22
def part16400x1b23 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b23 : table 16400 (((values j16400x1).drop 184).take 8) = part16400x1b23 := by decide +kernel
#print axioms check_part16400x1b23
def part16400x1b24 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b24 : table 16400 (((values j16400x1).drop 192).take 8) = part16400x1b24 := by decide +kernel
#print axioms check_part16400x1b24
def part16400x1b25 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b25 : table 16400 (((values j16400x1).drop 200).take 8) = part16400x1b25 := by decide +kernel
#print axioms check_part16400x1b25
end Five.Test.Offsets
