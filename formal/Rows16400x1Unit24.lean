import OffsetCore
import Dir16400x1

namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
def part16400x1b26 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b26 : table 16400 (((values j16400x1).drop 208).take 8) = part16400x1b26 := by decide +kernel
#print axioms check_part16400x1b26
def part16400x1b27 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b27 : table 16400 (((values j16400x1).drop 216).take 8) = part16400x1b27 := by decide +kernel
#print axioms check_part16400x1b27
def part16400x1b28 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b28 : table 16400 (((values j16400x1).drop 224).take 8) = part16400x1b28 := by decide +kernel
#print axioms check_part16400x1b28
def part16400x1b29 : List Result := [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
theorem check_part16400x1b29 : table 16400 (((values j16400x1).drop 232).take 8) = part16400x1b29 := by decide +kernel
#print axioms check_part16400x1b29
end Five.Test.Offsets
