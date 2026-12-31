import Rows16912x0
import Rows16912x1
import Rows16912x2
import Rows16912x3
import Rows16912x4
import Rows16912x5
import Rows16912x6
import Rows16912x7
import Rows16912x8
import Rows16912x9
import Rows16912x10
import Rows16912x11
import Rows16912x12
import Rows16912x13
import Rows16912x14
import Rows16912x15
import Rows16912x16
import Rows16912x17
import Rows528x0
import Rows528x1
import Rows528x2
import Rows528x3
import Rows528x4
import Rows528x5
import Rows528x6
import Rows528x7
import Rows528x8
import Rows528x9
import Rows528x10
import Rows528x11
import Rows528x12
import Rows528x13
import Rows16400x0
import Rows16400x1
import Rows16400x2
namespace Five.Test.Offsets
open Marked
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

def aggregated := (List.range 12).map fun i =>
  [part16912x0b0, part16912x0b1, part16912x0b2, part16912x0b3, part16912x0b4, part16912x0b5, part16912x0b6, part16912x0b7, part16912x0b8, part16912x0b9, part16912x0b10, part16912x0b11, part16912x0b12, part16912x0b13, part16912x0b14, part16912x1b0, part16912x1b1, part16912x1b2, part16912x1b3, part16912x1b4, part16912x1b5, part16912x1b6, part16912x1b7, part16912x1b8, part16912x1b9, part16912x2b0, part16912x2b1, part16912x2b2, part16912x2b3, part16912x2b4, part16912x2b5, part16912x2b6, part16912x2b7, part16912x3b0, part16912x3b1, part16912x3b2, part16912x3b3, part16912x3b4, part16912x3b5, part16912x3b6, part16912x3b7, part16912x3b8, part16912x3b9, part16912x3b10, part16912x3b11, part16912x4b0, part16912x4b1, part16912x5b0, part16912x6b0, part16912x7b0, part16912x7b1, part16912x8b0, part16912x8b1, part16912x8b2, part16912x8b3, part16912x8b4, part16912x8b5, part16912x8b6, part16912x8b7, part16912x8b8, part16912x8b9, part16912x8b10, part16912x9b0, part16912x9b1, part16912x9b2, part16912x9b3, part16912x9b4, part16912x9b5, part16912x9b6, part16912x10b0, part16912x11b0, part16912x12b0, part16912x12b1, part16912x12b2, part16912x12b3, part16912x12b4, part16912x12b5, part16912x12b6, part16912x12b7, part16912x12b8, part16912x12b9, part16912x12b10, part16912x12b11, part16912x12b12, part16912x12b13, part16912x12b14, part16912x12b15, part16912x13b0, part16912x13b1, part16912x13b2, part16912x13b3, part16912x13b4, part16912x13b5, part16912x13b6, part16912x13b7, part16912x13b8, part16912x13b9, part16912x13b10, part16912x13b11, part16912x13b12, part16912x13b13, part16912x13b14, part16912x13b15, part16912x14b0, part16912x15b0, part16912x15b1, part16912x15b2, part16912x15b3, part16912x15b4, part16912x15b5, part16912x15b6, part16912x15b7, part16912x15b8, part16912x15b9, part16912x15b10, part16912x15b11, part16912x15b12, part16912x15b13, part16912x15b14, part16912x15b15, part16912x15b16, part16912x15b17, part16912x15b18, part16912x15b19, part16912x15b20, part16912x15b21, part16912x15b22, part16912x15b23, part16912x15b24, part16912x15b25, part16912x15b26, part16912x15b27, part16912x15b28, part16912x15b29, part16912x15b30, part16912x15b31, part16912x15b32, part16912x15b33, part16912x15b34, part16912x15b35, part16912x15b36, part16912x15b37, part16912x15b38, part16912x15b39, part16912x15b40, part16912x15b41, part16912x15b42, part16912x15b43, part16912x15b44, part16912x16b0, part16912x16b1, part16912x16b2, part16912x16b3, part16912x16b4, part16912x16b5, part16912x16b6, part16912x16b7, part16912x16b8, part16912x16b9, part16912x16b10, part16912x16b11, part16912x16b12, part16912x17b0, part16912x17b1, part16912x17b2, part16912x17b3, part16912x17b4, part16912x17b5, part16912x17b6, part16912x17b7, part16912x17b8, part16912x17b9, part16912x17b10, part16912x17b11, part16912x17b12, part16912x17b13, part528x0b0, part528x0b1, part528x0b2, part528x0b3, part528x0b4, part528x0b5, part528x0b6, part528x0b7, part528x0b8, part528x0b9, part528x0b10, part528x0b11, part528x0b12, part528x1b0, part528x1b1, part528x1b2, part528x1b3, part528x1b4, part528x1b5, part528x1b6, part528x1b7, part528x1b8, part528x1b9, part528x1b10, part528x1b11, part528x1b12, part528x1b13, part528x1b14, part528x2b0, part528x2b1, part528x2b2, part528x2b3, part528x2b4, part528x2b5, part528x2b6, part528x3b0, part528x3b1, part528x3b2, part528x3b3, part528x3b4, part528x3b5, part528x3b6, part528x3b7, part528x3b8, part528x3b9, part528x3b10, part528x3b11, part528x3b12, part528x3b13, part528x3b14, part528x3b15, part528x4b0, part528x4b1, part528x4b2, part528x4b3, part528x4b4, part528x4b5, part528x4b6, part528x4b7, part528x4b8, part528x4b9, part528x4b10, part528x4b11, part528x5b0, part528x5b1, part528x5b2, part528x5b3, part528x5b4, part528x5b5, part528x5b6, part528x5b7, part528x5b8, part528x5b9, part528x5b10, part528x5b11, part528x5b12, part528x5b13, part528x5b14, part528x5b15, part528x6b0, part528x6b1, part528x6b2, part528x6b3, part528x6b4, part528x6b5, part528x6b6, part528x6b7, part528x6b8, part528x6b9, part528x6b10, part528x6b11, part528x6b12, part528x7b0, part528x7b1, part528x7b2, part528x7b3, part528x7b4, part528x7b5, part528x7b6, part528x7b7, part528x7b8, part528x7b9, part528x7b10, part528x7b11, part528x7b12, part528x7b13, part528x7b14, part528x7b15, part528x7b16, part528x7b17, part528x7b18, part528x7b19, part528x7b20, part528x7b21, part528x7b22, part528x7b23, part528x8b0, part528x8b1, part528x8b2, part528x8b3, part528x8b4, part528x8b5, part528x8b6, part528x8b7, part528x8b8, part528x8b9, part528x8b10, part528x8b11, part528x8b12, part528x9b0, part528x9b1, part528x9b2, part528x9b3, part528x9b4, part528x9b5, part528x9b6, part528x9b7, part528x9b8, part528x9b9, part528x9b10, part528x9b11, part528x9b12, part528x9b13, part528x9b14, part528x9b15, part528x10b0, part528x10b1, part528x10b2, part528x10b3, part528x10b4, part528x10b5, part528x10b6, part528x10b7, part528x10b8, part528x10b9, part528x10b10, part528x10b11, part528x10b12, part528x10b13, part528x11b0, part528x11b1, part528x11b2, part528x11b3, part528x11b4, part528x11b5, part528x11b6, part528x11b7, part528x11b8, part528x11b9, part528x11b10, part528x11b11, part528x12b0, part528x12b1, part528x12b2, part528x12b3, part528x13b0, part528x13b1, part16400x0b0, part16400x0b1, part16400x0b2, part16400x0b3, part16400x0b4, part16400x0b5, part16400x0b6, part16400x0b7, part16400x0b8, part16400x0b9, part16400x0b10, part16400x0b11, part16400x0b12, part16400x1b0, part16400x1b1, part16400x1b2, part16400x1b3, part16400x1b4, part16400x1b5, part16400x1b6, part16400x1b7, part16400x1b8, part16400x1b9, part16400x1b10, part16400x1b11, part16400x1b12, part16400x1b13, part16400x1b14, part16400x1b15, part16400x1b16, part16400x1b17, part16400x1b18, part16400x1b19, part16400x1b20, part16400x1b21, part16400x1b22, part16400x1b23, part16400x1b24, part16400x1b25, part16400x1b26, part16400x1b27, part16400x1b28, part16400x1b29, part16400x1b30, part16400x1b31, part16400x1b32, part16400x1b33, part16400x1b34, part16400x1b35, part16400x1b36, part16400x1b37, part16400x1b38, part16400x1b39, part16400x1b40, part16400x1b41, part16400x1b42, part16400x1b43, part16400x1b44, part16400x2b0, part16400x2b1, part16400x2b2, part16400x2b3, part16400x2b4, part16400x2b5, part16400x2b6, part16400x2b7, part16400x2b8, part16400x2b9, part16400x2b10, part16400x2b11, part16400x2b12].foldl (fun s part => plus s (part[i]?.getD (0,0,0))) (0,0,0)

theorem offsets : aggregated = [(0,0,0),(0,0,0),(488,40,0),(96,84,0),(148,0,0),(48,0,0),(96,48,0),(388,388,0),(32,0,0),(0,0,0),(32,32,0),(0,0,0)] := by decide +kernel
theorem sum_offsets : aggregated.foldl plus (0,0,0) = (1328,592,0) := by decide +kernel
#print axioms offsets
#print axioms sum_offsets
end Five.Test.Offsets
