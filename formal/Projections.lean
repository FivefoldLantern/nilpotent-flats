import Dir16912x0
import Dir16912x1
import Dir16912x2
import Dir16912x3
import Dir16912x4
import Dir16912x5
import Dir16912x6
import Dir16912x7
import Dir16912x8
import Dir16912x9
import Dir16912x10
import Dir16912x11
import Dir16912x12
import Dir16912x13
import Dir16912x14
import Dir16912x15
import Dir16912x16
import Dir16912x17
import Dir528x0
import Dir528x1
import Dir528x2
import Dir528x3
import Dir528x4
import Dir528x5
import Dir528x6
import Dir528x7
import Dir528x8
import Dir528x9
import Dir528x10
import Dir528x11
import Dir528x12
import Dir528x13
import Dir16400x0
import Dir16400x1
import Dir16400x2
namespace Five.Test.Marked
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false
theorem chain16912 : first16912 = from16912x0 ∧ to16912x0 = from16912x1 ∧ to16912x1 = from16912x2 ∧ to16912x2 = from16912x3 ∧ to16912x3 = from16912x4 ∧ to16912x4 = from16912x5 ∧ to16912x5 = from16912x6 ∧ to16912x6 = from16912x7 ∧ to16912x7 = from16912x8 ∧ to16912x8 = from16912x9 ∧ to16912x9 = from16912x10 ∧ to16912x10 = from16912x11 ∧ to16912x11 = from16912x12 ∧ to16912x12 = from16912x13 ∧ to16912x13 = from16912x14 ∧ to16912x14 = from16912x15 ∧ to16912x15 = from16912x16 ∧ to16912x16 = from16912x17 ∧ to16912x17 = 0 := by decide +kernel
#print axioms chain16912
theorem chain528 : first528 = from528x0 ∧ to528x0 = from528x1 ∧ to528x1 = from528x2 ∧ to528x2 = from528x3 ∧ to528x3 = from528x4 ∧ to528x4 = from528x5 ∧ to528x5 = from528x6 ∧ to528x6 = from528x7 ∧ to528x7 = from528x8 ∧ to528x8 = from528x9 ∧ to528x9 = from528x10 ∧ to528x10 = from528x11 ∧ to528x11 = from528x12 ∧ to528x12 = from528x13 ∧ to528x13 = 0 := by decide +kernel
#print axioms chain528
theorem chain16400 : first16400 = from16400x0 ∧ to16400x0 = from16400x1 ∧ to16400x1 = from16400x2 ∧ to16400x2 = 0 := by decide +kernel
#print axioms chain16400
def counts16912 := [4,5,6,7,8].map fun d => ([j16912x0,j16912x1,j16912x2,j16912x3,j16912x4,j16912x5,j16912x6,j16912x7,j16912x8,j16912x9,j16912x10,j16912x11,j16912x12,j16912x13,j16912x14,j16912x15,j16912x16,j16912x17].map (fun j => byDim j d)).sum
theorem projections16912 : counts16912 = [6667,336,4,0,0] := by decide +kernel
#print axioms projections16912
def counts528 := [4,5,6,7,8].map fun d => ([j528x0,j528x1,j528x2,j528x3,j528x4,j528x5,j528x6,j528x7,j528x8,j528x9,j528x10,j528x11,j528x12,j528x13].map (fun j => byDim j d)).sum
theorem projections528 : counts528 = [11343,424,4,0,0] := by decide +kernel
#print axioms projections528
def counts16400 := [4,5,6,7,8].map fun d => ([j16400x0,j16400x1,j16400x2].map (fun j => byDim j d)).sum
theorem projections16400 : counts16400 = [20210,1488,24,0,0] := by decide +kernel
#print axioms projections16400
theorem projection_totals :
    ([4,5,6,7,8] : List Nat).length = 5 ∧
    (List.range 5).map (fun i => (counts16912[i]?.getD 0)+(counts528[i]?.getD 0)+
      (counts16400[i]?.getD 0)) = [38220,2248,32,0,0] := by decide +kernel
#print axioms projection_totals
end Five.Test.Marked
