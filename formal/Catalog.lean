import Explore
import Truth
import Lean.Elab.Command

namespace Five.Test

/-- The witnesses have three fields each, the eliminated value, a
change of basis and its inverse, all in sixteen bits. -/
def who (w : Nat) := w % 65536
def leftM (w : Nat) := (w >>> 16) % 65536
def rightM (w : Nat) := (w >>> 32) % 65536
def turn (w p : Nat) := mul (mul (leftM w) p) (rightM w)
def invertible (w : Nat) :=
  mul (leftM w) (rightM w) == 33825 && mul (rightM w) (leftM w) == 33825
def witness (a v w : Nat) :=
  invertible w && turn w (who w) == v && (a == 0 || turn w a == a)

def marks : List Nat → Nat
  | [] => 0
  | w::ws => (1 <<< who w) ||| marks ws

def unionRows (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => rows a n ||| unionRows a n

def initial := unionRows 0 16

structure Job where
  rep : Nat
  mask : Nat
  ws : List Nat
  leaves : List (List Nat)

def accepted (a : Nat) (j : Job) : Bool :=
  j.ws.all (witness a j.rep) &&
    explore (fun l => j.leaves.contains l) 5 [j.rep] (splitOff j.rep j.mask)

def cleared (j : Job) := j.mask ^^^ marks j.ws
def linked : Nat → List Job → Bool
  | m, [] => m == 0
  | m, j::tail => j.mask == m && linked (cleared j) tail

def passed (a : Nat) : List Job → Prop
  | [] => True
  | j::tail => accepted a j = true ∧ passed a tail

def identified (a : Nat) (m : Nat) (ws : List Nat) (jobs : List Job) :=
  ws.all (witness 0 a) && linked ((flip a m) ^^^ 1) jobs

def excluded (f : Nat → List Nat → Bool) (a : Nat) (jobs : List Job) :=
  ∀ j ∈ jobs, ∀ b ∈ j.leaves, f a b = true

end Five.Test
