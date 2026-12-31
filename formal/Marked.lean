import Prepare
import Population

/-! Count projections through a fixed Jordan representative. Partition by the
first stabilizer orbit hit by a direction. An orbit of size e hitting a flat
in k nonzero vectors contributes e/k per incident flat through its chosen
representative. This is double counting of marked directions. -/
namespace Five.Test.Marked
open Lean Elab Term
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

abbrev Bases := List (List Nat)

def sweep (f : Nat → Nat → Bases) : Nat → Nat → Bases
  | 0, m => if m == 0 then [] else [[]]
  | n+1, m =>
    if m == 0 then [] else
    let v := pick 16 m
    let r := m ^^^ (1 <<< v)
    f v r ++ sweep f n r

/-- Any truncation contributes an empty, hence forbidden, leaf. -/
def grow : Nat → List Nat → Nat → Bases
  | 0, bs, m => if m == 0 then [bs] else [[]]
  | k+1, bs, m =>
    (if 4 ≤ bs.length then [bs] else []) ++
    sweep (fun v r => grow k (v::bs) (splitOff v r)) 4096 m

def groupOK (a : Nat) (g : List Nat) : Bool :=
  let ls := g.map leftM
  ls.contains 33825 && g.all (fun w => invertible w && turn w a == a) &&
  g.all (fun w => ls.all fun v => ls.contains (mul (leftM w) v))

def multiplicity (ws : List Nat) (bs : List Nat) :=
  ((sums bs).filter (marks ws).testBit).length

def weight (ws : List Nat) (bs : List Nat) :=
  ws.length / multiplicity ws bs

def exactJob (g : List Nat) (j : Job) : Bool :=
  let m := marks j.ws
  let orbit := marks (g.map (fun w => turn w j.rep))
  (j.ws.map who).length == Population.pop m 16 &&
  m.testBit j.rep && m == orbit && m &&& j.mask == m &&
  j.leaves.all (fun bs => 4 ≤ bs.length && bs.length ≤ 6 &&
    weight j.ws bs * multiplicity j.ws bs == j.ws.length) &&
  grow 5 [j.rep] (splitOff j.rep j.mask) == j.leaves

def chain : Nat → List Job → Nat → Bool
  | m, [], stop => m == stop
  | m, j::js, stop => j.mask == m && chain (cleared j) js stop

def values (jobs : List Job) : List (Nat × List Nat) :=
  jobs.flatMap fun j => j.leaves.map fun bs => (weight j.ws bs,bs)

def byDim (jobs : List Job) (d : Nat) : Nat :=
  ((values jobs).map (fun p => if p.2.length == d then p.1 else 0)).sum

def certified (g : List Nat) (fromMask toMask : Nat) (jobs : List Job) :=
  chain fromMask jobs toMask && jobs.all (exactJob g)

elab "orbitGroup " s:str : term => return toExpr (unpack s.getString)

elab "packet " k:num s:str : term => do
  let mut mask := k.getNat
  let mut jobs := #[]
  for line in s.getString.splitOn "/" do
    let fields := line.splitOn ";"
    let v := fields.head!.toNat!
    let ws := unpack fields[1]!
    let ls := (fields.drop 2).map unpack
    let val := mkApp4 (mkConst ``Job.mk) (mkRawNatLit v) (mkRawNatLit mask) (toExpr ws) (toExpr ls)
    jobs := jobs.push val
    mask := mask ^^^ marks ws
  Lean.Meta.mkListLit (mkConst ``Job) jobs.toList

end Five.Test.Marked
