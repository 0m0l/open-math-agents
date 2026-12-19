import OMAStatements.S_oeis_a355814
import Mathlib

-- Credit: @Cameron-Lyons
/-!
# A355814. The least terminal for 79 ordered pairs is not divisible by 35.

The candidate 111384 for n = 79 comes from @thehalvo. Thanks to
@csjune, @JohannesDav, @romson11, @sunidhiashtekar and @tarnhold for
prior work on the census, prime-power constraints and approach via
multiples of 35, recorded on the Left to Solve problem desk.

It suffices to exhibit a terminal with 79 solutions and exclude this
count at all multiples of 35 up to it. The least such terminal exists
by well-ordering. We need no assumption about its actual value.

The main step estimates how many ordered pairs are added on passing
from t/p to t. A solution not obtained by scaling has a denominator x
carrying the full p-power P of t, and a different denominator z prime
to p. For t = P m and x = P u, we descend through powers of p dividing
m^2 ± u^2 and directly verify quadratic non-residues or lifted square
roots modulo p^(2a) (with free non-residue prime multipliers from m*u
and 8x-unrolled reduced divisibility loops), eliminating residue tables.
In exceptional rows where B = 1, we distribute the prime powers forced
by the reduced denominator of a sum or difference of two reciprocal squares.

The last section is a ledger of these increments with finite search
certificates. We check that every new pair belongs to its ledger row.
A separate lower-bound certificate checks distinct solutions directly.
Multiplication of denominators propagates upper bounds down divisibility.
The numerical hints supplied by eval% are untrusted. All verifications
use kernel reduction.
-/

namespace Reciprocal79

def at16 (data i : ℕ) : ℕ := Nat.land (Nat.shiftRight data (Nat.mul 16 i)) 65535

def pairCode (a b : ℕ) := Nat.add (Nat.mul 131072 a) b

def item (w i : ℕ) := Nat.land (Nat.shiftRight w (Nat.mul 34 i)) 17179869183

def member (w code : ℕ) : ℕ → Bool :=
  Nat.rec false fun k r => Bool.or (Nat.beq (item w k) code) r

structure Job where
  m : ℕ
  p : ℕ
  big : ℕ
  count : ℕ
  pairs : ℕ
  deriving Lean.ToExpr

def Job.t (j : Job) := Nat.mul j.m j.big

def known (j : Job) (a b : ℕ) :=
  Bool.and (member j.pairs (pairCode a b) j.count)
    (member j.pairs (pairCode b a) j.count)

def accept (j : Job) (i x y z2 : ℕ) : Bool :=
  bif Nat.ble (Nat.mul j.t j.t) z2 then true else
  let z := Nat.sqrt z2
  bif Nat.beq (Nat.mul z z) z2 then
    bif Bool.and (Nat.beq (Nat.mod y j.p) 0) (Nat.beq (Nat.mod z j.p) 0) then true else
    bif Nat.beq i 0 then known j y z else
    bif Nat.beq i 1 then known j x y else known j x z
  else true

def topSq (t x : ℕ) := Nat.mul (Nat.mul t t) (Nat.mul x x)
def coeff (t x i : ℕ) :=
  bif Nat.beq i 0 then Nat.add (Nat.mul t t) (Nat.mul x x)
  else Nat.sub (Nat.mul t t) (Nat.mul x x)

def bottom (i c d : ℕ) :=
  bif Nat.beq i 0 then Nat.sub d c else
  bif Nat.beq i 1 then Nat.add c d else Nat.sub c d

def trialV (j : Job) (i x B cB2 c E v : ℕ) : Bool :=
  let a := Nat.mul v v
  let d := bottom i c (Nat.mul E a)
  let n := Nat.mul cB2 a
  bif Nat.beq (Nat.mod n d) 0 then accept j i x (Nat.mul B v) (Nat.div n d) else true

def hit0Single (j : Job) (x B cB2 c E v : ℕ) : Bool :=
  let a := Nat.mul v v
  accept j 0 x (Nat.mul B v) (Nat.div (Nat.mul cB2 a) (Nat.sub (Nat.mul E a) c))

def hit1Single (j : Job) (x B cB2 c E v : ℕ) : Bool :=
  let a := Nat.mul v v
  accept j 1 x (Nat.mul B v) (Nat.div (Nat.mul cB2 a) (Nat.add c (Nat.mul E a)))

def hit2Single (j : Job) (x B cB2 c E v : ℕ) : Bool :=
  let a := Nat.mul v v
  accept j 2 x (Nat.mul B v) (Nat.div (Nat.mul cB2 a) (Nat.sub c (Nat.mul E a)))

def single0 (j : Job) (x B cB2 c E v : ℕ) : Bool :=
  let a := Nat.mul v v
  bif Nat.beq (Nat.mod (Nat.mul cB2 a) (Nat.sub (Nat.mul E a) c)) 0 then hit0Single j x B cB2 c E v else true

def single1 (j : Job) (x B cB2 c E v : ℕ) : Bool :=
  let a := Nat.mul v v
  bif Nat.beq (Nat.mod (Nat.mul cB2 a) (Nat.add c (Nat.mul E a))) 0 then hit1Single j x B cB2 c E v else true

def single2 (j : Job) (x B cB2 c E v : ℕ) : Bool :=
  let a := Nat.mul v v
  bif Nat.beq (Nat.mod (Nat.mul cB2 a) (Nat.sub c (Nat.mul E a))) 0 then hit2Single j x B cB2 c E v else true

def line0Rem (j : Job) (x B cB2 c E b step : ℕ) : ℕ → Bool :=
  let h := hit0Single j x B cB2 c E
  Nat.rec true fun k r =>
    let v := Nat.add b (Nat.mul step k)
    let a := Nat.mul v v
    bif Nat.beq (Nat.mod (Nat.mul cB2 a) (Nat.sub (Nat.mul E a) c)) 0 then Bool.and (h v) r else r

def line1Rem (j : Job) (x B cB2 c E b step : ℕ) : ℕ → Bool :=
  let h := hit1Single j x B cB2 c E
  Nat.rec true fun k r =>
    let v := Nat.add b (Nat.mul step k)
    let a := Nat.mul v v
    bif Nat.beq (Nat.mod (Nat.mul cB2 a) (Nat.add c (Nat.mul E a))) 0 then Bool.and (h v) r else r

def line2Rem (j : Job) (x B cB2 c E b step : ℕ) : ℕ → Bool :=
  let h := hit2Single j x B cB2 c E
  Nat.rec true fun k r =>
    let v := Nat.add b (Nat.mul step k)
    let a := Nat.mul v v
    bif Nat.beq (Nat.mod (Nat.mul cB2 a) (Nat.sub c (Nat.mul E a))) 0 then Bool.and (h v) r else r

def hit0 (j : Job) (x B cB2 c E step v rem : ℕ) (r : Bool) : Bool :=
  Bool.and (hit0Single j x B cB2 c E v) (Bool.and (line0Rem j x B cB2 c E (Nat.add v step) step rem) r)

def hit1 (j : Job) (x B cB2 c E step v rem : ℕ) (r : Bool) : Bool :=
  Bool.and (hit1Single j x B cB2 c E v) (Bool.and (line1Rem j x B cB2 c E (Nat.add v step) step rem) r)

def hit2 (j : Job) (x B cB2 c E step v rem : ℕ) (r : Bool) : Bool :=
  Bool.and (hit2Single j x B cB2 c E v) (Bool.and (line2Rem j x B cB2 c E (Nat.add v step) step rem) r)

def line0Oct (j : Job) (x B cB2 c E b step s8 : ℕ) : ℕ → Bool :=
  let h := hit0 j x B cB2 c E step
  Nat.rec true fun k r =>
    let v0 := Nat.add b (Nat.mul s8 k)
    let a0 := Nat.mul v0 v0
    bif Nat.beq (Nat.mod (Nat.mul cB2 a0) (Nat.sub (Nat.mul E a0) c)) 0 then h v0 7 r else
    let v1 := Nat.add v0 step
    let a1 := Nat.mul v1 v1
    bif Nat.beq (Nat.mod (Nat.mul cB2 a1) (Nat.sub (Nat.mul E a1) c)) 0 then h v1 6 r else
    let v2 := Nat.add v1 step
    let a2 := Nat.mul v2 v2
    bif Nat.beq (Nat.mod (Nat.mul cB2 a2) (Nat.sub (Nat.mul E a2) c)) 0 then h v2 5 r else
    let v3 := Nat.add v2 step
    let a3 := Nat.mul v3 v3
    bif Nat.beq (Nat.mod (Nat.mul cB2 a3) (Nat.sub (Nat.mul E a3) c)) 0 then h v3 4 r else
    let v4 := Nat.add v3 step
    let a4 := Nat.mul v4 v4
    bif Nat.beq (Nat.mod (Nat.mul cB2 a4) (Nat.sub (Nat.mul E a4) c)) 0 then h v4 3 r else
    let v5 := Nat.add v4 step
    let a5 := Nat.mul v5 v5
    bif Nat.beq (Nat.mod (Nat.mul cB2 a5) (Nat.sub (Nat.mul E a5) c)) 0 then h v5 2 r else
    let v6 := Nat.add v5 step
    let a6 := Nat.mul v6 v6
    bif Nat.beq (Nat.mod (Nat.mul cB2 a6) (Nat.sub (Nat.mul E a6) c)) 0 then h v6 1 r else
    let v7 := Nat.add v6 step
    let a7 := Nat.mul v7 v7
    bif Nat.beq (Nat.mod (Nat.mul cB2 a7) (Nat.sub (Nat.mul E a7) c)) 0 then h v7 0 r else r

def line1Oct (j : Job) (x B cB2 c E b step s8 : ℕ) : ℕ → Bool :=
  let h := hit1 j x B cB2 c E step
  Nat.rec true fun k r =>
    let v0 := Nat.add b (Nat.mul s8 k)
    let a0 := Nat.mul v0 v0
    bif Nat.beq (Nat.mod (Nat.mul cB2 a0) (Nat.add c (Nat.mul E a0))) 0 then h v0 7 r else
    let v1 := Nat.add v0 step
    let a1 := Nat.mul v1 v1
    bif Nat.beq (Nat.mod (Nat.mul cB2 a1) (Nat.add c (Nat.mul E a1))) 0 then h v1 6 r else
    let v2 := Nat.add v1 step
    let a2 := Nat.mul v2 v2
    bif Nat.beq (Nat.mod (Nat.mul cB2 a2) (Nat.add c (Nat.mul E a2))) 0 then h v2 5 r else
    let v3 := Nat.add v2 step
    let a3 := Nat.mul v3 v3
    bif Nat.beq (Nat.mod (Nat.mul cB2 a3) (Nat.add c (Nat.mul E a3))) 0 then h v3 4 r else
    let v4 := Nat.add v3 step
    let a4 := Nat.mul v4 v4
    bif Nat.beq (Nat.mod (Nat.mul cB2 a4) (Nat.add c (Nat.mul E a4))) 0 then h v4 3 r else
    let v5 := Nat.add v4 step
    let a5 := Nat.mul v5 v5
    bif Nat.beq (Nat.mod (Nat.mul cB2 a5) (Nat.add c (Nat.mul E a5))) 0 then h v5 2 r else
    let v6 := Nat.add v5 step
    let a6 := Nat.mul v6 v6
    bif Nat.beq (Nat.mod (Nat.mul cB2 a6) (Nat.add c (Nat.mul E a6))) 0 then h v6 1 r else
    let v7 := Nat.add v6 step
    let a7 := Nat.mul v7 v7
    bif Nat.beq (Nat.mod (Nat.mul cB2 a7) (Nat.add c (Nat.mul E a7))) 0 then h v7 0 r else r

def line2Oct (j : Job) (x B cB2 c E b step s8 : ℕ) : ℕ → Bool :=
  let h := hit2 j x B cB2 c E step
  Nat.rec true fun k r =>
    let v0 := Nat.add b (Nat.mul s8 k)
    let a0 := Nat.mul v0 v0
    bif Nat.beq (Nat.mod (Nat.mul cB2 a0) (Nat.sub c (Nat.mul E a0))) 0 then h v0 7 r else
    let v1 := Nat.add v0 step
    let a1 := Nat.mul v1 v1
    bif Nat.beq (Nat.mod (Nat.mul cB2 a1) (Nat.sub c (Nat.mul E a1))) 0 then h v1 6 r else
    let v2 := Nat.add v1 step
    let a2 := Nat.mul v2 v2
    bif Nat.beq (Nat.mod (Nat.mul cB2 a2) (Nat.sub c (Nat.mul E a2))) 0 then h v2 5 r else
    let v3 := Nat.add v2 step
    let a3 := Nat.mul v3 v3
    bif Nat.beq (Nat.mod (Nat.mul cB2 a3) (Nat.sub c (Nat.mul E a3))) 0 then h v3 4 r else
    let v4 := Nat.add v3 step
    let a4 := Nat.mul v4 v4
    bif Nat.beq (Nat.mod (Nat.mul cB2 a4) (Nat.sub c (Nat.mul E a4))) 0 then h v4 3 r else
    let v5 := Nat.add v4 step
    let a5 := Nat.mul v5 v5
    bif Nat.beq (Nat.mod (Nat.mul cB2 a5) (Nat.sub c (Nat.mul E a5))) 0 then h v5 2 r else
    let v6 := Nat.add v5 step
    let a6 := Nat.mul v6 v6
    bif Nat.beq (Nat.mod (Nat.mul cB2 a6) (Nat.sub c (Nat.mul E a6))) 0 then h v6 1 r else
    let v7 := Nat.add v6 step
    let a7 := Nat.mul v7 v7
    bif Nat.beq (Nat.mod (Nat.mul cB2 a7) (Nat.sub c (Nat.mul E a7))) 0 then h v7 0 r else r

def line0 (j : Job) (x B cB2 c E b step n : ℕ) : Bool :=
  bif Nat.ble n 7 then line0Rem j x B cB2 c E b step n else
  let q := Nat.shiftRight n 3
  Bool.and (line0Oct j x B cB2 c E b step (Nat.shiftLeft step 3) q)
    (line0Rem j x B cB2 c E (Nat.add b (Nat.mul step (Nat.shiftLeft q 3))) step (Nat.land n 7))

def line1 (j : Job) (x B cB2 c E b step n : ℕ) : Bool :=
  bif Nat.ble n 7 then line1Rem j x B cB2 c E b step n else
  let q := Nat.shiftRight n 3
  Bool.and (line1Oct j x B cB2 c E b step (Nat.shiftLeft step 3) q)
    (line1Rem j x B cB2 c E (Nat.add b (Nat.mul step (Nat.shiftLeft q 3))) step (Nat.land n 7))

def line2 (j : Job) (x B cB2 c E b step n : ℕ) : Bool :=
  bif Nat.ble n 7 then line2Rem j x B cB2 c E b step n else
  let q := Nat.shiftRight n 3
  Bool.and (line2Oct j x B cB2 c E b step (Nat.shiftLeft step 3) q)
    (line2Rem j x B cB2 c E (Nat.add b (Nat.mul step (Nat.shiftLeft q 3))) step (Nat.land n 7))

def stripe0 (j : Job) (x B cB2 c E lo hi b step : ℕ) : Bool :=
  bif Nat.ble (Nat.succ hi) b then true else
  bif Nat.ble (Nat.succ lo) b then
    bif Nat.ble (Nat.succ hi) (Nat.add b step) then single0 j x B cB2 c E b
    else line0 j x B cB2 c E b step (Nat.succ (Nat.div (Nat.sub hi b) step))
  else
    let bot := Nat.div (Nat.sub (Nat.add step lo) b) step
    let top := Nat.div (Nat.sub (Nat.add step hi) b) step
    let n := Nat.sub top bot
    bif Nat.beq n 0 then true else
    let st := Nat.add b (Nat.mul step bot)
    bif Nat.beq n 1 then single0 j x B cB2 c E st
    else line0 j x B cB2 c E st step n

def stripe1 (j : Job) (x B cB2 c E lo hi b step : ℕ) : Bool :=
  bif Nat.ble (Nat.succ hi) b then true else
  bif Nat.ble (Nat.succ lo) b then
    bif Nat.ble (Nat.succ hi) (Nat.add b step) then single1 j x B cB2 c E b
    else line1 j x B cB2 c E b step (Nat.succ (Nat.div (Nat.sub hi b) step))
  else
    let bot := Nat.div (Nat.sub (Nat.add step lo) b) step
    let top := Nat.div (Nat.sub (Nat.add step hi) b) step
    let n := Nat.sub top bot
    bif Nat.beq n 0 then true else
    let st := Nat.add b (Nat.mul step bot)
    bif Nat.beq n 1 then single1 j x B cB2 c E st
    else line1 j x B cB2 c E st step n

def stripe2 (j : Job) (x B cB2 c E lo hi b step : ℕ) : Bool :=
  bif Nat.ble (Nat.succ hi) b then true else
  bif Nat.ble (Nat.succ lo) b then
    bif Nat.ble (Nat.succ hi) (Nat.add b step) then single2 j x B cB2 c E b
    else line2 j x B cB2 c E b step (Nat.succ (Nat.div (Nat.sub hi b) step))
  else
    let bot := Nat.div (Nat.sub (Nat.add step lo) b) step
    let top := Nat.div (Nat.sub (Nat.add step hi) b) step
    let n := Nat.sub top bot
    bif Nat.beq n 0 then true else
    let st := Nat.add b (Nat.mul step bot)
    bif Nat.beq n 1 then single2 j x B cB2 c E st
    else line2 j x B cB2 c E st step n

end Reciprocal79

namespace Reciprocal79

def primeBits : ℕ := eval% (List.range 6553).foldl
  (fun v n => if Nat.Prime n then Nat.add v (Nat.shiftLeft 1 n) else v) 0

def primeTest (n : ℕ) :=
  Nat.ble n 6552 && Nat.beq (Nat.land (Nat.shiftRight primeBits n) 1) 1

def nonfactor (n : ℕ) : ℕ → Bool :=
  Nat.rec true fun k r => Bool.and (Nat.ble 1 (Nat.mod n (Nat.add k 2))) r

def primeTableOK : Bool :=
  Nat.rec true (fun k r =>
    Bool.and (Bool.or (!(primeTest k)) (Nat.ble 2 k && nonfactor k (k.sqrt - 1))) r) 6553

def qrMaskOf (p : ℕ) : ℕ :=
  match p with
  | 3 => 0x3 | 5 => 0x13 | 7 => 0x17 | 11 => 0x23b | 13 => 0x161b
  | 17 => 0x1a317 | 19 => 0x30af3 | 23 => 0x5335f | 29 => 0x13d122f3
  | 31 => 0x121d47b7 | 37 => 0x165e211e9b | 41 => 0x1b382b50737
  | 43 => 0x35883a3ee53 | 47 => 0x4351b2753df | 53 => 0x12dd703303aed3
  | 59 => 0x22b62183e7b92bb | 61 => 0x1713e6940a59f23b
  | _ => 0

def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | k+1, b, e, acc =>
    bif Nat.beq e 0 then acc else
    let acc' := bif Nat.beq (Nat.land e 1) 1 then Nat.mod (Nat.mul acc b) m else acc
    powModAux m k (Nat.mod (Nat.mul b b) m) (Nat.shiftRight e 1) acc'

def isNRAdd (p gCoef E y : ℕ) : Bool :=
  Nat.ble 1 y && Nat.ble (Nat.succ y) p &&
  Nat.beq (Nat.mod (Nat.add (Nat.mul y y) (Nat.mul gCoef E)) p) 0

abbrev NRList := List (ℕ × ℕ)

def checkNRList (p k E : ℕ) (neg : Bool) : NRList → ℕ → ℕ
  | [], acc => acc
  | (q, a) :: rest, acc =>
    let Q := Nat.pow q a
    let okQ :=
      Nat.ble 1 a && !(Nat.beq q p) &&
      !(Nat.beq (Nat.mod acc q) 0) &&
      Nat.beq (Nat.mod k Q) 0 &&
      Nat.ble 1 (Nat.mod (Nat.div k Q) q) &&
      bif Nat.beq q 2 then
        Nat.beq (Nat.land E 3) (bif neg then 1 else 3)
      else
        let mq := qrMaskOf q
        let em := Nat.mod E q
        Nat.ble 1 mq && Nat.ble 1 em &&
        Nat.beq (Nat.land (Nat.shiftRight mq (bif neg then Nat.sub q em else em)) 1) 0
    bif okQ then checkNRList p k E neg rest (Nat.mul acc Q) else 0

abbrev Split := List (ℕ × ℕ)

def splitOK (N : ℕ) (l : Split) :=
  l.all fun v =>
    let a := Nat.pow v.1 v.2
    primeTest v.1 && Nat.beq (Nat.mod (Nat.mul v.1 N) (Nat.mul a a)) 0

def subrow (j : Job) (left : Bool) (x c E d f : ℕ) : Bool :=
  bif left then
    bif Nat.ble f d then stripe0 j x 1 c c E x (Nat.sub j.t 1) d d else true
  else
    bif Nat.ble (Nat.div (Nat.sub x 1) d) (Nat.div (Nat.sub j.t 1) f)
      then line2 j x 1 c c E d d (Nat.div (Nat.sub x 1) d)
      else line1 j x 1 c c E f f (Nat.div (Nat.sub j.t 1) f)

def splitScan (j : Job) (left : Bool) (x c E : ℕ) : Split → ℕ → ℕ → Bool
  | [], d, f => subrow j left x c E d f
  | (q,a)::l, d, f =>
    let b := Nat.pow q a
    Nat.beq (Nat.gcd (Nat.mul d f) b) 1 &&
      splitScan j left x c E l (Nat.mul d b) f &&
      splitScan j left x c E l d (Nat.mul f b)

inductive SlowHint where
  | divP
  | nr (y1 y2 : ℕ)
  | r1 (w : ℕ) (nr1 : NRList) (y2 : ℕ)
  | r2 (w : ℕ) (nr2 : NRList) (y1 : ℕ)
  | r12 (w1 w2 : ℕ) (nr1 nr2 : NRList)
  | p2 (mode : ℕ) (nr1 nr2 : NRList)
  | qs1 (q a rz w : ℕ) (nr1 : NRList) (y2 : ℕ)
  | qs2 (q a rz w : ℕ) (nr2 : NRList) (y1 : ℕ)
  | qs12 (q1 a1 rz1 w1 : ℕ) (nr1 : NRList) (q2 a2 rz2 w2 : ℕ) (nr2 : NRList)
  | qsp2 (mode q1 a1 rz1 : ℕ) (nr1 : NRList) (q2 a2 rz2 : ℕ) (nr2 : NRList)
  | solo (ds : Split)
  deriving Lean.ToExpr

inductive Chunk where
  | fast (len : ℕ) (bits : ℕ)
  | slow (h : SlowHint)
  deriving Lean.ToExpr

def checkFastLeftEmpty (m D hi1 dHi1 u E r : ℕ) : Bool :=
  bif Nat.ble hi1 r then
    bif Nat.ble r dHi1 then
      let k := Nat.mul m u
      Nat.beq (Nat.mod (Nat.mul E (Nat.mul r r)) D) (Nat.mod (Nat.mul k k) D)
    else false
  else false

def checkFastRightEmpty (m D hi1 dHi1 u E r : ℕ) : Bool :=
  bif Nat.ble hi1 r then
    bif Nat.ble r dHi1 then
      let k := Nat.mul m u
      Nat.beq (Nat.mod (Nat.add (Nat.mul E (Nat.mul r r)) (Nat.mul k k)) D) 0
    else false
  else false

def checkFastLeftR1 (j : Job) (m big D B2 hi u E r : ℕ) : Bool :=
  bif Nat.ble D r then false else
  let k := Nat.mul m u
  let c := Nat.mul k k
  bif Nat.beq (Nat.mod (Nat.mul E (Nat.mul r r)) D) (Nat.mod c D) then
    let x := Nat.mul big u
    let cB2 := Nat.mul B2 c
    Bool.and (stripe0 j x big cB2 c E u hi r D)
      (stripe0 j x big cB2 c E u hi (Nat.sub D r) D)
  else false

def checkFastRightR1 (j : Job) (m big D B2 hi u E r : ℕ) : Bool :=
  bif Nat.ble D r then false else
  let k := Nat.mul m u
  let c := Nat.mul k k
  bif Nat.beq (Nat.mod (Nat.add (Nat.mul E (Nat.mul r r)) c) D) 0 then
    let x := Nat.mul big u
    let cB2 := Nat.mul B2 c
    let lo := Nat.sub u 1
    Bool.and (stripe1 j x big cB2 c E lo hi r D)
      (stripe1 j x big cB2 c E lo hi (Nat.sub D r) D)
  else false

def checkFastDivP (p p2 E : ℕ) : Bool :=
  bif Nat.beq (Nat.mod E p) 0 then
    !(Nat.beq (Nat.mod E p2) 0)
  else false

def runFastLeftMask (j : Job) (m p p2 big D B2 m2 hi mask base bits : ℕ) : ℕ → Bool :=
  let hEmp := checkFastLeftEmpty m D (Nat.succ hi) (Nat.sub (Nat.sub D hi) 1)
  let hR1 := checkFastLeftR1 j m big D B2 hi
  let hDiv := checkFastDivP p p2
  Nat.rec true fun k r =>
    let u := Nat.add base k
    let w := Nat.land (Nat.shiftRight bits (Nat.shiftLeft k 5)) 4294967295
    let E := Nat.add m2 (Nat.mul u u)
    bif Nat.beq w 0 then
      let em := Nat.mod E p
      bif Nat.beq em 0 then false else
      bif Nat.beq (Nat.land (Nat.shiftRight mask em) 1) 0 then r else false
    else
      let tag := Nat.land w 3
      bif Nat.beq tag 3 then bif hEmp u E (Nat.shiftRight w 2) then r else false
      else bif Nat.beq tag 2 then bif hR1 u E (Nat.shiftRight w 2) then r else false
      else bif hDiv E then r else false

def runFastLeftWit (j : Job) (m p p2 big D B2 m2 hi gNeg base bits : ℕ) : ℕ → Bool :=
  let hEmp := checkFastLeftEmpty m D (Nat.succ hi) (Nat.sub (Nat.sub D hi) 1)
  let hR1 := checkFastLeftR1 j m big D B2 hi
  let hDiv := checkFastDivP p p2
  Nat.rec true fun k r =>
    let u := Nat.add base k
    let w := Nat.land (Nat.shiftRight bits (Nat.shiftLeft k 5)) 4294967295
    let E := Nat.add m2 (Nat.mul u u)
    let tag := Nat.land w 3
    bif Nat.beq tag 0 then
      let y := Nat.shiftRight w 2
      bif Nat.beq y 0 then false else
      bif Nat.ble p y then false else
      bif Nat.beq (Nat.mod (Nat.add (Nat.mul y y) (Nat.mul gNeg E)) p) 0 then r else false
    else bif Nat.beq tag 3 then bif hEmp u E (Nat.shiftRight w 2) then r else false
    else bif Nat.beq tag 2 then bif hR1 u E (Nat.shiftRight w 2) then r else false
    else bif hDiv E then r else false

def runFastRightMask (j : Job) (m p p2 big D B2 m2 hi mask base bits : ℕ) : ℕ → Bool :=
  let hEmp := checkFastRightEmpty m D (Nat.succ hi) (Nat.sub (Nat.sub D hi) 1)
  let hR1 := checkFastRightR1 j m big D B2 hi
  let hDiv := checkFastDivP p p2
  Nat.rec true fun k r =>
    let u := Nat.add base k
    let w := Nat.land (Nat.shiftRight bits (Nat.shiftLeft k 5)) 4294967295
    let E := Nat.sub m2 (Nat.mul u u)
    bif Nat.beq w 0 then
      let em := Nat.mod E p
      bif Nat.beq em 0 then false else
      bif Nat.beq (Nat.land (Nat.shiftRight mask (Nat.sub p em)) 1) 0 then r else false
    else
      let tag := Nat.land w 3
      bif Nat.beq tag 3 then bif hEmp u E (Nat.shiftRight w 2) then r else false
      else bif Nat.beq tag 2 then bif hR1 u E (Nat.shiftRight w 2) then r else false
      else bif hDiv E then r else false

def runFastRightWit (j : Job) (m p p2 big D B2 m2 hi g base bits : ℕ) : ℕ → Bool :=
  let hEmp := checkFastRightEmpty m D (Nat.succ hi) (Nat.sub (Nat.sub D hi) 1)
  let hR1 := checkFastRightR1 j m big D B2 hi
  let hDiv := checkFastDivP p p2
  Nat.rec true fun k r =>
    let u := Nat.add base k
    let w := Nat.land (Nat.shiftRight bits (Nat.shiftLeft k 5)) 4294967295
    let E := Nat.sub m2 (Nat.mul u u)
    let tag := Nat.land w 3
    bif Nat.beq tag 0 then
      let y := Nat.shiftRight w 2
      bif Nat.beq y 0 then false else
      bif Nat.ble p y then false else
      bif Nat.beq (Nat.mod (Nat.add (Nat.mul y y) (Nat.mul g E)) p) 0 then r else false
    else bif Nat.beq tag 3 then bif hEmp u E (Nat.shiftRight w 2) then r else false
    else bif Nat.beq tag 2 then bif hR1 u E (Nat.shiftRight w 2) then r else false
    else bif hDiv E then r else false

def runFastLeft (j : Job) (m p p2 big D B2 m2 hi gNeg mask base bits len : ℕ) : Bool :=
  bif Nat.beq mask 0 then runFastLeftWit j m p p2 big D B2 m2 hi gNeg base bits len
  else runFastLeftMask j m p p2 big D B2 m2 hi mask base bits len

def runFastRight (j : Job) (m p p2 big D B2 m2 hi g mask base bits len : ℕ) : Bool :=
  bif Nat.beq mask 0 then runFastRightWit j m p p2 big D B2 m2 hi g base bits len
  else runFastRightMask j m p p2 big D B2 m2 hi mask base bits len

def stripP (p : ℕ) : ℕ → ℕ → ℕ → (ℕ × ℕ)
  | 0, A, k => (A, k)
  | s+1, A, k =>
    bif Nat.beq (Nat.mod k p) 0 then
      stripP p s (Nat.mul A p) (Nat.div k p)
    else (A, k)

def checkQMul (M q : ℕ) : ℕ :=
  bif Nat.beq q 0 then M
  else bif Nat.beq (Nat.mod M q) 0 then 0
  else Nat.mul M q

def checkQSplit (j : Job) (i x B cB2 E k q a rz : ℕ) : Bool :=
  bif Nat.beq q 0 then true else
  primeTest q && !(Nat.beq q 2) && !(Nat.beq q j.p) &&
  Nat.ble 1 a && Nat.ble 1 (Nat.mod E q) &&
  let qa := Nat.pow q a
  Nat.beq (Nat.mod k qa) 0 &&
  let kq := Nat.div k qa
  Nat.ble 1 (Nat.mod kq q) &&
  let Dq := Nat.mul qa qa
  Nat.ble 1 rz && Nat.ble (Nat.succ rz) Dq &&
  let kB := Nat.mul kq B
  let Cq := Nat.mul kB kB
  let okRoot := bif Nat.beq i 2 then
    Nat.beq (Nat.mod (Nat.add (Nat.mul E (Nat.mul rz rz)) Cq) Dq) 0
  else
    Nat.beq (Nat.mod (Nat.mul E (Nat.mul rz rz)) Dq) (Nat.mod Cq Dq)
  okRoot &&
  let step := Nat.mul qa Dq
  let b1 := Nat.mul qa rz
  let b2 := Nat.mul qa (Nat.sub Dq rz)
  bif Nat.beq i 0 then
    stripe0 j x 1 cB2 cB2 E x (Nat.sub j.t 1) b1 step &&
    stripe0 j x 1 cB2 cB2 E x (Nat.sub j.t 1) b2 step
  else bif Nat.beq i 1 then
    stripe2 j x 1 cB2 cB2 E 0 (Nat.sub x 1) b1 step &&
    stripe2 j x 1 cB2 cB2 E 0 (Nat.sub x 1) b2 step
  else
    stripe1 j x 1 cB2 cB2 E 0 (Nat.sub j.t 1) b1 step &&
    stripe1 j x 1 cB2 cB2 E 0 (Nat.sub j.t 1) b2 step

def checkSlowSolo (j : Job) (left : Bool) (u B E : ℕ) (ds : Split) : Bool :=
  let k := Nat.mul j.m u
  let c := Nat.mul k k
  Nat.beq B 1 && splitOK (Nat.div c (Nat.gcd c E)) ds &&
    splitScan j left (Nat.mul j.big u) c E ds 1 1

def checkSlowOdd (j : Job) (g gNeg : ℕ) (left : Bool) (u B E : ℕ) (h : SlowHint) : Bool :=
  let k := Nat.mul j.m u
  let eMod := Nat.mod E j.p
  Nat.ble 2 B && Nat.ble 1 eMod &&
  let (A, k0) := bif Nat.beq (Nat.mod k j.p) 0 then stripP j.p 40 1 k else (1, k)
  Nat.ble 1 (Nat.mod k0 j.p) &&
  let B0 := Nat.mul B A
  let D := Nat.mul B0 B0
  let C0 := Nat.mul k0 k0
  let c := Nat.mul k k
  let cB2 := Nat.mul (Nat.mul B B) c
  let x := Nat.mul j.big u
  let isBig := Nat.beq B j.big
  let hiT := bif isBig then Nat.sub j.m 1 else Nat.div (Nat.sub j.t 1) B
  let lo0 := bif isBig then u else Nat.div x B
  match h with
  | .nr y1 y2 =>
    bif left then isNRAdd j.p gNeg E y1
    else
      bif isBig then isNRAdd j.p g E y1
      else isNRAdd j.p g E y1 && isNRAdd j.p gNeg E y2
  | .r1 w nr1 y2 =>
    Nat.ble 1 w && Nat.ble (Nat.succ w) D &&
    bif left then
      Nat.beq (Nat.mod (Nat.mul E (Nat.mul w w)) D) (Nat.mod C0 D) &&
      let step := Nat.mul A D
      stripe0 j x B cB2 c E lo0 hiT (Nat.mul A w) step &&
      stripe0 j x B cB2 c E lo0 hiT (Nat.mul A (Nat.sub D w)) step
    else
      let M1 := checkNRList j.p k E false nr1 1
      Nat.ble 1 M1 &&
      let wM := Nat.mod (Nat.mul M1 w) D
      Nat.beq (Nat.mod (Nat.add (Nat.mul E (Nat.mul wM wM)) C0) D) 0 &&
      let AM := Nat.mul A M1
      let step := Nat.mul AM D
      let lo1 := bif isBig then Nat.sub u 1 else 0
      stripe1 j x B cB2 c E lo1 hiT (Nat.mul AM w) step &&
      stripe1 j x B cB2 c E lo1 hiT (Nat.mul AM (Nat.sub D w)) step &&
      (bif isBig then true else isNRAdd j.p gNeg E y2)
  | .r2 w nr2 y1 =>
    !left && !isBig &&
    isNRAdd j.p g E y1 &&
    Nat.ble 1 w && Nat.ble (Nat.succ w) D &&
    let M2 := checkNRList j.p k E true nr2 1
    Nat.ble 1 M2 &&
    let wM := Nat.mod (Nat.mul M2 w) D
    Nat.beq (Nat.mod (Nat.mul E (Nat.mul wM wM)) D) (Nat.mod C0 D) &&
    let AM := Nat.mul A M2
    let step := Nat.mul AM D
    stripe2 j x B cB2 c E 0 (Nat.sub lo0 1) (Nat.mul AM w) step &&
    stripe2 j x B cB2 c E 0 (Nat.sub lo0 1) (Nat.mul AM (Nat.sub D w)) step
  | .r12 w1 w2 nr1 nr2 =>
    !left && !isBig &&
    Nat.ble 1 w1 && Nat.ble (Nat.succ w1) D &&
    Nat.ble 1 w2 && Nat.ble (Nat.succ w2) D &&
    let M1 := checkNRList j.p k E false nr1 1
    let M2 := checkNRList j.p k E true nr2 1
    Nat.ble 1 M1 && Nat.ble 1 M2 &&
    let w1M := Nat.mod (Nat.mul M1 w1) D
    let w2M := Nat.mod (Nat.mul M2 w2) D
    Nat.beq (Nat.mod (Nat.add (Nat.mul E (Nat.mul w1M w1M)) C0) D) 0 &&
    Nat.beq (Nat.mod (Nat.mul E (Nat.mul w2M w2M)) D) (Nat.mod C0 D) &&
    let AM1 := Nat.mul A M1
    let step1 := Nat.mul AM1 D
    let AM2 := Nat.mul A M2
    let step2 := Nat.mul AM2 D
    stripe1 j x B cB2 c E 0 hiT (Nat.mul AM1 w1) step1 &&
    stripe1 j x B cB2 c E 0 hiT (Nat.mul AM1 (Nat.sub D w1)) step1 &&
    stripe2 j x B cB2 c E 0 (Nat.sub lo0 1) (Nat.mul AM2 w2) step2 &&
    stripe2 j x B cB2 c E 0 (Nat.sub lo0 1) (Nat.mul AM2 (Nat.sub D w2)) step2
  | .qs1 q a rz w nr1 y2 =>
    Nat.ble 1 w && Nat.ble (Nat.succ w) D &&
    bif left then
      checkQSplit j 0 x B cB2 E k q a rz &&
      let M1 := checkQMul 1 q
      Nat.ble 1 M1 &&
      let wM := Nat.mod (Nat.mul M1 w) D
      Nat.beq (Nat.mod (Nat.mul E (Nat.mul wM wM)) D) (Nat.mod C0 D) &&
      let AM := Nat.mul A M1
      let step := Nat.mul AM D
      stripe0 j x B cB2 c E lo0 hiT (Nat.mul AM w) step &&
      stripe0 j x B cB2 c E lo0 hiT (Nat.mul AM (Nat.sub D w)) step
    else
      checkQSplit j 1 x B cB2 E k q a rz &&
      let M1 := checkQMul (checkNRList j.p k E false nr1 1) q
      Nat.ble 1 M1 &&
      let wM := Nat.mod (Nat.mul M1 w) D
      Nat.beq (Nat.mod (Nat.add (Nat.mul E (Nat.mul wM wM)) C0) D) 0 &&
      let AM := Nat.mul A M1
      let step := Nat.mul AM D
      let lo1 := bif isBig then Nat.sub u 1 else 0
      stripe1 j x B cB2 c E lo1 hiT (Nat.mul AM w) step &&
      stripe1 j x B cB2 c E lo1 hiT (Nat.mul AM (Nat.sub D w)) step &&
      (bif isBig then true else isNRAdd j.p gNeg E y2)
  | .qs2 q a rz w nr2 y1 =>
    !left && !isBig &&
    isNRAdd j.p g E y1 &&
    Nat.ble 1 w && Nat.ble (Nat.succ w) D &&
    checkQSplit j 2 x B cB2 E k q a rz &&
    let M2 := checkQMul (checkNRList j.p k E true nr2 1) q
    Nat.ble 1 M2 &&
    let wM := Nat.mod (Nat.mul M2 w) D
    Nat.beq (Nat.mod (Nat.mul E (Nat.mul wM wM)) D) (Nat.mod C0 D) &&
    let AM := Nat.mul A M2
    let step := Nat.mul AM D
    stripe2 j x B cB2 c E 0 (Nat.sub lo0 1) (Nat.mul AM w) step &&
    stripe2 j x B cB2 c E 0 (Nat.sub lo0 1) (Nat.mul AM (Nat.sub D w)) step
  | .qs12 q1 a1 rz1 w1 nr1 q2 a2 rz2 w2 nr2 =>
    !left && !isBig &&
    Nat.ble 1 w1 && Nat.ble (Nat.succ w1) D &&
    Nat.ble 1 w2 && Nat.ble (Nat.succ w2) D &&
    checkQSplit j 1 x B cB2 E k q1 a1 rz1 &&
    checkQSplit j 2 x B cB2 E k q2 a2 rz2 &&
    let M1 := checkQMul (checkNRList j.p k E false nr1 1) q1
    let M2 := checkQMul (checkNRList j.p k E true nr2 1) q2
    Nat.ble 1 M1 && Nat.ble 1 M2 &&
    let w1M := Nat.mod (Nat.mul M1 w1) D
    let w2M := Nat.mod (Nat.mul M2 w2) D
    Nat.beq (Nat.mod (Nat.add (Nat.mul E (Nat.mul w1M w1M)) C0) D) 0 &&
    Nat.beq (Nat.mod (Nat.mul E (Nat.mul w2M w2M)) D) (Nat.mod C0 D) &&
    let AM1 := Nat.mul A M1
    let step1 := Nat.mul AM1 D
    let AM2 := Nat.mul A M2
    let step2 := Nat.mul AM2 D
    stripe1 j x B cB2 c E 0 hiT (Nat.mul AM1 w1) step1 &&
    stripe1 j x B cB2 c E 0 hiT (Nat.mul AM1 (Nat.sub D w1)) step1 &&
    stripe2 j x B cB2 c E 0 (Nat.sub lo0 1) (Nat.mul AM2 w2) step2 &&
    stripe2 j x B cB2 c E 0 (Nat.sub lo0 1) (Nat.mul AM2 (Nat.sub D w2)) step2
  | _ => false

def checkSlowEven (j : Job) (left : Bool) (u B E : ℕ) (h : SlowHint) : Bool :=
  let k := Nat.mul j.m u
  let eMod := Nat.land E 1
  Nat.ble 2 B && Nat.ble 1 eMod &&
  let (A, k0) := bif Nat.beq (Nat.land k 1) 0 then stripP 2 40 1 k else (1, k)
  Nat.ble 1 (Nat.land k0 1) &&
  let B0 := Nat.mul B A
  let D := Nat.mul B0 B0
  let C0 := Nat.mul k0 k0
  let c := Nat.mul k k
  let cB2 := Nat.mul (Nat.mul B B) c
  let x := Nat.mul j.big u
  let isBig := Nat.beq B j.big
  let hiT := bif isBig then Nat.sub j.m 1 else Nat.div (Nat.sub j.t 1) B
  let lo0 := bif isBig then u else Nat.div x B
  match h with
  | .nr _ _ =>
    let m8 := bif Nat.beq D 4 then 3 else 7
    let em := Nat.land E m8
    bif left then Nat.ble 2 em
    else
      bif isBig then !(Nat.beq em m8)
      else Bool.and (!(Nat.beq em m8)) (Nat.ble 2 em)
  | .p2 mode nr1 nr2 =>
    Nat.beq D 4 &&
    let em := Nat.land E 3
    bif left then
      Nat.beq mode 1 && Nat.beq em 1 && stripe0 j x B cB2 c E lo0 hiT A (Nat.mul A 2)
    else
      let ok1 := bif Nat.beq (Nat.land mode 1) 1 then
        let M1 := checkNRList 2 k E false nr1 1
        Nat.ble 1 M1 && Nat.beq em 3 &&
        let AM1 := Nat.mul A M1
        stripe1 j x B cB2 c E (bif isBig then Nat.sub u 1 else 0) hiT AM1 (Nat.mul AM1 2)
      else !(Nat.beq em 3)
      let ok2 := bif isBig then true else
        bif Nat.beq (Nat.land mode 2) 2 then
          let M2 := checkNRList 2 k E true nr2 1
          Nat.ble 1 M2 && Nat.beq em 1 &&
          let AM2 := Nat.mul A M2
          stripe2 j x B cB2 c E 0 (Nat.sub lo0 1) AM2 (Nat.mul AM2 2)
        else Nat.ble 2 em
      ok1 && ok2
  | .qsp2 mode q1 a1 rz1 nr1 q2 a2 rz2 nr2 =>
    Nat.beq D 4 &&
    let em := Nat.land E 3
    bif left then
      Nat.beq mode 1 && Nat.beq em 1 &&
      checkQSplit j 0 x B cB2 E k q1 a1 rz1 &&
      let M1 := checkQMul 1 q1
      Nat.ble 1 M1 &&
      let AM1 := Nat.mul A M1
      stripe0 j x B cB2 c E lo0 hiT AM1 (Nat.mul AM1 2)
    else
      let ok1 := bif Nat.beq (Nat.land mode 1) 1 then
        checkQSplit j 1 x B cB2 E k q1 a1 rz1 &&
        let M1 := checkQMul (checkNRList 2 k E false nr1 1) q1
        Nat.ble 1 M1 && Nat.beq em 3 &&
        let AM1 := Nat.mul A M1
        stripe1 j x B cB2 c E (bif isBig then Nat.sub u 1 else 0) hiT AM1 (Nat.mul AM1 2)
      else !(Nat.beq em 3)
      let ok2 := bif isBig then true else
        bif Nat.beq (Nat.land mode 2) 2 then
          checkQSplit j 2 x B cB2 E k q2 a2 rz2 &&
          let M2 := checkQMul (checkNRList 2 k E true nr2 1) q2
          Nat.ble 1 M2 && Nat.beq em 1 &&
          let AM2 := Nat.mul A M2
          stripe2 j x B cB2 c E 0 (Nat.sub lo0 1) AM2 (Nat.mul AM2 2)
        else Nat.ble 2 em
      ok1 && ok2
  | .r1 w nr1 _ =>
    Nat.ble 16 D &&
    let half := Nat.shiftRight D 1
    Nat.ble 1 w && Nat.ble (Nat.succ w) half &&
    bif left then
      let stepH := Nat.mul A half
      Nat.beq (Nat.mod (Nat.mul E (Nat.mul w w)) D) (Nat.mod C0 D) &&
      stripe0 j x B cB2 c E lo0 hiT (Nat.mul A w) stepH &&
      stripe0 j x B cB2 c E lo0 hiT (Nat.mul A (Nat.sub half w)) stepH
    else
      let M1 := checkNRList 2 k E false nr1 1
      Nat.ble 1 M1 &&
      let wM := Nat.mod (Nat.mul M1 w) half
      Nat.beq (Nat.mod (Nat.add (Nat.mul E (Nat.mul wM wM)) C0) D) 0 &&
      let AM1 := Nat.mul A M1
      let stepH := Nat.mul AM1 half
      stripe1 j x B cB2 c E (bif isBig then Nat.sub u 1 else 0) hiT (Nat.mul AM1 w) stepH &&
      stripe1 j x B cB2 c E (bif isBig then Nat.sub u 1 else 0) hiT (Nat.mul AM1 (Nat.sub half w)) stepH &&
      (bif isBig then true else Nat.ble 2 (Nat.land E 7))
  | .r2 w nr2 _ =>
    !left && Nat.ble 16 D && !isBig && !(Nat.beq (Nat.land E 7) 7) &&
    let half := Nat.shiftRight D 1
    Nat.ble 1 w && Nat.ble (Nat.succ w) half &&
    let M2 := checkNRList 2 k E true nr2 1
    Nat.ble 1 M2 &&
    let wM := Nat.mod (Nat.mul M2 w) half
    Nat.beq (Nat.mod (Nat.mul E (Nat.mul wM wM)) D) (Nat.mod C0 D) &&
    let AM2 := Nat.mul A M2
    let stepH := Nat.mul AM2 half
    stripe2 j x B cB2 c E 0 (Nat.sub lo0 1) (Nat.mul AM2 w) stepH &&
    stripe2 j x B cB2 c E 0 (Nat.sub lo0 1) (Nat.mul AM2 (Nat.sub half w)) stepH
  | .qs1 q a rz w nr1 _ =>
    Nat.ble 16 D &&
    let half := Nat.shiftRight D 1
    Nat.ble 1 w && Nat.ble (Nat.succ w) half &&
    bif left then
      checkQSplit j 0 x B cB2 E k q a rz &&
      let M1 := checkQMul 1 q
      Nat.ble 1 M1 &&
      let wM := Nat.mod (Nat.mul M1 w) half
      Nat.beq (Nat.mod (Nat.mul E (Nat.mul wM wM)) D) (Nat.mod C0 D) &&
      let AM1 := Nat.mul A M1
      let stepH := Nat.mul AM1 half
      stripe0 j x B cB2 c E lo0 hiT (Nat.mul AM1 w) stepH &&
      stripe0 j x B cB2 c E lo0 hiT (Nat.mul AM1 (Nat.sub half w)) stepH
    else
      checkQSplit j 1 x B cB2 E k q a rz &&
      let M1 := checkQMul (checkNRList 2 k E false nr1 1) q
      Nat.ble 1 M1 &&
      let wM := Nat.mod (Nat.mul M1 w) half
      Nat.beq (Nat.mod (Nat.add (Nat.mul E (Nat.mul wM wM)) C0) D) 0 &&
      let AM1 := Nat.mul A M1
      let stepH := Nat.mul AM1 half
      stripe1 j x B cB2 c E (bif isBig then Nat.sub u 1 else 0) hiT (Nat.mul AM1 w) stepH &&
      stripe1 j x B cB2 c E (bif isBig then Nat.sub u 1 else 0) hiT (Nat.mul AM1 (Nat.sub half w)) stepH &&
      (bif isBig then true else Nat.ble 2 (Nat.land E 7))
  | .qs2 q a rz w nr2 _ =>
    !left && Nat.ble 16 D && !isBig && !(Nat.beq (Nat.land E 7) 7) &&
    let half := Nat.shiftRight D 1
    Nat.ble 1 w && Nat.ble (Nat.succ w) half &&
    checkQSplit j 2 x B cB2 E k q a rz &&
    let M2 := checkQMul (checkNRList 2 k E true nr2 1) q
    Nat.ble 1 M2 &&
    let wM := Nat.mod (Nat.mul M2 w) half
    Nat.beq (Nat.mod (Nat.mul E (Nat.mul wM wM)) D) (Nat.mod C0 D) &&
    let AM2 := Nat.mul A M2
    let stepH := Nat.mul AM2 half
    stripe2 j x B cB2 c E 0 (Nat.sub lo0 1) (Nat.mul AM2 w) stepH &&
    stripe2 j x B cB2 c E 0 (Nat.sub lo0 1) (Nat.mul AM2 (Nat.sub half w)) stepH
  | _ => false

def checkSlowOne (j : Job) (g gNeg : ℕ) (left : Bool) (u B E : ℕ) (h : SlowHint) : Bool :=
  match h with
  | .solo ds => checkSlowSolo j left u B E ds
  | .divP => Nat.ble 2 B && Nat.beq (Nat.mod E j.p) 0 && Nat.ble 1 (Nat.mod (Nat.mul j.m u) j.p)
  | _ => bif Nat.beq j.p 2 then checkSlowEven j left u B E h else checkSlowOdd j g gNeg left u B E h

def descendCheck (j : Job) (g gNeg : ℕ) (left : Bool) (u : ℕ) : ℕ → ℕ → ℕ → SlowHint → Bool
  | 0, _, _, _ => false
  | s+1, B, E, h =>
    let p2 := Nat.mul j.p j.p
    bif Bool.and (Nat.ble 2 B) (Nat.beq (Nat.mod E p2) 0) then
      descendCheck j g gNeg left u s (Nat.div B j.p) (Nat.div E p2) h
    else checkSlowOne j g gNeg left u B E h

def scanLeftChunks (j : Job) (m p p2 big D B2 m2 hi g gNeg mask stop : ℕ) : ℕ → List Chunk → Bool
  | u, [] => Nat.beq u stop
  | u, .fast len bits :: cs =>
    !(Nat.beq p 2) && Nat.ble 1 (Nat.mod m p) &&
    Nat.ble 1 (Nat.mod u p) && Nat.ble (Nat.add (Nat.mod u p) len) p &&
    runFastLeft j m p p2 big D B2 m2 hi gNeg mask u bits len &&
    scanLeftChunks j m p p2 big D B2 m2 hi g gNeg mask stop (Nat.add u len) cs
  | u, .slow h :: cs =>
    let E := Nat.add m2 (Nat.mul u u)
    descendCheck j g gNeg true u 17 big E h &&
    scanLeftChunks j m p p2 big D B2 m2 hi g gNeg mask stop (Nat.add u 1) cs

def scanRightChunks (j : Job) (m p p2 big D B2 m2 hi g gNeg mask stop : ℕ) : ℕ → List Chunk → Bool
  | u, [] => Nat.beq u stop
  | u, .fast len bits :: cs =>
    !(Nat.beq p 2) && Nat.ble 1 (Nat.mod m p) &&
    Nat.ble 1 (Nat.mod u p) && Nat.ble (Nat.add (Nat.mod u p) len) p &&
    runFastRight j m p p2 big D B2 m2 hi g mask u bits len &&
    scanRightChunks j m p p2 big D B2 m2 hi g gNeg mask stop (Nat.add u len) cs
  | u, .slow h :: cs =>
    let E := Nat.sub m2 (Nat.mul u u)
    descendCheck j g gNeg false u 17 big E h &&
    scanRightChunks j m p p2 big D B2 m2 hi g gNeg mask stop (Nat.add u 1) cs

end Reciprocal79

namespace Reciprocal79

-- Untrusted hint builders (evaluated by eval% only)
def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

def findNRList (p k E : ℕ) (neg : Bool) : (NRList × ℕ) := Id.run do
  let mut res : NRList := []
  let mut M := 1
  for q in smallPrimes do
    if q == p || k % q != 0 || E % q == 0 then continue
    let ok :=
      if q == 2 then (E % 4) == (if neg then 1 else 3)
      else
        let mq := qrMaskOf q
        let em := E % q
        let val := if neg then q - em else em
        ((mq >>> val) &&& 1) == 0
    if ok then
      let mut kv := k
      let mut a := 0
      let mut Q := 1
      for _ in [0:40] do
        if kv % q != 0 then break
        kv := kv / q; a := a + 1; Q := Q * q
      res := (q, a) :: res
      M := M * Q
  return (res, M)

def unitParts (k : ℕ) (E : ℕ) : Split := Id.run do
  let N := k*k / Nat.gcd (k*k) E
  let mut seen := 1
  let mut r := []
  let mut v := k
  for _ in [0:50] do
    if v < 2 then break
    let q := v.minFac
    if seen % q != 0 then
      seen := seen * q
      let mut d := 1
      let mut a := 0
      for _ in [0:45] do
        if (q*N) % (d*q*(d*q)) != 0 then break
        d := d*q; a := a+1
      if a > 0 then r := (q,a)::r
    v := v/q
  return r

def modInv (a m : ℕ) : ℕ :=
  ((Nat.gcdA (a % m) m : ℤ) % (m : ℤ) + (m : ℤ)).toNat % m

def makeSqTbl (p : ℕ) : Array ℕ := Id.run do
  if p == 2 then return #[]
  let mut a := Array.replicate p 0
  for s in [1:p] do
    a := a.set! ((s * s) % p) s
  return a

def findNonRes (p : ℕ) (sqTbl : Array ℕ) : ℕ := Id.run do
  if p == 2 then return 0
  for g in [2:p] do
    if sqTbl[g]! == 0 then return g
  return 0

def solveOdd (E : ℕ) (neg : Bool) (k0 p D : ℕ) (sqTbl : Array ℕ) : Option ℕ := Id.run do
  let ep := E % p
  let eSgnP := if neg then (p - ep) % p else ep
  let invE := modInv eSgnP p
  let s0 := sqTbl[invE]!
  if s0 == 0 then return none
  let mut s := s0
  let mut M := p
  for _ in [0:10] do
    if M >= D then break
    let M2 := min (M * M) D
    let stepM := M2 / M
    let eSgn := if neg then (M2 - (E % M2)) % M2 else E % M2
    let prod := (eSgn * ((s * s) % M2)) % M2
    let rem := (M2 + 1 - prod) % M2
    let qRem := rem / M
    let denom := (2 * eSgn * s) % stepM
    let tVal := (qRem * modInv denom stepM) % stepM
    s := (s + M * tVal) % M2
    M := M2
  return some ((k0 * s) % D)

def solveEven (E : ℕ) (neg : Bool) (k0 D : ℕ) : Option ℕ := Id.run do
  let e8 := if neg then (8 - E % 8) % 8 else E % 8
  if e8 != 1 then return none
  let mut s := 1
  let mut M := 8
  for _ in [0:80] do
    if M >= D then break
    let M2 := min (M * 2) D
    let eSgn := if neg then (M2 - (E % M2)) % M2 else E % M2
    let prod := (eSgn * ((s * s) % M2)) % M2
    if prod != 1 then s := (s + M / 2) % M2
    M := M2
  let half := D / 2
  let w := (k0 * s) % half
  return some (if w == 0 then half else w)

def sqrtNegOneMod (q : ℕ) : ℕ := Id.run do
  if q % 4 != 1 then return 0
  let exp := (q - 1) / 4
  for a in [2:100] do
    if a >= q then break
    let cand := powModAux q 17 a exp 1
    if (cand * cand) % q == q - 1 then return cand
  return 0

def solveOddQ (E : ℕ) (neg : Bool) (kB q Dq m u R : ℕ) : Option ℕ := Id.run do
  let t := if m % q == 0 then u % q else m % q
  if t == 0 then return none
  let r0 := (R * modInv t q) % q
  let eSgnP := if neg then (q - E % q) % q else E % q
  let mut s0 := 0
  if (eSgnP * ((r0 * r0) % q)) % q == 1 then
    s0 := r0
  else if q % 4 == 1 then
    let ji := sqrtNegOneMod q
    if ji == 0 then return none
    let c := (ji * r0) % q
    if (eSgnP * ((c * c) % q)) % q == 1 then s0 := c else return none
  else
    return none
  let mut s := s0
  let mut M := q
  for _ in [0:12] do
    if M >= Dq then break
    let M2 := min (M * M) Dq
    let stepM := M2 / M
    let eSgn := if neg then (M2 - (E % M2)) % M2 else E % M2
    let prod := (eSgn * ((s * s) % M2)) % M2
    let rem := (M2 + 1 - prod) % M2
    let qRem := rem / M
    let denom := (2 * eSgn * s) % stepM
    let tVal := (qRem * modInv denom stepM) % stepM
    s := (s + M * tVal) % M2
    M := M2
  let rz := (kB * s) % Dq
  if rz == 0 || rz >= Dq then return none
  let Cq := kB * kB
  let ok := if neg then (E * (rz * rz) + Cq) % Dq == 0 else (E * (rz * rz)) % Dq == Cq % Dq
  if ok then return some rz else return none

def bestQSplit (j : Job) (i B E k u M spanV spanZ stepV nStripes : ℕ) : (ℕ × ℕ × ℕ) := Id.run do
  let curTr := nStripes * spanV / stepV
  if curTr < 14 then return (0, 0, 0)
  let mut bestTr := curTr
  let mut best : (ℕ × ℕ × ℕ) := (0, 0, 0)
  let R := j.big / B
  let mut rem := k
  for _ in [0:40] do
    if rem < 2 then break
    let q := rem.minFac
    let mut a := 0
    let mut qa := 1
    for _ in [0:40] do
      if rem % q != 0 then break
      rem := rem / q; a := a + 1; qa := qa * q
    if q == 2 || q == j.p || q > 6552 || E % q == 0 || M % q == 0 then continue
    let Dq := qa * qa
    let stepZ := qa * Dq
    let newTr := nStripes * spanV / (stepV * q) + 2 * spanZ / stepZ + 8
    if newTr < bestTr then
      let kq := k / qa
      match solveOddQ E (i == 2) (kq * B) q Dq j.m u R with
      | some rz =>
        bestTr := newTr
        best := (q, a, rz)
      | none => pure ()
  return best

def makeChunks (j : Job) (g : ℕ) (sqTbl : Array ℕ) (left : Bool) (lo hi : ℕ) : List Chunk := Id.run do
  let mut chunks : Array Chunk := #[]
  let mut curLen := 0
  let mut curBits := 0
  let m := j.m
  let p := j.p
  let p2 := p * p
  let big := j.big
  let t := j.t
  let hasMask := qrMaskOf p != 0
  for u in [lo:hi] do
    let E0 := if left then m*m + u*u else m*m - u*u
    let k := m * u
    let mut E := E0
    let mut B := big
    for _ in [0:16] do
      if B <= 1 || E % p2 != 0 then break
      E := E / p2; B := B / p
    let isBig := B == big
    if isBig && p != 2 && k % p != 0 then
      if E % p == 0 then
        curBits := curBits + (1 <<< (32 * curLen))
        curLen := curLen + 1
        if curLen == 64 then
          chunks := chunks.push (.fast curLen curBits); curLen := 0; curBits := 0
        continue
      let D := big * big
      match solveOdd E (!left) k p D sqTbl with
      | none =>
        let em := E % p
        let tgt := if left then em else p - em
        let val := if hasMask then 0 else sqTbl[(g * tgt) % p]!
        curBits := curBits + ((val <<< 2) <<< (32 * curLen))
        curLen := curLen + 1
        if curLen == 64 then
          chunks := chunks.push (.fast curLen curBits); curLen := 0; curBits := 0
        continue
      | some w =>
        let lo1 := if left then u else u - 1
        let spanV := m - 1 - lo1
        let estTr := 2 * spanV / D
        let (nr1, M1) := if (!left) && estTr >= 10 then findNRList p k E false else ([], 1)
        let x := big * u
        let spanZ := if left then t - 1 - x else x - 1
        let (q1, a1, rz1) :=
          if 2 * spanV / (D * M1) >= 16 then
            bestQSplit j (if left then 0 else 1) big E k u M1 spanV spanZ (D * M1) 2
          else (0, 0, 0)
        if q1 > 0 then
          if curLen > 0 then
            chunks := chunks.push (.fast curLen curBits); curLen := 0; curBits := 0
          let Mtot := M1 * q1
          let wAdj := (w * modInv Mtot D) % D
          chunks := chunks.push (.slow (.qs1 q1 a1 rz1 wAdj nr1 0))
        else if M1 > 1 && estTr >= estTr / M1 + 7 then
          if curLen > 0 then
            chunks := chunks.push (.fast curLen curBits); curLen := 0; curBits := 0
          let wAdj := (w * modInv M1 D) % D
          chunks := chunks.push (.slow (.r1 wAdj nr1 0))
        else
          let tbit := if m <= w && w + m <= D then 3 else 2
          curBits := curBits + (((w <<< 2) + tbit) <<< (32 * curLen))
          curLen := curLen + 1
          if curLen == 64 then
            chunks := chunks.push (.fast curLen curBits); curLen := 0; curBits := 0
        continue
    if curLen > 0 then
      chunks := chunks.push (.fast curLen curBits); curLen := 0; curBits := 0
    if B == 1 then
      chunks := chunks.push (.slow (.solo (unitParts k E)))
    else if E % p == 0 then
      chunks := chunks.push (.slow .divP)
    else
      let mut A := 1
      let mut k0 := k
      for _ in [0:40] do
        if k0 % p != 0 then break
        A := A * p; k0 := k0 / p
      let B0 := B * A
      let D := B0 * B0
      let hiT := if isBig then m - 1 else (t - 1) / B
      let lo0 := if isBig then u else (big * u) / B
      let x := big * u
      if p == 2 then
        if D == 4 then
          let em := E % 4
          if left then
            if em == 1 then
              let spanV := hiT - lo0
              let (q1, a1, rz1) := bestQSplit j 0 B E k u 1 spanV (t - 1 - x) (2 * A) 1
              if q1 > 0 then chunks := chunks.push (.slow (.qsp2 1 q1 a1 rz1 [] 0 0 0 []))
              else chunks := chunks.push (.slow (.p2 1 [] []))
            else chunks := chunks.push (.slow (.nr 0 0))
          else
            let m1 := if em == 3 then 1 else 0
            let m2 := if !isBig && em == 1 then 2 else 0
            let mode := m1 + m2
            if mode == 0 then chunks := chunks.push (.slow (.nr 0 0))
            else
              let lo1 := if isBig then u - 1 else 0
              let spanV1 := hiT - lo1
              let (nr1, M1) := if m1 == 1 && spanV1 / (2 * A) >= 6 then findNRList 2 k E false else ([], 1)
              let (q1, a1, rz1) := if m1 == 1 then bestQSplit j 1 B E k u M1 spanV1 (x - 1) (2 * A * M1) 1 else (0, 0, 0)
              let spanV2 := lo0 - 1
              let (nr2, M2) := if m2 == 2 && spanV2 / (2 * A) >= 6 then findNRList 2 k E true else ([], 1)
              let (q2, a2, rz2) := if m2 == 2 then bestQSplit j 2 B E k u M2 spanV2 (t - 1) (2 * A * M2) 1 else (0, 0, 0)
              if q1 > 0 || q2 > 0 then
                chunks := chunks.push (.slow (.qsp2 mode q1 a1 rz1 nr1 q2 a2 rz2 nr2))
              else
                chunks := chunks.push (.slow (.p2 mode nr1 nr2))
        else
          let half := D / 2
          let step := A * half
          if left then
            match solveEven E false k0 D with
            | some w =>
              let spanV := hiT - lo0
              let (q1, a1, rz1) := bestQSplit j 0 B E k u 1 spanV (t - 1 - x) step 2
              if q1 > 0 then
                let w' := (w * modInv q1 half) % half
                chunks := chunks.push (.slow (.qs1 q1 a1 rz1 w' [] 0))
              else chunks := chunks.push (.slow (.r1 w [] 0))
            | none => chunks := chunks.push (.slow (.nr 0 0))
          else
            let r1 := solveEven E true k0 D
            let r2 := if isBig then none else solveEven E false k0 D
            match r1, r2 with
            | none, none => chunks := chunks.push (.slow (.nr 0 0))
            | some w1, none =>
              let lo1 := if isBig then u - 1 else 0
              let spanV1 := hiT - lo1
              let (nr1, M1) := if 2 * spanV1 / step >= 6 then findNRList 2 k E false else ([], 1)
              let (q1, a1, rz1) := bestQSplit j 1 B E k u M1 spanV1 (x - 1) (step * M1) 2
              if q1 > 0 then
                let w1' := (w1 * modInv (M1 * q1) half) % half
                chunks := chunks.push (.slow (.qs1 q1 a1 rz1 w1' nr1 0))
              else
                let w1' := (w1 * modInv M1 half) % half
                chunks := chunks.push (.slow (.r1 w1' nr1 0))
            | none, some w2 =>
              let spanV2 := lo0 - 1
              let (nr2, M2) := if 2 * spanV2 / step >= 6 then findNRList 2 k E true else ([], 1)
              let (q2, a2, rz2) := bestQSplit j 2 B E k u M2 spanV2 (t - 1) (step * M2) 2
              if q2 > 0 then
                let w2' := (w2 * modInv (M2 * q2) half) % half
                chunks := chunks.push (.slow (.qs2 q2 a2 rz2 w2' nr2 0))
              else
                let w2' := (w2 * modInv M2 half) % half
                chunks := chunks.push (.slow (.r2 w2' nr2 0))
            | some w1, some w2 =>
              let (nr1, M1) := if 2 * hiT / step >= 6 then findNRList 2 k E false else ([], 1)
              let (nr2, M2) := if 2 * (lo0 - 1) / step >= 6 then findNRList 2 k E true else ([], 1)
              let w1' := (w1 * modInv M1 half) % half
              let w2' := (w2 * modInv M2 half) % half
              chunks := chunks.push (.slow (.r12 w1' w2' nr1 nr2))
      else
        let step := A * D
        let em := E % p
        let nem := p - em
        if left then
          match solveOdd E false k0 p D sqTbl with
          | some w =>
            let spanV := hiT - lo0
            let (q1, a1, rz1) := bestQSplit j 0 B E k u 1 spanV (t - 1 - x) step 2
            if q1 > 0 then
              let w' := (w * modInv q1 D) % D
              chunks := chunks.push (.slow (.qs1 q1 a1 rz1 w' [] 0))
            else chunks := chunks.push (.slow (.r1 w [] 0))
          | none => chunks := chunks.push (.slow (.nr sqTbl[(g * em) % p]! 0))
        else
          let r1 := solveOdd E true k0 p D sqTbl
          let r2 := if isBig then none else solveOdd E false k0 p D sqTbl
          match r1, r2 with
          | none, none =>
            let y1 := sqTbl[(g * nem) % p]!
            let y2 := if isBig then 0 else sqTbl[(g * em) % p]!
            chunks := chunks.push (.slow (.nr y1 y2))
          | some w1, none =>
            let lo1 := if isBig then u - 1 else 0
            let spanV1 := hiT - lo1
            let (nr1, M1) := if 2 * spanV1 / step >= 6 then findNRList p k E false else ([], 1)
            let (q1, a1, rz1) := bestQSplit j 1 B E k u M1 spanV1 (x - 1) (step * M1) 2
            let y2 := if isBig then 0 else sqTbl[(g * em) % p]!
            if q1 > 0 then
              let w1' := (w1 * modInv (M1 * q1) D) % D
              chunks := chunks.push (.slow (.qs1 q1 a1 rz1 w1' nr1 y2))
            else
              let w1' := (w1 * modInv M1 D) % D
              chunks := chunks.push (.slow (.r1 w1' nr1 y2))
          | none, some w2 =>
            let spanV2 := lo0 - 1
            let (nr2, M2) := if 2 * spanV2 / step >= 6 then findNRList p k E true else ([], 1)
            let (q2, a2, rz2) := bestQSplit j 2 B E k u M2 spanV2 (t - 1) (step * M2) 2
            let y1 := sqTbl[(g * nem) % p]!
            if q2 > 0 then
              let w2' := (w2 * modInv (M2 * q2) D) % D
              chunks := chunks.push (.slow (.qs2 q2 a2 rz2 w2' nr2 y1))
            else
              let w2' := (w2 * modInv M2 D) % D
              chunks := chunks.push (.slow (.r2 w2' nr2 y1))
          | some w1, some w2 =>
            let spanV1 := hiT
            let spanV2 := lo0 - 1
            let (nr1, M1) := if 2 * spanV1 / step >= 6 then findNRList p k E false else ([], 1)
            let (nr2, M2) := if 2 * spanV2 / step >= 6 then findNRList p k E true else ([], 1)
            let (q1, a1, rz1) := bestQSplit j 1 B E k u M1 spanV1 (x - 1) (step * M1) 2
            let (q2, a2, rz2) := bestQSplit j 2 B E k u M2 spanV2 (t - 1) (step * M2) 2
            if q1 > 0 || q2 > 0 then
              let M1t := if q1 > 0 then M1 * q1 else M1
              let M2t := if q2 > 0 then M2 * q2 else M2
              let w1' := (w1 * modInv M1t D) % D
              let w2' := (w2 * modInv M2t D) % D
              chunks := chunks.push (.slow (.qs12 q1 a1 rz1 w1' nr1 q2 a2 rz2 w2' nr2))
            else
              let w1' := (w1 * modInv M1 D) % D
              let w2' := (w2 * modInv M2 D) % D
              chunks := chunks.push (.slow (.r12 w1' w2' nr1 nr2))
  if curLen > 0 then
    chunks := chunks.push (.fast curLen curBits)
  return chunks.toList

end Reciprocal79

namespace Reciprocal79

-- Soundness proofs: primes, QR masks, non-residues, roots
theorem andRec {n k : ℕ} {f : ℕ → Bool} (hk : k < n)
    (h : Nat.rec (motive := fun _ => Bool) true (fun i r => Bool.and (f i) r) n = true) :
    f k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hh := Bool.and_eq_true _ _ |>.mp h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | lt
    · exact hh.1
    · exact ih lt hh.2

set_option maxHeartbeats 10000000 in
theorem allPrimeBits : primeTableOK = true := by decide +kernel

theorem primeTest_sound {p : ℕ} (hp : primeTest p = true) : p.Prime := by
  have hl : p ≤ 6552 := Nat.ble_eq.mp (Bool.and_eq_true _ _ |>.mp hp).1
  have h := andRec (k := p) (n := 6553)
    (f := fun k => Bool.or (!(primeTest k)) (Nat.ble 2 k && nonfactor k (k.sqrt - 1)))
    (by omega) allPrimeBits
  simp only [hp, Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.ble_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro m hm hsm hd
  have hn := andRec (k := m-2) (n := p.sqrt-1)
    (f := fun k => Nat.ble 1 (Nat.mod p (Nat.add k 2))) (by omega) h.2
  rw [Nat.ble_eq] at hn
  change 1 ≤ p % (m-2+2) at hn
  rw [Nat.sub_add_cancel hm, Nat.mod_eq_zero_of_dvd hd] at hn
  omega

theorem primeTest_le {p : ℕ} (hp : primeTest p = true) : p ≤ 6552 :=
  Nat.ble_eq.mp (Bool.and_eq_true _ _ |>.mp hp).1

def qrPrimes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

def qrMaskAllOK : Bool :=
  qrPrimes.all fun p =>
    (List.range p).all fun x =>
      Nat.beq (Nat.land (Nat.shiftRight (qrMaskOf p) (Nat.mod (Nat.mul x x) p)) 1) 1

theorem qrMaskAllOK_true : qrMaskAllOK = true := by decide +kernel

theorem qrMask_mem {p : ℕ} (h : 1 ≤ qrMaskOf p) : p ∈ qrPrimes := by
  unfold qrMaskOf at h
  split at h <;> simp [qrPrimes] at h ⊢

theorem qrMask_prime {p : ℕ} (h : 1 ≤ qrMaskOf p) : p.Prime ∧ p ≠ 2 := by
  have hm := qrMask_mem h
  simp only [qrPrimes, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact ⟨by decide, by decide⟩

theorem qrMask_not_sq {p r : ℕ} (hm : 1 ≤ qrMaskOf p)
    (hz : Nat.land (Nat.shiftRight (qrMaskOf p) r) 1 = 0) (x : ℕ) :
    (x * x) % p ≠ r := by
  intro he
  have hp := (qrMask_prime hm).1
  have hmem := qrMask_mem hm
  have h1 := List.all_eq_true.mp qrMaskAllOK_true p hmem
  have hx : x % p < p := Nat.mod_lt x hp.pos
  have h2 := List.all_eq_true.mp h1 (x % p) (List.mem_range.mpr hx)
  rw [Nat.beq_eq] at h2
  have hsq : Nat.mod (Nat.mul (x % p) (x % p)) p = r := by
    change ((x % p) * (x % p)) % p = r
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, he]
  rw [hsq] at h2
  omega

theorem qrMask_not_isSquare {p r : ℕ} (hm : 1 ≤ qrMaskOf p) (hr : r < p)
    (hz : Nat.land (Nat.shiftRight (qrMaskOf p) r) 1 = 0) :
    ¬ IsSquare (r : ZMod p) := by
  rintro ⟨s, hs⟩
  have hp := (qrMask_prime hm).1
  have : NeZero p := ⟨hp.ne_zero⟩
  have hval : ((s.val * s.val : ℕ) : ZMod p) = (r : ZMod p) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ← hs]
  rw [ZMod.natCast_eq_natCast_iff'] at hval
  rw [Nat.mod_eq_of_lt hr] at hval
  exact qrMask_not_sq hm hz s.val hval

theorem powModAux_sound (m : ℕ) : ∀ k b e acc, 0 < m → e < 2^k →
    powModAux m k b e acc % m = (acc * b^e) % m
  | 0, _, e, _, _, he => by
    have : e = 0 := by omega
    subst e; simp [powModAux]
  | k+1, b, e, acc, hm, he => by
    rw [powModAux]
    cases h0 : Nat.beq e 0 with
    | true =>
      have : e = 0 := Nat.beq_eq.mp h0
      subst e; simp
    | false =>
      simp only [cond_false]
      have hdiv : Nat.shiftRight e 1 = e / 2 := Nat.shiftRight_eq_div_pow e 1
      have hlt : e / 2 < 2^k := by rw [pow_succ'] at he; omega
      have hih := powModAux_sound m k (Nat.mod (Nat.mul b b) m) (e / 2)
        (bif Nat.beq (Nat.land e 1) 1 then Nat.mod (Nat.mul acc b) m else acc) hm hlt
      rw [hdiv, hih]
      have hmod1 : Nat.land e 1 = e % 2 := by
        change e &&& 1 = e % 2; rw [Nat.and_one_is_mod]
      have he2 : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      rw [hmod1]
      cases hbit : Nat.beq (e % 2) 1 with
      | true =>
        have hodd : e % 2 = 1 := Nat.beq_eq.mp hbit
        simp only [cond_true]
        have h1 : b ^ e = b * (b * b) ^ (e / 2) := by
          conv_lhs => rw [he2, hodd, pow_add, pow_one, mul_comm, pow_mul, sq]
        rw [h1]
        change ((acc * b) % m * ((b * b) % m) ^ (e / 2)) % m = (acc * (b * (b * b) ^ (e / 2))) % m
        rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, mul_assoc]
      | false =>
        have heven : e % 2 = 0 := by
          have : e % 2 < 2 := Nat.mod_lt e (by decide)
          have hne : e % 2 ≠ 1 := fun h => Bool.false_ne_true (hbit.symm.trans (Nat.beq_eq.mpr h))
          omega
        simp only [cond_false]
        have h1 : b ^ e = (b * b) ^ (e / 2) := by
          conv_lhs => rw [he2, heven, add_zero, pow_mul, sq]
        rw [h1]
        change (acc * ((b * b) % m) ^ (e / 2)) % m = (acc * (b * b) ^ (e / 2)) % m
        rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem nrGen_not_isSquare {p g : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpl : p ≤ 131072)
    (hg1 : 2 ≤ g) (hg2 : g < p)
    (hpow : powModAux p 17 g (Nat.shiftRight (Nat.sub p 1) 1) 1 = p - 1) :
    ¬ IsSquare (g : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hdiv : Nat.shiftRight (Nat.sub p 1) 1 = (p - 1) / 2 := Nat.shiftRight_eq_div_pow (p - 1) 1
  rw [hdiv] at hpow
  have hmod := powModAux_sound p 17 g ((p - 1) / 2) 1 hp.pos (by omega)
  rw [hpow, one_mul, Nat.mod_eq_of_lt (by omega : p - 1 < p)] at hmod
  have hgp : ((g : ZMod p) ^ ((p - 1) / 2)) = (-1 : ZMod p) := by
    have h1 : ((g ^ ((p - 1) / 2) : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff', ← hmod, Nat.mod_eq_of_lt (by omega : p - 1 < p)]
    rw [Nat.cast_pow] at h1
    rw [h1, Nat.cast_sub hp.one_le, Nat.cast_one, ZMod.natCast_self, zero_sub]
  rintro ⟨s, hs⟩
  have hs0 : s ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hs
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff g p).mp hs)
    omega
  have hodd : 2 * ((p - 1) / 2) = p - 1 := by
    have := hp.eq_two_or_odd.resolve_left hp2; omega
  have h1 : (g : ZMod p) ^ ((p - 1) / 2) = 1 := by
    rw [hs, ← sq, ← pow_mul, hodd]
    exact ZMod.pow_card_sub_one_eq_one hs0
  rw [h1] at hgp
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by
    have h11 : (1 : ZMod p) + 1 = 0 := by
      calc (1 : ZMod p) + 1 = (-1 : ZMod p) + 1 := by rw [← hgp]
      _ = 0 := neg_add_cancel 1
    rw [show (2 : ℕ) = 1 + 1 by rfl, Nat.cast_add, Nat.cast_one]
    exact h11
  have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h2)
  have := hp.two_le
  omega

theorem isNRAdd_pos_sound {p g E y : ℕ} (hp : p.Prime)
    (hg : ¬ IsSquare (g : ZMod p)) (hglt : g < p)
    (hy1 : 1 ≤ y) (hyp : y < p)
    (hmod : (y * y + (p - g) * E) % p = 0) :
    ¬ p ∣ E ∧ ¬ IsSquare ((E % p : ℕ) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcast : ((y : ZMod p) * (y : ZMod p)) = (g : ZMod p) * (E : ZMod p) := by
    have h0 : ((y * y + (p - g) * E : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hmod)
    push_cast [Nat.cast_sub hglt.le, ZMod.natCast_self] at h0
    linear_combination h0
  have hy0 : (y : ZMod p) ≠ 0 := by
    intro h0; have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff y p).mp h0); omega
  have hE0 : (E : ZMod p) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hcast; exact mul_ne_zero hy0 hy0 hcast
  refine ⟨fun hd => hE0 ((ZMod.natCast_eq_zero_iff E p).mpr hd), ?_⟩
  rintro ⟨s, hs⟩
  have hEq : ((E % p : ℕ) : ZMod p) = (E : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq E p)
  rw [hEq] at hs
  have hs0 : s ≠ 0 := by intro h0; rw [h0, mul_zero] at hs; exact hE0 hs
  apply hg
  refine ⟨(y : ZMod p) * s⁻¹, ?_⟩
  have hmul : (y : ZMod p) * (y : ZMod p) = (g : ZMod p) * (s * s) := by rwa [hs] at hcast
  calc (g : ZMod p) = (g : ZMod p) * (s * s) * (s⁻¹ * s⁻¹) := by
        rw [mul_assoc, mul_mul_mul_comm, mul_inv_cancel₀ hs0, mul_one, mul_one]
    _ = ((y : ZMod p) * (y : ZMod p)) * (s⁻¹ * s⁻¹) := by rw [hmul]
    _ = _ := by ring

theorem isNRAdd_neg_sound {p g E y : ℕ} (hp : p.Prime)
    (hg : ¬ IsSquare (g : ZMod p))
    (hy1 : 1 ≤ y) (hyp : y < p)
    (hmod : (y * y + g * E) % p = 0) :
    ¬ p ∣ E ∧ ¬ IsSquare ((p - E % p : ℕ) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcast : ((y : ZMod p) * (y : ZMod p)) = (g : ZMod p) * (-(E : ZMod p)) := by
    have h0 : ((y * y + g * E : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hmod)
    push_cast at h0
    linear_combination h0
  have hy0 : (y : ZMod p) ≠ 0 := by
    intro h0; have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff y p).mp h0); omega
  have hE0 : (E : ZMod p) ≠ 0 := by
    intro h0; rw [h0, neg_zero, mul_zero] at hcast; exact mul_ne_zero hy0 hy0 hcast
  refine ⟨fun hd => hE0 ((ZMod.natCast_eq_zero_iff E p).mpr hd), ?_⟩
  rintro ⟨s, hs⟩
  have hEq : ((E % p : ℕ) : ZMod p) = (E : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq E p)
  have hsub : ((p - E % p : ℕ) : ZMod p) = -(E : ZMod p) := by
    rw [Nat.cast_sub (Nat.mod_lt E hp.pos).le, ZMod.natCast_self, zero_sub, hEq]
  rw [hsub] at hs
  have hs0 : s ≠ 0 := by intro h0; rw [h0, mul_zero] at hs; exact neg_ne_zero.mpr hE0 hs
  apply hg
  refine ⟨(y : ZMod p) * s⁻¹, ?_⟩
  have hmul : (y : ZMod p) * (y : ZMod p) = (g : ZMod p) * (s * s) := by rwa [hs] at hcast
  calc (g : ZMod p) = (g : ZMod p) * (s * s) * (s⁻¹ * s⁻¹) := by
        rw [mul_assoc, mul_mul_mul_comm, mul_inv_cancel₀ hs0, mul_one, mul_one]
    _ = ((y : ZMod p) * (y : ZMod p)) * (s⁻¹ * s⁻¹) := by rw [hmul]
    _ = _ := by ring

theorem not_mul_sq_mod_p {p a b x : ℕ} (hp : p.Prime)
    (hna : ¬ IsSquare (a : ZMod p)) (hb : ¬ p ∣ b) :
    ¬ (a * (x * x) ≡ b * b [MOD p]) := by
  have : Fact p.Prime := ⟨hp⟩
  intro h
  have hc : (a : ZMod p) * ((x : ZMod p) * (x : ZMod p)) = (b : ZMod p) * (b : ZMod p) := by
    have h1 : ((a * (x * x) : ℕ) : ZMod p) = ((b * b : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
    simpa using h1
  have hb0 : (b : ZMod p) ≠ 0 := fun h0 => hb ((ZMod.natCast_eq_zero_iff b p).mp h0)
  have hx0 : (x : ZMod p) ≠ 0 := by
    intro h0; rw [h0, mul_zero, mul_zero] at hc; exact mul_ne_zero hb0 hb0 hc.symm
  apply hna
  refine ⟨(b : ZMod p) * (x : ZMod p)⁻¹, ?_⟩
  calc (a : ZMod p) = (a : ZMod p) * ((x : ZMod p) * (x : ZMod p)) * ((x : ZMod p)⁻¹ * (x : ZMod p)⁻¹) := by
        rw [mul_assoc, mul_mul_mul_comm, mul_inv_cancel₀ hx0, mul_one, mul_one]
    _ = ((b : ZMod p) * (b : ZMod p)) * ((x : ZMod p)⁻¹ * (x : ZMod p)⁻¹) := by rw [hc]
    _ = _ := by ring

theorem odd_sq_roots {p m D v w : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hD : D = p^m)
    (hwp : ¬ p ∣ w) (hw0 : 0 < w) (hwD : w < D)
    (heq : v * v ≡ w * w [MOD D]) : v % D = w ∨ v % D = D - w := by
  have hDpos : 0 < D := by rw [hD]; exact Nat.pow_pos hp.pos
  let r := v % D
  have hrlt : r < D := Nat.mod_lt v hDpos
  have hreq : r * r ≡ w * w [MOD D] :=
    ((Nat.mod_modEq v D).mul (Nat.mod_modEq v D)).trans heq
  have hdvd : D ∣ (r + w) * (if w ≤ r then r - w else w - r) := by
    split_ifs with hle
    · have : (r + w) * (r - w) = r * r - w * w := by
        zify [hle, Nat.mul_le_mul hle hle]; ring
      rw [this]; exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul hle hle)).mp hreq.symm
    · have hle' : r ≤ w := by omega
      have : (r + w) * (w - r) = w * w - r * r := by
        zify [hle', Nat.mul_le_mul hle' hle']; ring
      rw [this]; exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul hle' hle')).mp hreq
  let d := if w ≤ r then r - w else w - r
  have hcop : ¬ (p ∣ (r + w) ∧ p ∣ d) := by
    rintro ⟨h1, h2⟩
    have h2w : p ∣ 2 * w := by
      dsimp only [d] at h2
      split_ifs at h2 with hle
      · have : 2 * w + (r - w) = r + w := by omega
        exact (Nat.dvd_add_left h2).mp (this.symm ▸ h1)
      · have : 2 * w = (r + w) + (w - r) := by omega
        rw [this]; exact dvd_add h1 h2
    rcases hp.dvd_mul.mp h2w with hp2' | hpw
    · exact hp2 (le_antisymm (Nat.le_of_dvd (by decide) hp2') hp.two_le)
    · exact hwp hpw
  have hsplit : D ∣ (r + w) ∨ D ∣ d := by
    rw [hD] at hdvd ⊢
    by_cases h1 : p ∣ (r + w)
    · left
      have h2 : ¬ p ∣ d := fun h2 => hcop ⟨h1, h2⟩
      exact ((hp.coprime_iff_not_dvd.mpr h2).pow_left m).dvd_of_dvd_mul_right hdvd
    · right
      exact ((hp.coprime_iff_not_dvd.mpr h1).pow_left m).dvd_of_dvd_mul_left hdvd
  rcases hsplit with hsum | hdiff
  · right
    obtain ⟨k, hk⟩ := hsum
    have hk1 : k = 1 := by nlinarith
    rw [hk1, mul_one] at hk
    change r = D - w; omega
  · left
    have hdlt : d < D := by dsimp only [d]; split_ifs <;> omega
    have hd0 : d = 0 := by
      by_contra hne; have := Nat.le_of_dvd (by omega) hdiff; omega
    dsimp only [d] at hd0
    split_ifs at hd0 <;> omega

theorem even_sq_roots {m D half v w : ℕ} (hm : 4 ≤ m) (hD : D = 2^m) (hhalf : half = D / 2)
    (hwodd : w % 2 = 1) (hw0 : 0 < w) (hwh : w < half)
    (heq : v * v ≡ w * w [MOD D]) : v % half = w ∨ v % half = half - w := by
  have h2m : D = 2 * half := by
    rw [hhalf, hD]
    have h1 : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    omega
  have hhalf_pow : half = 2 ^ (m - 1) := by
    have h1 : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    omega
  have hhpos : 0 < half := by rw [hhalf_pow]; positivity
  let r := v % half
  have hrlt : r < half := Nat.mod_lt v hhpos
  have hreq : r * r ≡ w * w [MOD D] := by
    have h2h : 2 ∣ half := by rw [hhalf_pow]; exact dvd_pow_self 2 (by omega)
    have hv_eq : v = r + half * (v / half) := by have := (Nat.div_add_mod v half).symm; omega
    have hvr : r * r ≡ v * v [MOD D] := by
      rw [Nat.modEq_iff_dvd' (Nat.mul_le_mul (Nat.mod_le v half) (Nat.mod_le v half))]
      obtain ⟨t, ht⟩ := h2h
      let q := v / half
      have hvq : v = r + half * q := hv_eq
      have hdiff : v * v - r * r = D * (q * r + t * q * q) := by
        have hle : r * r ≤ v * v := Nat.mul_le_mul (Nat.mod_le v half) (Nat.mod_le v half)
        zify [hle]; rw [hvq, h2m, ht]; push_cast; ring
      exact ⟨q * r + t * q * q, hdiff⟩
    exact hvr.trans heq
  have hrodd : r % 2 = 1 := by
    have h2D : 2 ∣ D := by rw [h2m]; exact dvd_mul_right 2 half
    have hmod2 : (r * r) % 2 = (w * w) % 2 := hreq.of_dvd h2D
    rw [Nat.mul_mod, Nat.mul_mod w, hwodd] at hmod2
    have hlt2 : r % 2 < 2 := Nat.mod_lt r (by decide)
    interval_cases h : (r % 2)
    · simp at hmod2
    · rfl
  let d := if w ≤ r then r - w else w - r
  have hdvd : D ∣ (r + w) * d := by
    dsimp only [d]
    split_ifs with hle
    · have : (r + w) * (r - w) = r * r - w * w := by
        zify [hle, Nat.mul_le_mul hle hle]; ring
      rw [this]; exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul hle hle)).mp hreq.symm
    · have hle' : r ≤ w := by omega
      have : (r + w) * (w - r) = w * w - r * r := by
        zify [hle', Nat.mul_le_mul hle' hle']; ring
      rw [this]; exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul hle' hle')).mp hreq
  have hnot4 : ¬ (4 ∣ (r + w) ∧ 4 ∣ d) := by
    rintro ⟨h1, h2⟩
    have h2w : 4 ∣ 2 * w := by
      dsimp only [d] at h2
      split_ifs at h2 with hle
      · have : 2 * w + (r - w) = r + w := by omega
        exact (Nat.dvd_add_left h2).mp (this.symm ▸ h1)
      · have : 2 * w = (r + w) + (w - r) := by omega
        rw [this]; exact dvd_add h1 h2
    omega
  have hsplit : half ∣ (r + w) ∨ half ∣ d := by
    have h2sum : 2 ∣ r + w := by omega
    have h2diff : 2 ∣ d := by dsimp only [d]; split_ifs <;> omega
    obtain ⟨a, ha⟩ := h2sum
    obtain ⟨b, hb⟩ := h2diff
    have hD4 : D = 4 * 2 ^ (m - 2) := by
      rw [hD, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add, show 2 + (m - 2) = m by omega]
    have hab : 2 ^ (m - 2) ∣ a * b := by
      rw [ha, hb, hD4] at hdvd
      have : 2 * a * (2 * b) = 4 * (a * b) := by ring
      rw [this] at hdvd
      exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) hdvd
    have hnot2 : ¬ (2 ∣ a ∧ 2 ∣ b) := by
      rintro ⟨ha2, hb2⟩
      exact hnot4 ⟨by rw [ha]; exact Nat.mul_dvd_mul_left 2 ha2,
                   by rw [hb]; exact Nat.mul_dvd_mul_left 2 hb2⟩
    have hp2 : Nat.Prime 2 := Nat.prime_two
    have hpow2 : 2 ^ (m - 2) ∣ a ∨ 2 ^ (m - 2) ∣ b := by
      by_cases ha2 : 2 ∣ a
      · left
        have hb2 : ¬ 2 ∣ b := fun h => hnot2 ⟨ha2, h⟩
        exact ((hp2.coprime_iff_not_dvd.mpr hb2).pow_left (m - 2)).dvd_of_dvd_mul_right hab
      · right
        exact ((hp2.coprime_iff_not_dvd.mpr ha2).pow_left (m - 2)).dvd_of_dvd_mul_left hab
    have hh2 : half = 2 * 2 ^ (m - 2) := by
      rw [hhalf_pow, show m - 1 = (m - 2) + 1 by omega, pow_succ']
    rcases hpow2 with h1 | h1
    · left; rw [hh2, ha]; exact Nat.mul_dvd_mul_left 2 h1
    · right; rw [hh2, hb]; exact Nat.mul_dvd_mul_left 2 h1
  rcases hsplit with hsum | hdiff
  · right
    obtain ⟨k, hk⟩ := hsum
    have hk1 : k = 1 := by nlinarith
    rw [hk1, mul_one] at hk
    change r = half - w; omega
  · left
    have hdlt : d < half := by dsimp only [d]; split_ifs <;> omega
    have hd0 : d = 0 := by
      by_contra hne; have := Nat.le_of_dvd (by omega) hdiff; omega
    dsimp only [d] at hd0
    split_ifs at hd0 <;> omega

end Reciprocal79

namespace Reciprocal79

-- Soundness of 8x-unrolled loops and stripes
private theorem rem_step {p : Bool} {a r : Bool}
    (h : (bif p then Bool.and a r else r) = true) :
    (bif p then a else true) = true ∧ r = true := by
  cases p <;> simp at h ⊢ <;> exact h

theorem line0Rem_sound {j : Job} {x B cB2 c E b step n k : ℕ} (hk : k < n)
    (h : line0Rem j x B cB2 c E b step n = true) :
    trialV j 0 x B cB2 c E (b + step * k) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hs := rem_step h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
    · exact hs.1
    · exact ih hlt hs.2

theorem line1Rem_sound {j : Job} {x B cB2 c E b step n k : ℕ} (hk : k < n)
    (h : line1Rem j x B cB2 c E b step n = true) :
    trialV j 1 x B cB2 c E (b + step * k) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hs := rem_step h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
    · exact hs.1
    · exact ih hlt hs.2

theorem line2Rem_sound {j : Job} {x B cB2 c E b step n k : ℕ} (hk : k < n)
    (h : line2Rem j x B cB2 c E b step n = true) :
    trialV j 2 x B cB2 c E (b + step * k) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hs := rem_step h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
    · exact hs.1
    · exact ih hlt hs.2

private theorem oct_step_aux {P : ℕ → Bool} {T : ℕ → Bool} {R : Bool} {step v0 : ℕ}
    {remF : ℕ → ℕ → Bool}
    (hrem : ∀ v rem k, k < rem → remF v rem = true → (bif P (v + step * k) then T (v + step * k) else true) = true)
    (hblock :
      (bif P v0 then Bool.and (T v0) (Bool.and (remF (v0 + step) 7) R) else
      bif P (v0 + step) then Bool.and (T (v0 + step)) (Bool.and (remF (v0 + step + step) 6) R) else
      bif P (v0 + step + step) then Bool.and (T (v0 + step + step)) (Bool.and (remF (v0 + step + step + step) 5) R) else
      bif P (v0 + step + step + step) then Bool.and (T (v0 + step + step + step)) (Bool.and (remF (v0 + step + step + step + step) 4) R) else
      bif P (v0 + step + step + step + step) then Bool.and (T (v0 + step + step + step + step)) (Bool.and (remF (v0 + step + step + step + step + step) 3) R) else
      bif P (v0 + step + step + step + step + step) then Bool.and (T (v0 + step + step + step + step + step)) (Bool.and (remF (v0 + step + step + step + step + step + step) 2) R) else
      bif P (v0 + step + step + step + step + step + step) then Bool.and (T (v0 + step + step + step + step + step + step)) (Bool.and (remF (v0 + step + step + step + step + step + step + step) 1) R) else
      bif P (v0 + step + step + step + step + step + step + step) then Bool.and (T (v0 + step + step + step + step + step + step + step)) (Bool.and (remF (v0 + step + step + step + step + step + step + step + step) 0) R) else R) = true) :
    (∀ d < 8, (bif P (v0 + step * d) then T (v0 + step * d) else true) = true) ∧ R = true := by
  have hcheck : ∀ d < 8, (bif P (v0 + step * d) then T (v0 + step * d) else true) = true := by
    intro d hd
    cases h0 : P v0 with
    | true =>
      simp only [h0, cond_true, Bool.and_eq_true] at hblock
      rcases Nat.eq_zero_or_pos d with rfl | hdpos
      · simpa [h0] using hblock.1
      · have := hrem (v0 + step) 7 (d - 1) (by omega) hblock.2.1
        rwa [show v0 + step + step * (d - 1) = v0 + step * d by
          have : step + step * (d - 1) = step * d := by
            calc step + step * (d - 1) = step * (1 + (d - 1)) := by ring
              _ = step * d := by rw [show 1 + (d - 1) = d by omega]
          omega] at this
    | false =>
      simp only [h0, cond_false] at hblock
      cases h1 : P (v0 + step) with
      | true =>
        simp only [h1, cond_true, Bool.and_eq_true] at hblock
        rcases (by omega : d = 0 ∨ d = 1 ∨ 2 ≤ d) with rfl | rfl | hd2
        · simp [h0]
        · simpa [h1] using hblock.1
        · have := hrem (v0 + step + step) 6 (d - 2) (by omega) hblock.2.1
          rwa [show v0 + step + step + step * (d - 2) = v0 + step * d by
            have : step + step + step * (d - 2) = step * d := by
              calc step + step + step * (d - 2) = step * (2 + (d - 2)) := by ring
                _ = step * d := by rw [show 2 + (d - 2) = d by omega]
            omega] at this
      | false =>
        simp only [h1, cond_false] at hblock
        cases h2 : P (v0 + step + step) with
        | true =>
          simp only [h2, cond_true, Bool.and_eq_true] at hblock
          rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ 3 ≤ d) with rfl | rfl | rfl | hd3
          · simp [h0]
          · simpa using (show (bif P (v0 + step) then T (v0 + step) else true) = true by simp [h1])
          · rw [show v0 + step * 2 = v0 + step + step by ring]; simp [h2, hblock.1]
          · have := hrem (v0 + step + step + step) 5 (d - 3) (by omega) hblock.2.1
            rwa [show v0 + step + step + step + step * (d - 3) = v0 + step * d by
              have : step + step + step + step * (d - 3) = step * d := by
                calc step + step + step + step * (d - 3) = step * (3 + (d - 3)) := by ring
                  _ = step * d := by rw [show 3 + (d - 3) = d by omega]
              omega] at this
        | false =>
          simp only [h2, cond_false] at hblock
          cases h3 : P (v0 + step + step + step) with
          | true =>
            simp only [h3, cond_true, Bool.and_eq_true] at hblock
            rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ 4 ≤ d) with rfl | rfl | rfl | rfl | hd4
            · simp [h0]
            · simpa using (show (bif P (v0 + step) then T (v0 + step) else true) = true by simp [h1])
            · rw [show v0 + step * 2 = v0 + step + step by ring]; simp [h2]
            · rw [show v0 + step * 3 = v0 + step + step + step by ring]; simp [h3, hblock.1]
            · have := hrem (v0 + step + step + step + step) 4 (d - 4) (by omega) hblock.2.1
              rwa [show v0 + step + step + step + step + step * (d - 4) = v0 + step * d by
                have : step + step + step + step + step * (d - 4) = step * d := by
                  calc step + step + step + step + step * (d - 4) = step * (4 + (d - 4)) := by ring
                    _ = step * d := by rw [show 4 + (d - 4) = d by omega]
                omega] at this
          | false =>
            simp only [h3, cond_false] at hblock
            cases h4 : P (v0 + step + step + step + step) with
            | true =>
              simp only [h4, cond_true, Bool.and_eq_true] at hblock
              rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ 5 ≤ d) with rfl|rfl|rfl|rfl|rfl|hd5
              · simp [h0]
              · simpa using (show (bif P (v0 + step) then T (v0 + step) else true) = true by simp [h1])
              · rw [show v0 + step * 2 = v0 + step + step by ring]; simp [h2]
              · rw [show v0 + step * 3 = v0 + step + step + step by ring]; simp [h3]
              · rw [show v0 + step * 4 = v0 + step + step + step + step by ring]; simp [h4, hblock.1]
              · have := hrem (v0 + step + step + step + step + step) 3 (d - 5) (by omega) hblock.2.1
                rwa [show v0 + step + step + step + step + step + step * (d - 5) = v0 + step * d by
                  have : step + step + step + step + step + step * (d - 5) = step * d := by
                    calc step + step + step + step + step + step * (d - 5) = step * (5 + (d - 5)) := by ring
                      _ = step * d := by rw [show 5 + (d - 5) = d by omega]
                  omega] at this
            | false =>
              simp only [h4, cond_false] at hblock
              cases h5 : P (v0 + step + step + step + step + step) with
              | true =>
                simp only [h5, cond_true, Bool.and_eq_true] at hblock
                rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ 6 ≤ d) with rfl|rfl|rfl|rfl|rfl|rfl|hd6
                · simp [h0]
                · simpa using (show (bif P (v0 + step) then T (v0 + step) else true) = true by simp [h1])
                · rw [show v0 + step * 2 = v0 + step + step by ring]; simp [h2]
                · rw [show v0 + step * 3 = v0 + step + step + step by ring]; simp [h3]
                · rw [show v0 + step * 4 = v0 + step + step + step + step by ring]; simp [h4]
                · rw [show v0 + step * 5 = v0 + step + step + step + step + step by ring]; simp [h5, hblock.1]
                · have := hrem (v0 + step + step + step + step + step + step) 2 (d - 6) (by omega) hblock.2.1
                  rwa [show v0 + step + step + step + step + step + step + step * (d - 6) = v0 + step * d by
                    have : step + step + step + step + step + step + step * (d - 6) = step * d := by
                      calc step + step + step + step + step + step + step * (d - 6) = step * (6 + (d - 6)) := by ring
                        _ = step * d := by rw [show 6 + (d - 6) = d by omega]
                    omega] at this
              | false =>
                simp only [h5, cond_false] at hblock
                cases h6 : P (v0 + step + step + step + step + step + step) with
                | true =>
                  simp only [h6, cond_true, Bool.and_eq_true] at hblock
                  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                  · simp [h0]
                  · simpa using (show (bif P (v0 + step) then T (v0 + step) else true) = true by simp [h1])
                  · rw [show v0 + step * 2 = v0 + step + step by ring]; simp [h2]
                  · rw [show v0 + step * 3 = v0 + step + step + step by ring]; simp [h3]
                  · rw [show v0 + step * 4 = v0 + step + step + step + step by ring]; simp [h4]
                  · rw [show v0 + step * 5 = v0 + step + step + step + step + step by ring]; simp [h5]
                  · rw [show v0 + step * 6 = v0 + step + step + step + step + step + step by ring]; simp [h6, hblock.1]
                  · have := hrem (v0 + step + step + step + step + step + step + step) 1 0 (by decide) hblock.2.1
                    rwa [show v0 + step + step + step + step + step + step + step + step * 0 = v0 + step * 7 by ring] at this
                | false =>
                  simp only [h6, cond_false] at hblock
                  cases h7 : P (v0 + step + step + step + step + step + step + step) with
                  | true =>
                    simp only [h7, cond_true, Bool.and_eq_true] at hblock
                    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                    · simp [h0]
                    · simpa using (show (bif P (v0 + step) then T (v0 + step) else true) = true by simp [h1])
                    · rw [show v0 + step * 2 = v0 + step + step by ring]; simp [h2]
                    · rw [show v0 + step * 3 = v0 + step + step + step by ring]; simp [h3]
                    · rw [show v0 + step * 4 = v0 + step + step + step + step by ring]; simp [h4]
                    · rw [show v0 + step * 5 = v0 + step + step + step + step + step by ring]; simp [h5]
                    · rw [show v0 + step * 6 = v0 + step + step + step + step + step + step by ring]; simp [h6]
                    · rw [show v0 + step * 7 = v0 + step + step + step + step + step + step + step by ring]; simp [h7, hblock.1]
                  | false =>
                    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                    · simp [h0]
                    · simpa using (show (bif P (v0 + step) then T (v0 + step) else true) = true by simp [h1])
                    · rw [show v0 + step * 2 = v0 + step + step by ring]; simp [h2]
                    · rw [show v0 + step * 3 = v0 + step + step + step by ring]; simp [h3]
                    · rw [show v0 + step * 4 = v0 + step + step + step + step by ring]; simp [h4]
                    · rw [show v0 + step * 5 = v0 + step + step + step + step + step by ring]; simp [h5]
                    · rw [show v0 + step * 6 = v0 + step + step + step + step + step + step by ring]; simp [h6]
                    · rw [show v0 + step * 7 = v0 + step + step + step + step + step + step + step by ring]; simp [h7]
  refine ⟨hcheck, ?_⟩
  cases h0 : P v0 <;> simp only [h0, cond_true, cond_false, Bool.and_eq_true] at hblock
  · cases h1 : P (v0 + step) <;> simp only [h1, cond_true, cond_false, Bool.and_eq_true] at hblock
    · cases h2 : P (v0 + step + step) <;> simp only [h2, cond_true, cond_false, Bool.and_eq_true] at hblock
      · cases h3 : P (v0 + step + step + step) <;> simp only [h3, cond_true, cond_false, Bool.and_eq_true] at hblock
        · cases h4 : P (v0 + step + step + step + step) <;> simp only [h4, cond_true, cond_false, Bool.and_eq_true] at hblock
          · cases h5 : P (v0 + step + step + step + step + step) <;> simp only [h5, cond_true, cond_false, Bool.and_eq_true] at hblock
            · cases h6 : P (v0 + step + step + step + step + step + step) <;> simp only [h6, cond_true, cond_false, Bool.and_eq_true] at hblock
              · cases h7 : P (v0 + step + step + step + step + step + step + step) <;> simp only [h7, cond_true, cond_false, Bool.and_eq_true] at hblock
                · exact hblock
                · exact hblock.2.2
              · exact hblock.2.2
            · exact hblock.2.2
          · exact hblock.2.2
        · exact hblock.2.2
      · exact hblock.2.2
    · exact hblock.2.2
  · exact hblock.2.2

theorem line0Oct_sound {j : Job} {x B cB2 c E b step q k : ℕ} (hk : k < 8 * q)
    (h : line0Oct j x B cB2 c E b step (8 * step) q = true) :
    trialV j 0 x B cB2 c E (b + step * k) = true := by
  induction q with
  | zero => omega
  | succ q ih =>
    have hs := oct_step_aux
      (P := fun v => Nat.beq (Nat.mod (Nat.mul cB2 (Nat.mul v v)) (Nat.sub (Nat.mul E (Nat.mul v v)) c)) 0)
      (T := hit0Single j x B cB2 c E)
      (remF := fun v rem => line0Rem j x B cB2 c E v step rem)
      (fun _ _ _ hidx hr => line0Rem_sound hidx hr) h
    rcases lt_or_ge k (8 * q) with hlt | hge
    · exact ih hlt hs.2
    · have hres := hs.1 (k - 8 * q) (by omega)
      have heq : Nat.add b (Nat.mul (8 * step) q) + step * (k - 8 * q) = b + step * k := by
        change b + 8 * step * q + step * (k - 8 * q) = b + step * k
        have : 8 * step * q + step * (k - 8 * q) = step * k := by
          calc 8 * step * q + step * (k - 8 * q) = step * (8 * q + (k - 8 * q)) := by ring
            _ = step * k := by rw [Nat.add_sub_of_le hge]
        omega
      rwa [heq] at hres

theorem line1Oct_sound {j : Job} {x B cB2 c E b step q k : ℕ} (hk : k < 8 * q)
    (h : line1Oct j x B cB2 c E b step (8 * step) q = true) :
    trialV j 1 x B cB2 c E (b + step * k) = true := by
  induction q with
  | zero => omega
  | succ q ih =>
    have hs := oct_step_aux
      (P := fun v => Nat.beq (Nat.mod (Nat.mul cB2 (Nat.mul v v)) (Nat.add c (Nat.mul E (Nat.mul v v)))) 0)
      (T := hit1Single j x B cB2 c E)
      (remF := fun v rem => line1Rem j x B cB2 c E v step rem)
      (fun _ _ _ hidx hr => line1Rem_sound hidx hr) h
    rcases lt_or_ge k (8 * q) with hlt | hge
    · exact ih hlt hs.2
    · have hres := hs.1 (k - 8 * q) (by omega)
      have heq : Nat.add b (Nat.mul (8 * step) q) + step * (k - 8 * q) = b + step * k := by
        change b + 8 * step * q + step * (k - 8 * q) = b + step * k
        have : 8 * step * q + step * (k - 8 * q) = step * k := by
          calc 8 * step * q + step * (k - 8 * q) = step * (8 * q + (k - 8 * q)) := by ring
            _ = step * k := by rw [Nat.add_sub_of_le hge]
        omega
      rwa [heq] at hres

theorem line2Oct_sound {j : Job} {x B cB2 c E b step q k : ℕ} (hk : k < 8 * q)
    (h : line2Oct j x B cB2 c E b step (8 * step) q = true) :
    trialV j 2 x B cB2 c E (b + step * k) = true := by
  induction q with
  | zero => omega
  | succ q ih =>
    have hs := oct_step_aux
      (P := fun v => Nat.beq (Nat.mod (Nat.mul cB2 (Nat.mul v v)) (Nat.sub c (Nat.mul E (Nat.mul v v)))) 0)
      (T := hit2Single j x B cB2 c E)
      (remF := fun v rem => line2Rem j x B cB2 c E v step rem)
      (fun _ _ _ hidx hr => line2Rem_sound hidx hr) h
    rcases lt_or_ge k (8 * q) with hlt | hge
    · exact ih hlt hs.2
    · have hres := hs.1 (k - 8 * q) (by omega)
      have heq : Nat.add b (Nat.mul (8 * step) q) + step * (k - 8 * q) = b + step * k := by
        change b + 8 * step * q + step * (k - 8 * q) = b + step * k
        have : 8 * step * q + step * (k - 8 * q) = step * k := by
          calc 8 * step * q + step * (k - 8 * q) = step * (8 * q + (k - 8 * q)) := by ring
            _ = step * k := by rw [Nat.add_sub_of_le hge]
        omega
      rwa [heq] at hres

private theorem shift3_mul (x : ℕ) : Nat.shiftLeft x 3 = 8 * x := by
  change x <<< 3 = 8 * x; rw [Nat.shiftLeft_eq]; ring

private theorem div8_mod8 (n : ℕ) :
    Nat.shiftRight n 3 = n / 8 ∧ Nat.land n 7 = n % 8 := by
  refine ⟨Nat.shiftRight_eq_div_pow n 3, ?_⟩
  change n &&& (2 ^ 3 - 1) = n % 2 ^ 3
  exact Nat.and_two_pow_sub_one_eq_mod n 3

theorem line0_sound {j : Job} {x B cB2 c E b step n k : ℕ} (hk : k < n)
    (h : line0 j x B cB2 c E b step n = true) :
    trialV j 0 x B cB2 c E (b + step * k) = true := by
  unfold line0 at h
  cases hle : Nat.ble n 7 with
  | true => simp only [hle, cond_true] at h; exact line0Rem_sound hk h
  | false =>
    simp only [hle, cond_false, Bool.and_eq_true] at h
    have ⟨hq, hrem⟩ := div8_mod8 n
    rw [hq, hrem, shift3_mul, shift3_mul] at h
    rcases lt_or_ge k (8 * (n / 8)) with hlt | hge
    · exact line0Oct_sound hlt h.1
    · have hres := line0Rem_sound (by omega : k - 8 * (n / 8) < n % 8) h.2
      rwa [show Nat.add b (Nat.mul step (8 * (n / 8))) + step * (k - 8 * (n / 8)) = b + step * k by
        change b + step * (8 * (n / 8)) + step * (k - 8 * (n / 8)) = b + step * k
        have : step * (8 * (n / 8)) + step * (k - 8 * (n / 8)) = step * k := by
          rw [← Nat.mul_add, Nat.add_sub_of_le hge]
        omega] at hres

theorem line1_sound {j : Job} {x B cB2 c E b step n k : ℕ} (hk : k < n)
    (h : line1 j x B cB2 c E b step n = true) :
    trialV j 1 x B cB2 c E (b + step * k) = true := by
  unfold line1 at h
  cases hle : Nat.ble n 7 with
  | true => simp only [hle, cond_true] at h; exact line1Rem_sound hk h
  | false =>
    simp only [hle, cond_false, Bool.and_eq_true] at h
    have ⟨hq, hrem⟩ := div8_mod8 n
    rw [hq, hrem, shift3_mul, shift3_mul] at h
    rcases lt_or_ge k (8 * (n / 8)) with hlt | hge
    · exact line1Oct_sound hlt h.1
    · have hres := line1Rem_sound (by omega : k - 8 * (n / 8) < n % 8) h.2
      rwa [show Nat.add b (Nat.mul step (8 * (n / 8))) + step * (k - 8 * (n / 8)) = b + step * k by
        change b + step * (8 * (n / 8)) + step * (k - 8 * (n / 8)) = b + step * k
        have : step * (8 * (n / 8)) + step * (k - 8 * (n / 8)) = step * k := by
          rw [← Nat.mul_add, Nat.add_sub_of_le hge]
        omega] at hres

theorem line2_sound {j : Job} {x B cB2 c E b step n k : ℕ} (hk : k < n)
    (h : line2 j x B cB2 c E b step n = true) :
    trialV j 2 x B cB2 c E (b + step * k) = true := by
  unfold line2 at h
  cases hle : Nat.ble n 7 with
  | true => simp only [hle, cond_true] at h; exact line2Rem_sound hk h
  | false =>
    simp only [hle, cond_false, Bool.and_eq_true] at h
    have ⟨hq, hrem⟩ := div8_mod8 n
    rw [hq, hrem, shift3_mul, shift3_mul] at h
    rcases lt_or_ge k (8 * (n / 8)) with hlt | hge
    · exact line2Oct_sound hlt h.1
    · have hres := line2Rem_sound (by omega : k - 8 * (n / 8) < n % 8) h.2
      rwa [show Nat.add b (Nat.mul step (8 * (n / 8))) + step * (k - 8 * (n / 8)) = b + step * k by
        change b + step * (8 * (n / 8)) + step * (k - 8 * (n / 8)) = b + step * k
        have : step * (8 * (n / 8)) + step * (k - 8 * (n / 8)) = step * k := by
          rw [← Nat.mul_add, Nat.add_sub_of_le hge]
        omega] at hres

private theorem stripe_sound_aux {S : ℕ → Bool} {L : ℕ → ℕ → Bool}
    {lo hi b step v : ℕ}
    (hL : ∀ st n k, k < n → L st n = true → S (st + step * k) = true)
    (hstep : 0 < step) (hlo : lo < v) (hhi : v ≤ hi)
    (hv : ∃ k, v = b + step * k)
    (h : (bif Nat.ble (Nat.succ hi) b then true else
          bif Nat.ble (Nat.succ lo) b then
            bif Nat.ble (Nat.succ hi) (Nat.add b step) then S b
            else L b (Nat.succ (Nat.div (Nat.sub hi b) step))
          else
            let bot := Nat.div (Nat.sub (Nat.add step lo) b) step
            let top := Nat.div (Nat.sub (Nat.add step hi) b) step
            let n := Nat.sub top bot
            bif Nat.beq n 0 then true else
            let st := Nat.add b (Nat.mul step bot)
            bif Nat.beq n 1 then S st else L st n) = true) : S v = true := by
  obtain ⟨k, rfl⟩ := hv
  have hbhi : b ≤ hi := by nlinarith
  have h1 : Nat.ble (Nat.succ hi) b = false :=
    Bool.eq_false_iff.mpr fun e => by have := Nat.ble_eq.mp e; omega
  rw [h1, cond_false] at h
  cases h2 : Nat.ble (Nat.succ lo) b with
  | true =>
    rw [h2, cond_true] at h
    cases h3 : Nat.ble (Nat.succ hi) (Nat.add b step) with
    | true =>
      rw [h3, cond_true] at h
      have hlt : hi < b + step := Nat.ble_eq.mp h3
      have hk0 : k = 0 := by nlinarith
      subst k; simpa using h
    | false =>
      rw [h3, cond_false] at h
      have hklt : k < (hi - b) / step + 1 := by
        have hsk : k * step ≤ hi - b := by rw [mul_comm]; omega
        have := (Nat.le_div_iff_mul_le hstep).mpr hsk
        omega
      exact hL b ((hi - b) / step + 1) k hklt h
  | false =>
    rw [h2, cond_false] at h
    have hblo : b ≤ lo := by
      have : ¬ (lo + 1 ≤ b) := fun e => Bool.false_ne_true (h2.symm.trans (Nat.ble_eq.mpr e))
      omega
    let bot := (step + lo - b) / step
    let top := (step + hi - b) / step
    have hbot : bot ≤ k := by
      have hlt : bot < k + 1 := (Nat.div_lt_iff_lt_mul hstep).mpr (by
        have : (k + 1) * step = step * k + step := by ring
        omega)
      omega
    have htop : k < top := by
      have hle : k + 1 ≤ top := (Nat.le_div_iff_mul_le hstep).mpr (by
        have : (k + 1) * step = step * k + step := by ring
        omega)
      omega
    have hn0 : Nat.beq (Nat.sub top bot) 0 = false :=
      Bool.eq_false_iff.mpr fun e => by have hsub : top - bot = 0 := Nat.beq_eq.mp e; omega
    change (bif Nat.beq (Nat.sub top bot) 0 then true else
            let st := Nat.add b (Nat.mul step bot)
            bif Nat.beq (Nat.sub top bot) 1 then S st else L st (Nat.sub top bot)) = true at h
    rw [hn0, cond_false] at h
    cases hn1 : Nat.beq (Nat.sub top bot) 1 with
    | true =>
      rw [hn1, cond_true] at h
      have : top - bot = 1 := Nat.beq_eq.mp hn1
      have : k = bot := by omega
      subst k; exact h
    | false =>
      rw [hn1, cond_false] at h
      have hres := hL (b + step * bot) (top - bot) (k - bot) (by omega) h
      rwa [show b + step * bot + step * (k - bot) = b + step * k by
        have : step * bot + step * (k - bot) = step * k := by
          rw [← Nat.mul_add, Nat.add_sub_of_le hbot]
        omega] at hres

theorem stripe0_sound {j : Job} {x B cB2 c E lo hi b step v : ℕ} (hstep : 0 < step)
    (hlo : lo < v) (hhi : v ≤ hi) (hv : ∃ k, v = b + step * k)
    (h : stripe0 j x B cB2 c E lo hi b step = true) :
    trialV j 0 x B cB2 c E v = true :=
  stripe_sound_aux (S := fun v => trialV j 0 x B cB2 c E v)
    (L := fun st n => line0 j x B cB2 c E st step n)
    (fun _ _ _ hk hl => line0_sound hk hl) hstep hlo hhi hv h

theorem stripe1_sound {j : Job} {x B cB2 c E lo hi b step v : ℕ} (hstep : 0 < step)
    (hlo : lo < v) (hhi : v ≤ hi) (hv : ∃ k, v = b + step * k)
    (h : stripe1 j x B cB2 c E lo hi b step = true) :
    trialV j 1 x B cB2 c E v = true :=
  stripe_sound_aux (S := fun v => trialV j 1 x B cB2 c E v)
    (L := fun st n => line1 j x B cB2 c E st step n)
    (fun _ _ _ hk hl => line1_sound hk hl) hstep hlo hhi hv h

theorem stripe2_sound {j : Job} {x B cB2 c E lo hi b step v : ℕ} (hstep : 0 < step)
    (hlo : lo < v) (hhi : v ≤ hi) (hv : ∃ k, v = b + step * k)
    (h : stripe2 j x B cB2 c E lo hi b step = true) :
    trialV j 2 x B cB2 c E v = true :=
  stripe_sound_aux (S := fun v => trialV j 2 x B cB2 c E v)
    (L := fun st n => line2 j x B cB2 c E st step n)
    (fun _ _ _ hk hl => line2_sound hk hl) hstep hlo hhi hv h

end Reciprocal79

namespace Reciprocal79

-- Number theory helpers & Bal equation
theorem force_block {p a E y : ℕ} (hp : p.Prime) (he : ¬ p*p ∣ E) (hy : 0 < y)
    (h : p^a * p^a ∣ E * (y*y)) : p^a ∣ y := by
  have he0 : E ≠ 0 := by rintro rfl; exact he (dvd_zero _)
  have hy0 : y ≠ 0 := hy.ne'
  rw [← pow_add, hp.pow_dvd_iff_le_factorization (by positivity : E * (y*y) ≠ 0),
    Nat.factorization_mul he0 (by positivity), Nat.factorization_mul hy0 hy0,
    Finsupp.add_apply, Finsupp.add_apply] at h
  rw [← sq, hp.pow_dvd_iff_le_factorization he0] at he
  rw [hp.pow_dvd_iff_le_factorization hy0]
  omega

theorem block_in_side {p a y z : ℕ} (hp : p.Prime) (hy : 0 < y) (hz : 0 < z)
    (h : p^a ∣ Nat.lcm y z) : p^a ∣ y ∨ p^a ∣ z := by
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero hy.ne' hz.ne'),
    Nat.factorization_lcm hy.ne' hz.ne', Finsupp.sup_apply, le_max_iff] at h
  rw [hp.pow_dvd_iff_le_factorization hy.ne', hp.pow_dvd_iff_le_factorization hz.ne']
  exact h

theorem component {N q a y z : ℕ} (hq : q.Prime)
    (hy : 0 < y) (hz : 0 < z) (hd : N ∣ Nat.lcm y z * Nat.lcm y z)
    (h : q^a * q^a ∣ q*N) : q^a ∣ y ∨ q^a ∣ z := by
  apply block_in_side hq hy hz
  apply force_block (E := q) hq _ (Nat.lcm_pos hy hz) (h.trans (Nat.mul_dvd_mul_left q hd))
  exact fun hq' => (Nat.not_dvd_of_pos_of_lt hq.pos
    (by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hq.pos)) hq'

theorem reduce_den {K E w : ℕ} (hk : 0 < K)
    (h : K ∣ E*w) : K / Nat.gcd K E ∣ w := by
  have hg := Nat.gcd_pos_of_pos_left E hk
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left K E), ← Nat.mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right K E)]
  exact h

def Bal (i E C Y Z : ℕ) : Prop :=
  if i = 0 then E*Y*Z = C*Y + C*Z
  else if i = 1 then E*Y*Z + C*Z = C*Y
  else E*Y*Z + C*Y = C*Z

theorem bal_scale {i E C Y Z d : ℕ} (hd : 0 < d)
    (h : Bal i (d*E) (d*C) Y Z) : Bal i E C Y Z := by
  unfold Bal at h ⊢
  split_ifs at h ⊢ <;>
    apply Nat.eq_of_mul_eq_mul_left hd <;>
    simpa only [Nat.mul_add, Nat.mul_assoc] using h

theorem bal_dvd {i E C Y Z : ℕ} (h : Bal i E C Y Z) : C ∣ E*Y*Z := by
  unfold Bal at h
  split_ifs at h
  · rw [h]; exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)
  · exact (Nat.dvd_add_left (dvd_mul_right C Z)).mp (h.symm ▸ dvd_mul_right C Y)
  · exact (Nat.dvd_add_left (dvd_mul_right C Y)).mp (h.symm ▸ dvd_mul_right C Z)

theorem bal_lcm {i E C Y Z V : ℕ} (h : Bal i E C Y Z)
    (hy : 0 < Y) (hz : 0 < Z) (y : Y ∣ V) (z : Z ∣ V) : C ∣ E*V := by
  obtain ⟨a,ha⟩ := y
  obtain ⟨b,hb⟩ := z
  have h1 : C*Y*V = Y*Z*(C*b) := by rw [hb]; ring
  have h2 : C*Z*V = Y*Z*(C*a) := by rw [ha]; ring
  have he : E*Y*Z*V = Y*Z*(E*V) := by ring
  unfold Bal at h
  split_ifs at h
  · have h' := congrArg (· * V) h
    rw [Nat.add_mul, h1, h2, he, ← Nat.mul_add] at h'
    rw [Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hy hz) h']
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)
  · have h' := congrArg (· * V) h
    rw [Nat.add_mul, h1, h2, he, ← Nat.mul_add] at h'
    have hx := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hy hz) h'
    exact (Nat.dvd_add_left (dvd_mul_right C a)).mp (hx.symm ▸ dvd_mul_right C b)
  · have h' := congrArg (· * V) h
    rw [Nat.add_mul, h1, h2, he, ← Nat.mul_add] at h'
    have hx := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hy hz) h'
    exact (Nat.dvd_add_left (dvd_mul_right C b)).mp (hx.symm ▸ dvd_mul_right C a)

def Match (i A C M : ℕ) : Prop :=
  if i = 1 then A+C ≡ 0 [MOD M] else A ≡ C [MOD M]

theorem bal_match {i E C V Z D : ℕ} (hd : 0 < D)
    (h : Bal i E (D*C) (D*V) Z) (cop : Nat.Coprime D Z) :
    Match i (E*V) C D := by
  have hz : C*(D*V) ≡ 0 [MOD D] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  unfold Bal at h; unfold Match
  have h1 : E*(D*V)*Z = D*(E*V*Z) := by ring
  simp only [h1, Nat.mul_assoc D C] at h
  split_ifs at h ⊢ <;> try omega
  · rw [← Nat.mul_add] at h
    have ha := Nat.eq_of_mul_eq_mul_left hd h
    apply Nat.ModEq.cancel_right_of_coprime cop
    rw [Nat.add_mul, ha, zero_mul]; exact hz
  · rw [← Nat.mul_add] at h
    have ha := Nat.eq_of_mul_eq_mul_left hd h
    apply Nat.ModEq.cancel_right_of_coprime cop
    rw [ha, Nat.add_comm]; simpa using (Nat.ModEq.refl (C*Z)).add hz
  · rw [← Nat.mul_add] at h
    have ha := Nat.eq_of_mul_eq_mul_left hd h
    apply Nat.ModEq.cancel_right_of_coprime cop
    rw [← ha]; simpa using ((Nat.ModEq.refl (E*V*Z)).add hz.symm)

theorem match_div {i E V C D p : ℕ} (h : Match i (E*V) C D)
    (hd : p ∣ D) (he : p ∣ E) : p ∣ C := by
  have h0 : E*V ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left he _)
  unfold Match at h
  split at h
  · exact (Nat.dvd_add_right (dvd_mul_of_dvd_left he V)).mp
      (Nat.modEq_zero_iff_dvd.mp (h.of_dvd hd))
  · exact Nat.modEq_zero_iff_dvd.mp ((h.of_dvd hd).symm.trans h0)

theorem bottom_eq {i C E Y Z : ℕ} (h : Bal i E C Y Z) :
    bottom i C (E*Y) * Z = C*Y := by
  unfold Bal at h
  by_cases h0 : i = 0
  · subst i; rw [if_pos rfl] at h; change (E*Y-C)*Z = C*Y
    rw [Nat.sub_mul, h, Nat.add_sub_cancel]
  have hh : Nat.beq i 0 = false := Bool.eq_false_iff.mpr (fun k => h0 (Nat.beq_eq.mp k))
  simp only [h0, if_false, bottom, hh, cond_false] at h ⊢
  by_cases h1 : i = 1
  · subst i; rw [if_pos rfl] at h; change (C+E*Y)*Z = C*Y
    rw [Nat.add_mul, Nat.add_comm]; exact h
  have hn : Nat.beq i 1 = false := Bool.eq_false_iff.mpr (fun k => h1 (Nat.beq_eq.mp k))
  rw [if_neg h1] at h; rw [hn]; change (C-E*Y)*Z = C*Y
  rw [Nat.sub_mul, ← h, Nat.add_sub_cancel_left]

-- Free NR divisibility lemma & list verifier soundness
theorem free_nr_dvd {i E B k v z p e q a : ℕ}
    (hi : i = 1 ∨ i = 2)
    (hp : p.Prime) (hB : B = p ^ e) (hv : 0 < v) (hz : 0 < z)
    (hq : q.Prime) (hqp : q ≠ p)
    (hdk : q ^ a ∣ k) (hndk : ¬ q ∣ (k / q ^ a)) (hndE : ¬ q ∣ E)
    (hnr : if q = 2 then E % 4 = (if i = 1 then 3 else 1)
           else if i = 1 then ¬ IsSquare ((E % q : ℕ) : ZMod q)
                else ¬ IsSquare ((q - E % q : ℕ) : ZMod q))
    (hbal : Bal i E (B * B * (k * k)) ((B * v) * (B * v)) (z * z)) :
    q ^ a ∣ v := by
  have hBpos : 0 < B := by rw [hB]; exact Nat.pow_pos hp.pos
  have hndB : ¬ q ∣ B := by
    rw [hB]; intro h
    exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))
  by_contra hndv
  let b := v.factorization q
  have hb_lt : b < a := by
    by_contra! hle
    exact hndv ((Nat.pow_dvd_pow q hle).trans (Nat.ordProj_dvd v q))
  have hqbv : q ^ b ∣ v := Nat.ordProj_dvd v q
  let v' := v / q ^ b
  have hv_eq : v = q ^ b * v' := (Nat.mul_div_cancel' hqbv).symm
  have hndv' : ¬ q ∣ v' := by
    intro h
    have h1 : q ^ (b + 1) ∣ v := by rw [hv_eq, pow_succ]; exact Nat.mul_dvd_mul_left (q ^ b) h
    have h2 : b + 1 ≤ b := (hq.pow_dvd_iff_le_factorization hv.ne').mp h1
    omega
  let k' := k / q ^ a
  have hk_eq : k = q ^ a * k' := (Nat.mul_div_cancel' hdk).symm
  let d := a - b
  have hd_pos : 1 ≤ d := by omega
  have hBB : 0 < B * B := Nat.mul_pos hBpos hBpos
  have hq2a_z2 : q ^ (2 * a) ∣ z * z := by
    rcases hi with rfl | rfl
    · simp only [Bal, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hbal
      have h1 : E * (v * v) * (z * z) + k * k * (z * z) = k * k * (B * B * (v * v)) := by
        apply Nat.eq_of_mul_eq_mul_left hBB; nlinarith only [hbal]
      have h2 : (z * z) * (E * (v' * v') + q ^ (2 * d) * (k' * k')) =
                q ^ (2 * a) * (k' * k' * (B * B) * (v' * v')) := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hq.pos : 0 < q ^ (2 * b))
        have hvv : v * v = q ^ (2 * b) * (v' * v') := by
          rw [hv_eq, show 2 * b = b + b by omega, pow_add]; ring
        have hkk : k * k = q ^ (2 * b) * (q ^ (2 * d) * (k' * k')) := by
          rw [hk_eq]
          have : q ^ a * q ^ a = q ^ (2 * b) * q ^ (2 * d) := by
            rw [← pow_add, ← pow_add, show a + a = 2 * b + 2 * d by omega]
          calc (q ^ a * k') * (q ^ a * k') = (q ^ a * q ^ a) * (k' * k') := by ring
            _ = (q ^ (2 * b) * q ^ (2 * d)) * (k' * k') := by rw [this]
            _ = _ := by ring
        have hkk2 : k * k = q ^ (2 * a) * (k' * k') := by
          rw [hk_eq, show 2 * a = a + a by omega, pow_add]; ring
        have hL : q ^ (2 * b) * ((z * z) * (E * (v' * v') + q ^ (2 * d) * (k' * k'))) =
            E * (v * v) * (z * z) + k * k * (z * z) := by rw [hvv, hkk]; ring
        have hR : q ^ (2 * b) * (q ^ (2 * a) * (k' * k' * (B * B) * (v' * v'))) =
            k * k * (B * B * (v * v)) := by rw [hvv, hkk2]; ring
        rw [hL, hR, h1]
      have hndW : ¬ q ∣ (E * (v' * v') + q ^ (2 * d) * (k' * k')) := by
        intro h
        have hqEv := (Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) _)).mp h
        rcases hq.dvd_mul.mp hqEv with hE | hvv
        · exact hndE hE
        · rcases hq.dvd_mul.mp hvv with hv1 | hv1 <;> exact hndv' hv1
      exact ((hq.coprime_iff_not_dvd.mpr hndW).pow_left (2 * a)).dvd_of_dvd_mul_right ⟨_, h2⟩
    · simp only [Bal, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hbal
      have h1 : E * (v * v) * (z * z) + k * k * (B * B * (v * v)) = k * k * (z * z) := by
        apply Nat.eq_of_mul_eq_mul_left hBB; nlinarith only [hbal]
      have h2 : E * (v' * v') * (z * z) + q ^ (2 * a) * (k' * k' * (B * B) * (v' * v')) =
                q ^ (2 * d) * (k' * k') * (z * z) := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hq.pos : 0 < q ^ (2 * b))
        have hvv : v * v = q ^ (2 * b) * (v' * v') := by
          rw [hv_eq, show 2 * b = b + b by omega, pow_add]; ring
        have hkk : k * k = q ^ (2 * b) * (q ^ (2 * d) * (k' * k')) := by
          rw [hk_eq]
          have : q ^ a * q ^ a = q ^ (2 * b) * q ^ (2 * d) := by
            rw [← pow_add, ← pow_add, show a + a = 2 * b + 2 * d by omega]
          calc (q ^ a * k') * (q ^ a * k') = (q ^ a * q ^ a) * (k' * k') := by ring
            _ = (q ^ (2 * b) * q ^ (2 * d)) * (k' * k') := by rw [this]
            _ = _ := by ring
        have hkk2 : k * k = q ^ (2 * a) * (k' * k') := by
          rw [hk_eq, show 2 * a = a + a by omega, pow_add]; ring
        have hL : q ^ (2 * b) * (E * (v' * v') * (z * z) + q ^ (2 * a) * (k' * k' * (B * B) * (v' * v'))) =
            E * (v * v) * (z * z) + k * k * (B * B * (v * v)) := by rw [hvv, hkk2]; ring
        have hR : q ^ (2 * b) * (q ^ (2 * d) * (k' * k') * (z * z)) = k * k * (z * z) := by
          rw [hkk]; ring
        rw [hL, hR, h1]
      have hle : E * (v' * v') ≤ q ^ (2 * d) * (k' * k') := by
        have hzz : 0 < z * z := Nat.mul_pos hz hz
        have hlt : E * (v' * v') * (z * z) ≤ q ^ (2 * d) * (k' * k') * (z * z) := by omega
        exact Nat.le_of_mul_le_mul_right hlt hzz
      have h3 : (z * z) * (q ^ (2 * d) * (k' * k') - E * (v' * v')) =
                q ^ (2 * a) * (k' * k' * (B * B) * (v' * v')) := by
        zify [hle] at h2 ⊢; linarith
      have hndW : ¬ q ∣ (q ^ (2 * d) * (k' * k') - E * (v' * v')) := by
        intro h
        have hq2d : q ∣ q ^ (2 * d) * (k' * k') :=
          dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) _
        have hsum : (q ^ (2 * d) * (k' * k') - E * (v' * v')) + E * (v' * v') =
                    q ^ (2 * d) * (k' * k') := Nat.sub_add_cancel hle
        have hqEv := (Nat.dvd_add_right h).mp (hsum.symm ▸ hq2d)
        rcases hq.dvd_mul.mp hqEv with hE | hvv
        · exact hndE hE
        · rcases hq.dvd_mul.mp hvv with hv1 | hv1 <;> exact hndv' hv1
      exact ((hq.coprime_iff_not_dvd.mpr hndW).pow_left (2 * a)).dvd_of_dvd_mul_right ⟨_, h3⟩
  have hqaz : q ^ a ∣ z := by
    rw [show 2 * a = a * 2 by omega, pow_mul, ← sq] at hq2a_z2
    exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hq2a_z2
  obtain ⟨z', hz'⟩ := hqaz
  have hndRHS : ¬ q ∣ (k' * B * v') := by
    intro h
    rcases hq.dvd_mul.mp h with h1 | hv1
    · rcases hq.dvd_mul.mp h1 with hk1 | hB1
      · exact hndk hk1
      · exact hndB hB1
    · exact hndv' hv1
  have hq2_q2d : q * q ∣ q ^ (2 * d) := by rw [← sq]; exact Nat.pow_dvd_pow q (by omega)
  have hq_q2d : q ∣ q ^ (2 * d) := (dvd_mul_right q q).trans hq2_q2d
  have hq2ab : 0 < q ^ (2 * a + 2 * b) := Nat.pow_pos hq.pos
  have hvv : v * v = q ^ (2 * b) * (v' * v') := by
    rw [hv_eq, show 2 * b = b + b by omega, pow_add]; ring
  have hkk : k * k = q ^ (2 * a) * (k' * k') := by
    rw [hk_eq, show 2 * a = a + a by omega, pow_add]; ring
  have hzz : z * z = q ^ (2 * a) * (z' * z') := by
    rw [hz', show 2 * a = a + a by omega, pow_add]; ring
  have hpow_split : q ^ (2 * a) * q ^ (2 * a) = q ^ (2 * a + 2 * b) * q ^ (2 * d) := by
    rw [← pow_add, ← pow_add, show 2 * a + 2 * a = 2 * a + 2 * b + 2 * d by omega]
  have hpow_ab : q ^ (2 * a) * q ^ (2 * b) = q ^ (2 * a + 2 * b) := (pow_add q _ _).symm
  rcases hi with rfl | rfl
  · simp only [Bal, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hbal
    have hred : E * ((v' * z') * (v' * z')) + q ^ (2 * d) * (k' * k' * (z' * z')) =
                (k' * B * v') * (k' * B * v') := by
      apply Nat.eq_of_mul_eq_mul_left hq2ab
      apply Nat.eq_of_mul_eq_mul_left hBB
      have hL : B * B * (q ^ (2 * a + 2 * b) * (E * ((v' * z') * (v' * z')) +
          q ^ (2 * d) * (k' * k' * (z' * z')))) =
          E * (B * v * (B * v)) * (z * z) + B * B * (k * k) * (z * z) := by
        rw [show B * v * (B * v) = B * B * (v * v) by ring, hvv, hkk, hzz]
        calc B * B * (q ^ (2 * a + 2 * b) * (E * ((v' * z') * (v' * z')) +
                q ^ (2 * d) * (k' * k' * (z' * z'))))
            = B * B * (E * (q ^ (2 * a + 2 * b) * ((v' * z') * (v' * z'))) +
                (q ^ (2 * a + 2 * b) * q ^ (2 * d)) * (k' * k' * (z' * z'))) := by ring
          _ = B * B * (E * ((q ^ (2 * a) * q ^ (2 * b)) * ((v' * z') * (v' * z'))) +
                (q ^ (2 * a) * q ^ (2 * a)) * (k' * k' * (z' * z'))) := by rw [← hpow_split, ← hpow_ab]
          _ = _ := by ring
      have hR : B * B * (q ^ (2 * a + 2 * b) * ((k' * B * v') * (k' * B * v'))) =
          B * B * (k * k) * (B * v * (B * v)) := by
        rw [show B * v * (B * v) = B * B * (v * v) by ring, hvv, hkk, ← hpow_ab]; ring
      rw [hL, hR, hbal]
    by_cases hq2 : q = 2
    · subst q; simp only [↓reduceIte] at hnr
      have hoddRHS : (k' * B * v') % 2 = 1 := by
        have : (k' * B * v') % 2 < 2 := Nat.mod_lt _ (by decide)
        have hne : (k' * B * v') % 2 ≠ 0 := fun h => hndRHS (Nat.dvd_of_mod_eq_zero h)
        omega
      have hsqRHS : ((k' * B * v') * (k' * B * v')) % 4 = 1 := by
        have : (k' * B * v') % 4 = 1 ∨ (k' * B * v') % 4 = 3 := by omega
        rcases this with h | h <;> rw [Nat.mul_mod, h]
      have hmod4 := congrArg (· % 4) hred
      rw [Nat.add_mod, Nat.mul_mod (2 ^ (2 * d)), Nat.mod_eq_zero_of_dvd hq2_q2d, zero_mul,
          Nat.zero_mod, add_zero, Nat.mod_mod, hsqRHS, Nat.mul_mod E, hnr] at hmod4
      have : ((v' * z') * (v' * z')) % 4 = 0 ∨ ((v' * z') * (v' * z')) % 4 = 1 := by
        have hlt : (v' * z') % 4 < 4 := Nat.mod_lt _ (by decide)
        rw [Nat.mul_mod]; interval_cases ((v' * z') % 4) <;> decide
      rcases this with h | h <;> rw [h] at hmod4 <;> omega
    · simp only [hq2, ↓reduceIte] at hnr
      have hmod : (E % q) * ((v' * z') * (v' * z')) ≡ (k' * B * v') * (k' * B * v') [MOD q] := by
        have h1 : E * ((v' * z') * (v' * z')) ≡ (k' * B * v') * (k' * B * v') [MOD q] := by
          have := congrArg (· % q) hred
          rw [Nat.add_mod, Nat.mul_mod (q ^ (2 * d)), Nat.mod_eq_zero_of_dvd hq_q2d, zero_mul,
              Nat.zero_mod, add_zero, Nat.mod_mod] at this
          exact this
        exact ((Nat.mod_modEq E q).mul_right _).trans h1
      exact not_mul_sq_mod_p hq hnr hndRHS hmod
  · simp only [Bal, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hbal
    have hred : E * ((v' * z') * (v' * z')) + (k' * B * v') * (k' * B * v') =
                q ^ (2 * d) * (k' * k' * (z' * z')) := by
      apply Nat.eq_of_mul_eq_mul_left hq2ab
      apply Nat.eq_of_mul_eq_mul_left hBB
      have hL : B * B * (q ^ (2 * a + 2 * b) * (E * ((v' * z') * (v' * z')) +
          (k' * B * v') * (k' * B * v'))) =
          E * (B * v * (B * v)) * (z * z) + B * B * (k * k) * (B * v * (B * v)) := by
        rw [show B * v * (B * v) = B * B * (v * v) by ring, hvv, hkk, hzz, ← hpow_ab]; ring
      have hR : B * B * (q ^ (2 * a + 2 * b) * (q ^ (2 * d) * (k' * k' * (z' * z')))) =
          B * B * (k * k) * (z * z) := by
        rw [hkk, hzz]
        calc B * B * (q ^ (2 * a + 2 * b) * (q ^ (2 * d) * (k' * k' * (z' * z'))))
            = B * B * ((q ^ (2 * a + 2 * b) * q ^ (2 * d)) * (k' * k' * (z' * z'))) := by ring
          _ = B * B * ((q ^ (2 * a) * q ^ (2 * a)) * (k' * k' * (z' * z'))) := by rw [← hpow_split]
          _ = _ := by ring
      rw [hL, hR, hbal]
    by_cases hq2 : q = 2
    · subst q; simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hnr
      have hoddRHS : (k' * B * v') % 2 = 1 := by
        have : (k' * B * v') % 2 < 2 := Nat.mod_lt _ (by decide)
        have hne : (k' * B * v') % 2 ≠ 0 := fun h => hndRHS (Nat.dvd_of_mod_eq_zero h)
        omega
      have hsqRHS : ((k' * B * v') * (k' * B * v')) % 4 = 1 := by
        have : (k' * B * v') % 4 = 1 ∨ (k' * B * v') % 4 = 3 := by omega
        rcases this with h | h <;> rw [Nat.mul_mod, h]
      have hmod4 := congrArg (· % 4) hred
      rw [Nat.add_mod, Nat.mul_mod (2 ^ (2 * d)), Nat.mod_eq_zero_of_dvd hq2_q2d, zero_mul,
          Nat.zero_mod, hsqRHS, Nat.mul_mod E, hnr] at hmod4
      have : ((v' * z') * (v' * z')) % 4 = 0 ∨ ((v' * z') * (v' * z')) % 4 = 1 := by
        have hlt : (v' * z') % 4 < 4 := Nat.mod_lt _ (by decide)
        rw [Nat.mul_mod]; interval_cases ((v' * z') % 4) <;> decide
      rcases this with h | h <;> rw [h] at hmod4 <;> omega
    · simp only [hq2, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hnr
      have hmod : (q - E % q) * ((v' * z') * (v' * z')) ≡ (k' * B * v') * (k' * B * v') [MOD q] := by
        have h0 : (E * ((v' * z') * (v' * z')) + (k' * B * v') * (k' * B * v')) % q = 0 := by
          rw [hred, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hq_q2d, zero_mul, Nat.zero_mod]
        have hltE : E % q < q := Nat.mod_lt E hq.pos
        have h1 : (E % q) * ((v' * z') * (v' * z')) + (q - E % q) * ((v' * z') * (v' * z')) =
            q * ((v' * z') * (v' * z')) := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hltE.le]
        have h2 : (E % q) * ((v' * z') * (v' * z')) + (k' * B * v') * (k' * B * v') ≡
                  (E % q) * ((v' * z') * (v' * z')) + (q - E % q) * ((v' * z') * (v' * z')) [MOD q] := by
          rw [h1]
          have hE : (E % q) * ((v' * z') * (v' * z')) + (k' * B * v') * (k' * B * v') ≡
                    E * ((v' * z') * (v' * z')) + (k' * B * v') * (k' * B * v') [MOD q] :=
            ((Nat.mod_modEq E q).mul_right _).add_right _
          exact hE.trans (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero h0) |>.trans
            (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right q _)).symm)
        exact (Nat.ModEq.add_left_cancel' _ h2).symm
      exact not_mul_sq_mod_p hq hnr hndRHS hmod

theorem checkNRList_sound {i E B k v z p e : ℕ}
    (hi : i = 1 ∨ i = 2) (hp : p.Prime) (hB : B = p ^ e) (hv : 0 < v) (hz : 0 < z)
    (hbal : Bal i E (B * B * (k * k)) ((B * v) * (B * v)) (z * z))
    (l : NRList) {acc M : ℕ}
    (hacc_dvd : acc ∣ v) (hacc_cop : Nat.Coprime acc p)
    (hres : checkNRList p k E (decide (i = 2)) l acc = M) (hM : 1 ≤ M) :
    M ∣ v ∧ Nat.Coprime M p := by
  induction l generalizing acc with
  | nil =>
    simp only [checkNRList] at hres
    rw [← hres]; exact ⟨hacc_dvd, hacc_cop⟩
  | cons qa rest ih =>
    rcases qa with ⟨q, a⟩
    unfold checkNRList at hres
    dsimp only at hres
    cases hok : (Nat.ble 1 a && !Nat.beq q p && !Nat.beq (Nat.mod acc q) 0 &&
        Nat.beq (Nat.mod k (Nat.pow q a)) 0 && Nat.ble 1 (Nat.mod (Nat.div k (Nat.pow q a)) q) &&
        (bif Nat.beq q 2 then Nat.beq (Nat.land E 3) (bif decide (i = 2) then 1 else 3)
         else Nat.ble 1 (qrMaskOf q) && Nat.ble 1 (Nat.mod E q) &&
           Nat.beq (Nat.land (Nat.shiftRight (qrMaskOf q)
             (bif decide (i = 2) then Nat.sub q (Nat.mod E q) else Nat.mod E q)) 1) 0)) with
    | false => rw [hok, cond_false] at hres; omega
    | true =>
      rw [hok, cond_true] at hres
      simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.beq_eq] at hok
      obtain ⟨⟨⟨⟨⟨ha, hqp⟩, hndacc⟩, hdk⟩, hndk⟩, hcond⟩ := hok
      have hqp' : q ≠ p := fun h => by rw [Nat.beq_eq.mpr h] at hqp; contradiction
      have hndacc' : ¬ q ∣ acc := fun h => by
        change Nat.beq (acc % q) 0 = false at hndacc
        rw [Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd h)] at hndacc; contradiction
      have hdk' : q ^ a ∣ k := Nat.dvd_of_mod_eq_zero hdk
      have hndk' : ¬ q ∣ (k / q ^ a) := fun h => by
        change 1 ≤ (k / q ^ a) % q at hndk; rw [Nat.mod_eq_zero_of_dvd h] at hndk; omega
      have hq_info : q.Prime ∧ ¬ q ∣ E ∧
          (if q = 2 then E % 4 = (if i = 1 then 3 else 1)
           else if i = 1 then ¬ IsSquare ((E % q : ℕ) : ZMod q)
                else ¬ IsSquare ((q - E % q : ℕ) : ZMod q)) := by
        cases hq2 : Nat.beq q 2 with
        | true =>
          have hq2' : q = 2 := Nat.beq_eq.mp hq2
          subst q
          simp only [hq2, cond_true, Nat.beq_eq] at hcond
          have hE4 : Nat.land E 3 = E % 4 := by
            change E &&& (2 ^ 2 - 1) = E % 2 ^ 2
            exact Nat.and_two_pow_sub_one_eq_mod E 2
          rw [hE4] at hcond
          rcases hi with rfl | rfl
          · simp only [show decide (1 = 2) = false from rfl, cond_false] at hcond
            exact ⟨Nat.prime_two, fun h => by omega, by simp [hcond]⟩
          · change E % 4 = 1 at hcond
            exact ⟨Nat.prime_two, fun h => by omega, by simp [hcond]⟩
        | false =>
          have hq2' : q ≠ 2 := fun h => Bool.false_ne_true (hq2.symm.trans (Nat.beq_eq.mpr h))
          simp only [hq2, cond_false, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hcond
          have hqprime := (qrMask_prime hcond.1.1).1
          have hndE : ¬ q ∣ E := fun h => by
            have h1 : 1 ≤ E % q := hcond.1.2; rw [Nat.mod_eq_zero_of_dvd h] at h1; omega
          refine ⟨hqprime, hndE, ?_⟩
          simp only [hq2', ↓reduceIte]
          rcases hi with rfl | rfl
          · simp only [show decide (1 = 2) = false from rfl, cond_false] at hcond
            simp only [↓reduceIte]
            exact qrMask_not_isSquare hcond.1.1 (Nat.mod_lt E hqprime.pos) hcond.2
          · simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
            exact qrMask_not_isSquare hcond.1.1 (by have : 1 ≤ E % q := hcond.1.2; have := Nat.mod_lt E hqprime.pos; omega) hcond.2
      have hqav : q ^ a ∣ v :=
        free_nr_dvd hi hp hB hv hz hq_info.1 hqp' hdk' hndk' hq_info.2.1 hq_info.2.2 hbal
      have hcop_qa : Nat.Coprime acc (q ^ a) :=
        ((hq_info.1.coprime_iff_not_dvd.mpr hndacc').symm).pow_right a
      have hcop_qp : Nat.Coprime (q ^ a) p :=
        ((Nat.coprime_primes hq_info.1 hp).mpr hqp').pow_left a
      exact ih (hcop_qa.mul_dvd_of_dvd_of_dvd hacc_dvd hqav)
        (hacc_cop.mul_left hcop_qp) hres

end Reciprocal79

namespace Reciprocal79

-- Connecting trialV, fast/slow checkers, descent, and chunks to Report & Scanned
theorem known_symm {j : Job} {a b : ℕ} (h : known j a b = true) : known j b a = true :=
  (Bool.and_eq_true _ _).mpr ((Bool.and_eq_true _ _).mp h).symm

def Report (j : Job) (i x y z : ℕ) : Prop :=
  (bif Nat.beq i 0 then known j y z else
    bif Nat.beq i 1 then known j x y else known j x z) = true

theorem accept_sound {j : Job} {i x y z : ℕ} (hzt : z < j.t)
    (hn : ¬ (j.p ∣ y ∧ j.p ∣ z)) (h : accept j i x y (z*z) = true) : Report j i x y z := by
  have h0 : Nat.ble (Nat.mul j.t j.t) (z*z) = false := by
    apply Bool.eq_false_iff.mpr
    intro hle
    exact Nat.not_le_of_gt (Nat.mul_self_lt_mul_self hzt) (Nat.ble_eq.mp hle)
  have h1 : Bool.and (Nat.beq (Nat.mod y j.p) 0) (Nat.beq (Nat.mod z j.p) 0) = false := by
    apply Bool.eq_false_iff.mpr
    intro k
    simp only [Bool.and_eq_true, Nat.beq_eq] at k
    exact hn ⟨Nat.dvd_of_mod_eq_zero k.1, Nat.dvd_of_mod_eq_zero k.2⟩
  have h2 : Nat.beq (Nat.mul z z) (z*z) = true := Nat.beq_eq.mpr rfl
  simp only [accept, h0, cond_false, Nat.sqrt_eq, h2, cond_true, h1] at h
  exact h

theorem bottom_eq_red {i B c E v z : ℕ} (hb : 0 < B)
    (hbal : Bal i E (B * B * c) ((B * v) * (B * v)) (z * z)) :
    bottom i c (E * (v * v)) * (z * z) = (B * B * c) * (v * v) := by
  have hBB : 0 < B * B := Nat.mul_pos hb hb
  have hbv : (B * v) * (B * v) = (B * B) * (v * v) := by ring
  unfold Bal at hbal
  by_cases h0 : i = 0
  · subst i
    rw [if_pos rfl] at hbal
    have h1 : E * (v * v) * (z * z) = B * B * c * (v * v) + c * (z * z) := by
      apply Nat.eq_of_mul_eq_mul_left hBB; nlinarith only [hbal, hbv]
    change (E * (v * v) - c) * (z * z) = B * B * c * (v * v)
    rw [Nat.sub_mul, h1, Nat.add_sub_cancel]
  have hh : Nat.beq i 0 = false := Bool.eq_false_iff.mpr fun k => h0 (Nat.beq_eq.mp k)
  simp only [h0, if_false, bottom, hh, cond_false] at hbal ⊢
  by_cases h1 : i = 1
  · subst i
    rw [if_pos rfl] at hbal
    have h2 : E * (v * v) * (z * z) + c * (z * z) = B * B * c * (v * v) := by
      apply Nat.eq_of_mul_eq_mul_left hBB; nlinarith only [hbal, hbv]
    change (c + E * (v * v)) * (z * z) = B * B * c * (v * v)
    rw [Nat.add_mul, Nat.add_comm]; exact h2
  have hn : Nat.beq i 1 = false := Bool.eq_false_iff.mpr fun k => h1 (Nat.beq_eq.mp k)
  rw [if_neg h1] at hbal
  rw [hn]
  have h2 : E * (v * v) * (z * z) + B * B * c * (v * v) = c * (z * z) := by
    apply Nat.eq_of_mul_eq_mul_left hBB; nlinarith only [hbal, hbv]
  change (c - E * (v * v)) * (z * z) = B * B * c * (v * v)
  rw [Nat.sub_mul, ← h2, Nat.add_sub_cancel_left]

theorem testR_sound {j : Job} {i x B c E v z : ℕ}
    (hb : 0 < B) (hc : 0 < c) (hv : 0 < v) (hzt : z < j.t)
    (hn : ¬ (j.p ∣ B * v ∧ j.p ∣ z))
    (hbal : Bal i E (B * B * c) ((B * v) * (B * v)) (z * z))
    (h : trialV j i x B (B * B * c) c E v = true) : Report j i x (B * v) z := by
  let d := bottom i c (E * (v * v))
  have he : (B * B * c) * (v * v) = d * (z * z) := (bottom_eq_red hb hbal).symm
  have hd : 0 < d := by
    have e0 : 0 < d * (z * z) := by
      rw [← he]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hb hb) hc) (Nat.mul_pos hv hv)
    exact Nat.pos_of_mul_pos_right e0
  have hdv : Nat.beq (Nat.mod (Nat.mul (B * B * c) (Nat.mul v v)) d) 0 = true :=
    Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd ⟨_, he⟩)
  have hq : Nat.div (Nat.mul (B * B * c) (Nat.mul v v)) d = z * z :=
    Nat.div_eq_of_eq_mul_right hd he
  change (bif Nat.beq (Nat.mod (Nat.mul (B * B * c) (Nat.mul v v)) d) 0 then
    accept j i x (Nat.mul B v) (Nat.div (Nat.mul (B * B * c) (Nat.mul v v)) d) else true) = true at h
  rw [hdv, cond_true, hq] at h
  exact accept_sound hzt hn h

-- Solo soundness directly to Report
theorem split_cover {j : Job} {left : Bool} {x c E N y z : ℕ}
    (hy : 0 < y) (hz : 0 < z) (hd : N ∣ Nat.lcm y z * Nat.lcm y z)
    (l : Split) {d f : ℕ} (dy : d ∣ y) (fz : f ∣ z)
    (hok : splitOK N l = true)
    (h : splitScan j left x c E l d f = true)
    (h' : splitScan j left x c E l f d = true) :
    ∃ D F, D ∣ y ∧ F ∣ z ∧ subrow j left x c E D F = true ∧ subrow j left x c E F D = true := by
  induction l generalizing d f with
  | nil => exact ⟨d, f, dy, fz, h, h'⟩
  | cons u l ih =>
    rcases u with ⟨q, a⟩
    simp only [splitOK, List.all_cons, Bool.and_eq_true, Nat.beq_eq] at hok
    simp only [splitScan, Bool.and_eq_true, Nat.beq_eq] at h h'
    have hq := primeTest_sound hok.1.1
    have hc : Nat.Coprime (d * f) (q ^ a) := h.1.1
    have hv := Nat.dvd_iff_mod_eq_zero.mpr hok.1.2
    rcases component (a := a) hq hy hz hd hv with e | e
    · exact ih ((Nat.coprime_mul_iff_left.mp hc).1.mul_dvd_of_dvd_of_dvd dy e) fz hok.2 h.1.2 h'.2
    · exact ih dy ((Nat.coprime_mul_iff_left.mp hc).2.mul_dvd_of_dvd_of_dvd fz e) hok.2 h.2 h'.1.2

theorem exact_line1 {j : Job} {x c E y d m : ℕ} (hy : 0 < y) (hm : y ≤ m) (hd : d ∣ y)
    (h : line1 j x 1 c c E d d (m / d) = true) : trialV j 1 x 1 c c E y = true := by
  have pd := Nat.pos_of_dvd_of_pos hd hy
  obtain ⟨k, rfl⟩ := hd
  cases k with
  | zero => simp at hy
  | succ k =>
    have hk : k < m / d := (Nat.le_div_iff_mul_le pd).mpr (by rwa [Nat.mul_comm])
    rw [Nat.mul_succ, Nat.add_comm]
    exact line1_sound hk h

theorem exact_line2 {j : Job} {x c E y d m : ℕ} (hy : 0 < y) (hm : y ≤ m) (hd : d ∣ y)
    (h : line2 j x 1 c c E d d (m / d) = true) : trialV j 2 x 1 c c E y = true := by
  have pd := Nat.pos_of_dvd_of_pos hd hy
  obtain ⟨k, rfl⟩ := hd
  cases k with
  | zero => simp at hy
  | succ k =>
    have hk : k < m / d := (Nat.le_div_iff_mul_le pd).mpr (by rwa [Nat.mul_comm])
    rw [Nat.mul_succ, Nat.add_comm]
    exact line2_sound hk h

theorem bal_swap {i E C Y Z : ℕ} (hi : i ≤ 2) (h : Bal i E C Y Z) :
    Bal (if i = 0 then 0 else 3 - i) E C Z Y := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · simp only [Bal, ↓reduceIte] at h ⊢; nlinarith only [h]
  · simp only [Bal, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at h ⊢; nlinarith only [h]
  · simp only [Bal, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at h ⊢; nlinarith only [h]

theorem report_swap {j : Job} {i x y z : ℕ} (hi : i ≤ 2)
    (h : Report j (if i = 0 then 0 else 3 - i) x z y) : Report j i x y z := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · exact known_symm (show known j z y = true from h)
  · exact h
  · exact h

structure Bounds (j : Job) (i x y : ℕ) : Prop where
  kind : i ≤ 2
  yp : 0 < y
  yt : y < j.t
  le0 : i = 0 → x < y
  le1 : i = 1 → j.big ∣ y → x ≤ y
  le2 : i = 2 → y < x
  nd2 : i = 2 → ¬j.big ∣ y

theorem checkSlowSolo_sound {j : Job} {u B E i y z : ℕ} {ds : Split}
    (hu : 0 < j.m * u) (ho : Bounds j i (j.big * u) y)
    (hz : 0 < z) (zt : z < j.t) (hn : ¬ j.p ∣ z)
    (z0 : i = 0 → j.big * u < z) (z1 : i = 1 → z < j.big * u)
    (hbal : Bal i E (B * B * (j.m * u * (j.m * u))) (y * y) (z * z))
    (h : checkSlowSolo j (Nat.beq i 0) u B E ds = true) :
    Report j i (j.big * u) y z := by
  simp only [checkSlowSolo, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨hB1, hok⟩, hscan⟩ := h
  subst hB1
  rw [one_mul, one_mul] at hbal
  let k := j.m * u
  let c := k * k
  have hc : 0 < c := Nat.mul_pos hu hu
  have hl := Nat.dvd_lcm_left y z
  have hr := Nat.dvd_lcm_right y z
  have hd : c ∣ E * (Nat.lcm y z * Nat.lcm y z) :=
    bal_lcm hbal (Nat.mul_pos ho.yp ho.yp) (Nat.mul_pos hz hz)
      (Nat.mul_dvd_mul hl hl) (Nat.mul_dvd_mul hr hr)
  have hbal1 : Bal i E (1 * 1 * c) ((1 * y) * (1 * y)) (z * z) := by simpa using hbal
  have hbal1s : Bal (if i = 0 then 0 else 3 - i) E (1 * 1 * c) ((1 * z) * (1 * z)) (y * y) := by
    simpa using bal_swap ho.kind hbal
  have hki := ho.kind
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · simp only [show Nat.beq 0 0 = true from rfl] at hscan
    obtain ⟨d, f, dy, fz, hdf, hfd⟩ := split_cover ho.yp hz (reduce_den hc hd) ds
      (one_dvd _) (one_dvd _) hok hscan hscan
    rcases le_total f d with le | le
    · have pd := Nat.pos_of_dvd_of_pos dy ho.yp
      have hle : Nat.ble f d = true := Nat.ble_eq.mpr le
      simp only [subrow, cond_true, hle] at hdf
      have htr := stripe0_sound pd (ho.le0 rfl) (Nat.le_sub_one_of_lt ho.yt) (by
        obtain ⟨q, hq⟩ := dy; cases q with
        | zero => simp at hq; have := ho.yp; omega
        | succ q => exact ⟨q, by rw [hq, Nat.mul_succ, Nat.add_comm]⟩) hdf
      simpa using testR_sound (B := 1) (by decide) hc ho.yp zt (fun p => hn p.2) hbal1 (by simpa using htr)
    · have pf := Nat.pos_of_dvd_of_pos fz hz
      have hle : Nat.ble d f = true := Nat.ble_eq.mpr le
      simp only [subrow, cond_true, hle] at hfd
      have htr := stripe0_sound pf (z0 rfl) (Nat.le_sub_one_of_lt zt) (by
        obtain ⟨q, hq⟩ := fz; cases q with
        | zero => simp at hq; omega
        | succ q => exact ⟨q, by rw [hq, Nat.mul_succ, Nat.add_comm]⟩) hfd
      have hrep := testR_sound (B := 1) (by decide) hc hz ho.yt (fun p => hn (by simpa using p.1)) hbal1s (by simpa using htr)
      exact report_swap (by decide : 0 ≤ 2) (by simpa using hrep)
  · simp only [show Nat.beq 1 0 = false from rfl] at hscan
    have hd' : c ∣ E * (Nat.lcm z y * Nat.lcm z y) := by rwa [Nat.lcm_comm]
    obtain ⟨d, f, dz, fy, hdf, _⟩ := split_cover hz ho.yp (reduce_den hc hd') ds
      (one_dvd _) (one_dvd _) hok hscan hscan
    simp only [subrow, cond_false] at hdf
    cases he : Nat.ble (Nat.div (Nat.sub (Nat.mul j.big u) 1) d) (Nat.div (Nat.sub j.t 1) f) with
    | true =>
      rw [he, cond_true] at hdf
      have htr := exact_line2 hz (Nat.le_sub_one_of_lt (z1 rfl)) dz hdf
      have hrep := testR_sound (B := 1) (by decide) hc hz ho.yt (fun p => hn (by simpa using p.1)) hbal1s (by simpa using htr)
      exact report_swap (by decide : 1 ≤ 2) (by simpa using hrep)
    | false =>
      rw [he, cond_false] at hdf
      have htr := exact_line1 ho.yp (Nat.le_sub_one_of_lt ho.yt) fy hdf
      simpa using testR_sound (B := 1) (by decide) hc ho.yp zt (fun p => hn p.2) hbal1 (by simpa using htr)
  · simp only [show Nat.beq 2 0 = false from rfl] at hscan
    obtain ⟨d, f, dy, fz, hdf, _⟩ := split_cover ho.yp hz (reduce_den hc hd) ds
      (one_dvd _) (one_dvd _) hok hscan hscan
    simp only [subrow, cond_false] at hdf
    cases he : Nat.ble (Nat.div (Nat.sub (Nat.mul j.big u) 1) d) (Nat.div (Nat.sub j.t 1) f) with
    | true =>
      rw [he, cond_true] at hdf
      have htr := exact_line2 ho.yp (Nat.le_sub_one_of_lt (ho.le2 rfl)) dy hdf
      simpa using testR_sound (B := 1) (by decide) hc ho.yp zt (fun p => hn p.2) hbal1 (by simpa using htr)
    | false =>
      rw [he, cond_false] at hdf
      have htr := exact_line1 hz (Nat.le_sub_one_of_lt zt) fz hdf
      have hrep := testR_sound (B := 1) (by decide) hc hz ho.yt (fun p => hn (by simpa using p.1)) hbal1s (by simpa using htr)
      exact report_swap (by decide : 2 ≤ 2) (by simpa using hrep)

-- stripP invariant & strong D = (B * A)^2 match & QSplit soundness
theorem stripP_sound {p : ℕ} (hp : p.Prime) : ∀ s A k A' k',
    (∃ ea, A = p ^ ea) →
    stripP p s A k = (A', k') →
    A * k = A' * k' ∧ (∃ ea', A' = p ^ ea')
  | 0, A, k, A', k', hA, h => by
    simp only [stripP, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, hA⟩
  | s + 1, A, k, A', k', hA, h => by
    rw [stripP] at h
    cases hc : Nat.beq (Nat.mod k p) 0 with
    | false =>
      simp only [hc, cond_false, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, hA⟩
    | true =>
      simp only [hc, cond_true] at h
      have hkp : p ∣ k := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hc)
      obtain ⟨ea, rfl⟩ := hA
      have hA1 : ∃ e, Nat.mul (p ^ ea) p = p ^ e := ⟨ea + 1, by rw [pow_succ]; rfl⟩
      have ⟨hak, ha'⟩ := stripP_sound hp s _ _ _ _ hA1 h
      refine ⟨?_, ha'⟩
      calc p ^ ea * k = p ^ ea * (p * (k / p)) := by rw [Nat.mul_div_cancel' hkp]
        _ = Nat.mul (p ^ ea) p * Nat.div k p := by change _ = (p ^ ea * p) * (k / p); ring
        _ = A' * k' := hak

theorem Match.of_dvd {i a b m d : ℕ} (h : Match i a b m) (hd : d ∣ m) : Match i a b d := by
  unfold Match at h ⊢
  split_ifs at h ⊢ <;> exact Nat.ModEq.of_dvd hd h

theorem bal_cancel_B2 {i E B k v z : ℕ} (hB : 0 < B)
    (hbal : Bal i E (B * B * (k * k)) ((B * v) * (B * v)) (z * z)) :
    (i = 0 → E * (v * v) * (z * z) = B * B * (k * k) * (v * v) + (k * k) * (z * z)) ∧
    (i = 1 → E * (v * v) * (z * z) + (k * k) * (z * z) = B * B * (k * k) * (v * v)) ∧
    (i ≠ 0 → i ≠ 1 → E * (v * v) * (z * z) + B * B * (k * k) * (v * v) = (k * k) * (z * z)) := by
  have hBB : 0 < B * B := Nat.mul_pos hB hB
  have hbv : (B * v) * (B * v) = (B * B) * (v * v) := by ring
  unfold Bal at hbal
  refine ⟨fun h0 => ?_, fun h1 => ?_, fun h0 h1 => ?_⟩
  · rw [if_pos h0] at hbal
    apply Nat.eq_of_mul_eq_mul_left hBB; nlinarith only [hbal, hbv]
  · rw [if_neg (by omega), if_pos h1] at hbal
    apply Nat.eq_of_mul_eq_mul_left hBB; nlinarith only [hbal, hbv]
  · rw [if_neg h0, if_neg h1] at hbal
    apply Nat.eq_of_mul_eq_mul_left hBB; nlinarith only [hbal, hbv]

theorem bal_dvd_pow_prod {i E B k v z r a : ℕ}
    (hB : 0 < B) (hdk : r ^ a ∣ k)
    (hbal : Bal i E (B * B * (k * k)) ((B * v) * (B * v)) (z * z)) :
    r ^ (2 * a) ∣ E * (v * v) * (z * z) := by
  have h2a : r ^ (2 * a) ∣ k * k := by
    rw [show 2 * a = a + a by omega, pow_add]
    exact Nat.mul_dvd_mul hdk hdk
  have h1 : r ^ (2 * a) ∣ B * B * (k * k) * (v * v) :=
    (h2a.trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _)
  have h2 : r ^ (2 * a) ∣ (k * k) * (z * z) := h2a.trans (dvd_mul_right _ _)
  have ⟨hb0, hb1, hb2⟩ := bal_cancel_B2 hB hbal
  by_cases hi0 : i = 0
  · rw [hb0 hi0]; exact dvd_add h1 h2
  · by_cases hi1 : i = 1
    · exact (Nat.dvd_add_left h2).mp ((hb1 hi1).symm ▸ h1)
    · exact (Nat.dvd_add_left h1).mp ((hb2 hi0 hi1).symm ▸ h2)

theorem bal_match_strong {i E v k B A k0 p eb ea z : ℕ}
    (hp : p.Prime) (hB : B = p ^ eb) (hA : A = p ^ ea)
    (hk : k = A * k0) (hndE : ¬ p ∣ E) (hndz : ¬ p ∣ z)
    (hbal : Bal i E (B * B * (k * k)) ((B * v) * (B * v)) (z * z)) :
    A ∣ v ∧ Match i (E * ((v / A) * (v / A))) (k0 * k0) ((B * A) * (B * A)) := by
  have hBpos : 0 < B := by rw [hB]; exact Nat.pow_pos hp.pos
  have hApos : 0 < A := by rw [hA]; exact Nat.pow_pos hp.pos
  have hdk : p ^ ea ∣ k := ⟨k0, by rwa [← hA]⟩
  have hdvd := bal_dvd_pow_prod hBpos hdk hbal
  have hcopE : Nat.Coprime p E := hp.coprime_iff_not_dvd.mpr hndE
  have hcopz : Nat.Coprime p z := hp.coprime_iff_not_dvd.mpr hndz
  have hcopEz : Nat.Coprime (p ^ (2 * ea)) (E * (z * z)) :=
    (hcopE.mul_right (hcopz.mul_right hcopz)).pow_left _
  have hdv2 : p ^ (2 * ea) ∣ v * v := by
    have h1 : p ^ (2 * ea) ∣ (E * (z * z)) * (v * v) := by
      rwa [show E * (v * v) * (z * z) = (E * (z * z)) * (v * v) by ring] at hdvd
    exact hcopEz.dvd_of_dvd_mul_left h1
  have hAv : A ∣ v := by
    rw [hA]
    have hsq : (p ^ ea) ^ 2 ∣ v ^ 2 := by
      rw [← pow_mul, mul_comm ea 2, sq]; exact hdv2
    exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hsq
  refine ⟨hAv, ?_⟩
  have hv_eq : v = A * (v / A) := (Nat.mul_div_cancel' hAv).symm
  have hbal' : Bal i E (((B * A) * (B * A)) * (k0 * k0))
      (((B * A) * (B * A)) * ((v / A) * (v / A))) (z * z) := by
    have e1 : B * B * (k * k) = ((B * A) * (B * A)) * (k0 * k0) := by rw [hk]; ring
    have e2 : (B * v) * (B * v) = ((B * A) * (B * A)) * ((v / A) * (v / A)) := by
      (conv_lhs => rw [hv_eq]); ring
    rwa [e1, e2] at hbal
  have hcopBA : Nat.Coprime (B * A) z := by
    rw [hB, hA, ← pow_add]; exact hcopz.pow_left _
  have hcopB0 : Nat.Coprime ((B * A) * (B * A)) (z * z) :=
    (hcopBA.mul_left hcopBA).mul_right (hcopBA.mul_left hcopBA)
  exact bal_match (Nat.mul_pos (Nat.mul_pos hBpos hApos) (Nat.mul_pos hBpos hApos)) hbal' hcopB0

theorem qsplit_z_match {i E B k v z p eb q a : ℕ}
    (hi : i ≤ 2) (hp : p.Prime) (hB : B = p ^ eb)
    (hq : q.Prime) (hdk : q ^ a ∣ k)
    (hndE : ¬ q ∣ E) (hndv : ¬ q ∣ v)
    (hbal : Bal i E (B * B * (k * k)) ((B * v) * (B * v)) (z * z)) :
    q ^ a ∣ z ∧ Match (if i = 2 then 1 else 0) (E * ((z / q ^ a) * (z / q ^ a)))
      (((k / q ^ a) * B) * ((k / q ^ a) * B)) (q ^ a * q ^ a) := by
  have hBpos : 0 < B := by rw [hB]; exact Nat.pow_pos hp.pos
  have hqa_pos : 0 < q ^ a := Nat.pow_pos hq.pos
  have hDq_pos : 0 < q ^ a * q ^ a := Nat.mul_pos hqa_pos hqa_pos
  have hdvd := bal_dvd_pow_prod hBpos hdk hbal
  have hcopE : Nat.Coprime q E := hq.coprime_iff_not_dvd.mpr hndE
  have hcopv : Nat.Coprime q v := hq.coprime_iff_not_dvd.mpr hndv
  have hcopEv : Nat.Coprime (q ^ (2 * a)) (E * (v * v)) :=
    (hcopE.mul_right (hcopv.mul_right hcopv)).pow_left _
  have hdz2 : q ^ (2 * a) ∣ z * z := hcopEv.dvd_of_dvd_mul_left hdvd
  have hqaz : q ^ a ∣ z := by
    have hsq : (q ^ a) ^ 2 ∣ z ^ 2 := by
      rw [← pow_mul, mul_comm a 2, sq]; exact hdz2
    exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hsq
  refine ⟨hqaz, ?_⟩
  set qa := q ^ a
  set kq := k / qa
  set z0 := z / qa
  set Dq := qa * qa
  have hk_eq : k = qa * kq := (Nat.mul_div_cancel' hdk).symm
  have hz_eq : z = qa * z0 := (Nat.mul_div_cancel' hqaz).symm
  have hcopDv : Nat.Coprime Dq (v * v) := by
    have h1 : Nat.Coprime qa v := hcopv.pow_left a
    exact (h1.mul_left h1).mul_right (h1.mul_left h1)
  have ⟨hb0, hb1, hb2⟩ := bal_cancel_B2 hBpos hbal
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · simp only [show (0 : ℕ) ≠ 2 by decide, ↓reduceIte, Match, show (0 : ℕ) ≠ 1 by decide]
    have heq := hb0 rfl
    have hred : E * (z0 * z0) * (v * v) = ((kq * B) * (kq * B)) * (v * v) + Dq * (kq * kq * (z0 * z0)) := by
      apply Nat.eq_of_mul_eq_mul_left hDq_pos
      have hL : Dq * (E * (z0 * z0) * (v * v)) = E * (v * v) * (z * z) := by
        (conv_rhs => rw [hz_eq]); change (qa * qa) * _ = _; ring
      have hR : Dq * (((kq * B) * (kq * B)) * (v * v) + Dq * (kq * kq * (z0 * z0))) =
          B * B * (k * k) * (v * v) + (k * k) * (z * z) := by
        (conv_rhs => rw [hk_eq, hz_eq]); change (qa * qa) * (_ + (qa * qa) * _) = _; ring
      rw [hL, hR, heq]
    have hmod : E * (z0 * z0) * (v * v) ≡ ((kq * B) * (kq * B)) * (v * v) [MOD Dq] := by
      rw [hred]
      have h1 := (Nat.ModEq.refl (((kq * B) * (kq * B)) * (v * v))).add
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right Dq (kq * kq * (z0 * z0))))
      rwa [add_zero] at h1
    exact Nat.ModEq.cancel_right_of_coprime hcopDv hmod
  · simp only [show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, Match, show (0 : ℕ) ≠ 1 by decide]
    have heq := hb1 rfl
    have hred : E * (z0 * z0) * (v * v) + Dq * (kq * kq * (z0 * z0)) = ((kq * B) * (kq * B)) * (v * v) := by
      apply Nat.eq_of_mul_eq_mul_left hDq_pos
      have hL : Dq * (E * (z0 * z0) * (v * v) + Dq * (kq * kq * (z0 * z0))) =
          E * (v * v) * (z * z) + (k * k) * (z * z) := by
        (conv_rhs => rw [hk_eq, hz_eq]); change (qa * qa) * (_ + (qa * qa) * _) = _; ring
      have hR : Dq * (((kq * B) * (kq * B)) * (v * v)) = B * B * (k * k) * (v * v) := by
        (conv_rhs => rw [hk_eq]); change (qa * qa) * _ = _; ring
      rw [hL, hR, heq]
    have hmod : E * (z0 * z0) * (v * v) ≡ ((kq * B) * (kq * B)) * (v * v) [MOD Dq] := by
      rw [← hred]
      have h1 := (Nat.ModEq.refl (E * (z0 * z0) * (v * v))).add
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right Dq (kq * kq * (z0 * z0)))).symm
      rwa [add_zero] at h1
    exact Nat.ModEq.cancel_right_of_coprime hcopDv hmod
  · simp only [↓reduceIte, Match]
    have heq := hb2 (by decide) (by decide)
    have hred : (E * (z0 * z0) + (kq * B) * (kq * B)) * (v * v) = Dq * (kq * kq * (z0 * z0)) := by
      apply Nat.eq_of_mul_eq_mul_left hDq_pos
      have hL : Dq * ((E * (z0 * z0) + (kq * B) * (kq * B)) * (v * v)) =
          E * (v * v) * (z * z) + B * B * (k * k) * (v * v) := by
        (conv_rhs => rw [hk_eq, hz_eq]); change (qa * qa) * _ = _; ring
      have hR : Dq * (Dq * (kq * kq * (z0 * z0))) = (k * k) * (z * z) := by
        (conv_rhs => rw [hk_eq, hz_eq]); change (qa * qa) * ((qa * qa) * _) = _; ring
      rw [hL, hR, heq]
    have hmod : (E * (z0 * z0) + (kq * B) * (kq * B)) * (v * v) ≡ 0 * (v * v) [MOD Dq] := by
      rw [hred, zero_mul]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right Dq _)
    exact Nat.ModEq.cancel_right_of_coprime hcopDv hmod

theorem checkQMul_sound {p v M0 q M : ℕ}
    (hq_info : q = 0 ∨ (q.Prime ∧ q ∣ v ∧ Nat.Coprime q p))
    (hM : checkQMul M0 q = M) (hMpos : 1 ≤ M)
    (hM0 : 1 ≤ M0 → M0 ∣ v ∧ Nat.Coprime M0 p) :
    M ∣ v ∧ Nat.Coprime M p := by
  rcases hq_info with rfl | ⟨hq, hqv, hqcop⟩
  · simp only [checkQMul, show Nat.beq 0 0 = true from rfl, cond_true] at hM
    subst hM; exact hM0 hMpos
  · have hq0 : Nat.beq q 0 = false := Bool.eq_false_iff.mpr fun e => by
      have := Nat.beq_eq.mp e; have := hq.two_le; omega
    simp only [checkQMul, hq0, cond_false] at hM
    cases hmod : Nat.beq (Nat.mod M0 q) 0 with
    | true => rw [hmod, cond_true] at hM; omega
    | false =>
      rw [hmod, cond_false] at hM
      have hnd : ¬ q ∣ M0 := fun hd => by
        change Nat.beq (M0 % q) 0 = false at hmod
        have := Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hd); rw [this] at hmod; contradiction
      have hM0pos : 1 ≤ M0 := by
        by_contra h0; have : M0 = 0 := by omega
        subst this; exact hnd (dvd_zero q)
      have ⟨hM0v, hM0cop⟩ := hM0 hM0pos
      have hcopM0q : Nat.Coprime M0 q := (hq.coprime_iff_not_dvd.mpr hnd).symm
      rw [← hM]
      exact ⟨hcopM0q.mul_dvd_of_dvd_of_dvd hM0v hqv, hM0cop.mul_left hqcop⟩

-- Helpers to connect Match i (E * v'^2) (k0^2) D to non-residue elimination and roots!
theorem odd_match_contra_nr {i E v' k0 D p : ℕ} (hp : p.Prime) (hpD : p ∣ D)
    (hndk0 : ¬ p ∣ k0) (hm : Match i (E * (v' * v')) (k0 * k0) D)
    (hnr : if i = 1 then ¬ IsSquare ((p - E % p : ℕ) : ZMod p)
           else ¬ IsSquare ((E % p : ℕ) : ZMod p)) : False := by
  have hm_p := hm.of_dvd hpD
  unfold Match at hm_p
  split_ifs at hm_p hnr with hi1
  · have hltE : E % p < p := Nat.mod_lt E hp.pos
    have h1 : (E % p) * (v' * v') + (p - E % p) * (v' * v') = p * (v' * v') := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hltE.le]
    have h2 : (E % p) * (v' * v') + k0 * k0 ≡ (E % p) * (v' * v') + (p - E % p) * (v' * v') [MOD p] := by
      rw [h1]
      exact (((Nat.mod_modEq E p).mul_right _).add_right _).trans
        (hm_p.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right p _)).symm)
    exact not_mul_sq_mod_p hp hnr hndk0 (Nat.ModEq.add_left_cancel' _ h2).symm
  · have h1 : (E % p) * (v' * v') ≡ k0 * k0 [MOD p] :=
      ((Nat.mod_modEq E p).mul_right _).trans hm_p
    exact not_mul_sq_mod_p hp hnr hndk0 h1

theorem odd_match_roots {i E v' k0 D p eb M w : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hD : D = p ^ eb * p ^ eb) (heb : 1 ≤ eb)
    (hndE : ¬ p ∣ E) (hndk0 : ¬ p ∣ k0)
    (hMv : M ∣ v') (hcopM : Nat.Coprime M p)
    (hw0 : 0 < w) (hwD : w < D)
    (hcheck : if i = 1 then (E * (((M * w) % D) * ((M * w) % D)) + k0 * k0) % D = 0
              else (E * (((M * w) % D) * ((M * w) % D))) % D = (k0 * k0) % D)
    (hm : Match i (E * (v' * v')) (k0 * k0) D) :
    (v' / M) % D = w ∨ (v' / M) % D = D - w := by
  have hDpow : D = p ^ (eb + eb) := by rw [hD, pow_add]
  have hpD : p ∣ D := by rw [hDpow]; exact dvd_pow_self p (by omega)
  have hcopED : Nat.Coprime E D := by
    rw [hDpow]; exact (hp.coprime_iff_not_dvd.mpr hndE).symm.pow_right _
  have hcopMD : Nat.Coprime M D := by
    rw [hDpow]; exact hcopM.pow_right _
  have hMw_eq : E * ((M * w) * (M * w)) ≡ E * (((M * w) % D) * ((M * w) % D)) [MOD D] :=
    Nat.ModEq.mul_left E ((Nat.mod_modEq (M * w) D).symm.mul (Nat.mod_modEq (M * w) D).symm)
  have hEv_eq : E * (v' * v') ≡ E * ((M * w) * (M * w)) [MOD D] := by
    unfold Match at hm
    split_ifs at hm hcheck with hi1
    · have hc : E * ((M * w) * (M * w)) + k0 * k0 ≡ 0 [MOD D] :=
        (hMw_eq.add_right _).trans (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero hcheck))
      exact Nat.ModEq.add_right_cancel' (k0 * k0) (hm.trans hc.symm)
    · exact hm.trans ((hcheck.symm : (k0 * k0) % D = _).trans hMw_eq.symm)
  have hvv : v' * v' ≡ (M * w) * (M * w) [MOD D] :=
    Nat.ModEq.cancel_left_of_coprime hcopED.symm hEv_eq
  have hvM : v' = M * (v' / M) := (Nat.mul_div_cancel' hMv).symm
  have hqq : (v' / M) * (v' / M) ≡ w * w [MOD D] := by
    have h1 : (M * M) * ((v' / M) * (v' / M)) ≡ (M * M) * (w * w) [MOD D] := by
      have e1 : (M * M) * ((v' / M) * (v' / M)) = v' * v' := by (conv_rhs => rw [hvM]); ring
      have e2 : (M * M) * (w * w) = (M * w) * (M * w) := by ring
      rw [e1, e2]; exact hvv
    exact Nat.ModEq.cancel_left_of_coprime (hcopMD.symm.mul_right hcopMD.symm) h1
  have hndw : ¬ p ∣ w := by
    intro hpw
    have hpMw : p ∣ M * w := dvd_mul_of_dvd_right hpw M
    have hpMw' : p ∣ (M * w) % D := (Nat.dvd_mod_iff hpD).mpr hpMw
    have hpk2 : p ∣ k0 * k0 := by
      split_ifs at hcheck with hi1
      · have h0 : p ∣ E * (((M * w) % D) * ((M * w) % D)) + k0 * k0 :=
          hpD.trans (Nat.dvd_of_mod_eq_zero hcheck)
        exact (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hpMw' _) E)).mp h0
      · have h0 : (k0 * k0) % p = (E * (((M * w) % D) * ((M * w) % D))) % p :=
          Nat.ModEq.of_dvd hpD hcheck.symm
        rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hpMw' _) E)] at h0
        exact Nat.dvd_of_mod_eq_zero h0
    exact hndk0 (hp.dvd_mul.mp hpk2 |>.elim id id)
  exact odd_sq_roots hp hp2 hDpow hndw hw0 hwD hqq

-- Even (p = 2) match helpers
theorem even_match_mod4 {i E v' k0 D : ℕ} (h4D : 4 ∣ D) (hEodd : E % 2 = 1) (hkodd : k0 % 2 = 1)
    (hm : Match i (E * (v' * v')) (k0 * k0) D) :
    v' % 2 = 1 ∧ (if i = 1 then E % 4 = 3 else E % 4 = 1) := by
  have hm4 := hm.of_dvd h4D
  have h2D : 2 ∣ D := (by decide : 2 ∣ 4).trans h4D
  have hm2 := hm.of_dvd h2D
  have hvodd : v' % 2 = 1 := by
    unfold Match at hm2
    split_ifs at hm2
    · have : (E * (v' * v') + k0 * k0) % 2 = 0 := hm2
      rw [Nat.add_mod, Nat.mul_mod E, hEodd, Nat.mul_mod k0, hkodd, Nat.mul_mod v'] at this
      have hlt : v' % 2 < 2 := Nat.mod_lt v' (by decide)
      interval_cases h : (v' % 2)
      · simp at this
      · rfl
    · have : (E * (v' * v')) % 2 = (k0 * k0) % 2 := hm2
      rw [Nat.mul_mod E, hEodd, Nat.mul_mod k0, hkodd, Nat.mul_mod v'] at this
      have hlt : v' % 2 < 2 := Nat.mod_lt v' (by decide)
      interval_cases h : (v' % 2)
      · simp at this
      · rfl
  refine ⟨hvodd, ?_⟩
  have hsqv : (v' * v') % 4 = 1 := by
    have : v' % 4 = 1 ∨ v' % 4 = 3 := by omega
    rcases this with h | h <;> rw [Nat.mul_mod, h]
  have hsqk : (k0 * k0) % 4 = 1 := by
    have : k0 % 4 = 1 ∨ k0 % 4 = 3 := by omega
    rcases this with h | h <;> rw [Nat.mul_mod, h]
  unfold Match at hm4
  split_ifs at hm4 ⊢
  · have : (E * (v' * v') + k0 * k0) % 4 = 0 := hm4
    rw [Nat.add_mod, Nat.mul_mod E, hsqv, hsqk] at this
    omega
  · have : (E * (v' * v')) % 4 = (k0 * k0) % 4 := hm4
    rw [Nat.mul_mod E, hsqv, hsqk] at this
    omega

theorem even_match_mod8 {i E v' k0 D : ℕ} (h8D : 8 ∣ D) (hEodd : E % 2 = 1) (hkodd : k0 % 2 = 1)
    (hm : Match i (E * (v' * v')) (k0 * k0) D) :
    if i = 1 then E % 8 = 7 else E % 8 = 1 := by
  have ⟨hvodd, _⟩ := even_match_mod4 ((by decide : 4 ∣ 8).trans h8D) hEodd hkodd hm
  have hm8 := hm.of_dvd h8D
  have hsqv : (v' * v') % 8 = 1 := by
    have hlt : v' % 8 < 8 := Nat.mod_lt v' (by decide)
    have : v' % 8 = 1 ∨ v' % 8 = 3 ∨ v' % 8 = 5 ∨ v' % 8 = 7 := by omega
    rcases this with h | h | h | h <;> rw [Nat.mul_mod, h]
  have hsqk : (k0 * k0) % 8 = 1 := by
    have : k0 % 8 = 1 ∨ k0 % 8 = 3 ∨ k0 % 8 = 5 ∨ k0 % 8 = 7 := by omega
    rcases this with h | h | h | h <;> rw [Nat.mul_mod, h]
  unfold Match at hm8
  split_ifs at hm8 ⊢
  · have : (E * (v' * v') + k0 * k0) % 8 = 0 := hm8
    rw [Nat.add_mod, Nat.mul_mod E, hsqv, hsqk] at this
    omega
  · have : (E * (v' * v')) % 8 = (k0 * k0) % 8 := hm8
    rw [Nat.mul_mod E, hsqv, hsqk] at this
    omega

theorem even_match_roots {i E v' k0 D half eb M w : ℕ}
    (hD : D = 2 ^ eb * 2 ^ eb) (heb : 2 ≤ eb) (hhalf : half = D / 2)
    (hEodd : E % 2 = 1) (hkodd : k0 % 2 = 1)
    (hMv : M ∣ v') (hcopM : Nat.Coprime M 2)
    (hw0 : 0 < w) (hwh : w < half)
    (hcheck : if i = 1 then (E * (((M * w) % half) * ((M * w) % half)) + k0 * k0) % D = 0
              else (E * (((M * w) % half) * ((M * w) % half))) % D = (k0 * k0) % D)
    (hm : Match i (E * (v' * v')) (k0 * k0) D) :
    (v' / M) % half = w ∨ (v' / M) % half = half - w := by
  have hDpow : D = 2 ^ (eb + eb) := by rw [hD, pow_add]
  have h2m : D = 2 * half := by
    rw [hhalf, hDpow]
    have hexp : 2 ^ (eb + eb) = 2 * 2 ^ (eb + eb - 1) := by
      rw [← pow_succ', show eb + eb - 1 + 1 = eb + eb by omega]
    rw [hexp, Nat.mul_div_cancel_left _ (by decide)]
  have hhalf_pow : half = 2 ^ (eb + eb - 1) := by
    rw [hhalf, hDpow]
    have hexp : 2 ^ (eb + eb) = 2 * 2 ^ (eb + eb - 1) := by
      rw [← pow_succ', show eb + eb - 1 + 1 = eb + eb by omega]
    rw [hexp, Nat.mul_div_cancel_left _ (by decide)]
  have h2h : 2 ∣ half := by rw [hhalf_pow]; exact dvd_pow_self 2 (by omega)
  have hsq_mod : ((M * w) % half) * ((M * w) % half) ≡ (M * w) * (M * w) [MOD D] := by
    let u := M * w
    let r := u % half
    let q := u / half
    have huq : u = r + half * q := (Nat.mod_add_div u half).symm
    rw [Nat.modEq_iff_dvd' (Nat.mul_le_mul (Nat.mod_le u half) (Nat.mod_le u half))]
    obtain ⟨t, ht⟩ := h2h
    have hdiff : u * u - r * r = D * (q * r + t * q * q) := by
      have hle : r * r ≤ u * u := Nat.mul_le_mul (Nat.mod_le u half) (Nat.mod_le u half)
      zify [hle]; rw [huq, h2m, ht]; push_cast; ring
    exact ⟨q * r + t * q * q, hdiff⟩
  have hcopED : Nat.Coprime E D := by
    rw [hDpow]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm.pow_right _
  have hcopMD : Nat.Coprime M D := by rw [hDpow]; exact hcopM.pow_right _
  have hMw_eq : E * ((M * w) * (M * w)) ≡ E * (((M * w) % half) * ((M * w) % half)) [MOD D] :=
    Nat.ModEq.mul_left E hsq_mod.symm
  have hEv_eq : E * (v' * v') ≡ E * ((M * w) * (M * w)) [MOD D] := by
    unfold Match at hm
    split_ifs at hm hcheck with hi1
    · have hc : E * ((M * w) * (M * w)) + k0 * k0 ≡ 0 [MOD D] :=
        (hMw_eq.add_right _).trans (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero hcheck))
      exact Nat.ModEq.add_right_cancel' (k0 * k0) (hm.trans hc.symm)
    · exact hm.trans ((hcheck.symm : (k0 * k0) % D = _).trans hMw_eq.symm)
  have hvv : v' * v' ≡ (M * w) * (M * w) [MOD D] :=
    Nat.ModEq.cancel_left_of_coprime hcopED.symm hEv_eq
  have hvM : v' = M * (v' / M) := (Nat.mul_div_cancel' hMv).symm
  have hqq : (v' / M) * (v' / M) ≡ w * w [MOD D] := by
    have h1 : (M * M) * ((v' / M) * (v' / M)) ≡ (M * M) * (w * w) [MOD D] := by
      have e1 : (M * M) * ((v' / M) * (v' / M)) = v' * v' := by (conv_rhs => rw [hvM]); ring
      have e2 : (M * M) * (w * w) = (M * w) * (M * w) := by ring
      rw [e1, e2]; exact hvv
    exact Nat.ModEq.cancel_left_of_coprime (hcopMD.symm.mul_right hcopMD.symm) h1
  have h2D : 2 ∣ D := by rw [hDpow]; exact dvd_pow_self 2 (by omega)
  have hwodd : w % 2 = 1 := by
    have ⟨hvodd, _⟩ := even_match_mod4 (by rw [hDpow]; exact Nat.pow_dvd_pow 2 (by omega : 2 ≤ eb + eb)) hEodd hkodd hm
    have hqodd : (v' / M) % 2 = 1 := by
      have := congrArg (· % 2) hvM
      rw [hvodd, Nat.mul_mod] at this
      have hM2 : M % 2 = 1 := by
        have hnd : ¬ 2 ∣ M := fun h => by
          have := Nat.dvd_gcd h (dvd_refl 2); rw [hcopM] at this; omega
        omega
      rw [hM2, one_mul, Nat.mod_mod] at this; exact this.symm
    have hmod2 : ((v' / M) * (v' / M)) % 2 = (w * w) % 2 := hqq.of_dvd h2D
    rw [Nat.mul_mod (v' / M), hqodd, Nat.mul_mod w] at hmod2
    have hlt2 : w % 2 < 2 := Nat.mod_lt w (by decide)
    interval_cases h : (w % 2)
    · simp at hmod2
    · rfl
  exact even_sq_roots (by omega : 4 ≤ eb + eb) hDpow hhalf hwodd hw0 hwh hqq

-- Helper: from v = AM * q and q % S = r0, get ∃ k, v = AM * r0 + (AM * S) * k
theorem prog_of_dvd_mod {v AM S r0 : ℕ} (hdvd : AM ∣ v) (hmod : (v / AM) % S = r0) :
    ∃ k, v = AM * r0 + (AM * S) * k := by
  refine ⟨(v / AM) / S, ?_⟩
  have h1 : v = AM * (v / AM) := (Nat.mul_div_cancel' hdvd).symm
  have h2 : v / AM = r0 + S * ((v / AM) / S) := by
    rw [← hmod]; exact (Nat.mod_add_div (v / AM) S).symm
  calc v = AM * (v / AM) := h1
    _ = AM * (r0 + S * ((v / AM) / S)) := congrArg (AM * ·) h2
    _ = AM * r0 + (AM * S) * ((v / AM) / S) := by ring

theorem land_1 (x : ℕ) : Nat.land x 1 = x % 2 := by
  change x &&& 1 = x % 2; exact Nat.and_one_is_mod x

theorem land_3 (x : ℕ) : Nat.land x 3 = x % 4 := by
  change x &&& (2 ^ 2 - 1) = x % 2 ^ 2; exact Nat.and_two_pow_sub_one_eq_mod x 2

theorem land_7 (x : ℕ) : Nat.land x 7 = x % 8 := by
  change x &&& (2 ^ 3 - 1) = x % 2 ^ 3; exact Nat.and_two_pow_sub_one_eq_mod x 3

theorem natRec_true_of {F : ℕ → Bool → Bool}
    (hfalse : ∀ k, F k false = false) {k n : ℕ} (hk : k < n)
    (h : (Nat.rec true F n : Bool) = true) : F k true = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change F n (Nat.rec true F n) = true at h
    have hr : (Nat.rec true F n : Bool) = true := by
      cases hprev : (Nat.rec true F n : Bool)
      · rw [hprev, hfalse] at h; contradiction
      · rfl
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
    · rwa [hr] at h
    · exact ih hlt hr

theorem dvd_div_of_coprime {A M v : ℕ} (hAv : A ∣ v) (hMv : M ∣ v) (hcop : Nat.Coprime A M) :
    A * M ∣ v ∧ M ∣ v / A ∧ (v / A) / M = v / (A * M) := by
  have hAMv : A * M ∣ v := hcop.mul_dvd_of_dvd_of_dvd hAv hMv
  refine ⟨hAMv, ?_, Nat.div_div_eq_div_mul v A M⟩
  obtain ⟨q, hq⟩ := hAMv
  rcases Nat.eq_zero_or_pos A with rfl | hApos
  · simp at hq; subst hq; simp
  · refine ⟨q, ?_⟩
    rw [hq, mul_assoc, Nat.mul_div_cancel_left _ hApos]

theorem checkQSplit_sound {j : Job} {i u B E v z q a rz : ℕ}
    (hp : j.p.Prime) (hu : 0 < j.m * u)
    (ho : Bounds j i (j.big * u) (B * v))
    (hz : 0 < z) (zt : z < j.t) (hn : ¬ j.p ∣ z)
    (z0 : i = 0 → j.big * u < z) (z1 : i = 1 → z < j.big * u)
    (hB : ∃ eb, B = j.p ^ eb)
    (hbal : Bal i E (B * B * (j.m * u * (j.m * u))) ((B * v) * (B * v)) (z * z))
    (hchk : checkQSplit j i (j.big * u) B (B * B * (j.m * u * (j.m * u))) E (j.m * u) q a rz = true) :
    (q = 0 ∨ (q.Prime ∧ q ∣ v ∧ Nat.Coprime q j.p)) ∨ Report j i (j.big * u) (B * v) z := by
  unfold checkQSplit at hchk
  cases hq0 : Nat.beq q 0 with
  | true => exact Or.inl (Or.inl (Nat.beq_eq.mp hq0))
  | false =>
    simp only [hq0, cond_false, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.beq_eq] at hchk
    obtain ⟨⟨⟨⟨⟨hpt, hq2⟩, hqp⟩, ha⟩, hE1⟩, hdk, hndkq, ⟨hrz1, hrzD⟩, hokRoot, hstripes⟩ := hchk
    have hq : q.Prime := primeTest_sound hpt
    have hq2' : q ≠ 2 := fun e => by rw [Nat.beq_eq.mpr e] at hq2; contradiction
    have hqp' : q ≠ j.p := fun e => by rw [Nat.beq_eq.mpr e] at hqp; contradiction
    by_cases hqv : q ∣ v
    · exact Or.inl (Or.inr ⟨hq, hqv, (Nat.coprime_primes hq hp).mpr hqp'⟩)
    · right
      obtain ⟨eb, hBeb⟩ := hB
      have hBpos : 0 < B := by rw [hBeb]; exact Nat.pow_pos hp.pos
      have hcB2_pos : 0 < B * B * (j.m * u * (j.m * u)) :=
        Nat.mul_pos (Nat.mul_pos hBpos hBpos) (Nat.mul_pos hu hu)
      have hndE : ¬ q ∣ E := fun hd => by
        change 1 ≤ E % q at hE1; rw [Nat.mod_eq_zero_of_dvd hd] at hE1; omega
      have hdk' : q ^ a ∣ j.m * u := Nat.dvd_of_mod_eq_zero hdk
      have hndkq' : ¬ q ∣ (j.m * u) / q ^ a := fun hd => by
        change 1 ≤ ((j.m * u) / q ^ a) % q at hndkq
        rw [Nat.mod_eq_zero_of_dvd hd] at hndkq; omega
      have hndB : ¬ q ∣ B := by
        rw [hBeb]; intro hd
        exact hqp' ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd))
      have hnd_kB : ¬ q ∣ ((j.m * u) / q ^ a) * B := fun hd =>
        (hq.dvd_mul.mp hd).elim hndkq' hndB
      have ⟨hqaz, hmz⟩ := qsplit_z_match ho.kind hp hBeb hq hdk' hndE hqv hbal
      set qa := q ^ a
      set Dq := qa * qa
      have hqa_pos : 0 < qa := Nat.pow_pos hq.pos
      have hDq_pos : 0 < Dq := Nat.mul_pos hqa_pos hqa_pos
      have hst_pos : 0 < qa * Dq := Nat.mul_pos hqa_pos hDq_pos
      have hrzD' : rz < Dq := hrzD
      have hcheck : if (if i = 2 then 1 else 0) = 1 then
          (E * (((1 * rz) % Dq) * ((1 * rz) % Dq)) + (((j.m * u) / qa) * B) * (((j.m * u) / qa) * B)) % Dq = 0
        else
          (E * (((1 * rz) % Dq) * ((1 * rz) % Dq))) % Dq =
            ((((j.m * u) / qa) * B) * (((j.m * u) / qa) * B)) % Dq := by
        rw [one_mul, Nat.mod_eq_of_lt hrzD']
        by_cases hi2 : i = 2
        · subst hi2
          simp only [show Nat.beq 2 2 = true from rfl, cond_true, ↓reduceIte, Nat.beq_eq] at hokRoot ⊢
          exact hokRoot
        · have hbeq : Nat.beq i 2 = false := Bool.eq_false_iff.mpr fun e => hi2 (Nat.beq_eq.mp e)
          simp only [hbeq, cond_false, hi2, ↓reduceIte, show (0 : ℕ) ≠ 1 by decide, Nat.beq_eq] at hokRoot ⊢
          exact hokRoot
      have hroots := odd_match_roots hq hq2' rfl ha hndE hnd_kB
        (one_dvd _) (Nat.coprime_one_left q) (by omega) hrzD' hcheck hmz
      have hbal_s := bal_swap ho.kind hbal
      have hbal1s : Bal (if i = 0 then 0 else 3 - i) E (1 * 1 * (B * B * (j.m * u * (j.m * u))))
          ((1 * z) * (1 * z)) ((B * v) * (B * v)) := by simpa using hbal_s
      have hki := ho.kind
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · simp only [show Nat.beq 0 0 = true from rfl, cond_true, Bool.and_eq_true] at hstripes
        rcases hroots with hr | hr
        · rw [Nat.div_one] at hr
          have htr := stripe0_sound hst_pos (z0 rfl) (Nat.le_sub_one_of_lt zt) (prog_of_dvd_mod hqaz hr) hstripes.1
          have hrep := testR_sound (B := 1) (by decide) hcB2_pos hz ho.yt (fun p => hn (by simpa using p.1)) hbal1s (by simpa using htr)
          exact report_swap (by decide : 0 ≤ 2) (by simpa using hrep)
        · rw [Nat.div_one] at hr
          have htr := stripe0_sound hst_pos (z0 rfl) (Nat.le_sub_one_of_lt zt) (prog_of_dvd_mod hqaz hr) hstripes.2
          have hrep := testR_sound (B := 1) (by decide) hcB2_pos hz ho.yt (fun p => hn (by simpa using p.1)) hbal1s (by simpa using htr)
          exact report_swap (by decide : 0 ≤ 2) (by simpa using hrep)
      · simp only [show Nat.beq 1 0 = false from rfl, show Nat.beq 1 1 = true from rfl,
          cond_false, cond_true, Bool.and_eq_true] at hstripes
        rcases hroots with hr | hr
        · rw [Nat.div_one] at hr
          have htr := stripe2_sound hst_pos hz (Nat.le_sub_one_of_lt (z1 rfl)) (prog_of_dvd_mod hqaz hr) hstripes.1
          have hrep := testR_sound (B := 1) (by decide) hcB2_pos hz ho.yt (fun p => hn (by simpa using p.1)) hbal1s (by simpa using htr)
          exact report_swap (by decide : 1 ≤ 2) (by simpa using hrep)
        · rw [Nat.div_one] at hr
          have htr := stripe2_sound hst_pos hz (Nat.le_sub_one_of_lt (z1 rfl)) (prog_of_dvd_mod hqaz hr) hstripes.2
          have hrep := testR_sound (B := 1) (by decide) hcB2_pos hz ho.yt (fun p => hn (by simpa using p.1)) hbal1s (by simpa using htr)
          exact report_swap (by decide : 1 ≤ 2) (by simpa using hrep)
      · simp only [show Nat.beq 2 0 = false from rfl, show Nat.beq 2 1 = false from rfl,
          cond_false, Bool.and_eq_true] at hstripes
        rcases hroots with hr | hr
        · rw [Nat.div_one] at hr
          have htr := stripe1_sound hst_pos hz (Nat.le_sub_one_of_lt zt) (prog_of_dvd_mod hqaz hr) hstripes.1
          have hrep := testR_sound (B := 1) (by decide) hcB2_pos hz ho.yt (fun p => hn (by simpa using p.1)) hbal1s (by simpa using htr)
          exact report_swap (by decide : 2 ≤ 2) (by simpa using hrep)
        · rw [Nat.div_one] at hr
          have htr := stripe1_sound hst_pos hz (Nat.le_sub_one_of_lt zt) (prog_of_dvd_mod hqaz hr) hstripes.2
          have hrep := testR_sound (B := 1) (by decide) hcB2_pos hz ho.yt (fun p => hn (by simpa using p.1)) hbal1s (by simpa using htr)
          exact report_swap (by decide : 2 ≤ 2) (by simpa using hrep)

theorem strip_split {p k : ℕ} (hp : p.Prime) :
    let t := bif Nat.beq (Nat.mod k p) 0 then stripP p 40 1 k else (1, k)
    k = t.1 * t.2 ∧ (∃ ea, t.1 = p ^ ea) := by
  dsimp only
  cases hk : Nat.beq (Nat.mod k p) 0 with
  | false =>
    simp only [cond_false]
    exact ⟨(one_mul k).symm, ⟨0, rfl⟩⟩
  | true =>
    simp only [cond_true]
    have hst := stripP_sound hp 40 1 k (stripP p 40 1 k).1 (stripP p 40 1 k).2 ⟨0, rfl⟩ rfl
    simp only [one_mul] at hst
    exact hst

theorem strip_split_two {k : ℕ} :
    let t := bif Nat.beq (Nat.land k 1) 0 then stripP 2 40 1 k else (1, k)
    k = t.1 * t.2 ∧ (∃ ea, t.1 = 2 ^ ea) := by
  have heq : Nat.land k 1 = Nat.mod k 2 := land_1 k
  simpa only [heq] using strip_split Nat.prime_two

theorem v_bounds {j : Job} {i u B v : ℕ} (hBpos : 0 < B) (hBbig : B ∣ j.big)
    (hu : 0 < j.m * u) (ho : Bounds j i (j.big * u) (B * v)) :
    v ≤ (bif Nat.beq B j.big then Nat.sub j.m 1 else Nat.div (Nat.sub j.t 1) B) ∧
    (i = 0 → (bif Nat.beq B j.big then u else Nat.div (Nat.mul j.big u) B) < v) ∧
    (i = 1 → (bif Nat.beq B j.big then Nat.sub u 1 else 0) < v) ∧
    (i = 2 → Nat.beq B j.big = false ∧ v ≤ Nat.sub (Nat.div (Nat.mul j.big u) B) 1) := by
  have hvpos : 0 < v := Nat.pos_of_mul_pos_left ho.yp
  have hupos : 0 < u := Nat.pos_of_mul_pos_left hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases hbig : Nat.beq B j.big with
    | true =>
      have hBeq : B = j.big := Nat.beq_eq.mp hbig
      simp only [cond_true]
      have hlt : B * v < B * j.m := by
        have := ho.yt; change B * v < j.m * j.big at this; rw [← hBeq, Nat.mul_comm j.m] at this; exact this
      have := Nat.lt_of_mul_lt_mul_left hlt
      change v ≤ j.m - 1; omega
    | false =>
      simp only [cond_false]
      exact (Nat.le_div_iff_mul_le hBpos).mpr (by rw [mul_comm]; exact Nat.le_sub_one_of_lt ho.yt)
  · intro hi0
    cases hbig : Nat.beq B j.big with
    | true =>
      have hBeq : B = j.big := Nat.beq_eq.mp hbig
      simp only [cond_true]
      have hlt := ho.le0 hi0; rw [← hBeq] at hlt
      exact Nat.lt_of_mul_lt_mul_left hlt
    | false =>
      simp only [cond_false]
      exact (Nat.div_lt_iff_lt_mul hBpos).mpr (by rw [mul_comm]; exact ho.le0 hi0)
  · intro hi1
    cases hbig : Nat.beq B j.big with
    | true =>
      have hBeq : B = j.big := Nat.beq_eq.mp hbig
      simp only [cond_true]
      have hle := ho.le1 hi1 (by rw [← hBeq]; exact dvd_mul_right _ _)
      rw [← hBeq] at hle
      have := Nat.le_of_mul_le_mul_left hle hBpos
      change u - 1 < v; omega
    | false =>
      simp only [cond_false]; exact hvpos
  · intro hi2
    have hbig : Nat.beq B j.big = false :=
      Bool.eq_false_iff.mpr fun e => ho.nd2 hi2 (by rw [← Nat.beq_eq.mp e]; exact dvd_mul_right _ _)
    refine ⟨hbig, ?_⟩
    obtain ⟨R, hR⟩ := hBbig
    have hlt : B * v < B * (R * u) := by
      have := ho.le2 hi2; rw [hR, mul_assoc] at this; exact this
    have hlt' : v < R * u := Nat.lt_of_mul_lt_mul_left hlt
    have hdiv : Nat.div (Nat.mul j.big u) B = R * u := by
      change (j.big * u) / B = R * u
      rw [hR, mul_assoc, Nat.mul_div_cancel_left _ hBpos]
    rw [hdiv]; change v ≤ R * u - 1; omega

theorem checkSlowOdd_sound {j : Job} {g u B E i y z : ℕ} {h : SlowHint}
    (hp : j.p.Prime) (hp2 : j.p ≠ 2)
    (hng : 2 ≤ g ∧ g < j.p ∧ ¬ IsSquare (g : ZMod j.p))
    (hu : 0 < j.m * u) (ho : Bounds j i (j.big * u) y)
    (hz : 0 < z) (zt : z < j.t) (hn : ¬ j.p ∣ z)
    (z0 : i = 0 → j.big * u < z) (z1 : i = 1 → z < j.big * u)
    (hpow : ∃ eb : ℕ, B = j.p ^ eb) (hBbig : B ∣ j.big)
    (hnE2 : 2 ≤ B → ¬ j.p * j.p ∣ E)
    (hbal : Bal i E (B * B * (j.m * u * (j.m * u))) (y * y) (z * z))
    (hchk : checkSlowOdd j g (j.p - g) (Nat.beq i 0) u B E h = true) :
    Report j i (j.big * u) y z := by
  have hBpos : 0 < B := by obtain ⟨eb, rfl⟩ := hpow; exact Nat.pow_pos hp.pos
  have hcpos : 0 < (j.m * u) * (j.m * u) := Nat.mul_pos hu hu
  unfold checkSlowOdd at hchk
  simp only [Bool.and_eq_true, Nat.ble_eq] at hchk
  obtain ⟨⟨hB2, hE1⟩, hk0_1, hbody⟩ := hchk
  obtain ⟨eb, hBeb⟩ := hpow
  have heb : 1 ≤ eb := by rw [hBeb] at hB2; cases eb with | zero => simp at hB2 | succ _ => omega
  have hcop : Nat.Coprime B z := by rw [hBeb]; exact (hp.coprime_iff_not_dvd.mpr hn).pow_left _
  have cp := (hcop.mul_left hcop).mul_right (hcop.mul_left hcop)
  have hBy : B ∣ y := by
    rw [hBeb]
    exact force_block hp (hnE2 hB2) ho.yp
      (by rw [← hBeb]; exact cp.dvd_of_dvd_mul_right ((dvd_mul_right _ _).trans (bal_dvd hbal)))
  obtain ⟨v, rfl⟩ := hBy
  have hv : 0 < v := Nat.pos_of_mul_pos_left ho.yp
  have hbalv : Bal i E (B * B * (j.m * u * (j.m * u))) ((B * v) * (B * v)) (z * z) := hbal
  have hndE : ¬ j.p ∣ E := fun hd => by
    change 1 ≤ E % j.p at hE1; rw [Nat.mod_eq_zero_of_dvd hd] at hE1; omega
  have hst := strip_split (k := Nat.mul j.m u) hp
  set t := (bif Nat.beq (Nat.mod (Nat.mul j.m u) j.p) 0 then stripP j.p 40 1 (Nat.mul j.m u) else (1, Nat.mul j.m u))
  obtain ⟨hkA, ⟨ea, hAea⟩⟩ := hst
  change 1 ≤ t.2 % j.p at hk0_1
  have hndk0 : ¬ j.p ∣ t.2 := fun hd => by rw [Nat.mod_eq_zero_of_dvd hd] at hk0_1; omega
  have hApos : 0 < t.1 := by rw [hAea]; exact Nat.pow_pos hp.pos
  set B0 := Nat.mul B t.1
  have hB0eb : B0 = j.p ^ (eb + ea) := by change B * t.1 = _; rw [hBeb, hAea, pow_add]
  have heb0 : 1 ≤ eb + ea := by omega
  have hB0pos : 0 < B0 := by rw [hB0eb]; exact Nat.pow_pos hp.pos
  have hDpos : 0 < B0 * B0 := Nat.mul_pos hB0pos hB0pos
  have hpD : j.p ∣ B0 * B0 := by
    rw [hB0eb]; exact (dvd_pow_self j.p (by omega)).trans (dvd_mul_right _ _)
  have ⟨hAv, hm0⟩ := bal_match_strong hp hBeb hAea hkA hndE hn hbalv
  have ⟨hv_hiT, hv_lo0, hv_lo1, hv_hi2⟩ := v_bounds hBpos hBbig hu ho
  have hki := ho.kind
  cases h with
  | solo _ => simp at hbody
  | divP => simp at hbody
  | p2 _ _ _ => simp at hbody
  | qsp2 _ _ _ _ _ _ _ _ _ => simp at hbody
  | nr y1 y2 =>
    dsimp only at hbody
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp only [show Nat.beq 0 0 = true from rfl, cond_true, isNRAdd,
        Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hbody
      have hnr := (isNRAdd_pos_sound hp hng.2.2 hng.2.1 hbody.1.1 hbody.1.2 hbody.2).2
      exact (odd_match_contra_nr hp hpD hndk0 hm0 (by simpa using hnr)).elim
    · simp only [show Nat.beq 1 0 = false from rfl, cond_false] at hbody
      have hisnr : isNRAdd j.p g E y1 = true := by
        cases hbig : Nat.beq B j.big <;> simp only [hbig, cond_true, cond_false, Bool.and_eq_true] at hbody
        · exact hbody.1
        · exact hbody
      simp only [isNRAdd, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hisnr
      have hnr := (isNRAdd_neg_sound hp hng.2.2 hisnr.1.1 hisnr.1.2 hisnr.2).2
      exact (odd_match_contra_nr hp hpD hndk0 hm0 (by simpa using hnr)).elim
    · have hbig := (hv_hi2 rfl).1
      simp only [show Nat.beq 2 0 = false from rfl, cond_false, hbig, Bool.and_eq_true,
        isNRAdd, Nat.ble_eq, Nat.beq_eq] at hbody
      have hnr := (isNRAdd_pos_sound hp hng.2.2 hng.2.1 hbody.2.1.1 hbody.2.1.2 hbody.2.2).2
      exact (odd_match_contra_nr hp hpD hndk0 hm0 (by simpa using hnr)).elim
  | r1 w nr1 y2 =>
    dsimp only at hbody
    simp only [Bool.and_eq_true, Nat.ble_eq] at hbody
    obtain ⟨⟨hw1, hwD⟩, hrest⟩ := hbody
    have hwD' : w < B0 * B0 := hwD
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp only [show Nat.beq 0 0 = true from rfl, cond_true, Bool.and_eq_true, Nat.beq_eq] at hrest
      obtain ⟨hcheck, hs1, hs2⟩ := hrest
      have hroots := odd_match_roots hp hp2 (by rw [hB0eb]) heb0 hndE hndk0
        (one_dvd _) (Nat.coprime_one_left j.p) (by omega) hwD'
        (by simp only [show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, one_mul, Nat.mod_eq_of_lt hwD']; exact hcheck) hm0
      have hst_pos : 0 < t.1 * (B0 * B0) := Nat.mul_pos hApos hDpos
      rcases hroots with hr | hr
      · rw [Nat.div_one] at hr
        exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
          (stripe0_sound hst_pos (hv_lo0 rfl) hv_hiT (prog_of_dvd_mod hAv hr) hs1)
      · rw [Nat.div_one] at hr
        exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
          (stripe0_sound hst_pos (hv_lo0 rfl) hv_hiT (prog_of_dvd_mod hAv hr) hs2)
    · simp only [show Nat.beq 1 0 = false from rfl, cond_false, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hrest
      obtain ⟨hM1, hcheck, ⟨hs1, hs2⟩, _⟩ := hrest
      set M1 := checkNRList j.p (Nat.mul j.m u) E false nr1 1
      have ⟨hM1v, hM1cop⟩ := checkNRList_sound (i := 1) (Or.inl rfl) hp hBeb hv hz hbalv nr1
        (one_dvd v) (Nat.coprime_one_left j.p) rfl hM1
      have hcopAM : Nat.Coprime t.1 M1 := by rw [hAea]; exact (hM1cop.symm).pow_left ea
      have ⟨hAMv, hM1v', hdiv_eq⟩ := dvd_div_of_coprime hAv hM1v hcopAM
      have hroots := odd_match_roots hp hp2 (by rw [hB0eb]) heb0 hndE hndk0
        hM1v' hM1cop (by omega) hwD' (by simp only [↓reduceIte]; exact hcheck) hm0
      rw [hdiv_eq] at hroots
      have hst_pos : 0 < (t.1 * M1) * (B0 * B0) :=
        Nat.mul_pos (Nat.mul_pos hApos (by omega)) hDpos
      rcases hroots with hr | hr
      · exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
          (stripe1_sound hst_pos (hv_lo1 rfl) hv_hiT (prog_of_dvd_mod hAMv hr) hs1)
      · exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
          (stripe1_sound hst_pos (hv_lo1 rfl) hv_hiT (prog_of_dvd_mod hAMv hr) hs2)
    · have hbig := (hv_hi2 rfl).1
      simp only [show Nat.beq 2 0 = false from rfl, cond_false, hbig, Bool.and_eq_true,
        isNRAdd, Nat.ble_eq, Nat.beq_eq] at hrest
      obtain ⟨_, _, _, ⟨hy1, hy2⟩, hmod⟩ := hrest
      have hnr := (isNRAdd_pos_sound hp hng.2.2 hng.2.1 hy1 hy2 hmod).2
      exact (odd_match_contra_nr hp hpD hndk0 hm0 (by simpa using hnr)).elim
  | r2 w nr2 y1 =>
    dsimp only at hbody
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.beq_eq] at hbody
    obtain ⟨⟨⟨⟨⟨hnl, hnbig⟩, hisnr⟩, hw1⟩, hwD⟩, hM2, hcheck, hs1, hs2⟩ := hbody
    have hwD' : w < B0 * B0 := hwD
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp at hnl
    · simp only [isNRAdd, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hisnr
      have hnr := (isNRAdd_neg_sound hp hng.2.2 hisnr.1.1 hisnr.1.2 hisnr.2).2
      exact (odd_match_contra_nr hp hpD hndk0 hm0 (by simpa using hnr)).elim
    · set M2 := checkNRList j.p (Nat.mul j.m u) E true nr2 1
      have ⟨hM2v, hM2cop⟩ := checkNRList_sound (i := 2) (Or.inr rfl) hp hBeb hv hz hbalv nr2
        (one_dvd v) (Nat.coprime_one_left j.p) rfl hM2
      have hcopAM : Nat.Coprime t.1 M2 := by rw [hAea]; exact (hM2cop.symm).pow_left ea
      have ⟨hAMv, hM2v', hdiv_eq⟩ := dvd_div_of_coprime hAv hM2v hcopAM
      have hroots := odd_match_roots hp hp2 (by rw [hB0eb]) heb0 hndE hndk0
        hM2v' hM2cop (by omega) hwD' (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact hcheck) hm0
      rw [hdiv_eq] at hroots
      have hst_pos : 0 < (t.1 * M2) * (B0 * B0) :=
        Nat.mul_pos (Nat.mul_pos hApos (by omega)) hDpos
      have ⟨hbig, hvhi⟩ := hv_hi2 rfl
      simp only [hbig, cond_false] at hs1 hs2
      rcases hroots with hr | hr
      · exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
          (stripe2_sound hst_pos hv hvhi (prog_of_dvd_mod hAMv hr) hs1)
      · exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
          (stripe2_sound hst_pos hv hvhi (prog_of_dvd_mod hAMv hr) hs2)
  | r12 w1 w2 nr1 nr2 =>
    dsimp only at hbody
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.beq_eq] at hbody
    obtain ⟨⟨⟨⟨⟨⟨hnl, hnbig⟩, hw1_1⟩, hw1_D⟩, hw2_1⟩, hw2_D⟩, ⟨hM1, hM2⟩, ⟨hck1, hck2⟩, ⟨⟨hs1a, hs1b⟩, hs2a⟩, hs2b⟩ := hbody
    have hw1_D' : w1 < B0 * B0 := hw1_D
    have hw2_D' : w2 < B0 * B0 := hw2_D
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp at hnl
    · set M1 := checkNRList j.p (Nat.mul j.m u) E false nr1 1
      have ⟨hM1v, hM1cop⟩ := checkNRList_sound (i := 1) (Or.inl rfl) hp hBeb hv hz hbalv nr1
        (one_dvd v) (Nat.coprime_one_left j.p) rfl hM1
      have hcopAM : Nat.Coprime t.1 M1 := by rw [hAea]; exact (hM1cop.symm).pow_left ea
      have ⟨hAMv, hM1v', hdiv_eq⟩ := dvd_div_of_coprime hAv hM1v hcopAM
      have hroots := odd_match_roots hp hp2 (by rw [hB0eb]) heb0 hndE hndk0
        hM1v' hM1cop (by omega) hw1_D' (by simp only [↓reduceIte]; exact hck1) hm0
      rw [hdiv_eq] at hroots
      have hst_pos : 0 < (t.1 * M1) * (B0 * B0) :=
        Nat.mul_pos (Nat.mul_pos hApos (by omega)) hDpos
      rcases hroots with hr | hr
      · exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
          (stripe1_sound hst_pos hv hv_hiT (prog_of_dvd_mod hAMv hr) hs1a)
      · exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
          (stripe1_sound hst_pos hv hv_hiT (prog_of_dvd_mod hAMv hr) hs1b)
    · set M2 := checkNRList j.p (Nat.mul j.m u) E true nr2 1
      have ⟨hM2v, hM2cop⟩ := checkNRList_sound (i := 2) (Or.inr rfl) hp hBeb hv hz hbalv nr2
        (one_dvd v) (Nat.coprime_one_left j.p) rfl hM2
      have hcopAM : Nat.Coprime t.1 M2 := by rw [hAea]; exact (hM2cop.symm).pow_left ea
      have ⟨hAMv, hM2v', hdiv_eq⟩ := dvd_div_of_coprime hAv hM2v hcopAM
      have hroots := odd_match_roots hp hp2 (by rw [hB0eb]) heb0 hndE hndk0
        hM2v' hM2cop (by omega) hw2_D' (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact hck2) hm0
      rw [hdiv_eq] at hroots
      have hst_pos : 0 < (t.1 * M2) * (B0 * B0) :=
        Nat.mul_pos (Nat.mul_pos hApos (by omega)) hDpos
      have ⟨hbig, hvhi⟩ := hv_hi2 rfl
      simp only [hbig, cond_false] at hs2a hs2b
      rcases hroots with hr | hr
      · exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
          (stripe2_sound hst_pos hv hvhi (prog_of_dvd_mod hAMv hr) hs2a)
      · exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
          (stripe2_sound hst_pos hv hvhi (prog_of_dvd_mod hAMv hr) hs2b)
  | qs1 q a rz w nr1 y2 =>
    dsimp only at hbody
    simp only [Bool.and_eq_true, Nat.ble_eq] at hbody
    obtain ⟨⟨hw1, hwD⟩, hrest⟩ := hbody
    have hwD' : w < B0 * B0 := hwD
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp only [show Nat.beq 0 0 = true from rfl, cond_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hrest
      obtain ⟨hqs, hM1, hcheck, hs1, hs2⟩ := hrest
      rcases checkQSplit_sound hp hu ho hz zt hn z0 z1 ⟨eb, hBeb⟩ hbalv hqs with hq_info | hrep
      · set M1 := checkQMul 1 q
        have ⟨hM1v, hM1cop⟩ := checkQMul_sound hq_info rfl hM1 (fun _ => ⟨one_dvd v, Nat.coprime_one_left j.p⟩)
        have hcopAM : Nat.Coprime t.1 M1 := by rw [hAea]; exact (hM1cop.symm).pow_left ea
        have ⟨hAMv, hM1v', hdiv_eq⟩ := dvd_div_of_coprime hAv hM1v hcopAM
        have hroots := odd_match_roots hp hp2 (by rw [hB0eb]) heb0 hndE hndk0
          hM1v' hM1cop (by omega) hwD'
          (by simp only [show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact hcheck) hm0
        rw [hdiv_eq] at hroots
        have hst_pos : 0 < (t.1 * M1) * (B0 * B0) :=
          Nat.mul_pos (Nat.mul_pos hApos (by omega)) hDpos
        rcases hroots with hr | hr
        · exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
            (stripe0_sound hst_pos (hv_lo0 rfl) hv_hiT (prog_of_dvd_mod hAMv hr) hs1)
        · exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
            (stripe0_sound hst_pos (hv_lo0 rfl) hv_hiT (prog_of_dvd_mod hAMv hr) hs2)
      · exact hrep
    · simp only [show Nat.beq 1 0 = false from rfl, cond_false, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hrest
      obtain ⟨hqs, hM1, hcheck, ⟨hs1, hs2⟩, _⟩ := hrest
      rcases checkQSplit_sound hp hu ho hz zt hn z0 z1 ⟨eb, hBeb⟩ hbalv hqs with hq_info | hrep
      · set M1 := checkQMul (checkNRList j.p (Nat.mul j.m u) E false nr1 1) q
        have ⟨hM1v, hM1cop⟩ := checkQMul_sound hq_info rfl hM1 (fun hM0 =>
          checkNRList_sound (i := 1) (Or.inl rfl) hp hBeb hv hz hbalv nr1
            (one_dvd v) (Nat.coprime_one_left j.p) rfl hM0)
        have hcopAM : Nat.Coprime t.1 M1 := by rw [hAea]; exact (hM1cop.symm).pow_left ea
        have ⟨hAMv, hM1v', hdiv_eq⟩ := dvd_div_of_coprime hAv hM1v hcopAM
        have hroots := odd_match_roots hp hp2 (by rw [hB0eb]) heb0 hndE hndk0
          hM1v' hM1cop (by omega) hwD' (by simp only [↓reduceIte]; exact hcheck) hm0
        rw [hdiv_eq] at hroots
        have hst_pos : 0 < (t.1 * M1) * (B0 * B0) :=
          Nat.mul_pos (Nat.mul_pos hApos (by omega)) hDpos
        rcases hroots with hr | hr
        · exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
            (stripe1_sound hst_pos (hv_lo1 rfl) hv_hiT (prog_of_dvd_mod hAMv hr) hs1)
        · exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
            (stripe1_sound hst_pos (hv_lo1 rfl) hv_hiT (prog_of_dvd_mod hAMv hr) hs2)
      · exact hrep
    · have hbig := (hv_hi2 rfl).1
      simp only [show Nat.beq 2 0 = false from rfl, cond_false, hbig, Bool.and_eq_true,
        isNRAdd, Nat.ble_eq, Nat.beq_eq] at hrest
      obtain ⟨_, _, _, _, ⟨hy1, hy2⟩, hmod⟩ := hrest
      have hnr := (isNRAdd_pos_sound hp hng.2.2 hng.2.1 hy1 hy2 hmod).2
      exact (odd_match_contra_nr hp hpD hndk0 hm0 (by simpa using hnr)).elim
  | qs2 q a rz w nr2 y1 =>
    dsimp only at hbody
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.beq_eq] at hbody
    obtain ⟨⟨⟨⟨⟨⟨hnl, hnbig⟩, hisnr⟩, hw1⟩, hwD⟩, hqs⟩, hM2, hcheck, hs1, hs2⟩ := hbody
    have hwD' : w < B0 * B0 := hwD
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp at hnl
    · simp only [isNRAdd, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hisnr
      have hnr := (isNRAdd_neg_sound hp hng.2.2 hisnr.1.1 hisnr.1.2 hisnr.2).2
      exact (odd_match_contra_nr hp hpD hndk0 hm0 (by simpa using hnr)).elim
    · rcases checkQSplit_sound hp hu ho hz zt hn z0 z1 ⟨eb, hBeb⟩ hbalv hqs with hq_info | hrep
      · set M2 := checkQMul (checkNRList j.p (Nat.mul j.m u) E true nr2 1) q
        have ⟨hM2v, hM2cop⟩ := checkQMul_sound hq_info rfl hM2 (fun hM0 =>
          checkNRList_sound (i := 2) (Or.inr rfl) hp hBeb hv hz hbalv nr2
            (one_dvd v) (Nat.coprime_one_left j.p) rfl hM0)
        have hcopAM : Nat.Coprime t.1 M2 := by rw [hAea]; exact (hM2cop.symm).pow_left ea
        have ⟨hAMv, hM2v', hdiv_eq⟩ := dvd_div_of_coprime hAv hM2v hcopAM
        have hroots := odd_match_roots hp hp2 (by rw [hB0eb]) heb0 hndE hndk0
          hM2v' hM2cop (by omega) hwD' (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact hcheck) hm0
        rw [hdiv_eq] at hroots
        have hst_pos : 0 < (t.1 * M2) * (B0 * B0) :=
          Nat.mul_pos (Nat.mul_pos hApos (by omega)) hDpos
        have ⟨hbig, hvhi⟩ := hv_hi2 rfl
        simp only [hbig, cond_false] at hs1 hs2
        rcases hroots with hr | hr
        · exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
            (stripe2_sound hst_pos hv hvhi (prog_of_dvd_mod hAMv hr) hs1)
        · exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
            (stripe2_sound hst_pos hv hvhi (prog_of_dvd_mod hAMv hr) hs2)
      · exact hrep
  | qs12 q1 a1 rz1 w1 nr1 q2 a2 rz2 w2 nr2 =>
    dsimp only at hbody
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.beq_eq] at hbody
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hnl, hnbig⟩, hw1_1⟩, hw1_D⟩, hw2_1⟩, hw2_D⟩, hqs1⟩, hqs2⟩, ⟨hM1, hM2⟩, ⟨hck1, hck2⟩, ⟨⟨hs1a, hs1b⟩, hs2a⟩, hs2b⟩ := hbody
    have hw1_D' : w1 < B0 * B0 := hw1_D
    have hw2_D' : w2 < B0 * B0 := hw2_D
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp at hnl
    · rcases checkQSplit_sound hp hu ho hz zt hn z0 z1 ⟨eb, hBeb⟩ hbalv hqs1 with hq_info | hrep
      · set M1 := checkQMul (checkNRList j.p (Nat.mul j.m u) E false nr1 1) q1
        have ⟨hM1v, hM1cop⟩ := checkQMul_sound hq_info rfl hM1 (fun hM0 =>
          checkNRList_sound (i := 1) (Or.inl rfl) hp hBeb hv hz hbalv nr1
            (one_dvd v) (Nat.coprime_one_left j.p) rfl hM0)
        have hcopAM : Nat.Coprime t.1 M1 := by rw [hAea]; exact (hM1cop.symm).pow_left ea
        have ⟨hAMv, hM1v', hdiv_eq⟩ := dvd_div_of_coprime hAv hM1v hcopAM
        have hroots := odd_match_roots hp hp2 (by rw [hB0eb]) heb0 hndE hndk0
          hM1v' hM1cop (by omega) hw1_D' (by simp only [↓reduceIte]; exact hck1) hm0
        rw [hdiv_eq] at hroots
        have hst_pos : 0 < (t.1 * M1) * (B0 * B0) :=
          Nat.mul_pos (Nat.mul_pos hApos (by omega)) hDpos
        rcases hroots with hr | hr
        · exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
            (stripe1_sound hst_pos hv hv_hiT (prog_of_dvd_mod hAMv hr) hs1a)
        · exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
            (stripe1_sound hst_pos hv hv_hiT (prog_of_dvd_mod hAMv hr) hs1b)
      · exact hrep
    · rcases checkQSplit_sound hp hu ho hz zt hn z0 z1 ⟨eb, hBeb⟩ hbalv hqs2 with hq_info | hrep
      · set M2 := checkQMul (checkNRList j.p (Nat.mul j.m u) E true nr2 1) q2
        have ⟨hM2v, hM2cop⟩ := checkQMul_sound hq_info rfl hM2 (fun hM0 =>
          checkNRList_sound (i := 2) (Or.inr rfl) hp hBeb hv hz hbalv nr2
            (one_dvd v) (Nat.coprime_one_left j.p) rfl hM0)
        have hcopAM : Nat.Coprime t.1 M2 := by rw [hAea]; exact (hM2cop.symm).pow_left ea
        have ⟨hAMv, hM2v', hdiv_eq⟩ := dvd_div_of_coprime hAv hM2v hcopAM
        have hroots := odd_match_roots hp hp2 (by rw [hB0eb]) heb0 hndE hndk0
          hM2v' hM2cop (by omega) hw2_D' (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact hck2) hm0
        rw [hdiv_eq] at hroots
        have hst_pos : 0 < (t.1 * M2) * (B0 * B0) :=
          Nat.mul_pos (Nat.mul_pos hApos (by omega)) hDpos
        have ⟨hbig, hvhi⟩ := hv_hi2 rfl
        simp only [hbig, cond_false] at hs2a hs2b
        rcases hroots with hr | hr
        · exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
            (stripe2_sound hst_pos hv hvhi (prog_of_dvd_mod hAMv hr) hs2a)
        · exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
            (stripe2_sound hst_pos hv hvhi (prog_of_dvd_mod hAMv hr) hs2b)
      · exact hrep

theorem checkSlowEven_sound {j : Job} {u B E i y z : ℕ} {h : SlowHint}
    (hp2 : j.p = 2)
    (hu : 0 < j.m * u) (ho : Bounds j i (j.big * u) y)
    (hz : 0 < z) (zt : z < j.t) (hn : ¬ j.p ∣ z)
    (z0 : i = 0 → j.big * u < z) (z1 : i = 1 → z < j.big * u)
    (hpow : ∃ eb : ℕ, B = j.p ^ eb) (hBbig : B ∣ j.big)
    (hnE2 : 2 ≤ B → ¬ j.p * j.p ∣ E)
    (hbal : Bal i E (B * B * (j.m * u * (j.m * u))) (y * y) (z * z))
    (hchk : checkSlowEven j (Nat.beq i 0) u B E h = true) :
    Report j i (j.big * u) y z := by
  have hp : j.p.Prime := by rw [hp2]; exact Nat.prime_two
  have hBpos : 0 < B := by obtain ⟨eb, rfl⟩ := hpow; exact Nat.pow_pos hp.pos
  have hcpos : 0 < (j.m * u) * (j.m * u) := Nat.mul_pos hu hu
  unfold checkSlowEven at hchk
  simp only [Bool.and_eq_true, Nat.ble_eq] at hchk
  obtain ⟨⟨hB2, hE1⟩, hk0_1, hbody⟩ := hchk
  rw [land_1] at hE1 hk0_1
  obtain ⟨eb, hBeb⟩ := hpow
  have hBeb2 : B = 2 ^ eb := by rwa [hp2] at hBeb
  have heb : 1 ≤ eb := by rw [hBeb2] at hB2; cases eb with | zero => simp at hB2 | succ _ => omega
  have hcop : Nat.Coprime B z := by rw [hBeb]; exact (hp.coprime_iff_not_dvd.mpr hn).pow_left _
  have cp := (hcop.mul_left hcop).mul_right (hcop.mul_left hcop)
  have hBy : B ∣ y := by
    rw [hBeb]
    exact force_block hp (hnE2 hB2) ho.yp
      (by rw [← hBeb]; exact cp.dvd_of_dvd_mul_right ((dvd_mul_right _ _).trans (bal_dvd hbal)))
  obtain ⟨v, rfl⟩ := hBy
  have hv : 0 < v := Nat.pos_of_mul_pos_left ho.yp
  have hbalv : Bal i E (B * B * (j.m * u * (j.m * u))) ((B * v) * (B * v)) (z * z) := hbal
  have hEodd : E % 2 = 1 := by omega
  have hndE : ¬ 2 ∣ E := by omega
  have hndz2 : ¬ 2 ∣ z := by rwa [hp2] at hn
  have hst := strip_split_two (k := Nat.mul j.m u)
  set t := (bif Nat.beq (Nat.land (Nat.mul j.m u) 1) 0 then stripP 2 40 1 (Nat.mul j.m u) else (1, Nat.mul j.m u))
  obtain ⟨hkA, ⟨ea, hAea⟩⟩ := hst
  change 1 ≤ t.2 % 2 at hk0_1
  have hk0odd : t.2 % 2 = 1 := by omega
  have hApos : 0 < t.1 := by rw [hAea]; exact Nat.pow_pos (by decide : 0 < 2)
  set B0 := Nat.mul B t.1
  have hB0eb : B0 = 2 ^ (eb + ea) := by change B * t.1 = _; rw [hBeb2, hAea, pow_add]
  have heb0 : 1 ≤ eb + ea := by omega
  have hB0pos : 0 < B0 := by rw [hB0eb]; exact Nat.pow_pos (by decide : 0 < 2)
  have hDpos : 0 < B0 * B0 := Nat.mul_pos hB0pos hB0pos
  have h4D : 4 ∣ B0 * B0 := by
    rw [hB0eb, ← pow_add]
    exact Nat.pow_dvd_pow 2 (by omega : 2 ≤ (eb + ea) + (eb + ea))
  have ⟨hAv, hm0⟩ := bal_match_strong Nat.prime_two hBeb2 hAea hkA hndE hndz2 hbalv
  have ⟨hv_hiT, hv_lo0, hv_lo1, hv_hi2⟩ := v_bounds hBpos hBbig hu ho
  have hki := ho.kind
  have hDpow_ge : B0 * B0 ≠ 4 → 2 ≤ eb + ea := by
    intro hne
    by_contra! hlt
    have heb1 : eb + ea = 1 := by omega
    rw [hB0eb, heb1] at hne; exact hne rfl
  cases h with
  | solo _ => simp at hbody
  | divP => simp at hbody
  | r12 _ _ _ _ => simp at hbody
  | qs12 _ _ _ _ _ _ _ _ _ _ => simp at hbody
  | nr _ _ =>
    dsimp only at hbody
    cases hD4 : Nat.beq (B0 * B0) 4 with
    | true =>
      have hmod4 := (even_match_mod4 h4D hEodd hk0odd hm0).2
      simp only [show Nat.beq (Nat.mul B0 B0) 4 = true from hD4, cond_true, land_3] at hbody
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · simp only [show Nat.beq 0 0 = true from rfl, cond_true, Nat.ble_eq] at hbody
        simp only [show (0 : ℕ) ≠ 1 by decide, ↓reduceIte] at hmod4; omega
      · simp only [show Nat.beq 1 0 = false from rfl, cond_false] at hbody
        simp only [↓reduceIte] at hmod4
        cases hbig : Nat.beq B j.big <;> simp only [hbig, cond_true, cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hbody
        · rw [hmod4] at hbody; simp at hbody
        · rw [hmod4] at hbody; simp at hbody
      · have hbig := (hv_hi2 rfl).1
        simp only [show Nat.beq 2 0 = false from rfl, cond_false, hbig, Bool.and_eq_true, Nat.ble_eq] at hbody
        simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hmod4; omega
    | false =>
      have hDne : B0 * B0 ≠ 4 := fun e => Bool.false_ne_true (hD4.symm.trans (Nat.beq_eq.mpr e))
      have heb2 : 2 ≤ eb + ea := hDpow_ge hDne
      have h8D : 8 ∣ B0 * B0 := by
        rw [hB0eb, ← pow_add]; exact Nat.pow_dvd_pow 2 (by omega : 3 ≤ (eb + ea) + (eb + ea))
      have hmod8 := even_match_mod8 h8D hEodd hk0odd hm0
      simp only [show Nat.beq (Nat.mul B0 B0) 4 = false from hD4, cond_false, land_7] at hbody
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · simp only [show Nat.beq 0 0 = true from rfl, cond_true, Nat.ble_eq] at hbody
        simp only [show (0 : ℕ) ≠ 1 by decide, ↓reduceIte] at hmod8; omega
      · simp only [show Nat.beq 1 0 = false from rfl, cond_false] at hbody
        simp only [↓reduceIte] at hmod8
        cases hbig : Nat.beq B j.big <;> simp only [hbig, cond_true, cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hbody
        · rw [hmod8] at hbody; simp at hbody
        · rw [hmod8] at hbody; simp at hbody
      · have hbig := (hv_hi2 rfl).1
        simp only [show Nat.beq 2 0 = false from rfl, cond_false, hbig, Bool.and_eq_true, Nat.ble_eq] at hbody
        simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hmod8; omega
  | p2 mode nr1 nr2 =>
    dsimp only at hbody
    simp only [Bool.and_eq_true, Nat.beq_eq, land_3] at hbody
    obtain ⟨hD4, hrest⟩ := hbody
    have ⟨hv'odd, hmod4⟩ := even_match_mod4 h4D hEodd hk0odd hm0
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp only [show Nat.beq 0 0 = true from rfl, cond_true, Bool.and_eq_true, Nat.beq_eq] at hrest
      have hprog := prog_of_dvd_mod hAv hv'odd
      have hprog' : ∃ q, v = t.1 + (t.1 * 2) * q := by simpa only [mul_one] using hprog
      exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
        (stripe0_sound (Nat.mul_pos hApos (by decide)) (hv_lo0 rfl) hv_hiT hprog' hrest.2)
    · simp only [show Nat.beq 1 0 = false from rfl, cond_false, Bool.and_eq_true] at hrest
      have hok1 := hrest.1
      simp only [↓reduceIte] at hmod4
      cases hm1 : Nat.beq (Nat.land mode 1) 1 with
      | false =>
        simp only [hm1, cond_false, Bool.not_eq_true'] at hok1
        rw [hmod4] at hok1; simp at hok1
      | true =>
        simp only [hm1, cond_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hok1
        set M1 := checkNRList 2 (Nat.mul j.m u) E false nr1 1
        have ⟨hM1v, hM1cop⟩ := checkNRList_sound (i := 1) (M := M1) (Or.inl rfl) Nat.prime_two hBeb2 hv hz hbalv nr1
          (one_dvd v) (Nat.coprime_one_left 2) rfl hok1.1.1
        have hcopAM : Nat.Coprime t.1 M1 := by rw [hAea]; exact (hM1cop.symm).pow_left ea
        have ⟨hAMv, hM1v', hdiv_eq⟩ := dvd_div_of_coprime hAv hM1v hcopAM
        have hqodd : (v / (t.1 * M1)) % 2 = 1 := by
          rw [← hdiv_eq]
          have h1 := congrArg (· % 2) (Nat.mul_div_cancel' hM1v').symm
          rw [hv'odd, Nat.mul_mod] at h1
          have hM2 : M1 % 2 = 1 := by
            have hnd : ¬ 2 ∣ M1 := fun h => by
              have := Nat.dvd_gcd h (dvd_refl 2); rw [hM1cop] at this; omega
            omega
          rw [hM2, one_mul, Nat.mod_mod] at h1; exact h1.symm
        have hprog' : ∃ q, v = t.1 * M1 + (t.1 * M1 * 2) * q := by
          simpa only [mul_one] using prog_of_dvd_mod hAMv hqodd
        exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
          (stripe1_sound (Nat.mul_pos (Nat.mul_pos hApos (by omega)) (by decide))
            (hv_lo1 rfl) hv_hiT hprog' hok1.2)
    · have ⟨hbig, hvhi⟩ := hv_hi2 rfl
      simp only [show Nat.beq 2 0 = false from rfl, cond_false, hbig, Bool.and_eq_true] at hrest
      have hok2 := hrest.2
      simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hmod4
      cases hm2 : Nat.beq (Nat.land mode 2) 2 with
      | false =>
        simp only [hm2, cond_false, Nat.ble_eq] at hok2; omega
      | true =>
        simp only [hm2, cond_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hok2
        set M2 := checkNRList 2 (Nat.mul j.m u) E true nr2 1
        have ⟨hM2v, hM2cop⟩ := checkNRList_sound (i := 2) (M := M2) (Or.inr rfl) Nat.prime_two hBeb2 hv hz hbalv nr2
          (one_dvd v) (Nat.coprime_one_left 2) rfl hok2.1.1
        have hcopAM : Nat.Coprime t.1 M2 := by rw [hAea]; exact (hM2cop.symm).pow_left ea
        have ⟨hAMv, hM2v', hdiv_eq⟩ := dvd_div_of_coprime hAv hM2v hcopAM
        have hqodd : (v / (t.1 * M2)) % 2 = 1 := by
          rw [← hdiv_eq]
          have h1 := congrArg (· % 2) (Nat.mul_div_cancel' hM2v').symm
          rw [hv'odd, Nat.mul_mod] at h1
          have hM2 : M2 % 2 = 1 := by
            have hnd : ¬ 2 ∣ M2 := fun h => by
              have := Nat.dvd_gcd h (dvd_refl 2); rw [hM2cop] at this; omega
            omega
          rw [hM2, one_mul, Nat.mod_mod] at h1; exact h1.symm
        have hprog' : ∃ q, v = t.1 * M2 + (t.1 * M2 * 2) * q := by
          simpa only [mul_one] using prog_of_dvd_mod hAMv hqodd
        exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
          (stripe2_sound (Nat.mul_pos (Nat.mul_pos hApos (by omega)) (by decide))
            hv hvhi hprog' hok2.2)
  | qsp2 mode q1 a1 rz1 nr1 q2 a2 rz2 nr2 =>
    dsimp only at hbody
    simp only [Bool.and_eq_true, Nat.beq_eq, land_3] at hbody
    obtain ⟨hD4, hrest⟩ := hbody
    have ⟨hv'odd, hmod4⟩ := even_match_mod4 h4D hEodd hk0odd hm0
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp only [show Nat.beq 0 0 = true from rfl, cond_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hrest
      obtain ⟨⟨⟨_, _⟩, hqs⟩, hM1, hs0⟩ := hrest
      rcases checkQSplit_sound hp hu ho hz zt hn z0 z1 ⟨eb, hBeb⟩ hbalv hqs with hq_info | hrep
      · rw [hp2] at hq_info
        set M1 := checkQMul 1 q1
        have ⟨hM1v, hM1cop⟩ := checkQMul_sound hq_info rfl hM1 (fun _ => ⟨one_dvd v, Nat.coprime_one_left 2⟩)
        have hcopAM : Nat.Coprime t.1 M1 := by rw [hAea]; exact (hM1cop.symm).pow_left ea
        have ⟨hAMv, hM1v', hdiv_eq⟩ := dvd_div_of_coprime hAv hM1v hcopAM
        have hqodd : (v / (t.1 * M1)) % 2 = 1 := by
          rw [← hdiv_eq]
          have h1 := congrArg (· % 2) (Nat.mul_div_cancel' hM1v').symm
          rw [hv'odd, Nat.mul_mod] at h1
          have hM2 : M1 % 2 = 1 := by
            have hnd : ¬ 2 ∣ M1 := fun h => by
              have := Nat.dvd_gcd h (dvd_refl 2); rw [hM1cop] at this; omega
            omega
          rw [hM2, one_mul, Nat.mod_mod] at h1; exact h1.symm
        have hprog' : ∃ q, v = t.1 * M1 + (t.1 * M1 * 2) * q := by
          simpa only [mul_one] using prog_of_dvd_mod hAMv hqodd
        exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
          (stripe0_sound (Nat.mul_pos (Nat.mul_pos hApos (by omega)) (by decide))
            (hv_lo0 rfl) hv_hiT hprog' hs0)
      · exact hrep
    · simp only [show Nat.beq 1 0 = false from rfl, cond_false, Bool.and_eq_true] at hrest
      have hok1 := hrest.1
      simp only [↓reduceIte] at hmod4
      cases hm1 : Nat.beq (Nat.land mode 1) 1 with
      | false =>
        simp only [hm1, cond_false, Bool.not_eq_true'] at hok1
        rw [hmod4] at hok1; simp at hok1
      | true =>
        simp only [hm1, cond_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hok1
        obtain ⟨hqs, ⟨hM1, _⟩, hs1⟩ := hok1
        rcases checkQSplit_sound hp hu ho hz zt hn z0 z1 ⟨eb, hBeb⟩ hbalv hqs with hq_info | hrep
        · rw [hp2] at hq_info
          set M1 := checkQMul (checkNRList 2 (Nat.mul j.m u) E false nr1 1) q1
          have ⟨hM1v, hM1cop⟩ := checkQMul_sound hq_info rfl hM1 (fun hM0 =>
            checkNRList_sound (i := 1) (Or.inl rfl) Nat.prime_two hBeb2 hv hz hbalv nr1
              (one_dvd v) (Nat.coprime_one_left 2) rfl hM0)
          have hcopAM : Nat.Coprime t.1 M1 := by rw [hAea]; exact (hM1cop.symm).pow_left ea
          have ⟨hAMv, hM1v', hdiv_eq⟩ := dvd_div_of_coprime hAv hM1v hcopAM
          have hqodd : (v / (t.1 * M1)) % 2 = 1 := by
            rw [← hdiv_eq]
            have h1 := congrArg (· % 2) (Nat.mul_div_cancel' hM1v').symm
            rw [hv'odd, Nat.mul_mod] at h1
            have hM2 : M1 % 2 = 1 := by
              have hnd : ¬ 2 ∣ M1 := fun h => by
                have := Nat.dvd_gcd h (dvd_refl 2); rw [hM1cop] at this; omega
              omega
            rw [hM2, one_mul, Nat.mod_mod] at h1; exact h1.symm
          have hprog' : ∃ q, v = t.1 * M1 + (t.1 * M1 * 2) * q := by
            simpa only [mul_one] using prog_of_dvd_mod hAMv hqodd
          exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
            (stripe1_sound (Nat.mul_pos (Nat.mul_pos hApos (by omega)) (by decide))
              (hv_lo1 rfl) hv_hiT hprog' hs1)
        · exact hrep
    · have ⟨hbig, hvhi⟩ := hv_hi2 rfl
      simp only [show Nat.beq 2 0 = false from rfl, cond_false, hbig, Bool.and_eq_true] at hrest
      have hok2 := hrest.2
      simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hmod4
      cases hm2 : Nat.beq (Nat.land mode 2) 2 with
      | false =>
        simp only [hm2, cond_false, Nat.ble_eq] at hok2; omega
      | true =>
        simp only [hm2, cond_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hok2
        obtain ⟨hqs, ⟨hM2, _⟩, hs2⟩ := hok2
        rcases checkQSplit_sound hp hu ho hz zt hn z0 z1 ⟨eb, hBeb⟩ hbalv hqs with hq_info | hrep
        · rw [hp2] at hq_info
          set M2 := checkQMul (checkNRList 2 (Nat.mul j.m u) E true nr2 1) q2
          have ⟨hM2v, hM2cop⟩ := checkQMul_sound hq_info rfl hM2 (fun hM0 =>
            checkNRList_sound (i := 2) (Or.inr rfl) Nat.prime_two hBeb2 hv hz hbalv nr2
              (one_dvd v) (Nat.coprime_one_left 2) rfl hM0)
          have hcopAM : Nat.Coprime t.1 M2 := by rw [hAea]; exact (hM2cop.symm).pow_left ea
          have ⟨hAMv, hM2v', hdiv_eq⟩ := dvd_div_of_coprime hAv hM2v hcopAM
          have hqodd : (v / (t.1 * M2)) % 2 = 1 := by
            rw [← hdiv_eq]
            have h1 := congrArg (· % 2) (Nat.mul_div_cancel' hM2v').symm
            rw [hv'odd, Nat.mul_mod] at h1
            have hM2 : M2 % 2 = 1 := by
              have hnd : ¬ 2 ∣ M2 := fun h => by
                have := Nat.dvd_gcd h (dvd_refl 2); rw [hM2cop] at this; omega
              omega
            rw [hM2, one_mul, Nat.mod_mod] at h1; exact h1.symm
          have hprog' : ∃ q, v = t.1 * M2 + (t.1 * M2 * 2) * q := by
            simpa only [mul_one] using prog_of_dvd_mod hAMv hqodd
          exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
            (stripe2_sound (Nat.mul_pos (Nat.mul_pos hApos (by omega)) (by decide))
              hv hvhi hprog' hs2)
        · exact hrep
  | r1 w nr1 _ =>
    dsimp only at hbody
    simp only [Bool.and_eq_true, Nat.ble_eq] at hbody
    obtain ⟨hD16, ⟨hw1, hwhalf⟩, hrest⟩ := hbody
    have hD16' : 16 ≤ B0 * B0 := hD16
    have hhalf_eq : Nat.shiftRight (B0 * B0) 1 = (B0 * B0) / 2 :=
      Nat.shiftRight_eq_div_pow _ 1
    have hwhalf' : w < Nat.shiftRight (B0 * B0) 1 := hwhalf
    have heb2 : 2 ≤ eb + ea := hDpow_ge (by omega)
    have hhalf_pos : 0 < Nat.shiftRight (B0 * B0) 1 := by rw [hhalf_eq]; omega
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp only [show Nat.beq 0 0 = true from rfl, cond_true, Bool.and_eq_true, Nat.beq_eq] at hrest
      obtain ⟨⟨hcheck, hs1⟩, hs2⟩ := hrest
      have hroots := even_match_roots (by rw [hB0eb]) heb2 hhalf_eq hEodd hk0odd
        (one_dvd _) (Nat.coprime_one_left 2) (by omega) hwhalf'
        (by simp only [show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, one_mul, Nat.mod_eq_of_lt hwhalf']; exact hcheck) hm0
      have hst_pos : 0 < t.1 * Nat.shiftRight (B0 * B0) 1 := Nat.mul_pos hApos hhalf_pos
      rcases hroots with hr | hr
      · rw [Nat.div_one] at hr
        exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
          (stripe0_sound hst_pos (hv_lo0 rfl) hv_hiT (prog_of_dvd_mod hAv hr) hs1)
      · rw [Nat.div_one] at hr
        exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
          (stripe0_sound hst_pos (hv_lo0 rfl) hv_hiT (prog_of_dvd_mod hAv hr) hs2)
    · simp only [show Nat.beq 1 0 = false from rfl, cond_false, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hrest
      obtain ⟨hM1, hcheck, ⟨hs1, hs2⟩, _⟩ := hrest
      set M1 := checkNRList 2 (Nat.mul j.m u) E false nr1 1
      have ⟨hM1v, hM1cop⟩ := checkNRList_sound (i := 1) (Or.inl rfl) Nat.prime_two hBeb2 hv hz hbalv nr1
        (one_dvd v) (Nat.coprime_one_left 2) rfl hM1
      have hcopAM : Nat.Coprime t.1 M1 := by rw [hAea]; exact (hM1cop.symm).pow_left ea
      have ⟨hAMv, hM1v', hdiv_eq⟩ := dvd_div_of_coprime hAv hM1v hcopAM
      have hroots := even_match_roots (by rw [hB0eb]) heb2 hhalf_eq hEodd hk0odd
        hM1v' hM1cop (by omega) hwhalf' (by simp only [↓reduceIte]; exact hcheck) hm0
      rw [hdiv_eq] at hroots
      have hst_pos : 0 < (t.1 * M1) * Nat.shiftRight (B0 * B0) 1 :=
        Nat.mul_pos (Nat.mul_pos hApos (by omega)) hhalf_pos
      rcases hroots with hr | hr
      · exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
          (stripe1_sound hst_pos (hv_lo1 rfl) hv_hiT (prog_of_dvd_mod hAMv hr) hs1)
      · exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
          (stripe1_sound hst_pos (hv_lo1 rfl) hv_hiT (prog_of_dvd_mod hAMv hr) hs2)
    · have hbig := (hv_hi2 rfl).1
      simp only [show Nat.beq 2 0 = false from rfl, cond_false, hbig, Bool.and_eq_true,
        Nat.ble_eq, land_7] at hrest
      have h8D : 8 ∣ B0 * B0 := by
        rw [hB0eb, ← pow_add]; exact Nat.pow_dvd_pow 2 (by omega : 3 ≤ (eb + ea) + (eb + ea))
      have hmod8 := even_match_mod8 h8D hEodd hk0odd hm0
      simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hmod8
      omega
  | r2 w nr2 _ =>
    dsimp only at hbody
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.beq_eq, land_7] at hbody
    obtain ⟨⟨⟨⟨hnl, hD16⟩, hnbig⟩, hE8⟩, ⟨hw1, hwhalf⟩, hM2, hcheck, hs1, hs2⟩ := hbody
    have hD16' : 16 ≤ B0 * B0 := hD16
    have hhalf_eq : Nat.shiftRight (B0 * B0) 1 = (B0 * B0) / 2 :=
      Nat.shiftRight_eq_div_pow _ 1
    have hwhalf' : w < Nat.shiftRight (B0 * B0) 1 := hwhalf
    have heb2 : 2 ≤ eb + ea := hDpow_ge (by omega)
    have hhalf_pos : 0 < Nat.shiftRight (B0 * B0) 1 := by rw [hhalf_eq]; omega
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp at hnl
    · have h8D : 8 ∣ B0 * B0 := by
        rw [hB0eb, ← pow_add]; exact Nat.pow_dvd_pow 2 (by omega : 3 ≤ (eb + ea) + (eb + ea))
      have hmod8 := even_match_mod8 h8D hEodd hk0odd hm0
      simp only [↓reduceIte] at hmod8
      rw [hmod8] at hE8; simp at hE8
    · set M2 := checkNRList 2 (Nat.mul j.m u) E true nr2 1
      have ⟨hM2v, hM2cop⟩ := checkNRList_sound (i := 2) (Or.inr rfl) Nat.prime_two hBeb2 hv hz hbalv nr2
        (one_dvd v) (Nat.coprime_one_left 2) rfl hM2
      have hcopAM : Nat.Coprime t.1 M2 := by rw [hAea]; exact (hM2cop.symm).pow_left ea
      have ⟨hAMv, hM2v', hdiv_eq⟩ := dvd_div_of_coprime hAv hM2v hcopAM
      have hroots := even_match_roots (by rw [hB0eb]) heb2 hhalf_eq hEodd hk0odd
        hM2v' hM2cop (by omega) hwhalf' (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact hcheck) hm0
      rw [hdiv_eq] at hroots
      have hst_pos : 0 < (t.1 * M2) * Nat.shiftRight (B0 * B0) 1 :=
        Nat.mul_pos (Nat.mul_pos hApos (by omega)) hhalf_pos
      have ⟨hbig, hvhi⟩ := hv_hi2 rfl
      simp only [hbig, cond_false] at hs1 hs2
      rcases hroots with hr | hr
      · exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
          (stripe2_sound hst_pos hv hvhi (prog_of_dvd_mod hAMv hr) hs1)
      · exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
          (stripe2_sound hst_pos hv hvhi (prog_of_dvd_mod hAMv hr) hs2)
  | qs1 q a rz w nr1 _ =>
    dsimp only at hbody
    simp only [Bool.and_eq_true, Nat.ble_eq] at hbody
    obtain ⟨hD16, ⟨hw1, hwhalf⟩, hrest⟩ := hbody
    have hD16' : 16 ≤ B0 * B0 := hD16
    have hhalf_eq : Nat.shiftRight (B0 * B0) 1 = (B0 * B0) / 2 :=
      Nat.shiftRight_eq_div_pow _ 1
    have hwhalf' : w < Nat.shiftRight (B0 * B0) 1 := hwhalf
    have heb2 : 2 ≤ eb + ea := hDpow_ge (by omega)
    have hhalf_pos : 0 < Nat.shiftRight (B0 * B0) 1 := by rw [hhalf_eq]; omega
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp only [show Nat.beq 0 0 = true from rfl, cond_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hrest
      obtain ⟨hqs, hM1, hcheck, hs1, hs2⟩ := hrest
      rcases checkQSplit_sound hp hu ho hz zt hn z0 z1 ⟨eb, hBeb⟩ hbalv hqs with hq_info | hrep
      · rw [hp2] at hq_info
        set M1 := checkQMul 1 q
        have ⟨hM1v, hM1cop⟩ := checkQMul_sound hq_info rfl hM1 (fun _ => ⟨one_dvd v, Nat.coprime_one_left 2⟩)
        have hcopAM : Nat.Coprime t.1 M1 := by rw [hAea]; exact (hM1cop.symm).pow_left ea
        have ⟨hAMv, hM1v', hdiv_eq⟩ := dvd_div_of_coprime hAv hM1v hcopAM
        have hroots := even_match_roots (by rw [hB0eb]) heb2 hhalf_eq hEodd hk0odd
          hM1v' hM1cop (by omega) hwhalf'
          (by simp only [show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact hcheck) hm0
        rw [hdiv_eq] at hroots
        have hst_pos : 0 < (t.1 * M1) * Nat.shiftRight (B0 * B0) 1 :=
          Nat.mul_pos (Nat.mul_pos hApos (by omega)) hhalf_pos
        rcases hroots with hr | hr
        · exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
            (stripe0_sound hst_pos (hv_lo0 rfl) hv_hiT (prog_of_dvd_mod hAMv hr) hs1)
        · exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
            (stripe0_sound hst_pos (hv_lo0 rfl) hv_hiT (prog_of_dvd_mod hAMv hr) hs2)
      · exact hrep
    · simp only [show Nat.beq 1 0 = false from rfl, cond_false, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hrest
      obtain ⟨hqs, hM1, hcheck, ⟨hs1, hs2⟩, _⟩ := hrest
      rcases checkQSplit_sound hp hu ho hz zt hn z0 z1 ⟨eb, hBeb⟩ hbalv hqs with hq_info | hrep
      · rw [hp2] at hq_info
        set M1 := checkQMul (checkNRList 2 (Nat.mul j.m u) E false nr1 1) q
        have ⟨hM1v, hM1cop⟩ := checkQMul_sound hq_info rfl hM1 (fun hM0 =>
          checkNRList_sound (i := 1) (Or.inl rfl) Nat.prime_two hBeb2 hv hz hbalv nr1
            (one_dvd v) (Nat.coprime_one_left 2) rfl hM0)
        have hcopAM : Nat.Coprime t.1 M1 := by rw [hAea]; exact (hM1cop.symm).pow_left ea
        have ⟨hAMv, hM1v', hdiv_eq⟩ := dvd_div_of_coprime hAv hM1v hcopAM
        have hroots := even_match_roots (by rw [hB0eb]) heb2 hhalf_eq hEodd hk0odd
          hM1v' hM1cop (by omega) hwhalf' (by simp only [↓reduceIte]; exact hcheck) hm0
        rw [hdiv_eq] at hroots
        have hst_pos : 0 < (t.1 * M1) * Nat.shiftRight (B0 * B0) 1 :=
          Nat.mul_pos (Nat.mul_pos hApos (by omega)) hhalf_pos
        rcases hroots with hr | hr
        · exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
            (stripe1_sound hst_pos (hv_lo1 rfl) hv_hiT (prog_of_dvd_mod hAMv hr) hs1)
        · exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
            (stripe1_sound hst_pos (hv_lo1 rfl) hv_hiT (prog_of_dvd_mod hAMv hr) hs2)
      · exact hrep
    · have hbig := (hv_hi2 rfl).1
      simp only [show Nat.beq 2 0 = false from rfl, cond_false, hbig, Bool.and_eq_true,
        Nat.ble_eq, land_7] at hrest
      have h8D : 8 ∣ B0 * B0 := by
        rw [hB0eb, ← pow_add]; exact Nat.pow_dvd_pow 2 (by omega : 3 ≤ (eb + ea) + (eb + ea))
      have hmod8 := even_match_mod8 h8D hEodd hk0odd hm0
      simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hmod8
      omega
  | qs2 q a rz w nr2 _ =>
    dsimp only at hbody
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.beq_eq, land_7] at hbody
    obtain ⟨⟨⟨⟨hnl, hD16⟩, hnbig⟩, hE8⟩, ⟨⟨hw1, hwhalf⟩, hqs⟩, hM2, hcheck, hs1, hs2⟩ := hbody
    have hD16' : 16 ≤ B0 * B0 := hD16
    have hhalf_eq : Nat.shiftRight (B0 * B0) 1 = (B0 * B0) / 2 :=
      Nat.shiftRight_eq_div_pow _ 1
    have hwhalf' : w < Nat.shiftRight (B0 * B0) 1 := hwhalf
    have heb2 : 2 ≤ eb + ea := hDpow_ge (by omega)
    have hhalf_pos : 0 < Nat.shiftRight (B0 * B0) 1 := by rw [hhalf_eq]; omega
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp at hnl
    · have h8D : 8 ∣ B0 * B0 := by
        rw [hB0eb, ← pow_add]; exact Nat.pow_dvd_pow 2 (by omega : 3 ≤ (eb + ea) + (eb + ea))
      have hmod8 := even_match_mod8 h8D hEodd hk0odd hm0
      simp only [↓reduceIte] at hmod8
      rw [hmod8] at hE8; simp at hE8
    · rcases checkQSplit_sound hp hu ho hz zt hn z0 z1 ⟨eb, hBeb⟩ hbalv hqs with hq_info | hrep
      · rw [hp2] at hq_info
        set M2 := checkQMul (checkNRList 2 (Nat.mul j.m u) E true nr2 1) q
        have ⟨hM2v, hM2cop⟩ := checkQMul_sound hq_info rfl hM2 (fun hM0 =>
          checkNRList_sound (i := 2) (Or.inr rfl) Nat.prime_two hBeb2 hv hz hbalv nr2
            (one_dvd v) (Nat.coprime_one_left 2) rfl hM0)
        have hcopAM : Nat.Coprime t.1 M2 := by rw [hAea]; exact (hM2cop.symm).pow_left ea
        have ⟨hAMv, hM2v', hdiv_eq⟩ := dvd_div_of_coprime hAv hM2v hcopAM
        have hroots := even_match_roots (by rw [hB0eb]) heb2 hhalf_eq hEodd hk0odd
          hM2v' hM2cop (by omega) hwhalf' (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact hcheck) hm0
        rw [hdiv_eq] at hroots
        have hst_pos : 0 < (t.1 * M2) * Nat.shiftRight (B0 * B0) 1 :=
          Nat.mul_pos (Nat.mul_pos hApos (by omega)) hhalf_pos
        have ⟨hbig, hvhi⟩ := hv_hi2 rfl
        simp only [hbig, cond_false] at hs1 hs2
        rcases hroots with hr | hr
        · exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
            (stripe2_sound hst_pos hv hvhi (prog_of_dvd_mod hAMv hr) hs1)
        · exact testR_sound hBpos hcpos hv zt (fun p => hn p.2) hbalv
            (stripe2_sound hst_pos hv hvhi (prog_of_dvd_mod hAMv hr) hs2)
      · exact hrep

theorem checkSlowOne_sound {j : Job} {g u B E i y z : ℕ} {h : SlowHint}
    (hp : j.p.Prime) (hng : j.p ≠ 2 → 2 ≤ g ∧ g < j.p ∧ ¬ IsSquare (g : ZMod j.p))
    (hu : 0 < j.m * u) (ho : Bounds j i (j.big * u) y)
    (hz : 0 < z) (zt : z < j.t) (hn : ¬ j.p ∣ z)
    (z0 : i = 0 → j.big * u < z) (z1 : i = 1 → z < j.big * u)
    (hpow : ∃ eb : ℕ, B = j.p ^ eb) (hBbig : B ∣ j.big)
    (hnE2 : 2 ≤ B → ¬ j.p * j.p ∣ E)
    (hbal : Bal i E (B * B * (j.m * u * (j.m * u))) (y * y) (z * z))
    (hchk : checkSlowOne j g (j.p - g) (Nat.beq i 0) u B E h = true) :
    Report j i (j.big * u) y z := by
  have hBpos : 0 < B := by obtain ⟨eb, rfl⟩ := hpow; exact Nat.pow_pos hp.pos
  cases h with
  | solo ds =>
    exact checkSlowSolo_sound hu ho hz zt hn z0 z1 hbal hchk
  | divP =>
    simp only [checkSlowOne, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hchk
    obtain ⟨⟨hB2, hEp⟩, hkp⟩ := hchk
    obtain ⟨eb, rfl⟩ := hpow
    have heb : 1 ≤ eb := by cases eb with | zero => simp at hB2 | succ _ => omega
    have hcop : Nat.Coprime (j.p ^ eb) z := (hp.coprime_iff_not_dvd.mpr hn).pow_left _
    have cp := (hcop.mul_left hcop).mul_right (hcop.mul_left hcop)
    have hdiv := cp.dvd_of_dvd_mul_right ((dvd_mul_right _ _).trans (bal_dvd hbal))
    have hBy : j.p ^ eb ∣ y := force_block hp (hnE2 hB2) ho.yp hdiv
    obtain ⟨v, rfl⟩ := hBy
    rw [Nat.mul_mul_mul_comm (j.p ^ eb) v (j.p ^ eb) v] at hbal
    have hm := bal_match (Nat.mul_pos hBpos hBpos) hbal cp
    have hpD : j.p ∣ j.p ^ eb * j.p ^ eb := (dvd_pow_self j.p (by omega)).trans (dvd_mul_right _ _)
    have hpk2 := match_div hm hpD (Nat.dvd_of_mod_eq_zero hEp)
    have hpk : j.p ∣ j.m * u := hp.dvd_mul.mp hpk2 |>.elim id id
    change 1 ≤ (j.m * u) % j.p at hkp
    rw [Nat.mod_eq_zero_of_dvd hpk] at hkp; omega
  | nr _ _ | r1 _ _ _ | r2 _ _ _ | r12 _ _ _ _ | p2 _ _ _
  | qs1 _ _ _ _ _ _ | qs2 _ _ _ _ _ _ | qs12 _ _ _ _ _ _ _ _ _ _ | qsp2 _ _ _ _ _ _ _ _ _ =>
    dsimp only [checkSlowOne] at hchk
    cases hp2 : Nat.beq j.p 2 with
    | true =>
      simp only [hp2, cond_true] at hchk
      exact checkSlowEven_sound (Nat.beq_eq.mp hp2) hu ho hz zt hn z0 z1 hpow hBbig hnE2 hbal hchk
    | false =>
      simp only [hp2, cond_false] at hchk
      have hne2 : j.p ≠ 2 := fun e => Bool.false_ne_true (hp2.symm.trans (Nat.beq_eq.mpr e))
      exact checkSlowOdd_sound hp hne2 (hng hne2) hu ho hz zt hn z0 z1 hpow hBbig hnE2 hbal hchk

theorem descendCheck_sound {j : Job} {g u i y z : ℕ} {h : SlowHint}
    (hp : j.p.Prime) (hng : j.p ≠ 2 → 2 ≤ g ∧ g < j.p ∧ ¬ IsSquare (g : ZMod j.p))
    (hu : 0 < j.m * u) (ho : Bounds j i (j.big * u) y)
    (hz : 0 < z) (zt : z < j.t) (hn : ¬ j.p ∣ z)
    (z0 : i = 0 → j.big * u < z) (z1 : i = 1 → z < j.big * u) :
    ∀ s B E, (∃ eb, B = j.p ^ eb) → B ∣ j.big →
      Bal i E (B * B * (j.m * u * (j.m * u))) (y * y) (z * z) →
      descendCheck j g (j.p - g) (Nat.beq i 0) u s B E h = true →
      Report j i (j.big * u) y z
  | 0, _, _, _, _, _, hchk => by simp [descendCheck] at hchk
  | s + 1, B, E, hpow, hBbig, hbal, hchk => by
    rw [descendCheck] at hchk
    cases hc : Bool.and (Nat.ble 2 B) (Nat.beq (Nat.mod E (Nat.mul j.p j.p)) 0) with
    | false =>
      simp only [hc, cond_false] at hchk
      have hnE2 : 2 ≤ B → ¬ j.p * j.p ∣ E := by
        intro hB2 hd
        have h1 : Nat.ble 2 B = true := Nat.ble_eq.mpr hB2
        have h2 : Nat.beq (Nat.mod E (Nat.mul j.p j.p)) 0 = true :=
          Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hd)
        rw [h1, h2] at hc; contradiction
      exact checkSlowOne_sound hp hng hu ho hz zt hn z0 z1 hpow hBbig hnE2 hbal hchk
    | true =>
      simp only [hc, cond_true] at hchk
      have ⟨hB2, hEp2⟩ := (Bool.and_eq_true _ _).mp hc
      have hB2' : 2 ≤ B := Nat.ble_eq.mp hB2
      have hEp2' : j.p * j.p ∣ E := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hEp2)
      obtain ⟨eb, rfl⟩ := hpow
      have heb : 1 ≤ eb := by cases eb with | zero => simp at hB2' | succ _ => omega
      have hBdiv : Nat.div (j.p ^ eb) j.p = j.p ^ (eb - 1) := by
        apply Nat.div_eq_of_eq_mul_right hp.pos
        rw [← pow_succ', show eb - 1 + 1 = eb by omega]
      have hB'big : Nat.div (j.p ^ eb) j.p ∣ j.big := by
        rw [hBdiv]
        exact (Nat.pow_dvd_pow j.p (by omega : eb - 1 ≤ eb)).trans hBbig
      have hbal' : Bal i (Nat.div E (Nat.mul j.p j.p))
          (Nat.div (j.p ^ eb) j.p * Nat.div (j.p ^ eb) j.p * (j.m * u * (j.m * u))) (y * y) (z * z) := by
        apply bal_scale (Nat.mul_pos hp.pos hp.pos)
        have h1 : j.p * j.p * Nat.div E (Nat.mul j.p j.p) = E := Nat.mul_div_cancel' hEp2'
        have h2 : j.p * j.p * (Nat.div (j.p ^ eb) j.p * Nat.div (j.p ^ eb) j.p * (j.m * u * (j.m * u))) =
            j.p ^ eb * j.p ^ eb * (j.m * u * (j.m * u)) := by
          rw [hBdiv]
          have hpe : j.p * j.p ^ (eb - 1) = j.p ^ eb := by
            rw [← pow_succ', show eb - 1 + 1 = eb by omega]
          calc j.p * j.p * (j.p ^ (eb - 1) * j.p ^ (eb - 1) * (j.m * u * (j.m * u)))
              = (j.p * j.p ^ (eb - 1)) * (j.p * j.p ^ (eb - 1)) * (j.m * u * (j.m * u)) := by ring
            _ = _ := by rw [hpe]
        rw [h1, h2]; exact hbal
      exact descendCheck_sound hp hng hu ho hz zt hn z0 z1 s _ _ ⟨eb - 1, hBdiv⟩ hB'big hbal' hchk

-- Fast path soundness
theorem fast_block_match {j : Job} {i u E y z : ℕ}
    (hp : j.p.Prime) (hpow : ∃ e, j.big = j.p ^ e) (_hfac : j.p ∣ j.big)
    (ho : Bounds j i (j.big * u) y) (_hz : 0 < z) (hn : ¬ j.p ∣ z)
    (hnE2 : ¬ j.p * j.p ∣ E)
    (hbal : Bal i E (j.big * j.big * (j.m * u * (j.m * u))) (y * y) (z * z)) :
    i ≠ 2 ∧ ∃ v, y = j.big * v ∧ 0 < v ∧ v ≤ j.m - 1 ∧
      (i = 0 → u < v) ∧ (i = 1 → u ≤ v) ∧
      Match i (E * (v * v)) ((j.m * u) * (j.m * u)) (j.big * j.big) := by
  obtain ⟨e, he⟩ := hpow
  have hBpos : 0 < j.big := by rw [he]; exact Nat.pow_pos hp.pos
  have hcop : Nat.Coprime j.big z := by rw [he]; exact (hp.coprime_iff_not_dvd.mpr hn).pow_left _
  have cp := (hcop.mul_left hcop).mul_right (hcop.mul_left hcop)
  have hBy : j.big ∣ y := by
    rw [he]
    exact force_block hp hnE2 ho.yp
      (by rw [← he]; exact cp.dvd_of_dvd_mul_right ((dvd_mul_right _ _).trans (bal_dvd hbal)))
  have hne2 : i ≠ 2 := fun h2 => ho.nd2 h2 hBy
  obtain ⟨v, rfl⟩ := hBy
  have hv : 0 < v := Nat.pos_of_mul_pos_left ho.yp
  have hvm : v ≤ j.m - 1 := by
    have hlt := ho.yt; change j.big * v < j.m * j.big at hlt
    rw [Nat.mul_comm j.m] at hlt
    have := Nat.lt_of_mul_lt_mul_left hlt; omega
  have hbal_m : Bal i E ((j.big * j.big) * (j.m * u * (j.m * u))) ((j.big * j.big) * (v * v)) (z * z) := by
    rwa [Nat.mul_mul_mul_comm j.big v j.big v] at hbal
  refine ⟨hne2, v, rfl, hv, hvm, ?_, ?_, bal_match (Nat.mul_pos hBpos hBpos) hbal_m cp⟩
  · intro hi0; exact Nat.lt_of_mul_lt_mul_left (ho.le0 hi0)
  · intro hi1; exact Nat.le_of_mul_le_mul_left (ho.le1 hi1 (dvd_mul_right _ _)) hBpos

theorem root_eq_implies_ndE_rpos {E r k D p : ℕ} (hp : p.Prime) (hpD : p ∣ D) (hndk : ¬ p ∣ k)
    (heq : (E * (r * r)) % D = (k * k) % D ∨ (E * (r * r) + k * k) % D = 0) :
    ¬ p ∣ E ∧ 0 < r := by
  have hEr : ¬ p ∣ E * (r * r) := by
    intro hd
    have hpk2 : p ∣ k * k := by
      rcases heq with h | h
      · have hmod : (E * (r * r)) % p = (k * k) % p := Nat.ModEq.of_dvd hpD h
        rw [Nat.mod_eq_zero_of_dvd hd] at hmod
        exact Nat.dvd_of_mod_eq_zero hmod.symm
      · have h0 : p ∣ E * (r * r) + k * k := hpD.trans (Nat.dvd_of_mod_eq_zero h)
        exact (Nat.dvd_add_right hd).mp h0
    exact hndk (hp.dvd_mul.mp hpk2 |>.elim id id)
  refine ⟨fun hE => hEr (dvd_mul_of_dvd_left hE _), ?_⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact (hEr (by simp)).elim
  · exact hr

theorem checkFastLeftEmpty_sound {j : Job} {u E r y z : ℕ}
    (hp : j.p.Prime) (hp2 : j.p ≠ 2) (hpow : ∃ e, j.big = j.p ^ e) (hfac : j.p ∣ j.big)
    (hu : 0 < j.m * u) (hndk : ¬ j.p ∣ j.m * u)
    (ho : Bounds j 0 (j.big * u) y) (hz : 0 < z) (hn : ¬ j.p ∣ z)
    (hbal : Bal 0 E (j.big * j.big * (j.m * u * (j.m * u))) (y * y) (z * z))
    (h : checkFastLeftEmpty j.m (j.big * j.big) (Nat.succ (Nat.sub j.m 1))
          (Nat.sub (Nat.sub (j.big * j.big) (Nat.sub j.m 1)) 1) u E r = true) : False := by
  obtain ⟨e, he⟩ := hpow
  have he1 : 1 ≤ e := by rw [he] at hfac; cases e with | zero => simp at hfac; exact (hp.ne_one hfac).elim | succ _ => omega
  have hpD : j.p ∣ j.big * j.big := hfac.trans (dvd_mul_right _ _)
  unfold checkFastLeftEmpty at h
  cases h1 : Nat.ble (Nat.succ (Nat.sub j.m 1)) r with
  | false => rw [h1, cond_false] at h; contradiction
  | true =>
    rw [h1, cond_true] at h
    cases h2 : Nat.ble r (Nat.sub (Nat.sub (j.big * j.big) (Nat.sub j.m 1)) 1) with
    | false => rw [h2, cond_false] at h; contradiction
    | true =>
      rw [h2, cond_true] at h
      have heq : (E * (r * r)) % (j.big * j.big) = ((j.m * u) * (j.m * u)) % (j.big * j.big) := Nat.beq_eq.mp h
      have hlo : j.m ≤ r := by
        have : j.m - 1 + 1 ≤ r := Nat.ble_eq.mp h1
        have hm : 0 < j.m := Nat.pos_of_mul_pos_right hu; omega
      have hhi : r ≤ j.big * j.big - j.m := by
        have : r ≤ j.big * j.big - (j.m - 1) - 1 := Nat.ble_eq.mp h2
        have hm : 0 < j.m := Nat.pos_of_mul_pos_right hu; omega
      have ⟨hndE, hrpos⟩ := root_eq_implies_ndE_rpos hp hpD hndk (Or.inl heq)
      have hnE2 : ¬ j.p * j.p ∣ E := fun hd => hndE ((dvd_mul_right j.p j.p).trans hd)
      have ⟨_, v, _, hv, hvm, _, _, hm⟩ := fast_block_match hp ⟨e, he⟩ hfac ho hz hn hnE2 hbal
      have hrD : r < j.big * j.big := by have hm : 0 < j.m := Nat.pos_of_mul_pos_right hu; omega
      have hroots := odd_match_roots hp hp2 (by rw [he]) he1 hndE hndk
        (one_dvd v) (Nat.coprime_one_left j.p) hrpos hrD
        (by simp only [show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, one_mul, Nat.mod_eq_of_lt hrD]; exact heq) hm
      rw [Nat.div_one, Nat.mod_eq_of_lt (by omega : v < j.big * j.big)] at hroots
      omega

theorem checkFastRightEmpty_sound {j : Job} {i u E r y z : ℕ}
    (hi : i ≠ 0) (hp : j.p.Prime) (hp2 : j.p ≠ 2) (hpow : ∃ e, j.big = j.p ^ e) (hfac : j.p ∣ j.big)
    (hu : 0 < j.m * u) (hndk : ¬ j.p ∣ j.m * u)
    (ho : Bounds j i (j.big * u) y) (hz : 0 < z) (hn : ¬ j.p ∣ z)
    (hbal : Bal i E (j.big * j.big * (j.m * u * (j.m * u))) (y * y) (z * z))
    (h : checkFastRightEmpty j.m (j.big * j.big) (Nat.succ (Nat.sub j.m 1))
          (Nat.sub (Nat.sub (j.big * j.big) (Nat.sub j.m 1)) 1) u E r = true) : False := by
  obtain ⟨e, he⟩ := hpow
  have he1 : 1 ≤ e := by rw [he] at hfac; cases e with | zero => simp at hfac; exact (hp.ne_one hfac).elim | succ _ => omega
  have hpD : j.p ∣ j.big * j.big := hfac.trans (dvd_mul_right _ _)
  unfold checkFastRightEmpty at h
  cases h1 : Nat.ble (Nat.succ (Nat.sub j.m 1)) r with
  | false => rw [h1, cond_false] at h; contradiction
  | true =>
    rw [h1, cond_true] at h
    cases h2 : Nat.ble r (Nat.sub (Nat.sub (j.big * j.big) (Nat.sub j.m 1)) 1) with
    | false => rw [h2, cond_false] at h; contradiction
    | true =>
      rw [h2, cond_true] at h
      have heq : (E * (r * r) + (j.m * u) * (j.m * u)) % (j.big * j.big) = 0 := Nat.beq_eq.mp h
      have hlo : j.m ≤ r := by
        have : j.m - 1 + 1 ≤ r := Nat.ble_eq.mp h1
        have hm : 0 < j.m := Nat.pos_of_mul_pos_right hu; omega
      have hhi : r ≤ j.big * j.big - j.m := by
        have : r ≤ j.big * j.big - (j.m - 1) - 1 := Nat.ble_eq.mp h2
        have hm : 0 < j.m := Nat.pos_of_mul_pos_right hu; omega
      have ⟨hndE, hrpos⟩ := root_eq_implies_ndE_rpos hp hpD hndk (Or.inr heq)
      have hnE2 : ¬ j.p * j.p ∣ E := fun hd => hndE ((dvd_mul_right j.p j.p).trans hd)
      have ⟨hne2, v, _, hv, hvm, _, _, hm⟩ := fast_block_match hp ⟨e, he⟩ hfac ho hz hn hnE2 hbal
      have hi1 : i = 1 := by have := ho.kind; omega
      subst i
      have hrD : r < j.big * j.big := by have hm : 0 < j.m := Nat.pos_of_mul_pos_right hu; omega
      have hroots := odd_match_roots hp hp2 (by rw [he]) he1 hndE hndk
        (one_dvd v) (Nat.coprime_one_left j.p) hrpos hrD
        (by simp only [↓reduceIte, one_mul, Nat.mod_eq_of_lt hrD]; exact heq) hm
      rw [Nat.div_one, Nat.mod_eq_of_lt (by omega : v < j.big * j.big)] at hroots
      omega

theorem checkFastLeftR1_sound {j : Job} {u E r y z : ℕ}
    (hp : j.p.Prime) (hp2 : j.p ≠ 2) (hpow : ∃ e, j.big = j.p ^ e) (hfac : j.p ∣ j.big)
    (hu : 0 < j.m * u) (hndk : ¬ j.p ∣ j.m * u)
    (ho : Bounds j 0 (j.big * u) y) (hz : 0 < z) (zt : z < j.t) (hn : ¬ j.p ∣ z)
    (hbal : Bal 0 E (j.big * j.big * (j.m * u * (j.m * u))) (y * y) (z * z))
    (h : checkFastLeftR1 j j.m j.big (j.big * j.big) (j.big * j.big) (Nat.sub j.m 1) u E r = true) :
    Report j 0 (j.big * u) y z := by
  obtain ⟨e, he⟩ := hpow
  have he1 : 1 ≤ e := by rw [he] at hfac; cases e with | zero => simp at hfac; exact (hp.ne_one hfac).elim | succ _ => omega
  have hBpos : 0 < j.big := by rw [he]; exact Nat.pow_pos hp.pos
  have hpD : j.p ∣ j.big * j.big := hfac.trans (dvd_mul_right _ _)
  unfold checkFastLeftR1 at h
  cases h1 : Nat.ble (j.big * j.big) r with
  | true => rw [h1, cond_true] at h; contradiction
  | false =>
    rw [h1, cond_false] at h
    dsimp only at h
    have hrD : r < j.big * j.big := by
      have : ¬ (j.big * j.big ≤ r) := fun e => Bool.false_ne_true (h1.symm.trans (Nat.ble_eq.mpr e))
      omega
    cases h2 : Nat.beq (Nat.mod (Nat.mul E (Nat.mul r r)) (j.big * j.big))
        (Nat.mod (Nat.mul (Nat.mul j.m u) (Nat.mul j.m u)) (j.big * j.big)) with
    | false => rw [h2, cond_false] at h; contradiction
    | true =>
      rw [h2, cond_true] at h
      have hst := (Bool.and_eq_true _ _).mp h
      have heq : (E * (r * r)) % (j.big * j.big) = ((j.m * u) * (j.m * u)) % (j.big * j.big) := Nat.beq_eq.mp h2
      have ⟨hndE, hrpos⟩ := root_eq_implies_ndE_rpos hp hpD hndk (Or.inl heq)
      have hnE2 : ¬ j.p * j.p ∣ E := fun hd => hndE ((dvd_mul_right j.p j.p).trans hd)
      obtain ⟨_, v, rfl, hv, hvm, hlo, _, hm⟩ := fast_block_match hp ⟨e, he⟩ hfac ho hz hn hnE2 hbal
      have hroots := odd_match_roots hp hp2 (by rw [he]) he1 hndE hndk
        (one_dvd v) (Nat.coprime_one_left j.p) hrpos hrD
        (by simp only [show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, one_mul, Nat.mod_eq_of_lt hrD]; exact heq) hm
      rw [Nat.div_one] at hroots
      have hDpos : 0 < j.big * j.big := Nat.mul_pos hBpos hBpos
      rcases hroots with hr | hr
      · have hprog : ∃ q, v = r + (j.big * j.big) * q := by
          simpa only [one_mul] using prog_of_dvd_mod (one_dvd v) (by simpa using hr)
        exact testR_sound hBpos (Nat.mul_pos hu hu) hv zt (fun p => hn p.2) hbal
          (stripe0_sound hDpos (hlo rfl) hvm hprog hst.1)
      · have hprog : ∃ q, v = (j.big * j.big - r) + (j.big * j.big) * q := by
          simpa only [one_mul] using prog_of_dvd_mod (one_dvd v) (by simpa using hr)
        exact testR_sound hBpos (Nat.mul_pos hu hu) hv zt (fun p => hn p.2) hbal
          (stripe0_sound hDpos (hlo rfl) hvm hprog hst.2)

theorem checkFastRightR1_sound {j : Job} {i u E r y z : ℕ}
    (hi : i ≠ 0) (hp : j.p.Prime) (hp2 : j.p ≠ 2) (hpow : ∃ e, j.big = j.p ^ e) (hfac : j.p ∣ j.big)
    (hu : 0 < j.m * u) (hndk : ¬ j.p ∣ j.m * u)
    (ho : Bounds j i (j.big * u) y) (hz : 0 < z) (zt : z < j.t) (hn : ¬ j.p ∣ z)
    (hbal : Bal i E (j.big * j.big * (j.m * u * (j.m * u))) (y * y) (z * z))
    (h : checkFastRightR1 j j.m j.big (j.big * j.big) (j.big * j.big) (Nat.sub j.m 1) u E r = true) :
    Report j i (j.big * u) y z := by
  obtain ⟨e, he⟩ := hpow
  have he1 : 1 ≤ e := by rw [he] at hfac; cases e with | zero => simp at hfac; exact (hp.ne_one hfac).elim | succ _ => omega
  have hBpos : 0 < j.big := by rw [he]; exact Nat.pow_pos hp.pos
  have hpD : j.p ∣ j.big * j.big := hfac.trans (dvd_mul_right _ _)
  unfold checkFastRightR1 at h
  cases h1 : Nat.ble (j.big * j.big) r with
  | true => rw [h1, cond_true] at h; contradiction
  | false =>
    rw [h1, cond_false] at h
    dsimp only at h
    have hrD : r < j.big * j.big := by
      have : ¬ (j.big * j.big ≤ r) := fun e => Bool.false_ne_true (h1.symm.trans (Nat.ble_eq.mpr e))
      omega
    cases h2 : Nat.beq (Nat.mod (Nat.add (Nat.mul E (Nat.mul r r)) (Nat.mul (Nat.mul j.m u) (Nat.mul j.m u))) (j.big * j.big)) 0 with
    | false => rw [h2, cond_false] at h; contradiction
    | true =>
      rw [h2, cond_true] at h
      have hst := (Bool.and_eq_true _ _).mp h
      have heq : (E * (r * r) + (j.m * u) * (j.m * u)) % (j.big * j.big) = 0 := Nat.beq_eq.mp h2
      have ⟨hndE, hrpos⟩ := root_eq_implies_ndE_rpos hp hpD hndk (Or.inr heq)
      have hnE2 : ¬ j.p * j.p ∣ E := fun hd => hndE ((dvd_mul_right j.p j.p).trans hd)
      obtain ⟨hne2, v, rfl, hv, hvm, _, hle1, hm⟩ := fast_block_match hp ⟨e, he⟩ hfac ho hz hn hnE2 hbal
      have hi1 : i = 1 := by have := ho.kind; omega
      subst i
      have hroots := odd_match_roots hp hp2 (by rw [he]) he1 hndE hndk
        (one_dvd v) (Nat.coprime_one_left j.p) hrpos hrD
        (by simp only [↓reduceIte, one_mul, Nat.mod_eq_of_lt hrD]; exact heq) hm
      rw [Nat.div_one] at hroots
      have hDpos : 0 < j.big * j.big := Nat.mul_pos hBpos hBpos
      have hupos : 0 < u := Nat.pos_of_mul_pos_left hu
      have hlo : u - 1 < v := by have := hle1 rfl; omega
      rcases hroots with hr | hr
      · have hprog : ∃ q, v = r + (j.big * j.big) * q := by
          simpa only [one_mul] using prog_of_dvd_mod (one_dvd v) (by simpa using hr)
        exact testR_sound hBpos (Nat.mul_pos hu hu) hv zt (fun p => hn p.2) hbal
          (stripe1_sound hDpos hlo hvm hprog hst.1)
      · have hprog : ∃ q, v = (j.big * j.big - r) + (j.big * j.big) * q := by
          simpa only [one_mul] using prog_of_dvd_mod (one_dvd v) (by simpa using hr)
        exact testR_sound hBpos (Nat.mul_pos hu hu) hv zt (fun p => hn p.2) hbal
          (stripe1_sound hDpos hlo hvm hprog hst.2)

theorem checkFastDivP_sound {j : Job} {i u E y z : ℕ}
    (hp : j.p.Prime) (hpow : ∃ e, j.big = j.p ^ e) (hfac : j.p ∣ j.big)
    (hndk : ¬ j.p ∣ j.m * u)
    (ho : Bounds j i (j.big * u) y) (hz : 0 < z) (hn : ¬ j.p ∣ z)
    (hbal : Bal i E (j.big * j.big * (j.m * u * (j.m * u))) (y * y) (z * z))
    (h : checkFastDivP j.p (j.p * j.p) E = true) : False := by
  unfold checkFastDivP at h
  cases h1 : Nat.beq (Nat.mod E j.p) 0 with
  | false => rw [h1, cond_false] at h; contradiction
  | true =>
    rw [h1, cond_true] at h
    have hEp : j.p ∣ E := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h1)
    have hnE2 : ¬ j.p * j.p ∣ E := fun hd => by
      have : Nat.beq (Nat.mod E (j.p * j.p)) 0 = true :=
        Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hd)
      rw [this] at h; contradiction
    have ⟨_, v, _, _, _, _, _, hm⟩ := fast_block_match hp hpow hfac ho hz hn hnE2 hbal
    have hpD : j.p ∣ j.big * j.big := hfac.trans (dvd_mul_right _ _)
    have hpk2 := match_div hm hpD hEp
    exact hndk (hp.dvd_mul.mp hpk2 |>.elim id id)

theorem runFastLeft_sound {j : Job} {g base bits len u y z : ℕ}
    (hp : j.p.Prime) (hp2 : j.p ≠ 2) (hpow : ∃ e, j.big = j.p ^ e) (hfac : j.p ∣ j.big)
    (hng : 2 ≤ g ∧ g < j.p ∧ ¬ IsSquare (g : ZMod j.p))
    (hu_lo : base ≤ u) (hu_hi : u < base + len)
    (hu : 0 < j.m * u) (hndk : ¬ j.p ∣ j.m * u)
    (ho : Bounds j 0 (j.big * u) y) (hz : 0 < z) (zt : z < j.t) (hn : ¬ j.p ∣ z)
    (hbal : Bal 0 (j.m * j.m + u * u) (j.big * j.big * (j.m * u * (j.m * u))) (y * y) (z * z))
    (h : runFastLeft j j.m j.p (j.p * j.p) j.big (j.big * j.big) (j.big * j.big) (j.m * j.m)
          (Nat.sub j.m 1) (j.p - g) (qrMaskOf j.p) base bits len = true) :
    Report j 0 (j.big * u) y z := by
  have hpD : j.p ∣ j.big * j.big := hfac.trans (dvd_mul_right _ _)
  have hubase : Nat.add base (u - base) = u := by change base + (u - base) = u; omega
  unfold runFastLeft at h
  cases hm0 : Nat.beq (qrMaskOf j.p) 0 with
  | true =>
    rw [hm0, cond_true] at h
    unfold runFastLeftWit at h
    have hstep := natRec_true_of (k := u - base) (n := len) (by
      intro k; dsimp only
      cases Nat.beq (Nat.land (Nat.land (Nat.shiftRight bits (Nat.shiftLeft k 5)) 4294967295) 3) 0 with
      | true =>
        simp only [cond_true]
        cases Nat.beq (Nat.shiftRight (Nat.land (Nat.shiftRight bits (Nat.shiftLeft k 5)) 4294967295) 2) 0 with
        | true => rfl
        | false =>
          simp only [cond_false]
          cases Nat.ble j.p (Nat.shiftRight (Nat.land (Nat.shiftRight bits (Nat.shiftLeft k 5)) 4294967295) 2) with
          | true => rfl
          | false => simp only [cond_false]; cases Nat.beq _ 0 <;> rfl
      | false =>
        simp only [cond_false]
        cases Nat.beq (Nat.land (Nat.land (Nat.shiftRight bits (Nat.shiftLeft k 5)) 4294967295) 3) 3 with
        | true => simp only [cond_true]; cases checkFastLeftEmpty _ _ _ _ _ _ _ <;> rfl
        | false =>
          simp only [cond_false]
          cases Nat.beq (Nat.land (Nat.land (Nat.shiftRight bits (Nat.shiftLeft k 5)) 4294967295) 3) 2 with
          | true => simp only [cond_true]; cases checkFastLeftR1 _ _ _ _ _ _ _ _ _ <;> rfl
          | false => simp only [cond_false]; cases checkFastDivP _ _ _ <;> rfl) (by omega) h
    dsimp only at hstep
    rw [hubase] at hstep
    set w := Nat.land (Nat.shiftRight bits (Nat.shiftLeft (u - base) 5)) 4294967295
    cases htag0 : Nat.beq (Nat.land w 3) 0 with
    | true =>
      rw [htag0, cond_true] at hstep
      cases hy0 : Nat.beq (Nat.shiftRight w 2) 0 with
      | true => rw [hy0, cond_true] at hstep; contradiction
      | false =>
        rw [hy0, cond_false] at hstep
        cases hyp : Nat.ble j.p (Nat.shiftRight w 2) with
        | true => rw [hyp, cond_true] at hstep; contradiction
        | false =>
          rw [hyp, cond_false] at hstep
          cases hmod : Nat.beq (Nat.mod (Nat.add (Nat.mul (Nat.shiftRight w 2) (Nat.shiftRight w 2))
              (Nat.mul (j.p - g) (Nat.add (j.m * j.m) (Nat.mul u u)))) j.p) 0 with
          | false => rw [hmod, cond_false] at hstep; contradiction
          | true =>
            have hy1 : 1 ≤ Nat.shiftRight w 2 := by
              have : Nat.shiftRight w 2 ≠ 0 := fun e => Bool.false_ne_true (hy0.symm.trans (Nat.beq_eq.mpr e)); omega
            have hylt : Nat.shiftRight w 2 < j.p := by
              have : ¬ (j.p ≤ Nat.shiftRight w 2) := fun e => Bool.false_ne_true (hyp.symm.trans (Nat.ble_eq.mpr e)); omega
            have ⟨hndE, hnr⟩ := isNRAdd_pos_sound hp hng.2.2 hng.2.1 hy1 hylt (Nat.beq_eq.mp hmod)
            have hnE2 : ¬ j.p * j.p ∣ j.m * j.m + u * u := fun hd => hndE ((dvd_mul_right j.p j.p).trans hd)
            have ⟨_, v, _, _, _, _, _, hm⟩ := fast_block_match hp hpow hfac ho hz hn hnE2 hbal
            exact (odd_match_contra_nr hp hpD hndk hm (by simpa using hnr)).elim
    | false =>
      rw [htag0, cond_false] at hstep
      cases htag3 : Nat.beq (Nat.land w 3) 3 with
      | true =>
        rw [htag3, cond_true] at hstep
        cases he : checkFastLeftEmpty j.m (j.big * j.big) (Nat.succ (Nat.sub j.m 1))
            (Nat.sub (Nat.sub (j.big * j.big) (Nat.sub j.m 1)) 1) u (Nat.add (j.m * j.m) (Nat.mul u u)) (Nat.shiftRight w 2) with
        | false => rw [he, cond_false] at hstep; contradiction
        | true => exact (checkFastLeftEmpty_sound hp hp2 hpow hfac hu hndk ho hz hn hbal he).elim
      | false =>
        rw [htag3, cond_false] at hstep
        cases htag2 : Nat.beq (Nat.land w 3) 2 with
        | true =>
          rw [htag2, cond_true] at hstep
          cases hr1 : checkFastLeftR1 j j.m j.big (j.big * j.big) (j.big * j.big) (Nat.sub j.m 1)
              u (Nat.add (j.m * j.m) (Nat.mul u u)) (Nat.shiftRight w 2) with
          | false => rw [hr1, cond_false] at hstep; contradiction
          | true => exact checkFastLeftR1_sound hp hp2 hpow hfac hu hndk ho hz zt hn hbal hr1
        | false =>
          rw [htag2, cond_false] at hstep
          cases hd : checkFastDivP j.p (j.p * j.p) (Nat.add (j.m * j.m) (Nat.mul u u)) with
          | false => rw [hd, cond_false] at hstep; contradiction
          | true => exact (checkFastDivP_sound hp hpow hfac hndk ho hz hn hbal hd).elim
  | false =>
    rw [hm0, cond_false] at h
    have hm1 : 1 ≤ qrMaskOf j.p := by
      have : qrMaskOf j.p ≠ 0 := fun e => Bool.false_ne_true (hm0.symm.trans (Nat.beq_eq.mpr e)); omega
    unfold runFastLeftMask at h
    have hstep := natRec_true_of (k := u - base) (n := len) (by
      intro k; dsimp only
      cases Nat.beq (Nat.land (Nat.shiftRight bits (Nat.shiftLeft k 5)) 4294967295) 0 with
      | true =>
        simp only [cond_true]
        cases Nat.beq (Nat.mod (Nat.add (j.m * j.m) (Nat.mul (Nat.add base k) (Nat.add base k))) j.p) 0 with
        | true => rfl
        | false => simp only [cond_false]; cases Nat.beq _ 0 <;> rfl
      | false =>
        simp only [cond_false]
        cases Nat.beq (Nat.land (Nat.land (Nat.shiftRight bits (Nat.shiftLeft k 5)) 4294967295) 3) 3 with
        | true => simp only [cond_true]; cases checkFastLeftEmpty _ _ _ _ _ _ _ <;> rfl
        | false =>
          simp only [cond_false]
          cases Nat.beq (Nat.land (Nat.land (Nat.shiftRight bits (Nat.shiftLeft k 5)) 4294967295) 3) 2 with
          | true => simp only [cond_true]; cases checkFastLeftR1 _ _ _ _ _ _ _ _ _ <;> rfl
          | false => simp only [cond_false]; cases checkFastDivP _ _ _ <;> rfl) (by omega) h
    dsimp only at hstep
    rw [hubase] at hstep
    set w := Nat.land (Nat.shiftRight bits (Nat.shiftLeft (u - base) 5)) 4294967295
    cases hw0 : Nat.beq w 0 with
    | true =>
      rw [hw0, cond_true] at hstep
      cases hem0 : Nat.beq (Nat.mod (Nat.add (j.m * j.m) (Nat.mul u u)) j.p) 0 with
      | true => rw [hem0, cond_true] at hstep; contradiction
      | false =>
        rw [hem0, cond_false] at hstep
        cases hbit : Nat.beq (Nat.land (Nat.shiftRight (qrMaskOf j.p) (Nat.mod (Nat.add (j.m * j.m) (Nat.mul u u)) j.p)) 1) 0 with
        | false => rw [hbit, cond_false] at hstep; contradiction
        | true =>
          have hndE : ¬ j.p ∣ j.m * j.m + u * u := fun hd => by
            have : Nat.beq (Nat.mod (Nat.add (j.m * j.m) (Nat.mul u u)) j.p) 0 = true :=
              Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hd)
            rw [this] at hem0; contradiction
          have hnr := qrMask_not_isSquare hm1 (Nat.mod_lt _ hp.pos) (Nat.beq_eq.mp hbit)
          have hnE2 : ¬ j.p * j.p ∣ j.m * j.m + u * u := fun hd => hndE ((dvd_mul_right j.p j.p).trans hd)
          have ⟨_, v, _, _, _, _, _, hm⟩ := fast_block_match hp hpow hfac ho hz hn hnE2 hbal
          exact (odd_match_contra_nr hp hpD hndk hm (by simpa using hnr)).elim
    | false =>
      rw [hw0, cond_false] at hstep
      cases htag3 : Nat.beq (Nat.land w 3) 3 with
      | true =>
        rw [htag3, cond_true] at hstep
        cases he : checkFastLeftEmpty j.m (j.big * j.big) (Nat.succ (Nat.sub j.m 1))
            (Nat.sub (Nat.sub (j.big * j.big) (Nat.sub j.m 1)) 1) u (Nat.add (j.m * j.m) (Nat.mul u u)) (Nat.shiftRight w 2) with
        | false => rw [he, cond_false] at hstep; contradiction
        | true => exact (checkFastLeftEmpty_sound hp hp2 hpow hfac hu hndk ho hz hn hbal he).elim
      | false =>
        rw [htag3, cond_false] at hstep
        cases htag2 : Nat.beq (Nat.land w 3) 2 with
        | true =>
          rw [htag2, cond_true] at hstep
          cases hr1 : checkFastLeftR1 j j.m j.big (j.big * j.big) (j.big * j.big) (Nat.sub j.m 1)
              u (Nat.add (j.m * j.m) (Nat.mul u u)) (Nat.shiftRight w 2) with
          | false => rw [hr1, cond_false] at hstep; contradiction
          | true => exact checkFastLeftR1_sound hp hp2 hpow hfac hu hndk ho hz zt hn hbal hr1
        | false =>
          rw [htag2, cond_false] at hstep
          cases hd : checkFastDivP j.p (j.p * j.p) (Nat.add (j.m * j.m) (Nat.mul u u)) with
          | false => rw [hd, cond_false] at hstep; contradiction
          | true => exact (checkFastDivP_sound hp hpow hfac hndk ho hz hn hbal hd).elim

theorem runFastRight_sound {j : Job} {i g base bits len u y z : ℕ}
    (hi : i ≠ 0) (hp : j.p.Prime) (hp2 : j.p ≠ 2) (hpow : ∃ e, j.big = j.p ^ e) (hfac : j.p ∣ j.big)
    (hng : 2 ≤ g ∧ g < j.p ∧ ¬ IsSquare (g : ZMod j.p))
    (hu_lo : base ≤ u) (hu_hi : u < base + len)
    (hu : 0 < j.m * u) (hndk : ¬ j.p ∣ j.m * u)
    (ho : Bounds j i (j.big * u) y) (hz : 0 < z) (zt : z < j.t) (hn : ¬ j.p ∣ z)
    (hbal : Bal i (j.m * j.m - u * u) (j.big * j.big * (j.m * u * (j.m * u))) (y * y) (z * z))
    (h : runFastRight j j.m j.p (j.p * j.p) j.big (j.big * j.big) (j.big * j.big) (j.m * j.m)
          (Nat.sub j.m 1) g (qrMaskOf j.p) base bits len = true) :
    Report j i (j.big * u) y z := by
  have hpD : j.p ∣ j.big * j.big := hfac.trans (dvd_mul_right _ _)
  have hubase : Nat.add base (u - base) = u := by change base + (u - base) = u; omega
  unfold runFastRight at h
  cases hm0 : Nat.beq (qrMaskOf j.p) 0 with
  | true =>
    rw [hm0, cond_true] at h
    unfold runFastRightWit at h
    have hstep := natRec_true_of (k := u - base) (n := len) (by
      intro k; dsimp only
      cases Nat.beq (Nat.land (Nat.land (Nat.shiftRight bits (Nat.shiftLeft k 5)) 4294967295) 3) 0 with
      | true =>
        simp only [cond_true]
        cases Nat.beq (Nat.shiftRight (Nat.land (Nat.shiftRight bits (Nat.shiftLeft k 5)) 4294967295) 2) 0 with
        | true => rfl
        | false =>
          simp only [cond_false]
          cases Nat.ble j.p (Nat.shiftRight (Nat.land (Nat.shiftRight bits (Nat.shiftLeft k 5)) 4294967295) 2) with
          | true => rfl
          | false => simp only [cond_false]; cases Nat.beq _ 0 <;> rfl
      | false =>
        simp only [cond_false]
        cases Nat.beq (Nat.land (Nat.land (Nat.shiftRight bits (Nat.shiftLeft k 5)) 4294967295) 3) 3 with
        | true => simp only [cond_true]; cases checkFastRightEmpty _ _ _ _ _ _ _ <;> rfl
        | false =>
          simp only [cond_false]
          cases Nat.beq (Nat.land (Nat.land (Nat.shiftRight bits (Nat.shiftLeft k 5)) 4294967295) 3) 2 with
          | true => simp only [cond_true]; cases checkFastRightR1 _ _ _ _ _ _ _ _ _ <;> rfl
          | false => simp only [cond_false]; cases checkFastDivP _ _ _ <;> rfl) (by omega) h
    dsimp only at hstep
    rw [hubase] at hstep
    set w := Nat.land (Nat.shiftRight bits (Nat.shiftLeft (u - base) 5)) 4294967295
    cases htag0 : Nat.beq (Nat.land w 3) 0 with
    | true =>
      rw [htag0, cond_true] at hstep
      cases hy0 : Nat.beq (Nat.shiftRight w 2) 0 with
      | true => rw [hy0, cond_true] at hstep; contradiction
      | false =>
        rw [hy0, cond_false] at hstep
        cases hyp : Nat.ble j.p (Nat.shiftRight w 2) with
        | true => rw [hyp, cond_true] at hstep; contradiction
        | false =>
          rw [hyp, cond_false] at hstep
          cases hmod : Nat.beq (Nat.mod (Nat.add (Nat.mul (Nat.shiftRight w 2) (Nat.shiftRight w 2))
              (Nat.mul g (Nat.sub (j.m * j.m) (Nat.mul u u)))) j.p) 0 with
          | false => rw [hmod, cond_false] at hstep; contradiction
          | true =>
            have hy1 : 1 ≤ Nat.shiftRight w 2 := by
              have : Nat.shiftRight w 2 ≠ 0 := fun e => Bool.false_ne_true (hy0.symm.trans (Nat.beq_eq.mpr e)); omega
            have hylt : Nat.shiftRight w 2 < j.p := by
              have : ¬ (j.p ≤ Nat.shiftRight w 2) := fun e => Bool.false_ne_true (hyp.symm.trans (Nat.ble_eq.mpr e)); omega
            have ⟨hndE, hnr⟩ := isNRAdd_neg_sound hp hng.2.2 hy1 hylt (Nat.beq_eq.mp hmod)
            have hnE2 : ¬ j.p * j.p ∣ j.m * j.m - u * u := fun hd => hndE ((dvd_mul_right j.p j.p).trans hd)
            have ⟨hne2, v, _, _, _, _, _, hm⟩ := fast_block_match hp hpow hfac ho hz hn hnE2 hbal
            have hi1 : i = 1 := by have := ho.kind; omega
            subst i
            exact (odd_match_contra_nr hp hpD hndk hm (by simpa using hnr)).elim
    | false =>
      rw [htag0, cond_false] at hstep
      cases htag3 : Nat.beq (Nat.land w 3) 3 with
      | true =>
        rw [htag3, cond_true] at hstep
        cases he : checkFastRightEmpty j.m (j.big * j.big) (Nat.succ (Nat.sub j.m 1))
            (Nat.sub (Nat.sub (j.big * j.big) (Nat.sub j.m 1)) 1) u (Nat.sub (j.m * j.m) (Nat.mul u u)) (Nat.shiftRight w 2) with
        | false => rw [he, cond_false] at hstep; contradiction
        | true => exact (checkFastRightEmpty_sound hi hp hp2 hpow hfac hu hndk ho hz hn hbal he).elim
      | false =>
        rw [htag3, cond_false] at hstep
        cases htag2 : Nat.beq (Nat.land w 3) 2 with
        | true =>
          rw [htag2, cond_true] at hstep
          cases hr1 : checkFastRightR1 j j.m j.big (j.big * j.big) (j.big * j.big) (Nat.sub j.m 1)
              u (Nat.sub (j.m * j.m) (Nat.mul u u)) (Nat.shiftRight w 2) with
          | false => rw [hr1, cond_false] at hstep; contradiction
          | true => exact checkFastRightR1_sound hi hp hp2 hpow hfac hu hndk ho hz zt hn hbal hr1
        | false =>
          rw [htag2, cond_false] at hstep
          cases hd : checkFastDivP j.p (j.p * j.p) (Nat.sub (j.m * j.m) (Nat.mul u u)) with
          | false => rw [hd, cond_false] at hstep; contradiction
          | true => exact (checkFastDivP_sound hp hpow hfac hndk ho hz hn hbal hd).elim
  | false =>
    rw [hm0, cond_false] at h
    have hm1 : 1 ≤ qrMaskOf j.p := by
      have : qrMaskOf j.p ≠ 0 := fun e => Bool.false_ne_true (hm0.symm.trans (Nat.beq_eq.mpr e)); omega
    unfold runFastRightMask at h
    have hstep := natRec_true_of (k := u - base) (n := len) (by
      intro k; dsimp only
      cases Nat.beq (Nat.land (Nat.shiftRight bits (Nat.shiftLeft k 5)) 4294967295) 0 with
      | true =>
        simp only [cond_true]
        cases Nat.beq (Nat.mod (Nat.sub (j.m * j.m) (Nat.mul (Nat.add base k) (Nat.add base k))) j.p) 0 with
        | true => rfl
        | false => simp only [cond_false]; cases Nat.beq _ 0 <;> rfl
      | false =>
        simp only [cond_false]
        cases Nat.beq (Nat.land (Nat.land (Nat.shiftRight bits (Nat.shiftLeft k 5)) 4294967295) 3) 3 with
        | true => simp only [cond_true]; cases checkFastRightEmpty _ _ _ _ _ _ _ <;> rfl
        | false =>
          simp only [cond_false]
          cases Nat.beq (Nat.land (Nat.land (Nat.shiftRight bits (Nat.shiftLeft k 5)) 4294967295) 3) 2 with
          | true => simp only [cond_true]; cases checkFastRightR1 _ _ _ _ _ _ _ _ _ <;> rfl
          | false => simp only [cond_false]; cases checkFastDivP _ _ _ <;> rfl) (by omega) h
    dsimp only at hstep
    rw [hubase] at hstep
    set w := Nat.land (Nat.shiftRight bits (Nat.shiftLeft (u - base) 5)) 4294967295
    cases hw0 : Nat.beq w 0 with
    | true =>
      rw [hw0, cond_true] at hstep
      cases hem0 : Nat.beq (Nat.mod (Nat.sub (j.m * j.m) (Nat.mul u u)) j.p) 0 with
      | true => rw [hem0, cond_true] at hstep; contradiction
      | false =>
        rw [hem0, cond_false] at hstep
        cases hbit : Nat.beq (Nat.land (Nat.shiftRight (qrMaskOf j.p)
            (Nat.sub j.p (Nat.mod (Nat.sub (j.m * j.m) (Nat.mul u u)) j.p))) 1) 0 with
        | false => rw [hbit, cond_false] at hstep; contradiction
        | true =>
          have hndE : ¬ j.p ∣ j.m * j.m - u * u := fun hd => by
            have : Nat.beq (Nat.mod (Nat.sub (j.m * j.m) (Nat.mul u u)) j.p) 0 = true :=
              Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hd)
            rw [this] at hem0; contradiction
          have hEmod_pos : 0 < (j.m * j.m - u * u) % j.p := by
            have : (j.m * j.m - u * u) % j.p ≠ 0 := fun e => hndE (Nat.dvd_of_mod_eq_zero e); omega
          have hnr := qrMask_not_isSquare hm1 (by omega : j.p - (j.m * j.m - u * u) % j.p < j.p) (Nat.beq_eq.mp hbit)
          have hnE2 : ¬ j.p * j.p ∣ j.m * j.m - u * u := fun hd => hndE ((dvd_mul_right j.p j.p).trans hd)
          have ⟨hne2, v, _, _, _, _, _, hm⟩ := fast_block_match hp hpow hfac ho hz hn hnE2 hbal
          have hi1 : i = 1 := by have := ho.kind; omega
          subst i
          exact (odd_match_contra_nr hp hpD hndk hm (by simpa using hnr)).elim
    | false =>
      rw [hw0, cond_false] at hstep
      cases htag3 : Nat.beq (Nat.land w 3) 3 with
      | true =>
        rw [htag3, cond_true] at hstep
        cases he : checkFastRightEmpty j.m (j.big * j.big) (Nat.succ (Nat.sub j.m 1))
            (Nat.sub (Nat.sub (j.big * j.big) (Nat.sub j.m 1)) 1) u (Nat.sub (j.m * j.m) (Nat.mul u u)) (Nat.shiftRight w 2) with
        | false => rw [he, cond_false] at hstep; contradiction
        | true => exact (checkFastRightEmpty_sound hi hp hp2 hpow hfac hu hndk ho hz hn hbal he).elim
      | false =>
        rw [htag3, cond_false] at hstep
        cases htag2 : Nat.beq (Nat.land w 3) 2 with
        | true =>
          rw [htag2, cond_true] at hstep
          cases hr1 : checkFastRightR1 j j.m j.big (j.big * j.big) (j.big * j.big) (Nat.sub j.m 1)
              u (Nat.sub (j.m * j.m) (Nat.mul u u)) (Nat.shiftRight w 2) with
          | false => rw [hr1, cond_false] at hstep; contradiction
          | true => exact checkFastRightR1_sound hi hp hp2 hpow hfac hu hndk ho hz zt hn hbal hr1
        | false =>
          rw [htag2, cond_false] at hstep
          cases hd : checkFastDivP j.p (j.p * j.p) (Nat.sub (j.m * j.m) (Nat.mul u u)) with
          | false => rw [hd, cond_false] at hstep; contradiction
          | true => exact (checkFastDivP_sound hp hpow hfac hndk ho hz hn hbal hd).elim

theorem not_dvd_range {p base len u : ℕ} (_hp : 0 < p)
    (h1 : 1 ≤ base % p) (h2 : base % p + len ≤ p) (hlo : base ≤ u) (hhi : u < base + len) :
    ¬ p ∣ u := by
  intro hd
  have h0 : u % p = 0 := Nat.mod_eq_zero_of_dvd hd
  have hmod : u % p = base % p + (u - base) := by
    have hbe : u = p * (base / p) + (base % p + (u - base)) := by
      have := (Nat.div_add_mod base p).symm; omega
    conv_lhs => rw [hbe]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  omega

theorem scanLeftChunks_sound {j : Job} {g stop u y z : ℕ}
    (hp : j.p.Prime) (hpow : ∃ e, j.big = j.p ^ e) (hfac : j.p ∣ j.big)
    (hng : j.p ≠ 2 → 2 ≤ g ∧ g < j.p ∧ ¬ IsSquare (g : ZMod j.p))
    (hu : 0 < j.m * u) (ho : Bounds j 0 (j.big * u) y)
    (hz : 0 < z) (zt : z < j.t) (hn : ¬ j.p ∣ z)
    (z0 : 0 = 0 → j.big * u < z) (z1 : 0 = 1 → z < j.big * u)
    (hbal : Bal 0 (j.m * j.m + u * u) (j.big * j.big * (j.m * u * (j.m * u))) (y * y) (z * z)) :
    ∀ cs base, base ≤ u → u < stop →
      scanLeftChunks j j.m j.p (j.p * j.p) j.big (j.big * j.big) (j.big * j.big) (j.m * j.m)
        (Nat.sub j.m 1) g (j.p - g) (qrMaskOf j.p) stop base cs = true →
      Report j 0 (j.big * u) y z
  | [], base, hlo, hhi, h => by
    simp only [scanLeftChunks, Nat.beq_eq] at h; omega
  | .fast len bits :: cs, base, hlo, hhi, h => by
    simp only [scanLeftChunks, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨⟨hp2, hm1⟩, hb1⟩, hb2⟩, hrun⟩, hrest⟩ := h
    rcases lt_or_ge u (base + len) with hlt | hge
    · have hne2 : j.p ≠ 2 := fun e => by rw [Nat.beq_eq.mpr e] at hp2; contradiction
      have hndm : ¬ j.p ∣ j.m := fun hd => by
        change 1 ≤ j.m % j.p at hm1; rw [Nat.mod_eq_zero_of_dvd hd] at hm1; omega
      have hndu : ¬ j.p ∣ u := not_dvd_range hp.pos hb1 hb2 hlo hlt
      have hndk : ¬ j.p ∣ j.m * u := fun hd => (hp.dvd_mul.mp hd).elim hndm hndu
      exact runFastLeft_sound hp hne2 hpow hfac (hng hne2) hlo hlt hu hndk ho hz zt hn hbal hrun
    · exact scanLeftChunks_sound hp hpow hfac hng hu ho hz zt hn z0 z1 hbal cs (base + len) hge hhi hrest
  | .slow sh :: cs, base, hlo, hhi, h => by
    simp only [scanLeftChunks, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
    · exact descendCheck_sound hp hng hu ho hz zt hn z0 z1 17 j.big (j.m * j.m + base * base)
        hpow (dvd_refl j.big) hbal h.1
    · exact scanLeftChunks_sound hp hpow hfac hng hu ho hz zt hn z0 z1 hbal cs (base + 1) (by omega) hhi h.2

theorem scanRightChunks_sound {j : Job} {i g stop u y z : ℕ}
    (hi : i ≠ 0) (hp : j.p.Prime) (hpow : ∃ e, j.big = j.p ^ e) (hfac : j.p ∣ j.big)
    (hng : j.p ≠ 2 → 2 ≤ g ∧ g < j.p ∧ ¬ IsSquare (g : ZMod j.p))
    (hu : 0 < j.m * u) (ho : Bounds j i (j.big * u) y)
    (hz : 0 < z) (zt : z < j.t) (hn : ¬ j.p ∣ z)
    (z0 : i = 0 → j.big * u < z) (z1 : i = 1 → z < j.big * u)
    (hbal : Bal i (j.m * j.m - u * u) (j.big * j.big * (j.m * u * (j.m * u))) (y * y) (z * z)) :
    ∀ cs base, base ≤ u → u < stop →
      scanRightChunks j j.m j.p (j.p * j.p) j.big (j.big * j.big) (j.big * j.big) (j.m * j.m)
        (Nat.sub j.m 1) g (j.p - g) (qrMaskOf j.p) stop base cs = true →
      Report j i (j.big * u) y z
  | [], base, hlo, hhi, h => by
    simp only [scanRightChunks, Nat.beq_eq] at h; omega
  | .fast len bits :: cs, base, hlo, hhi, h => by
    simp only [scanRightChunks, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨⟨hp2, hm1⟩, hb1⟩, hb2⟩, hrun⟩, hrest⟩ := h
    rcases lt_or_ge u (base + len) with hlt | hge
    · have hne2 : j.p ≠ 2 := fun e => by rw [Nat.beq_eq.mpr e] at hp2; contradiction
      have hndm : ¬ j.p ∣ j.m := fun hd => by
        change 1 ≤ j.m % j.p at hm1; rw [Nat.mod_eq_zero_of_dvd hd] at hm1; omega
      have hndu : ¬ j.p ∣ u := not_dvd_range hp.pos hb1 hb2 hlo hlt
      have hndk : ¬ j.p ∣ j.m * u := fun hd => (hp.dvd_mul.mp hd).elim hndm hndu
      exact runFastRight_sound hi hp hne2 hpow hfac (hng hne2) hlo hlt hu hndk ho hz zt hn hbal hrun
    · exact scanRightChunks_sound hi hp hpow hfac hng hu ho hz zt hn z0 z1 hbal cs (base + len) hge hhi hrest
  | .slow sh :: cs, base, hlo, hhi, h => by
    simp only [scanRightChunks, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
    · have hbeq : Nat.beq i 0 = false := Bool.eq_false_iff.mpr fun e => hi (Nat.beq_eq.mp e)
      exact descendCheck_sound hp hng hu ho hz zt hn z0 z1 17 j.big (j.m * j.m - base * base)
        hpow (dvd_refl j.big) hbal (by rw [hbeq]; exact h.1)
    · exact scanRightChunks_sound hi hp hpow hfac hng hu ho hz zt hn z0 z1 hbal cs (base + 1) (by omega) hhi h.2

end Reciprocal79

namespace Reciprocal79

open OMA.S_oeis_a355814

def EqSq (t s a b : ℕ) : Prop :=
  (s*s+t*t)*(a*a*b*b) = (a*a+b*b)*(s*s*t*t)

structure Sol (t s a b : ℕ) : Prop where
  hs : 0 < s
  ha : 0 < a
  hb : 0 < b
  at' : a < t
  bt' : b < t
  eqn : EqSq t s a b

theorem clear_equation {t s a b : ℕ} (ht : 0 < t) (hs : 0 < s)
    (ha : 0 < a) (hb : 0 < b) :
    (1 : ℚ) / (s : ℚ) ^ 2 + 1 / (t : ℚ) ^ 2 = 1 / (a : ℚ) ^ 2 + 1 / (b : ℚ) ^ 2 ↔
      EqSq t s a b := by
  have hs' : (s : ℚ) ≠ 0 := by positivity
  have ht' : (t : ℚ) ≠ 0 := by positivity
  have ha' : (a : ℚ) ≠ 0 := by positivity
  have hb' : (b : ℚ) ≠ 0 := by positivity
  unfold EqSq
  field_simp
  norm_cast
  ring_nf

theorem Sol.swap {t s a b : ℕ} (h : Sol t s a b) : Sol t s b a := by
  refine ⟨h.hs, h.hb, h.ha, h.bt', h.at', ?_⟩
  have e := h.eqn
  unfold EqSq at e ⊢
  nlinarith only [e]

theorem Sol.small {t s a b : ℕ} (h : Sol t s a b) : s < a := by
  by_contra! he
  have hs := h.hs
  have ha := h.ha
  have h1 : a*a*(t*t)*(b*b) ≤ s*s*(t*t)*(b*b) := by gcongr
  have h2 : s*s*(b*b)*(a*a) < s*s*(t*t)*(a*a) := by
    gcongr <;> exact h.bt'
  have e := h.eqn
  unfold EqSq at e
  nlinarith only [e,h1,h2]

theorem Sol.dvd_lcm {t s a b : ℕ} (h : Sol t s a b) :
    t ∣ Nat.lcm s (Nat.lcm a b) := by
  let l := Nat.lcm s (Nat.lcm a b)
  have ds : s ∣ l := Nat.dvd_lcm_left _ _
  have da : a ∣ l := (Nat.dvd_lcm_left _ b).trans (Nat.dvd_lcm_right _ _)
  have db : b ∣ l := (Nat.dvd_lcm_right a _).trans (Nat.dvd_lcm_right _ _)
  have he : Bal 0 (s*s+t*t) (s*s*(t*t)) (a*a) (b*b) := by
    have e := h.eqn
    unfold EqSq at e
    change (s*s+t*t)*(a*a)*(b*b) = _ + _
    nlinarith only [e]
  have hd := bal_lcm he (Nat.mul_pos h.ha h.ha) (Nat.mul_pos h.hb h.hb)
    (Nat.mul_dvd_mul da da) (Nat.mul_dvd_mul db db)
  rw [Nat.add_mul] at hd
  have h0 : s*s*(t*t) ∣ t*t*(l*l) := by
    rw [Nat.mul_comm (s*s)]
    exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul ds ds)
  have h1 := Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos h.hs h.hs) ((Nat.dvd_add_left h0).mp hd)
  rw [← sq, ← sq] at h1
  exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp h1

theorem Sol.carries {t s a b p e : ℕ} (h : Sol t s a b)
    (hp : p.Prime) (hd : p^e ∣ t) : p^e ∣ s ∨ p^e ∣ a ∨ p^e ∣ b := by
  exact (block_in_side hp h.hs (Nat.lcm_pos h.ha h.hb) (hd.trans h.dvd_lcm)).imp_right
    (block_in_side hp h.ha h.hb)

def Route (i t x y z : ℕ) : Prop :=
  if i = 0 then Sol t x y z else if i = 1 then Sol t z x y else Sol t y x z

theorem Route.balance {i t x y z : ℕ} (hr : Route i t x y z) :
    Bal i (coeff t x i) (topSq t x) (y*y) (z*z) := by
  unfold Route at hr
  by_cases hi : i = 0
  · subst i
    rw [if_pos rfl] at hr
    have h := hr.eqn
    unfold EqSq at h
    change (t*t+x*x)*(y*y)*(z*z) = t*t*(x*x)*(y*y) + t*t*(x*x)*(z*z)
    nlinarith only [h]
  have he : Nat.beq i 0 = false := Bool.eq_false_iff.mpr (fun k => hi (Nat.beq_eq.mp k))
  simp only [hi, if_false, Bal, coeff, he, cond_false, topSq] at hr ⊢
  split_ifs at hr ⊢ <;>
    have hh := congrArg (fun n => n*(y*y)*(z*z))
      (Nat.sub_add_cancel (Nat.mul_self_le_mul_self hr.at'.le)) <;>
    have h := hr.eqn <;> unfold EqSq at h <;>
    first
    | change (t*t-x*x)*(y*y)*(z*z) + t*t*(x*x)*(z*z) = t*t*(x*x)*(y*y)
      nlinarith only [h,hh]
    | change (t*t-x*x)*(y*y)*(z*z) + t*t*(x*x)*(y*y) = t*t*(x*x)*(z*z)
      nlinarith only [h,hh]

theorem Route.reduce {i m u P y z : ℕ} (hp : 0 < P)
    (hr : Route i (m*P) (P*u) y z) :
    Bal i (coeff m u i) (P*P*(m*u*(m*u))) (y*y) (z*z) := by
  apply bal_scale (Nat.mul_pos hp hp)
  have he : P*P*coeff m u i = coeff (m*P) (P*u) i := by
    unfold coeff
    cases Nat.beq i 0
    · change P*P*(m*m-u*u) = m*P*(m*P)-P*u*(P*u)
      rw [Nat.mul_sub, Nat.mul_mul_mul_comm m P m P, Nat.mul_mul_mul_comm P u P u,
        Nat.mul_comm (m*m)]
    · change P*P*(m*m+u*u) = m*P*(m*P)+P*u*(P*u)
      ring
  have hc : P*P*(P*P*(m*u*(m*u))) = topSq (m*P) (P*u) := by
    change _ = m*P*(m*P)*(P*u*(P*u))
    ring
  rw [he,hc]
  exact hr.balance

structure Ready (j : Job) : Prop where
  prime : j.p.Prime
  fac : j.p ∣ j.big
  power : ∃ e : ℕ, j.big = j.p^e

theorem Ready.pos {j : Job} (r : Ready j) : 0 < j.big := by
  obtain ⟨e, he⟩ := r.power
  rw [he]
  exact Nat.pow_pos r.prime.pos

def Scanned (j : Job) (lo hi : ℕ) : Prop :=
  ∀ u : ℕ, lo ≤ u → u < hi → 0 < u → ∀ i y z : ℕ,
    Route i j.t (j.big*u) y z → Bounds j i (j.big*u) y →
    0 < z → z < j.t → ¬ j.p ∣ z →
    (i = 0 → j.big*u < z) → (i = 1 → z < j.big*u) →
    Report j i (j.big*u) y z

theorem Scanned.use {j : Job} {i x y z : ℕ} (h : Scanned j 1 j.m)
    (hd : j.big ∣ x) (hx : 0 < x) (hxt : x < j.t)
    (hr : Route i j.t x y z) (hb : Bounds j i x y)
    (hz : 0 < z) (hzt : z < j.t) (hn : ¬ j.p ∣ z)
    (z0 : i = 0 → x < z) (z1 : i = 1 → z < x) : Report j i x y z := by
  obtain ⟨u,rfl⟩ := hd
  have h1 := Nat.pos_of_mul_pos_left hx
  change j.big*u < j.m*j.big at hxt
  rw [Nat.mul_comm j.m] at hxt
  exact h u h1 (Nat.lt_of_mul_lt_mul_left hxt) h1 i y z hr hb hz hzt hn z0 z1

theorem left_report {j : Job} {s a b : ℕ}
    (h : Scanned j 1 j.m) (r : Sol j.t s a b) (hd : j.big ∣ s) (hn : ¬ j.p ∣ b) :
    known j a b = true :=
  h.use (i := 0) (y := a) hd r.hs (r.small.trans r.at') r
    ⟨by decide,r.ha,r.at',fun _ => r.small,by omega,by omega,by omega⟩
    r.hb r.bt' hn (fun _ => r.swap.small) (by omega)

theorem right_report {j : Job} {s a b : ℕ}
    (h : Scanned j 1 j.m) (r : Sol j.t s a b) (hd : j.big ∣ a)
    (hn : ¬ j.p ∣ s) (ho : j.big ∣ b → a ≤ b) : known j a b = true :=
  h.use (i := 1) (y := b) hd r.ha r.at' r
    ⟨by decide,r.hb,r.bt',by omega,fun _ => ho,by omega,by omega⟩
    r.hs (r.small.trans r.at') hn (by omega) (fun _ => r.small)

theorem mixed_report {j : Job} {s a b : ℕ}
    (h : Scanned j 1 j.m) (r : Sol j.t s a b) (hd : j.big ∣ a)
    (hn : ¬ j.p ∣ b) (hns : ¬ j.big ∣ s) : known j a b = true :=
  h.use (i := 2) (y := s) hd r.ha r.at' r
    ⟨by decide,r.hs,r.small.trans r.at',by omega,by omega,fun _ => r.small,fun _ => hns⟩
    r.hb r.bt' hn (by omega) (by omega)

theorem exhaustive {j : Job} {s a b : ℕ}
    (v : Ready j) (h : Scanned j 1 j.m) (r : Sol j.t s a b) :
    (j.p ∣ s ∧ j.p ∣ a ∧ j.p ∣ b) ∨ known j a b = true := by
  by_cases old : j.p ∣ s ∧ j.p ∣ a ∧ j.p ∣ b
  · exact .inl old
  right
  by_cases ds : j.big ∣ s
  · by_cases db : j.p ∣ b
    · exact known_symm (left_report h r.swap ds fun da => old ⟨v.fac.trans ds,da,db⟩)
    · exact left_report h r ds db
  have full : j.big ∣ a ∨ j.big ∣ b := by
    obtain ⟨e,he⟩ := v.power
    have hd : j.big ∣ j.t := dvd_mul_left _ _
    rw [he] at hd ds ⊢
    exact (r.carries v.prime hd).resolve_left ds
  by_cases sp : j.p ∣ s
  · rcases full with da | db
    · exact mixed_report h r da (fun d => old ⟨sp,v.fac.trans da,d⟩) ds
    · exact known_symm (mixed_report h r.swap db (fun d => old ⟨sp,d,v.fac.trans db⟩) ds)
  by_cases da : j.big ∣ a
  · by_cases db : j.big ∣ b
    · rcases le_total a b with hab | hba
      · exact right_report h r da sp (fun _ => hab)
      · exact known_symm (right_report h r.swap db sp (fun _ => hba))
    · exact right_report h r da sp (fun f => (db f).elim)
  exact known_symm (right_report h r.swap (full.resolve_left da) sp (fun f => (da f).elim))

noncomputable def solutions (t : ℕ) : Finset (ℕ × ℕ) := open Classical in
  (Finset.Ico 1 t ×ˢ Finset.Ico 1 t).filter (fun pq => IsSol t pq.1 pq.2)

theorem solution_iff {t a b : ℕ} : (a,b) ∈ solutions t ↔ ∃ s, Sol t s a b := by
  simp only [solutions, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨⟨ha,hat⟩,hb,hbt⟩,s,hs,e⟩
    exact ⟨s,hs,ha,hb,hat,hbt,(clear_equation (Nat.zero_lt_of_lt hat) hs ha hb).mp e⟩
  · rintro ⟨s,h⟩
    exact ⟨⟨⟨h.ha,h.at'⟩,h.hb,h.bt'⟩,s,h.hs,
      (clear_equation (h.ha.trans h.at') h.hs h.ha h.hb).mpr h.eqn⟩

theorem mul_sol {k t s a b : ℕ} (hk : 0 < k) :
    Sol (k*t) (k*s) (k*a) (k*b) ↔ Sol t s a b := by
  have eq : EqSq (k*t) (k*s) (k*a) (k*b) ↔ EqSq t s a b := by
    unfold EqSq
    rw [← Nat.mul_right_inj (show k^6 ≠ 0 from (Nat.pow_pos hk).ne')
      (b := (s*s+t*t)*(a*a*b*b)) (c := (a*a+b*b)*(s*s*t*t))]
    ring_nf
  constructor
  · intro h
    exact ⟨Nat.pos_of_mul_pos_left h.hs,Nat.pos_of_mul_pos_left h.ha,
      Nat.pos_of_mul_pos_left h.hb,Nat.lt_of_mul_lt_mul_left h.at',
      Nat.lt_of_mul_lt_mul_left h.bt',eq.mp h.eqn⟩
  · intro h
    exact ⟨Nat.mul_pos hk h.hs,Nat.mul_pos hk h.ha,Nat.mul_pos hk h.hb,
      Nat.mul_lt_mul_of_pos_left h.at' hk,Nat.mul_lt_mul_of_pos_left h.bt' hk,eq.mpr h.eqn⟩

def scale (k : ℕ) (ab : ℕ × ℕ) := (k*ab.1, k*ab.2)

theorem monotone_dvd {t v : ℕ} (hd : t ∣ v) (hv : 0 < v) :
    numSols t ≤ numSols v := by
  obtain ⟨k, hk⟩ := hd
  rw [Nat.mul_comm] at hk
  subst v
  have hp := Nat.pos_of_mul_pos_right hv
  change (solutions t).card ≤ (solutions (k*t)).card
  apply Finset.card_le_card_of_injOn (scale k)
  · rintro ⟨a,b⟩ h
    obtain ⟨s,hs⟩ := solution_iff.mp h
    exact solution_iff.mpr ⟨k*s, (mul_sol hp).mpr hs⟩
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp (congrArg Prod.fst h))
      (Nat.eq_of_mul_eq_mul_left hp (congrArg Prod.snd h))

theorem member_sound {w c n : ℕ} (h : member w c n = true) :
    ∃ k < n, item w k = c := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    change Bool.or (Nat.beq (item w n) c) (member w c n) = true at h
    rcases (Bool.or_eq_true _ _).mp h with h | h
    · exact ⟨_,Nat.lt_succ_self _,Nat.beq_eq.mp h⟩
    obtain ⟨k,hk,he⟩ := ih h
    exact ⟨k,Nat.lt_succ_of_lt hk,he⟩

def unpack (w : ℕ) : ℕ × ℕ := (w / 131072, w % 131072)

theorem unpack_pair {a b : ℕ} (hb : b < 131072) : unpack (pairCode a b) = (a,b) := by
  change ((131072*a+b)/131072, (131072*a+b)%131072) = (a,b)
  rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hb, Nat.mul_add_mod, Nat.mod_eq_of_lt hb,
    Nat.add_zero]

theorem increment {j : Job} (v : Ready j) (h : Scanned j 1 j.m) (ht : j.t ≤ 131072) :
    numSols j.t ≤ numSols (j.t/j.p) + j.count := by
  let old := solutions (j.t/j.p)
  let news := (Finset.range j.count).image (fun k => unpack (item j.pairs k))
  have hs : solutions j.t ⊆ old.image (scale j.p) ∪ news := by
    rintro ⟨a,b⟩ hab
    obtain ⟨s,r⟩ := solution_iff.mp hab
    rcases exhaustive v h r with ⟨⟨c,rfl⟩,⟨u,rfl⟩,⟨w,rfl⟩⟩ | hn
    · apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨(u,w),solution_iff.mpr ⟨c,?_⟩,rfl⟩
      apply (mul_sol v.prime.pos).mp
      have hd : j.p ∣ j.t := v.fac.trans (dvd_mul_left _ _)
      rwa [Nat.mul_div_cancel' hd]
    · apply Finset.mem_union_right
      obtain ⟨k,hk,he⟩ := member_sound ((Bool.and_eq_true _ _).mp hn).1
      exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hk,by
        rw [he,unpack_pair (lt_of_lt_of_le r.bt' ht)]⟩
  refine (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans ?_)
  exact Nat.add_le_add Finset.card_image_le (Finset.card_image_le.trans
    (Finset.card_range j.count).le)

def digit (w k i : ℕ) :=
  Nat.land (Nat.shiftRight w (Nat.add (Nat.mul 51 k) i)) 131071

def point (w k : ℕ) := (digit w k 17, digit w k 0)
def label (p : ℕ × ℕ) := pairCode p.1 p.2

def checkSol (t s a b : ℕ) :=
  Nat.ble 1 s && Nat.ble 1 a && Nat.ble 1 b &&
    Nat.ble (Nat.succ a) t && Nat.ble (Nat.succ b) t &&
    Nat.beq ((s*s+t*t)*(a*a*b*b)) ((a*a+b*b)*(s*s*t*t))

def checkEntry (t w k : ℕ) :=
  let v := point w k
  checkSol t (digit w k 34) v.1 v.2 &&
    (Nat.beq k 0 || Nat.ble (Nat.succ (label (point w (Nat.sub k 1)))) (label v))

def lower (t w : ℕ) : ℕ → Bool :=
  Nat.rec true fun k r => Bool.and (checkEntry t w k) r

theorem lower_bound {t w n : ℕ} (h : lower t w n = true) : n ≤ numSols t := by
  have he (k : ℕ) (hk : k < n) := (Bool.and_eq_true _ _).mp
    (andRec (f := checkEntry t w) hk h)
  have hlt (i k : ℕ) (hik : i < k) (hk : k < n) :
      label (point w i) < label (point w k) := by
    induction k with
    | zero => omega
    | succ k ih =>
      have hs : label (point w k) < label (point w (k+1)) := by
        have hp := (he (k+1) hk).2
        rcases (Bool.or_eq_true _ _).mp hp with h0 | h1
        · exact False.elim (Nat.succ_ne_zero _ (Nat.beq_eq.mp h0))
        · exact Nat.ble_eq.mp h1
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hik) with rfl | hi
      · exact hs
      · exact (ih hi (by omega)).trans hs
  change n ≤ (solutions t).card
  rw [← Finset.card_range n]
  apply Finset.card_le_card_of_injOn (point w)
  · intro k hk
    have hm := (he k (Finset.mem_range.mp hk)).1
    simp only [checkSol, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hm
    exact solution_iff.mpr ⟨digit w k 34,hm.1.1.1.1.1,hm.1.1.1.1.2,
      hm.1.1.1.2,hm.1.1.2,hm.1.2,hm.2⟩
  · intro i hi k hk e
    rcases lt_trichotomy i k with h1 | h1 | h1
    · exact (ne_of_lt (hlt i k h1 (Finset.mem_range.mp hk)) (congrArg label e)).elim
    · exact h1
    · exact (ne_of_lt (hlt k i h1 (Finset.mem_range.mp hi)) (congrArg label e.symm)).elim

def target (L i : ℕ) := Nat.land (Nat.shiftRight L (Nat.mul 24 i)) 131071
def cap (L i : ℕ) := Nat.land (Nat.shiftRight L (Nat.add (Nat.mul 24 i) 17)) 127
def Through (L i : ℕ) : Prop := ∀ k ≤ i, numSols (target L k) ≤ cap L k
def Interval (L a b : ℕ) : Prop := Through L a → Through L b

theorem Interval.thenDo {L a b c : ℕ} (h : Interval L a b) (g : Interval L b c) :
    Interval L a c := fun s => g (h s)

structure Packet where
  j : Job
  parent : ℕ
  exponent : ℕ
  nrg : ℕ
  l : List Chunk
  r : List Chunk
  deriving Lean.ToExpr

def generate (L i : ℕ) (d : ℕ × ℕ × ℕ × ℕ) : Packet :=
  let (a,p,e,w) := d
  let P := p^e
  let j : Job := ⟨target L (i+1)/P, p, P, cap L (i+1) - cap L a, w⟩
  let sqTbl := makeSqTbl p
  let g := findNonRes p sqTbl
  ⟨j, a, e, g, makeChunks j g sqTbl true 1 j.m, makeChunks j g sqTbl false 1 j.m⟩

def generateList (L : ℕ) : ℕ → List (ℕ × ℕ × ℕ × ℕ) → List Packet
  | _, [] => []
  | i, d::ds => generate L i d :: generateList L (i+1) ds

def header (L i : ℕ) (w : Packet) : Bool :=
  let j := w.j
  primeTest j.p && Nat.beq (Nat.mod j.big j.p) 0 &&
    Nat.beq j.big (Nat.pow j.p w.exponent) && Nat.ble j.p 131072 &&
    (Nat.beq j.p 2 ||
      (Nat.ble 2 w.nrg && Nat.ble (Nat.succ w.nrg) j.p &&
        Nat.beq (powModAux j.p 17 w.nrg (Nat.shiftRight (Nat.sub j.p 1) 1) 1) (Nat.sub j.p 1))) &&
    Nat.beq (target L (i+1)) j.t && Nat.ble j.t 131072 &&
    Nat.ble w.parent i && Nat.beq (target L w.parent) (Nat.div j.t j.p) &&
    Nat.ble (Nat.add (cap L w.parent) j.count) (cap L (i+1))

def sweep (w : Packet) : Bool :=
  let j := w.j
  let m := j.m
  let p := j.p
  let p2 := Nat.mul p p
  let big := j.big
  let B2 := Nat.mul big big
  let m2 := Nat.mul m m
  let hi := Nat.sub m 1
  let g := w.nrg
  let gNeg := Nat.sub p g
  let mask := qrMaskOf p
  scanLeftChunks j m p p2 big B2 B2 m2 hi g gNeg mask m 1 w.l &&
    scanRightChunks j m p p2 big B2 B2 m2 hi g gNeg mask m 1 w.r

theorem sweep_sound {w : Packet}
    (v : Ready w.j) (hng : w.j.p ≠ 2 → 2 ≤ w.nrg ∧ w.nrg < w.j.p ∧ ¬ IsSquare (w.nrg : ZMod w.j.p))
    (hs : sweep w = true) : Scanned w.j 1 w.j.m := by
  simp only [sweep, Bool.and_eq_true] at hs
  intro u hu1 hum hup i y z route bound hz hzt hnd z0 z1
  have hmp : 0 < w.j.m := Nat.pos_of_mul_pos_right (show 0 < w.j.m * w.j.big from hz.trans hzt)
  have hred := Route.reduce v.pos route
  by_cases hi0 : i = 0
  · subst i
    have hbal : Bal 0 (w.j.m * w.j.m + u * u)
        (w.j.big * w.j.big * (w.j.m * u * (w.j.m * u))) (y * y) (z * z) := by
      simp only [coeff, show Nat.beq 0 0 = true from rfl, cond_true] at hred; exact hred
    exact scanLeftChunks_sound v.prime v.power v.fac hng (Nat.mul_pos hmp hup) bound
      hz hzt hnd z0 z1 hbal w.l 1 hu1 hum hs.1
  · have hbeq : Nat.beq i 0 = false := Bool.eq_false_iff.mpr fun e => hi0 (Nat.beq_eq.mp e)
    have hbal : Bal i (w.j.m * w.j.m - u * u)
        (w.j.big * w.j.big * (w.j.m * u * (w.j.m * u))) (y * y) (z * z) := by
      simp only [coeff, hbeq, cond_false] at hred; exact hred
    exact scanRightChunks_sound hi0 v.prime v.power v.fac hng (Nat.mul_pos hmp hup) bound
      hz hzt hnd z0 z1 hbal w.r 1 hu1 hum hs.2

theorem extend {L i : ℕ} {w : Packet} (h : header L i w = true)
    (hs : sweep w = true) : Interval L i (i+1) := by
  simp only [header, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hd⟩, he⟩, hpl⟩, hnr⟩, htg⟩, hl⟩, hi⟩, hq⟩, hb⟩ := h
  have hprime := primeTest_sound hp
  have v : Ready w.j := ⟨hprime, Nat.dvd_of_mod_eq_zero hd, _, he⟩
  have hng : w.j.p ≠ 2 → 2 ≤ w.nrg ∧ w.nrg < w.j.p ∧ ¬ IsSquare (w.nrg : ZMod w.j.p) := by
    intro hne2
    rcases (Bool.or_eq_true _ _).mp hnr with h2 | hrest
    · exact (hne2 (Nat.beq_eq.mp h2)).elim
    · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hrest
      exact ⟨hrest.1.1, hrest.1.2, nrGen_not_isSquare hprime hne2 hpl hrest.1.1 hrest.1.2 hrest.2⟩
  intro old k hk
  rcases Nat.eq_or_lt_of_le hk with rfl | hlt
  · rw [htg]
    have hpa := old _ hi
    rw [hq] at hpa
    exact (increment v (sweep_sound v hng hs) hl).trans ((Nat.add_le_add hpa (Nat.le_refl w.j.count)).trans hb)
  · exact old k (Nat.le_of_lt_succ hlt)

def batch (L stop : ℕ) : ℕ → List Packet → Bool
  | i, [] => Nat.beq i stop
  | i, w::ws => header L i w && sweep w && batch L stop (i+1) ws

theorem verify {L a b : ℕ} (ws : List Packet) (h : batch L b a ws = true) : Interval L a b := by
  induction ws generalizing a with
  | nil =>
    have e : a = b := Nat.beq_eq.mp h
    subst b
    exact fun v => v
  | cons w ws ih =>
    simp only [batch, Bool.and_eq_true] at h
    exact (extend h.1.1 h.1.2).thenDo (ih h.2)

theorem at_one : numSols 1 = 0 := by
  simp [numSols]

theorem start {L : ℕ} (h : target L 0 = 1) : Through L 0 := by
  intro k hk
  have hk' : k = 0 := by omega
  rw [hk',h,at_one]
  exact Nat.zero_le _

def exclude (L n refs : ℕ) (high : List (ℕ × ℕ)) (k : ℕ) :=
  let t := Nat.mul 35 k
  let i := at16 refs k
  bif Nat.beq i 0 then
    lower t ((high.find? fun z => Nat.beq z.1 k).getD (0,0)).2 80
  else
    Nat.ble i n && Nat.ble 1 (target L i) &&
      Nat.beq (Nat.mod (target L i) t) 0 && Nat.ble (cap L i) 78

def excludes (L n refs : ℕ) (high : List (ℕ × ℕ)) (m : ℕ) : Bool :=
  Nat.rec true (fun k r => Bool.and (exclude L n refs high (k+1)) r) m

theorem no_exact {L n refs : ℕ} {high : List (ℕ × ℕ)} {m : ℕ}
    (h : Through L n) (he : excludes L n refs high m = true) (k : ℕ) (hk : 0 < k)
    (hkm : k ≤ m) : numSols (35*k) ≠ 79 := by
  have hx := andRec (k := k-1) (n := m) (f := fun i => exclude L n refs high (i+1))
    (by omega) he
  rw [Nat.sub_add_cancel hk] at hx
  unfold exclude at hx
  cases hc : Nat.beq (at16 refs k) 0 with
  | true =>
    simp only [hc,cond_true] at hx
    have hl : 80 ≤ numSols (35*k) := lower_bound hx
    omega
  | false =>
    simp only [hc,cond_false,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at hx
    have hu : numSols (35*k) ≤ 78 :=
      (monotone_dvd (Nat.dvd_of_mod_eq_zero hx.1.2) hx.1.1.2).trans ((h _ hx.1.1.1).trans hx.2)
    omega

theorem refute (hw : numSols 111384 = 79)
    (hh : ∀ k, 0 < k → k ≤ 3182 → numSols (35*k) ≠ 79) :
    ¬ (∀ n t : ℕ, Odd n → IsLeast {u : ℕ | 1 ≤ u ∧ numSols u = n} t → 35 ∣ t) := by
  classical
  intro h
  have ex : ∃ t : ℕ, 1 ≤ t ∧ numSols t = 79 := ⟨111384,by decide,hw⟩
  obtain ⟨k,hk⟩ := h 79 (Nat.find ex) ⟨39,rfl⟩ (Nat.isLeast_find ex)
  have hm : Nat.find ex ≤ 111384 := Nat.find_min' ex ⟨by decide,hw⟩
  have hs := Nat.find_spec ex
  rw [hk] at hs hm
  exact hh k (by omega) (by omega) hs.2

end Reciprocal79

namespace Reciprocal79
open OMA.S_oeis_a355814

def ledger : ℕ := 0x1318002fa4004f3b00335e00128c0026d2009789c06eec40776260476f805706803f81004a9d801ef50032af002669001246008ac4e07f20c0839d705e76204b32404b92807313a03f4c804e83407329803eb7c05ae3805f48204a4ec03ec0804309c82b8eac1e7a802e578032dac02634801223001bacc08b73e09b1c60639fa08af0a096aaa07adf206a90605ef960772de05e93a8577ca05396e0738e203ec9407b58885f50e036fdc04b66c03ea6402b0f404336143b43c06694c02778402b9b404ae5b05add7c5a71c04641a0377ed04b71243e6040563b10072b014f4c3a3e58982a84e442276062f6182a2bc0261a401211801a3d402b4190339a281b11709b38d09fb3189716e88ed54882fb045b37b88a6c4863188c8eb47886bff48e7ff867795857539c66a26c7ea7586bac3462483062bb087a55503efb9077a5186ae2686386787b7afc533d302f6030355310671d784f94b04fa4d25731286b6c382f83997378865f9398832a983722f053905043a748871fee6afca85704504f02662b85607af3a24baeaa46f2d04f0d103e49d45238e013a8604e4a60478d08335bd03f1a303383303734701f6b205363781b59a0325320133f603230203e13b01336a047afe53664a0232520436d73130ae0466ebe1302203e313826e7e0271f1c0ee88f532cc81f14db0663ab2a2c4c2f08b02a675c4b71b02a4c902e20d01208c00777280755cc2391f42769c22e1d88262df01f0bf826f12c2615e01e0d203252082b339e1a36b06787049aea9c9d6a9483953c9332cc7339c56f56e44b61484f5eaf86eff15f9f1470f1b84daba83ba88366cb07570e2876cc8882d12e969ff65b47086ae9ca4ae4984b9c584f14b85b1b0286875a6364d65f5ce8578c364f74f8517d72667d826f753e2f6bac4a36242b640433a8ec5f4feb5e3ffc2f4d0c468c4657474e4345643799bf633bd2765ffa6724da42ede423574d471c3d372f8427412724fe4c33082403ab3f3539e82350543af8d44f2c3c638fe7472eb25651361afeb55f112a271b4822ed582360bc46e4de19a7d423818c1fb2c43e471842241847874a6edff2522aa80f65a822de081b4938135f182ada341395c8338c7c335afe433d761f67d81b51f82f85a612ee701b4b680eea1017b008279884133e483ee03812e150138f382b84d43b5ca227844812dcf03a37c8423c28136e6817240813674c1f5d743e8ff7134d981742a81f49c41b10581721d8475261313a742f04dc3e79d11b01081aeb283322641ee754130338334adc0eef881ae8f816dbd85329c60e4d851f72c82f45f022813313a0b81a375f17add82e18103e1c7032f7301b03c40621395f0a9a579fe638199852e1962209d81ee86c3256223224ea3a25300fa60d0b195e2632502a29901e396c1315d0431544030059131e902233ae132bb01b30101764901f5c5c134a500f4ef60f7a700f57701726c41787901baef0172d7717a1d00fa630176d500f8bf01e264826189c2222740635981a10681f77fa1b3c18138ad80f66e31e06901a0ec412ef42263d86160af00e046006445c777f7f5b25435bac9d738d71792e2676aff5810fef3b51b26effaa6b2fed8ee6195b98ca471dbe4f08f6576fe967012b4b667a4b59e64d40be4b374f5b946a4f888543b04e2d6cc45ba3976ef5465da7025335422fa04f5b9a912aeefc2f85ec2a4e342f900a5705ae738a926f65ee272d544b4a9633807427421c2b0d9c534dde1b4a2d3f57fc4f17ba3f71f62720342baa043128ae3b621a03484333158a4f070c277d2c373eb14b11b61f10c12d88622fa81a230b03239b864e4ffb238fc42561254b840232f9c94ade9442f40b13725f1794d31b9e4203a1442adc6407925d07999c2378cc0f8afb1ba67613a4690b8a4c1f7c3726dc1e37ae1e0b2a0c1f96bd1366112f237c0382a40f74d52fa3743e43ad0f73540f2494130c3e0f8dda3245ba27b1ac277b651307522331b43ae3a3274e240b93520fa32e0fa0fe0f6a4e0b19a40b9d932afd7a17ab1c3b3ed413142c179c352746131b97b21af88e0f6d0a23930c1ef6a427774b1f6ef40b54b41efc3f07093c1380ba0f4889176afd0f62ec24eb6e16eeb617546e2702ac17088d1b2129131abc135e461b30561752ca033dbc1b32631344061b0de21e4dee0ef6ea0b2e6c0b2b6a0ef35c3e35520f239f1adb063e1b1217233607414a175b670fb0940717740ee2f40b37090b0fcc1b12ce070d794e1ffe0d3ddf0b06170fa12107007c0ef75323976c12fa320f25f21af1fe06e9841ae12d36889506e1dc16d9cb23295d1a54e74629d63a2d1e226b0d3a2ffd1f18461a2e7c24ebd72efcee1a726f17072f060b1322f4743615542f51261e120c1334fc22f8251633f4362ec21e238c2a289b0b5b440f66340f769c264f4c1a3ee4137c1416e79a1716163a389a0b9ce417388a1742621854c40bad4c1756121f6eae235a951f739a06ea791b912213825e179afa13a9be27437a221e1416e0c4179f5a177ddb02557313848e0f70751a31c41f55a913342a122b11122a1c161f2c0afe922305452225bc0edd1312e3c61a2f941232dc1a0c08220e380ee40c0a19d70af7bc22e70e0f0b6c0f25ac07019407467c0b28f4071bd4076ddc0b11fc075a2c07395c0e3c4b138b1e0777b433639b0a283207af7c0b8b64079bcc073ca40f433407746c0b881c0a0b7c0b7e4407a5a41989110e03480607a80e21e8161275161fb81204ec27b1f21a12980744b51214c81328220f228706de2b1e4b321eed120b6bf20f214c075ab80b709806f3e8072ef81e0c4e0af848077b8806d9a80791680b407807b2380a47c7077db80782180f542807a97806e6c807335807a2e8076a08074fc80788a806fa780b97f806fed8071fa8079e880719180705680712880735880b28680756580b07980726380233451a07620a08340e2fda0a0578060dac0e02301001f8614c5d4b737722dccd2b2abb290b491b78a923a2391d92a33351031381af1370bb1d76332168413badfb2368cd1f85833111931b46592f5d0b1b24711b351f3b48cf27314b11af9f2e3aa73339a22301b72f9ece1f1e271fb30a2f256619137d1ee1ff3320571382c72b16391395a54701fd1ef1953783761b5b8a236c5b137e211af5d22ada112ee8b207a1ad1f918b1f6c7e26f22116ec632d451e1b9d0718e91b138e662b3f83174f191b54fa1ba446278e890b748f159db61f7c5a1f6e451b74b2271de1036db90f47da1b344d2343571767060338f30f41d627a955136e221b9b6307600d0333352f718d07616b237fa20f593707a9e10f35ce2745411327b91b47b70adf8913af362358ce1f2bd30f2fca034b8b0321fb06db6f1ba55e19a53b139a6e1f4d520b8d2b0f81d21701da1b23c22a271a2f853d13767907167f1b730e2b495b0b7a071f6f3a253c5e1b7a930b7b42170e6e1b27960f70de0b646d0330331f1a991f653f1f7c7d3c3c6e0f5c160f5d511f53561753bf1b0bb206ff870b3cea13270a0b4a0a1740551f3a970b1bb1131b8e0b409b1eda9d16e5471732861b377212fa9b2118d2172e490b0e050af9a60af42e0b135a0f23e50aee4d1edb920edf66131a531b13370afd9d0f124226f65e2b037e0eed9e42332202e2d11b0a310ae0e726fc620af98312f2ad1aef1f16da7a1791ae22ee2a06e5011b3a5103823b07b21537193b0b89570b53e21a3926177dfe138a060fa21607446f139c123d88cb036ca103781d2622dd038f1507abcb224be107b1891e51591718f50e5415022ee52a3296063e35163b561a3b790398a712368d123782078b410a26f70e34a31a30cf0c3f9302e7bd09630f162f2b070ca70640420304730b3add1a1aa9122c060320110912ab071d0f2a14eb0e3aca1331910b35ab0b4e471e0d891e255316f7df03567b06245e0741f9220fff02f31616380e076f170773310efe2912208a0762c90387b306fabe0e1f95078bcd07981b07063a07940103b0b71a168f071d32030a0e0321060b37fe034b220e173e1618e2072c8227b2a1073fa607569e037ce603716a07aad6036d96035a720793de0e150e0779122a0aaa1e27a603b27e1b7656142a621a11c606217f060e5b161f721a23af1a0df21a09060e26250e0992032c5f0a089d0a05be0203d4038a2916deda0b06c60707de160f0a0710121358f10ee45207597d0aec860af4ba0730e2033916184e9d0305220b19c703365a077ab603abee07497e0f149503207a0372820b288b0346c206deb7070d5603572a03a93207679203a3ba0b802e03b16602f77612ed7b0382ea06dc410f699f035f5e0ee5f6033e8e0b5c390b59c3036fc607175106eb050390960f4d750b26150b126506f267077ead0b3c3b0734d9120f96131eb3079eab0b439d07ad6f07aaf90754d7074aff0b860f07b25b06f4dd0779c11368870703a12212de07812307974906f6c70a06040640f107ab620e3a1b07a18a0745aa0757b60776e2077f16077a2a0f9956076b6607ad0607595a07681e071e4a073f1a07618e076332078f7e0700c2072d0e077bce0ede4e079c9e074f8206fbd606ff1e0770520748f2039dfc0736e60b88ee07267e03a48c073a2e12071c0b1ca606e68202111707147203942407040a0721920792c60b31fa03ae64038d9406e33a070f8606dcaa03a02c0e0c9403965403a6bc0383bc062c6f0390dc07591406f05a06e826039ab40379e403893403700c03758403697c03723c034f3c0327dc03651c035fa4037f5c0a25990361d403410403686403528403479403444c035e8c033844034bf4033b8c0348ac03516c03309c0e094c060a640333e4031e0403372c0710e402f9ec032b24030a5402eccc02e63c0a0627031cec02dfac02ebb4030c8403165c02f01403131402fd340305f402fc1c02f24402ff6402db4c06f58c02e5241202760603b106041a0601a40602bc020a410206d60a21160601180400a80fb02b13a83d0f56c11b98610bac111390730f507707ab850b1b25039b1d0b15f30efd571380970b43e316f8b10f3d9907ae871ba3dd070b8f0b993303ad290379350f549107a16713310513065d10eabf0aef651f8fa10f60df0387f9077b1f0b3565038dfd0389e3073795035fc712fbf903779107669d1ce1731b71470755ef134915075adb1767291317dd074ed30529170f144f0f4ab91752ed1739390f077502f1090ae7312334930f04ff032ceb232a7513216f0f19810b1bf70af86b1f0c1b1cedc11309a516f1db03028912e58d06fa0f12df4306e0a11ae9ed0b6355178f5b0b9bef13aecd0b2589163bbf03800b162c290749e713544b0b63e10b69131435750b830d0b883f0fa76b0b97d5023a610d06a307b1cf201e370b272d0638771330790e138d133e6b1343110f5ef50f5a4f032e03136ce7137ad91392170f84250fa0090fa4af1a338b2619910232b91221c50e28e102fccb063719162369062cfb02e5d31e2b9d02e8d5121c9302e1b906f70d06f37f1a22970e2e9f0f0c610b08d30721b502292708273d0728d103337b1a0a1e03170b0b570706122f075e23073e250353790e1045078c590341b30793750361b1077705039e1f03a8c90797030206b3060a8703ac570ae015072b470f042d0ae3170604c90af523070d330afb270202df0f2241071f3f0201ea06ec1d0b797b133d53075e690728450fa69907a0950b10350b948d0f4f5f076a710755630b676f07828107586507978f078b8707a99b03ac7a03a78e03b0da03ad9203afc203a5ea03972603a2a203aa4a03a8a603a072039582039d2a03983e0394f60399e203851a03969a038ef203923a1206f90386be038cc203897a0387d6037e8a038d4e038baa0e0b9f0381460386320369360375ca03799e03644a03742603776e036ada0362a60368aa0363be035dba03523e036102036562034bae0360760790ff039e6503509a120be503500e0e0fb9035d2e035586035842035ed203876d03adb5039dd9034cc603a42303ae4103579303a7f7037449034e01034866034e6a020cb7036e8b039c7b0342850ae6a5035f3b037fc50392e90340320309190301710346360364f90342ee030ced032b8d03a6df032f610344920334b603316e033cc7034c170351d503a7b103a2c5037bf1036ab7039ad70ae4bb02fbb303186903aa2707805103846b03a1f3033b4603af13039677030ed70386e103932f0329a3038e4306f5f50208e3033e02060cfd02f0370333120325cf039f7d033aba03035b02db290381f50378ef0398ed072f3e039ef103a5c70775a703a30b038c9f03af5903293a0322aa0390b90313e602defd032bf6036053032d9a032ade032a52039979037d0903221e03955f0391450a087a03a7250374030367b50361f7036bcf0784f7038a6f031f62034bd1036959031a7603172e030efa03244e0316a203109e031c1a035f81031ed6073867035ddd036a2b0380dd0607850371d30346e50386550375ed03581f0319ea034fa5034ce9037cc30365850350bd02fb4a0314fe030cca033c8103642703098203540503551d035333034ca3034771033f3d03003603086a035bf303518f0e07ee0342cb03179703014e030b260338210334070330bf0357d9072c1903367d02fae10302f2031e6d0332ef033b690327ff030496031823033b23032ed502f91a07121f02f0e602fe060309eb033d0d0326a102e93e02f28a02f8020305d10314090e055502f56902f17202ebfa06e65f032a2f02fefb07031502e2ae032ca50e096f0315ad031fcb031b6b032f1b030f6302efce031f8503095f0326e702e07e0322cd02eae2030bd502f14f02ea5602ed35030f1d06ee9302dd360307bb02e10a02e56a030e4b0302cf02f8f702e22202e24502fde302f68102fd1102e96102f5af0306e902f33902ddc202d9ee02fb6d02f0c302eca902e05b02dde502ea330a07cb02e6eb02e4750a03020e064a0a048312038e02036b02020d0605320a04a602015e02171b0600d206013b02008c00005400003c03b14303b2e703b0fd03b07103ace303aab303aa6d03a90f03a58103a4f503a65303a35103a0db03a27f039f37039fc3039d4d039cc1039ba9039a4b039a050394470393bb0395190396310395eb0391d103902d038ecf038db7038ab5038ce5038c1303899d03872703869b0385c90383530384b10383df03816902073f037f39037ef3037d95037bab037e67037d4f037a4d0378630377d70376bf03751b0375610373bd0372eb0371010372190372a503702f036fa3036ed1036dff036d2d036c15036f5d036b890369e5036b430366570367fb0365cb0364b303628316050f03609903623d035c7f035d97035a09035cc50358ab035bad035b210356350352a703503103521b034dbb035149034d2f034e8d034b45034a730349a103472b0347fd0344fb03469f0345cd03458703423f033ef7034429033fc90340e103416d03400f0200f5033bf5033baf0338ad0337db03397f033a0b0335f10336370336c30331d70333c1032e8f03321d0332a9032fa7032dbd02066d032d310327730329e9031d9b03265b03231303242b0324b70323590324fd0320e303209d031ef9031adf031d55031c83031cc90318af031a0d0316c50313c303156703114d03107b0315210312f10311070311d9030e91030fa9030dbf030a77030801030847030abd0304b903058b0303e703001303024303009f0300e502ffcd02ff4102fe6f02f63b0205e102fc8502fa5502f79902f93d02f49702f3c502f2f302f45102efab02f07d02eed902eb4b02ee0702e9a702ecef02eb9102e77702e84902e80302e28b02dbfb02059b02e42f02e35d02e3e902dfcf02dd9f02de7102dd5902dbb502dc8702da5702dae302043d0e03f70a03250200af0602990a02530201c706018102006902004600001e00001400000c02002300000f00000a000004000006000005000003000002000001
abbrev Zone := Interval ledger

set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 200000 in
theorem check0 : Zone 0 921 := by
  have cert0 : Zone 0 16 := verify (eval% generateList ledger 0 [
      (0,2,1,0x0),
      (0,3,1,0x0),
      (0,5,1,0x0),
      (1,3,1,0x0),
      (1,2,2,0x0),
      (1,5,1,0x0),
      (2,5,1,0x0),
      (3,7,1,0xe0007),
      (4,2,2,0x0),
      (5,5,1,0x0),
      (4,5,1,0x0),
      (6,7,1,0x1c000e),
      (7,7,1,0x2a0015),
      (8,11,1,0x4d00134009a009a),
      (8,13,1,0x0),
      (8,17,1,0xb2803b801dc0165006e8016c00b600dd)]) (by decide +kernel)
  have cert16 : Zone 16 32 := verify (eval% generateList ledger 16 [
      (8,19,1,0x6900214010a00d2),
      (8,5,2,0x0),
      (8,23,1,0x11f80578030e007700af008fc00ee0187),
      (8,29,1,0x16a80af005aa0261015e00b5404c202d5006580230011800cb),
      (8,31,1,0x0),
      (8,1601,1,0x0),
      (8,1597,1,0x0),
      (8,1613,1,0x0),
      (8,1607,1,0x0),
      (8,1619,1,0x0),
      (8,1627,1,0x0),
      (8,1621,1,0x0),
      (8,1637,1,0x0),
      (8,1667,1,0x0),
      (8,1663,1,0x0),
      (8,1669,1,0x0)]) (by decide +kernel)
  have cert32 : Zone 32 48 := verify (eval% generateList ledger 32 [
      (8,41,1,0x0),
      (8,1609,1,0x0),
      (8,1657,1,0x0),
      (8,1697,1,0x0),
      (8,1699,1,0x0),
      (8,1693,1,0x0),
      (8,1723,1,0x0),
      (8,1733,1,0x0),
      (8,1709,1,0x0),
      (8,1741,1,0x0),
      (8,1721,1,0x0),
      (8,1747,1,0x0),
      (8,1759,1,0x0),
      (8,1753,1,0x0),
      (8,1787,1,0x0),
      (8,1777,1,0x0)]) (by decide +kernel)
  have cert48 : Zone 48 64 := verify (eval% generateList ledger 48 [
      (8,1783,1,0x0),
      (8,1789,1,0x0),
      (8,1823,1,0x0),
      (8,1811,1,0x0),
      (8,1831,1,0x0),
      (8,1847,1,0x0),
      (8,43,1,0x0),
      (8,1801,1,0x0),
      (8,1861,1,0x0),
      (8,1867,1,0x0),
      (8,1871,1,0x0),
      (8,1879,1,0x0),
      (8,1877,1,0x0),
      (8,1889,1,0x0),
      (8,1873,1,0x0),
      (8,1901,1,0x0)]) (by decide +kernel)
  have cert64 : Zone 64 80 := verify (eval% generateList ledger 64 [
      (8,1913,1,0x0),
      (8,1907,1,0x0),
      (8,1951,1,0x0),
      (8,1933,1,0x0),
      (8,1931,1,0x0),
      (8,1949,1,0x0),
      (8,1973,1,0x0),
      (8,1987,1,0x0),
      (8,1979,1,0x0),
      (8,2003,1,0x0),
      (8,1997,1,0x0),
      (8,2011,1,0x0),
      (8,2027,1,0x0),
      (8,1993,1,0x0),
      (8,1999,1,0x0),
      (8,2029,1,0x0)]) (by decide +kernel)
  have cert80 : Zone 80 96 := verify (eval% generateList ledger 80 [
      (8,2017,1,0x0),
      (8,2039,1,0x0),
      (8,2063,1,0x0),
      (8,2053,1,0x0),
      (8,2083,1,0x0),
      (8,2081,1,0x0),
      (8,2087,1,0x0),
      (8,2069,1,0x0),
      (8,2099,1,0x0),
      (8,2111,1,0x0),
      (8,2113,1,0x0),
      (8,2143,1,0x0),
      (8,2131,1,0x0),
      (8,2141,1,0x0),
      (8,2137,1,0x0),
      (8,2129,1,0x0)]) (by decide +kernel)
  have cert96 : Zone 96 112 := verify (eval% generateList ledger 96 [
      (8,2153,1,0x0),
      (8,2089,1,0x0),
      (8,2179,1,0x0),
      (8,2161,1,0x0),
      (8,2203,1,0x0),
      (8,47,1,0x0),
      (8,2207,1,0x0),
      (8,2221,1,0x0),
      (8,2243,1,0x0),
      (8,2239,1,0x0),
      (8,2213,1,0x0),
      (8,2251,1,0x0),
      (8,2237,1,0x0),
      (8,2273,1,0x0),
      (8,2269,1,0x0),
      (8,2267,1,0x0)]) (by decide +kernel)
  have cert112 : Zone 112 128 := verify (eval% generateList ledger 112 [
      (8,2297,1,0x0),
      (8,2293,1,0x0),
      (8,2281,1,0x0),
      (8,2287,1,0x0),
      (8,2309,1,0x0),
      (8,2311,1,0x0),
      (8,7,2,0x0),
      (8,2341,1,0x0),
      (8,2351,1,0x0),
      (8,2347,1,0x0),
      (8,2339,1,0x0),
      (8,2371,1,0x0),
      (8,2333,1,0x0),
      (8,2357,1,0x0),
      (8,2381,1,0x0),
      (8,2383,1,0x0)]) (by decide +kernel)
  have cert128 : Zone 128 144 := verify (eval% generateList ledger 128 [
      (8,2389,1,0x0),
      (8,2377,1,0x0),
      (8,2399,1,0x0),
      (8,2393,1,0x0),
      (8,2411,1,0x0),
      (8,2417,1,0x0),
      (8,2423,1,0x0),
      (8,2447,1,0x0),
      (8,2437,1,0x0),
      (8,2467,1,0x0),
      (8,2441,1,0x0),
      (8,2473,1,0x0),
      (8,2459,1,0x0),
      (8,2477,1,0x0),
      (8,2503,1,0x0),
      (8,2539,1,0x0)]) (by decide +kernel)
  have cert144 : Zone 144 160 := verify (eval% generateList ledger 144 [
      (8,2543,1,0x0),
      (8,2521,1,0x0),
      (8,2551,1,0x0),
      (8,2531,1,0x0),
      (8,2557,1,0x0),
      (8,2549,1,0x0),
      (8,2591,1,0x0),
      (8,2579,1,0x0),
      (8,37,1,0x2220071c081802500184805340578020d01308091004a0040c012200984041a02bc00e381110029a0309),
      (8,2593,1,0x0),
      (8,2609,1,0x0),
      (8,2617,1,0x0),
      (8,2633,1,0x0),
      (8,2621,1,0x0),
      (8,2657,1,0x0),
      (8,2647,1,0x0)]) (by decide +kernel)
  have cert160 : Zone 160 176 := verify (eval% generateList ledger 160 [
      (8,2659,1,0x0),
      (8,2687,1,0x0),
      (8,2663,1,0x0),
      (8,2671,1,0x0),
      (8,2677,1,0x0),
      (8,2683,1,0x0),
      (8,2689,1,0x0),
      (8,2693,1,0x0),
      (8,2711,1,0x0),
      (8,2707,1,0x0),
      (8,2699,1,0x0),
      (8,2713,1,0x0),
      (8,2719,1,0x0),
      (8,2731,1,0x0),
      (8,2729,1,0x0),
      (8,2741,1,0x0)]) (by decide +kernel)
  have cert176 : Zone 176 192 := verify (eval% generateList ledger 176 [
      (8,2749,1,0x0),
      (8,2753,1,0x0),
      (8,2767,1,0x0),
      (8,2789,1,0x0),
      (8,2797,1,0x0),
      (8,2777,1,0x0),
      (8,2791,1,0x0),
      (8,2801,1,0x0),
      (8,2803,1,0x0),
      (8,53,1,0x0),
      (8,2819,1,0x0),
      (8,2837,1,0x0),
      (8,2843,1,0x0),
      (8,2833,1,0x0),
      (8,2851,1,0x0),
      (8,2857,1,0x0)]) (by decide +kernel)
  have cert192 : Zone 192 208 := verify (eval% generateList ledger 192 [
      (8,2861,1,0x0),
      (8,2879,1,0x0),
      (8,2897,1,0x0),
      (8,2903,1,0x0),
      (8,2887,1,0x0),
      (8,2909,1,0x0),
      (8,2917,1,0x0),
      (8,2927,1,0x0),
      (8,2939,1,0x0),
      (8,2969,1,0x0),
      (8,2971,1,0x0),
      (8,2963,1,0x0),
      (8,2953,1,0x0),
      (8,2957,1,0x0),
      (8,2999,1,0x0),
      (8,3001,1,0x0)]) (by decide +kernel)
  have cert208 : Zone 208 224 := verify (eval% generateList ledger 208 [
      (8,3011,1,0x0),
      (8,3019,1,0x0),
      (8,3023,1,0x0),
      (8,3041,1,0x0),
      (8,3037,1,0x0),
      (8,3061,1,0x0),
      (8,3049,1,0x0),
      (8,3067,1,0x0),
      (8,3089,1,0x0),
      (8,3079,1,0x0),
      (8,3083,1,0x0),
      (8,3109,1,0x0),
      (8,3119,1,0x0),
      (8,3121,1,0x0),
      (8,3137,1,0x0),
      (8,3163,1,0x0)]) (by decide +kernel)
  have cert224 : Zone 224 240 := verify (eval% generateList ledger 224 [
      (8,3167,1,0x0),
      (8,3181,1,0x0),
      (8,3169,1,0x0),
      (9,5,1,0x0),
      (9,7,1,0x0),
      (10,7,1,0x38001c),
      (13,3,2,0x348016800b40069),
      (11,7,1,0x10a00720039002140054002a),
      (15,13,2,0x0),
      (12,5,2,0x0),
      (12,17,1,0x1650077003b802ca00dd002d8016c01ba),
      (12,19,1,0xd200428021401a4),
      (13,5,2,0x0),
      (18,5,3,0x0),
      (12,13,1,0x16c00b2c059602d8016580738039c02cb00e38034801a401c7001180038001c0023),
      (13,11,1,0xf780604039c00e700c0807bc01ce01ce)]) (by decide +kernel)
  have cert240 : Zone 240 256 := verify (eval% generateList ledger 240 [
      (12,23,1,0x23f00af0061c00ee015e011f801dc030e005080228011400a1),
      (12,11,1,0xc08057802bc0181009a0026801340134),
      (13,557,1,0x0),
      (13,563,1,0x0),
      (13,19,1,0x29900d2006900532013b0063c031e0276),
      (13,571,1,0x0),
      (13,541,1,0x0),
      (13,547,1,0x0),
      (13,577,1,0x0),
      (13,587,1,0x0),
      (13,613,1,0x0),
      (12,797,1,0x0),
      (12,811,1,0x0),
      (13,593,1,0x0),
      (13,641,1,0x0),
      (13,599,1,0x0)]) (by decide +kernel)
  have cert256 : Zone 256 272 := verify (eval% generateList ledger 256 [
      (13,569,1,0x0),
      (13,617,1,0x0),
      (13,601,1,0x0),
      (13,619,1,0x0),
      (18,331,1,0x0),
      (12,827,1,0x0),
      (13,607,1,0x0),
      (13,631,1,0x0),
      (13,659,1,0x0),
      (12,839,1,0x0),
      (12,823,1,0x0),
      (13,643,1,0x0),
      (12,809,1,0x0),
      (18,349,1,0x51cc216690b34a398),
      (13,661,1,0x0),
      (18,347,1,0x0)]) (by decide +kernel)
  have cert272 : Zone 272 288 := verify (eval% generateList ledger 272 [
      (12,857,1,0x0),
      (18,353,1,0x0),
      (13,653,1,0x0),
      (12,859,1,0x0),
      (13,709,1,0x0),
      (12,821,1,0x0),
      (13,719,1,0x0),
      (13,647,1,0x0),
      (13,701,1,0x0),
      (12,877,1,0x0),
      (18,397,1,0x0),
      (13,739,1,0x0),
      (13,691,1,0x0),
      (18,421,1,0x0),
      (13,677,1,0x0),
      (13,23,1,0x35e81068092a0165020d01af40450014200b28125402840228)]) (by decide +kernel)
  have cert288 : Zone 288 304 := verify (eval% generateList ledger 288 [
      (13,733,1,0x0),
      (12,829,1,0x0),
      (18,379,1,0x301d8f8b87c5c603b),
      (18,373,1,0x0),
      (13,727,1,0x0),
      (18,337,1,0x374a1020481026e94),
      (12,863,1,0x0),
      (12,883,1,0x0),
      (18,359,1,0x0),
      (13,13,1,0x1a0005400666010400a800d0002a00104008200ccc02080150),
      (13,673,1,0x0),
      (18,383,1,0x0),
      (12,907,1,0x0),
      (12,887,1,0x0),
      (12,853,1,0x0),
      (18,431,1,0x0)]) (by decide +kernel)
  have cert304 : Zone 304 320 := verify (eval% generateList ledger 304 [
      (13,773,1,0x0),
      (18,389,1,0x0),
      (12,929,1,0x0),
      (12,881,1,0x0),
      (18,401,1,0x47459e274f13a8e8b),
      (12,911,1,0x0),
      (18,443,1,0x0),
      (18,461,1,0x0),
      (13,683,1,0x0),
      (12,953,1,0x0),
      (18,433,1,0x0),
      (13,769,1,0x0),
      (18,449,1,0x0),
      (18,419,1,0x0),
      (12,947,1,0x0),
      (18,367,1,0x0)]) (by decide +kernel)
  have cert320 : Zone 320 336 := verify (eval% generateList ledger 320 [
      (13,757,1,0x0),
      (18,439,1,0x660892018900ccc11),
      (18,503,1,0x0),
      (13,743,1,0x0),
      (13,751,1,0x0),
      (13,761,1,0x0),
      (12,977,1,0x0),
      (12,941,1,0x0),
      (18,409,1,0x0),
      (13,787,1,0x0),
      (12,29,1,0x2d5015e00b5404c202bc016a8098405aa00cb0046002300196),
      (13,823,1,0x0),
      (18,509,1,0x0),
      (12,967,1,0x0),
      (12,937,1,0x0),
      (18,467,1,0x0)]) (by decide +kernel)
  have cert336 : Zone 336 352 := verify (eval% generateList ledger 336 [
      (18,479,1,0x0),
      (13,811,1,0x0),
      (13,827,1,0x0),
      (18,499,1,0x0),
      (13,829,1,0x0),
      (12,971,1,0x0),
      (18,521,1,0x0),
      (18,463,1,0x0),
      (12,983,1,0x0),
      (12,1013,1,0x0),
      (12,919,1,0x0),
      (13,821,1,0x0),
      (18,523,1,0x0),
      (18,557,1,0x0),
      (18,487,1,0x0),
      (18,491,1,0x0)]) (by decide +kernel)
  have cert352 : Zone 352 368 := verify (eval% generateList ledger 352 [
      (12,1031,1,0x0),
      (13,839,1,0x0),
      (18,547,1,0x0),
      (18,571,1,0x0),
      (13,797,1,0x0),
      (18,541,1,0x0),
      (14,5,2,0x0),
      (18,563,1,0x0),
      (13,883,1,0x0),
      (13,853,1,0x0),
      (18,457,1,0x51398476823b4a273),
      (12,1049,1,0x0),
      (13,857,1,0x0),
      (12,1039,1,0x0),
      (12,997,1,0x0),
      (12,1019,1,0x0)]) (by decide +kernel)
  have cert368 : Zone 368 384 := verify (eval% generateList ledger 368 [
      (12,1069,1,0x0),
      (12,991,1,0x0),
      (12,1021,1,0x0),
      (12,1033,1,0x0),
      (13,881,1,0x0),
      (13,809,1,0x0),
      (12,1051,1,0x0),
      (18,577,1,0x0),
      (18,569,1,0x6521ac74163a0ca43),
      (13,887,1,0x0),
      (13,863,1,0x0),
      (13,877,1,0x0),
      (13,907,1,0x0),
      (18,619,1,0x0),
      (12,31,1,0x20d00c1c064c01c7018381068038e0326),
      (18,587,1,0x0)]) (by decide +kernel)
  have cert384 : Zone 384 400 := verify (eval% generateList ledger 384 [
      (18,593,1,0x0),
      (12,1061,1,0x0),
      (13,929,1,0x0),
      (18,599,1,0x0),
      (12,1091,1,0x0),
      (12,1093,1,0x0),
      (12,1103,1,0x0),
      (13,859,1,0x0),
      (12,1097,1,0x0),
      (119,233,1,0x0),
      (12,1009,1,0x0),
      (13,977,1,0x0),
      (12,1063,1,0x0),
      (12,1087,1,0x0),
      (18,631,1,0x0),
      (13,967,1,0x0)]) (by decide +kernel)
  have cert400 : Zone 400 416 := verify (eval% generateList ledger 400 [
      (18,613,1,0x0),
      (13,911,1,0x6c8986414320ad913),
      (18,617,1,0x0),
      (18,607,1,0x0),
      (12,1109,1,0x6e779f608fb04dcef),
      (13,997,1,0x0),
      (13,919,1,0x0),
      (13,941,1,0x0),
      (119,229,1,0x0),
      (119,271,1,0x0),
      (12,1151,1,0x0),
      (13,1013,1,0x0),
      (119,307,1,0x0),
      (12,1123,1,0x0),
      (119,251,1,0x0),
      (18,19,1,0x20d00a640532041a)]) (by decide +kernel)
  have cert416 : Zone 416 432 := verify (eval% generateList ledger 416 [
      (12,1163,1,0x0),
      (15,5,2,0x0),
      (119,257,1,0x5cdc88da446d2b9b9),
      (13,971,1,0x0),
      (119,311,1,0x0),
      (13,983,1,0x0),
      (13,953,1,0x0),
      (119,283,1,0x0),
      (13,991,1,0x0),
      (13,1051,1,0x0),
      (12,1153,1,0x0),
      (13,1019,1,0x0),
      (13,947,1,0x0),
      (13,937,1,0xb61c43b6a1db56c38),
      (13,1039,1,0x0),
      (119,293,1,0x0)]) (by decide +kernel)
  have cert432 : Zone 432 448 := verify (eval% generateList ledger 432 [
      (119,263,1,0x0),
      (119,239,1,0x51b08d28c6946a36116df82a1c150e2dbf),
      (18,601,1,0x0),
      (119,379,1,0x0),
      (119,397,1,0x0),
      (13,1021,1,0x0),
      (13,1033,1,0x0),
      (119,353,1,0x0),
      (119,347,1,0x0),
      (119,331,1,0x0),
      (12,1117,1,0x0),
      (12,1129,1,0x0),
      (12,1187,1,0x0),
      (119,317,1,0x0),
      (13,1031,1,0x0),
      (119,313,1,0x0)]) (by decide +kernel)
  have cert448 : Zone 448 464 := verify (eval% generateList ledger 448 [
      (119,281,1,0x0),
      (12,1181,1,0x0),
      (119,373,1,0x0),
      (12,1193,1,0x0),
      (119,269,1,0x0),
      (119,277,1,0x0),
      (12,1171,1,0x0),
      (119,421,1,0x0),
      (119,401,1,0x0),
      (119,367,1,0x0),
      (119,241,1,0x525f8ac445c42089d1588a92fc113a2e21),
      (119,337,1,0x0),
      (119,431,1,0x0),
      (119,383,1,0x0),
      (13,31,1,0x0),
      (12,1223,1,0x0)]) (by decide +kernel)
  have cert464 : Zone 464 480 := verify (eval% generateList ledger 464 [
      (12,1201,1,0x0),
      (119,349,1,0x0),
      (119,389,1,0x0),
      (119,443,1,0x0),
      (119,359,1,0x0),
      (13,1049,1,0x0),
      (119,439,1,0x0),
      (12,1217,1,0x0),
      (13,1009,1,0x0),
      (119,449,1,0x0),
      (119,409,1,0x0),
      (12,1283,1,0x0),
      (12,1259,1,0x0),
      (12,1249,1,0x0),
      (12,1277,1,0x0),
      (18,23,1,0x59d81b580f460253036b02cec064a015e012981e8c02bc0325)]) (by decide +kernel)
  have cert480 : Zone 480 496 := verify (eval% generateList ledger 480 [
      (12,1229,1,0x0),
      (13,29,1,0x43f820d010fe0723041a021fc0e46087f033a814c80a64067501308069003480261),
      (12,1231,1,0x0),
      (119,433,1,0x0),
      (119,419,1,0x8a4da86f5437b149b),
      (12,1289,1,0x0),
      (12,1213,1,0x0),
      (12,1307,1,0x0),
      (12,1291,1,0x0),
      (12,1237,1,0x0),
      (12,1279,1,0x0),
      (12,1301,1,0x0),
      (12,1319,1,0x0),
      (12,1297,1,0x0),
      (12,1327,1,0x0),
      (12,1373,1,0x0)]) (by decide +kernel)
  have cert496 : Zone 496 512 := verify (eval% generateList ledger 496 [
      (12,1361,1,0x0),
      (12,1303,1,0x0),
      (12,1381,1,0x0),
      (12,1367,1,0x0),
      (12,1321,1,0x0),
      (12,1427,1,0x0),
      (12,1409,1,0x0),
      (16,5,2,0x2bc01298094c0578),
      (12,1447,1,0x0),
      (12,1453,1,0x0),
      (12,1399,1,0x0),
      (12,1433,1,0x0),
      (12,1439,1,0x0),
      (12,1451,1,0x0),
      (12,1429,1,0x0),
      (13,17,1,0x2bc0106809840488024401308085e02ca020d015e00594042f014b8044402220297)]) (by decide +kernel)
  have cert512 : Zone 512 528 := verify (eval% generateList ledger 512 [
      (12,1471,1,0x0),
      (12,1459,1,0x0),
      (12,1487,1,0x0),
      (12,1423,1,0x0),
      (12,1499,1,0x0),
      (12,1481,1,0x0),
      (12,1493,1,0x0),
      (12,1511,1,0x0),
      (12,1483,1,0x0),
      (12,1523,1,0x0),
      (12,1553,1,0x0),
      (12,1559,1,0x0),
      (12,1531,1,0x0),
      (12,1489,1,0x0),
      (12,1543,1,0x0),
      (12,1579,1,0x0)]) (by decide +kernel)
  have cert528 : Zone 528 544 := verify (eval% generateList ledger 528 [
      (12,1571,1,0x0),
      (12,1583,1,0x0),
      (12,1549,1,0x0),
      (12,1567,1,0x0),
      (14,283,1,0x0),
      (14,263,1,0x0),
      (14,271,1,0x0),
      (14,229,1,0x0),
      (14,257,1,0x0),
      (14,239,1,0x5228139b09cd8a450),
      (14,227,1,0x0),
      (14,241,1,0x0),
      (14,223,1,0x4cb319ea4cf529966144d872fc397e289b),
      (14,269,1,0xbeb7cf12678937d6f),
      (14,181,1,0x63b5a71053882c76b),
      (14,277,1,0x0)]) (by decide +kernel)
  have cert544 : Zone 544 560 := verify (eval% generateList ledger 544 [
      (14,281,1,0x7ec7b6e21e140db886dc43f63db710f0a0),
      (14,197,1,0x0),
      (14,233,1,0x0),
      (14,211,1,0x875a38aa5c5530eb4481ea1d690eb4903d366617140b8a06ccc),
      (14,251,1,0x180582b241592300b),
      (14,157,1,0x0),
      (12,7,2,0x0),
      (14,191,1,0x0),
      (14,193,1,0x7fd520fbd07deffaa33220e834741a6644),
      (13,7,2,0x0),
      (14,167,1,0x38659462ca31670cb),
      (14,179,1,0x0),
      (14,163,1,0x578c98704c382af19),
      (18,7,2,0x145009f404fa028a),
      (14,151,1,0x1377094a44a5226ee),
      (14,173,1,0x60f9ae3ed71f6c1f34e0d8f5fc7afe9c1b)]) (by decide +kernel)
  have cert560 : Zone 560 576 := verify (eval% generateList ledger 560 [
      (14,199,1,0x0),
      (14,149,1,0x59a21b35cd9aeb344),
      (15,241,1,0x0),
      (14,7,2,0x0),
      (119,7,3,0x0),
      (15,229,1,0x68a9259212c90d152),
      (15,239,1,0x0),
      (15,233,1,0x0),
      (15,211,1,0x931fb10a98855263f),
      (15,199,1,0x0),
      (15,227,1,0xa40b315258a934816),
      (15,181,1,0x0),
      (15,223,1,0x65eb0bff45ffacbd6),
      (16,7,2,0x5ef010f4087a0bde),
      (15,191,1,0x0),
      (15,179,1,0x29f40c3c861e453e8)]) (by decide +kernel)
  have cert576 : Zone 576 592 := verify (eval% generateList ledger 576 [
      (15,197,1,0x690a896d44b6ad215),
      (17,7,2,0x0),
      (15,193,1,0x83ef406de036f07de1a6304b6425b234c6),
      (15,157,1,0x0),
      (12,37,1,0x44400e38103004a0037c80ee00c24029a02bc0106809840488025002060091004c2020d015e0077006f901c70222005340612),
      (15,173,1,0x0),
      (15,167,1,0x87b036cc1b6610f6),
      (119,41,1,0x3b561dab059b01ea00f500b36),
      (119,43,1,0x0),
      (15,163,1,0x67779ce1ce70eceef),
      (15,149,1,0x69ee20285670675924050b4f70eb24b383),
      (15,151,1,0x718ba420d318a83864841b8c5d08403d5841c3263147ab08420),
      (14,31,1,0x734828e814740e69028b0055402aa0516),
      (14,23,1,0xc5a83c282d1e06eb0866814741f7207850785062d413c4032503c283ee40dd6168f028e84334064a09e2),
      (15,137,1,0x4c87248652432990e),
      (15,139,1,0x5584a60213010ab09)]) (by decide +kernel)
  have cert592 : Zone 592 608 := verify (eval% generateList ledger 592 [
      (15,127,1,0x0),
      (14,19,1,0xb47833f419fa168f0483016dc0fa406c1036081f480b6e0906),
      (15,131,1,0x0),
      (14,29,1,0xfdc031d83e4e1e140f93868ac3c281f270e9686a18350c1d2d0d1587c9c27a60f0a078504f4c18ec1fb8045c818100c0808b9),
      (33,41,2,0x0),
      (119,47,1,0x336807a803d4066d),
      (153,7,2,0x0),
      (15,31,1,0xa4b039a41cd21496),
      (55,43,2,0x0),
      (15,23,1,0xe9984718389a118509ed8182c238c1d3308c2871340c1613db),
      (15,19,1,0xf53857942bca1ea7055501b040df4066d036082aa80cda06fa02990134c09a60532),
      (119,53,1,0x0),
      (14,17,1,0xa3a03fc024180d8907f8051d01fe00ad407ab828e81eae08f706c48483015a80ff0056a023dc15a80660051d03d5c12fe03e9047b83d5c11ee0ad4033002b5007d2097f),
      (15,29,1,0x136c8488449a2238c126887bb4471824d10f768934434560519091089b64149e071c03f700fdc0e380a4f028c868ac07ee07ee),
      (16,181,1,0x8f8723e1d1f0f1f0e),
      (16,179,1,0xb94b376edbb777296)]) (by decide +kernel)
  have cert608 : Zone 608 624 := verify (eval% generateList ledger 608 [
      (16,167,1,0x2f4b90d9c86ce5e97),
      (16,173,1,0x86ce187f541ac211d30fec3670423aa0d6),
      (16,163,1,0x874da5c4d2e270e9b23a80ad3056984750),
      (16,157,1,0x847826a31351908f02bd98df3c6f9e57b3),
      (102,47,2,0x0),
      (16,149,1,0x8a862a0d5506b150c),
      (16,151,1,0x48419ef78f7bc9083),
      (16,139,1,0x98082f8297c1530105b38204e90274b670),
      (16,137,1,0x64132fc357e1ac826095d82ad0156812bb),
      (14,13,1,0x3390189c0c4e067201658071c038e02cb),
      (16,131,1,0x746aa993d4c9ee8d53b1a97ec4bf627635),
      (119,59,1,0x104506db436da208a),
      (16,127,1,0x0),
      (15,17,1,0x3586160a0b9f0238c2c141ac3091083058208a104507ab825fc1964036b060b048841672049f04bf83d5c11c6173e047180e38093e0b3901c70238c06d60cb2),
      (17,167,1,0x0),
      (16,113,1,0xfd5e7eaf)]) (by decide +kernel)
  have cert624 : Zone 624 640 := verify (eval% generateList ledger 624 [
      (119,61,1,0x0),
      (17,157,1,0x71c3b7121b890e387),
      (17,163,1,0x9738aa36551b32e71527498074c03aa4e9),
      (17,151,1,0xa9492a9a154d15292),
      (17,149,1,0x9ad22effd77ff35a4),
      (16,23,1,0x4c5e173e0cfb81f9c2e7c262f0b018580c0fce19f7),
      (17,139,1,0x334f97364b9b2669f),
      (17,137,1,0x6fd93561dab0edfb2),
      (17,131,1,0x613a0a64156da22cf546ca993d4c9ea8d914c8309d0459eab6d),
      (17,127,1,0x0),
      (16,19,1,0x8ae825b41be408d5067e82e7c173e0cfd04b68457411aa0df2),
      (186,53,2,0x0),
      (17,23,1,0x170b8a854555a19fa150a8b85c416816310e828235433f42aad0b18882d011aa1d05),
      (17,113,1,0x47499a438d21c8e93),
      (19,137,1,0x97b79276a1d95027b813dc3b2893b52f6f),
      (19,131,1,0x0)]) (by decide +kernel)
  have cert640 : Zone 640 656 := verify (eval% generateList ledger 640 [
      (19,127,1,0x8ea0afbfd7dff1d412d9891fbc9fbe263323f796cc44c664fdf),
      (19,113,1,0x0),
      (20,59,1,0x6441122650d9c719f38cfa1b38dea22044244cb220840886f51),
      (21,53,1,0x33580ade856f466b0),
      (19,71,1,0x3f189ea8cf6d66ff23d519f8c4dfe47b6b),
      (21,59,1,0x480d1e5d4f2ea901a),
      (19,73,1,0x31e70832c9d3a23a511d293a74419663ce),
      (21,61,1,0x0),
      (20,61,1,0x5bbd16ef50ae0451a2ddeadde88a348570),
      (20,67,1,0x25f30b7345b9a4be6),
      (153,47,1,0x12ae4590849e5a4f2cb2109572),
      (153,53,1,0x544303fc504dc72e73973a09b81fe2a886),
      (19,79,1,0x0),
      (21,67,1,0x38cb12034901a719610f4040e8207421e8),
      (20,71,1,0x0),
      (20,73,1,0x86ce2a6ad53570d9c)]) (by decide +kernel)
  have cert656 : Zone 656 672 := verify (eval% generateList ledger 656 [
      (153,59,1,0x81102aa3157fc90f755464088121eeabfe41c31a374d1ba8386),
      (21,71,1,0x0),
      (19,83,1,0x5d3689a544d2aba6d),
      (153,61,1,0x4be49b1acd8d697c91d308b054582a3a61092c8234411a21259),
      (17,89,1,0x24548724c392648a9),
      (33,43,1,0x0),
      (33,47,1,0x66d0066d12d1866d0336825a3066d01d600eb00cda03368cda0),
      (20,79,1,0x51018fa94b2fc4b5525aa965f87d4aa203),
      (153,67,1,0x0),
      (33,59,1,0x6d4e979f97d2ca0a35051afa58bcfcda9d2ec9116ac8b565d92),
      (55,47,1,0x52401f940fca0a4803b358e75473aa766b0fca0468c23461f94),
      (33,53,1,0x21c5f0e2f),
      (21,79,1,0x349d90338819c693b),
      (19,89,1,0x4f178a384fb904ff627fb1f72051c29e2f),
      (153,71,1,0x0),
      (55,59,1,0x63f12a1e550f2c7e2)]) (by decide +kernel)
  have cert672 : Zone 672 688 := verify (eval% generateList ledger 672 [
      (20,83,1,0x259c0122809144b38),
      (33,61,1,0x29b306414320a5366),
      (153,73,1,0x70283067d833ee050),
      (16,97,1,0x178a2bc515a2e0eaed01a86f9037c8203507576b45c1d5d8acec56763abb1353089ec44f626a6),
      (55,61,1,0x2c1794d98a6cc582f),
      (33,67,1,0x0),
      (17,97,1,0x6863933ad67f6350c2675b431c6a18b3fb193282a7015383265),
      (21,83,1,0x0),
      (55,53,1,0x2ddb15d60aeb05bb6),
      (55,67,1,0x0),
      (33,71,1,0x0),
      (21,73,1,0x95301aa412a6087a043d0254c0d5212a6),
      (102,59,1,0x6d3d2e095704ada7a),
      (102,61,1,0x0),
      (20,89,1,0x0),
      (153,79,1,0x89983086d843713304fed1a8ecd4769fda)]) (by decide +kernel)
  have cert688 : Zone 688 704 := verify (eval% generateList ledger 688 [
      (16,103,1,0x0),
      (16,101,1,0x16f3ab79d59c1a18910c48b383),
      (17,101,1,0x5db3982a4c152bb67296d12b4095a052da1a3c84d5426aa3479),
      (19,97,1,0x5b818535c375814d70a6badc0c29ae1bac),
      (55,71,1,0x9ebb1ad54d6ab3d76),
      (102,53,1,0x79a1ad49d6a4ef3433f3f990f8c87c7e7f220e890ec4876441d),
      (21,89,1,0x0),
      (55,73,1,0x0),
      (33,73,1,0x7fc027ec1c07063ce4fd83fe00c79ce038),
      (17,103,1,0x0),
      (153,83,1,0x83f529bbd4ddf07ea),
      (102,67,1,0x62ee1bad4dd6ac5dc),
      (19,101,1,0x3f8512de096f07f0a),
      (16,107,1,0x3bfa9c968e4b477f52e2f9304898245c5f24928ea1075084925),
      (19,103,1,0x0),
      (20,97,1,0x2b9d133ac99d6573a)]) (by decide +kernel)
  have cert704 : Zone 704 720 := verify (eval% generateList ledger 704 [
      (16,109,1,0x3a1e92a0c9506743d),
      (17,107,1,0x637a1849cc24ec6f4),
      (21,97,1,0x0),
      (17,109,1,0x14398724c39262873),
      (186,59,1,0x7b2f33e9d9f4ef65e),
      (19,107,1,0x18de899d04ce831bd),
      (20,101,1,0x393502f9417ca726a),
      (21,101,1,0xa10e3a185d0c3421c32dc15674ab3a65b8),
      (20,103,1,0x47d19a40cfd7a547e3481a3e8ca8fc7ebd09e982eac175613d3),
      (19,109,1,0x448d0c94064a0891a),
      (20,107,1,0xaf8c3e2c5f1635f18),
      (20,109,1,0x0),
      (229,2,3,0x15000600030002a),
      (230,2,3,0x23000a000500046),
      (242,11,2,0x0),
      (234,5,3,0x0)]) (by decide +kernel)
  have cert720 : Zone 720 736 := verify (eval% generateList ledger 720 [
      (237,5,3,0x0),
      (230,5,2,0x1308091004880261),
      (228,7,1,0x21400e400720042800a80054),
      (232,5,2,0x0),
      (231,3,3,0x0),
      (232,3,2,0x69002d0016800d2003c000fc007e0078001f800a80054003f),
      (230,419,1,0x0),
      (230,449,1,0x685ba2dd116e8d0b7),
      (230,401,1,0x0),
      (230,467,1,0x0),
      (230,443,1,0x0),
      (230,461,1,0x0),
      (230,479,1,0x0),
      (230,463,1,0x0),
      (230,503,1,0x0),
      (230,439,1,0x0)]) (by decide +kernel)
  have cert736 : Zone 736 752 := verify (eval% generateList ledger 736 [
      (230,509,1,0x0),
      (230,491,1,0x0),
      (230,431,1,0x0),
      (230,409,1,0x0),
      (230,521,1,0x0),
      (231,5,2,0x1f800690034803f0),
      (230,421,1,0x0),
      (230,433,1,0x0),
      (230,487,1,0x0),
      (230,547,1,0x0),
      (230,457,1,0x0),
      (230,499,1,0x4feb1c070e0389fd6),
      (230,569,1,0x0),
      (230,523,1,0x0),
      (230,563,1,0x0),
      (230,19,1,0x1a40085004280348)]) (by decide +kernel)
  have cert752 : Zone 752 768 := verify (eval% generateList ledger 752 [
      (230,17,1,0x2ca00ee00aa0025301dc0165006e8016c01298154002d80374),
      (230,557,1,0x0),
      (230,617,1,0x0),
      (230,601,1,0x0),
      (230,577,1,0x0),
      (230,607,1,0x0),
      (230,571,1,0x0),
      (230,641,1,0x0),
      (230,593,1,0x0),
      (230,599,1,0x0),
      (230,619,1,0x0),
      (230,659,1,0x0),
      (230,587,1,0x0),
      (230,647,1,0x0),
      (359,5,3,0x11988659032c82331),
      (230,701,1,0x0)]) (by decide +kernel)
  have cert768 : Zone 768 784 := verify (eval% generateList ledger 768 [
      (230,643,1,0x0),
      (230,653,1,0x0),
      (230,541,1,0x0),
      (230,613,1,0x0),
      (230,677,1,0x0),
      (230,661,1,0x0),
      (230,683,1,0x0),
      (230,673,1,0x0),
      (230,719,1,0x0),
      (230,691,1,0x0),
      (230,751,1,0x0),
      (232,283,1,0x0),
      (232,293,1,0x0),
      (230,631,1,0x1ecf878503c283d9f),
      (230,733,1,0x0),
      (418,5,3,0xe9305014280a1d26)]) (by decide +kernel)
  have cert784 : Zone 784 800 := verify (eval% generateList ledger 784 [
      (230,709,1,0x0),
      (230,773,1,0x0),
      (230,743,1,0x0),
      (230,23,1,0x47e015e00c3801dc02bc023f003b8061c00a10045002280142),
      (230,761,1,0x0),
      (232,269,1,0x0),
      (232,331,1,0x0),
      (232,277,1,0x0),
      (230,727,1,0x0),
      (230,787,1,0x0),
      (232,373,1,0x599b99398c9ccb337),
      (232,491,1,0x0),
      (232,353,1,0x0),
      (232,317,1,0x0),
      (230,739,1,0x0),
      (232,337,1,0x0)]) (by decide +kernel)
  have cert800 : Zone 800 816 := verify (eval% generateList ledger 800 [
      (238,5,4,0x0),
      (232,281,1,0x0),
      (232,347,1,0x62f31674cb3a6c5e6),
      (230,13,1,0x2d8016580b2c05b002cb00e700738059601c7006900348038e00230007000380046),
      (232,383,1,0x0),
      (230,769,1,0x0),
      (232,359,1,0x0),
      (232,479,1,0x982b319598cad3056),
      (232,379,1,0x0),
      (230,757,1,0x0),
      (232,401,1,0x0),
      (232,449,1,0x0),
      (232,311,1,0x0),
      (232,307,1,0x0),
      (232,409,1,0x0),
      (232,503,1,0x0)]) (by decide +kernel)
  have cert816 : Zone 816 832 := verify (eval% generateList ledger 816 [
      (232,271,1,0x4d471c71d133c155438e3a6a382aa8899e),
      (232,463,1,0x0),
      (232,367,1,0x0),
      (232,313,1,0x0),
      (232,487,1,0x0),
      (232,433,1,0x0),
      (232,431,1,0x0),
      (232,389,1,0x0),
      (232,349,1,0x0),
      (232,439,1,0x0),
      (232,421,1,0x0),
      (232,523,1,0x0),
      (232,443,1,0x0),
      (232,499,1,0x77e0aa0a95054efc130bb0834041a06176),
      (232,461,1,0x0),
      (232,467,1,0x0)]) (by decide +kernel)
  have cert832 : Zone 832 848 := verify (eval% generateList ledger 832 [
      (232,457,1,0x0),
      (232,419,1,0x0),
      (232,397,1,0x0),
      (232,509,1,0x0),
      (504,5,3,0x0),
      (232,521,1,0x0),
      (416,5,3,0x0),
      (230,11,1,0x18100af0057803020134004d002680268),
      (416,19,2,0x0),
      (231,331,1,0x0),
      (231,313,1,0x0),
      (232,23,1,0x7f802ac41cb6047e06bd020d015620ff0049500b2810680d7a02d48050808fc0e5b022800a100594092a01420114003c6019e00cf0078c028405a9),
      (231,211,1,0x0),
      (231,293,1,0x578ea2dd11e223d8645ba2bc74c04827601ec323c444ec06024),
      (231,307,1,0x0),
      (231,199,1,0x0)]) (by decide +kernel)
  have cert848 : Zone 848 864 := verify (eval% generateList ledger 848 [
      (231,353,1,0x0),
      (231,317,1,0x728a96c38b61ce515),
      (231,269,1,0x0),
      (231,277,1,0x0),
      (231,347,1,0x0),
      (231,349,1,0x0),
      (231,263,1,0x76a8b9865cc32ed51),
      (231,337,1,0x0),
      (231,233,1,0x7ff83b291d948fff06ff32ae1d570edfe61735853ac29d62e6b),
      (232,19,1,0x53201a401054048303480299009d8031e0241820a8063c04ec),
      (231,251,1,0x0),
      (231,257,1,0x4d4d0242412129a9a),
      (231,311,1,0x0),
      (231,197,1,0x0),
      (231,223,1,0x4c388627031389871),
      (231,239,1,0x5b069ffe0fff0b60d)]) (by decide +kernel)
  have cert864 : Zone 864 880 := verify (eval% generateList ledger 864 [
      (231,271,1,0x68970d7f59cda1ffe1afeb44b83ffcce6d),
      (234,293,1,0x0),
      (231,191,1,0x0),
      (231,227,1,0x0),
      (234,269,1,0x0),
      (231,281,1,0x7e1fb8415c20afc3f),
      (231,283,1,0x82ffb09a984d505ff),
      (234,233,1,0x0),
      (331,29,2,0x0),
      (234,257,1,0x0),
      (480,23,2,0x0),
      (231,179,1,0x0),
      (234,283,1,0x0),
      (231,193,1,0x2f1e8f618b36e53ac29d6166dc7b0c5e3d151c0a2d8516c2a38),
      (234,181,1,0x0),
      (234,317,1,0x0)]) (by decide +kernel)
  have cert880 : Zone 880 896 := verify (eval% generateList ledger 880 [
      (234,281,1,0x67baae1a170d0cf753d7802be815f47af0),
      (234,307,1,0x0),
      (234,263,1,0x68469dbc8ede4d08d),
      (234,311,1,0x0),
      (234,251,1,0x0),
      (234,197,1,0x6f9518c7cc63edf2a),
      (231,181,1,0x0),
      (234,239,1,0x0),
      (231,241,1,0x38038a75853ac7007),
      (234,271,1,0x0),
      (234,211,1,0x0),
      (574,17,2,0x0),
      (234,241,1,0x69702e2117108d2e0),
      (234,313,1,0x0),
      (234,277,1,0x3b8303c981e4c7706),
      (234,227,1,0x0)]) (by decide +kernel)
  have cert896 : Zone 896 912 := verify (eval% generateList ledger 896 [
      (231,229,1,0x446e932cc996688dd),
      (234,191,1,0x0),
      (480,5,3,0x74cc393b1c9d8e9985bd22de90a1b843ec21f61437),
      (234,229,1,0x0),
      (234,223,1,0x34440db846dc26888),
      (234,179,1,0x63ce198593a745767330b31e70aece9d3a),
      (234,173,1,0x4db707dc88e302bed15f691c603ee49b6e),
      (578,19,2,0x0),
      (234,167,1,0x66bea4ea12750cd7d28c586d6036b0518b09c90189c0c4e1392),
      (482,29,2,0x0),
      (234,199,1,0x2b880c70063805710),
      (242,5,2,0x6c481ce00e700d8902b500834041a056a00a500134009a014a),
      (234,193,1,0x6ed32f7f17bf8dda6),
      (383,31,2,0x0),
      (234,163,1,0x66833319598cacd064f9716378cbc016492c6f27cb89f2e475023a813e5c592411c60b2499780238c2c92),
      (463,31,2,0x0)]) (by decide +kernel)
  have cert912 : Zone 912 921 := verify (eval% generateList ledger 912 [
      (230,7,2,0x0),
      (232,7,2,0x26480708038404c9),
      (231,7,2,0x62000fc007e00c4),
      (233,13,3,0x0),
      (234,7,2,0x28a013e809f40514007a800c8006400f50019000c400620032),
      (231,31,1,0xe2b02c1432dc06270582871580c4e196e),
      (232,11,1,0x34981298094c06930241810680834048301ef00c08073801ce018100f78044c020d010680898039c039c),
      (232,17,1,0x578020d01308091004880261010bc0594041a02bc00c4e035202ca021780a5c022201a90189c0444052e),
      (231,29,1,0xcbe8627032fa15690c4e065f42f940d890ab4865f426be0f9607cb04d7c1b1217ca0391813b009d80723)]) (by decide +kernel)
  exact (Interval.thenDo (Interval.thenDo (Interval.thenDo (Interval.thenDo (Interval.thenDo cert0 (Interval.thenDo cert16 cert32)) (Interval.thenDo (Interval.thenDo cert48 cert64) (Interval.thenDo cert80 cert96))) (Interval.thenDo (Interval.thenDo cert112 (Interval.thenDo cert128 cert144)) (Interval.thenDo (Interval.thenDo cert160 cert176) (Interval.thenDo cert192 cert208)))) (Interval.thenDo (Interval.thenDo (Interval.thenDo cert224 (Interval.thenDo cert240 cert256)) (Interval.thenDo (Interval.thenDo cert272 cert288) (Interval.thenDo cert304 cert320))) (Interval.thenDo (Interval.thenDo (Interval.thenDo cert336 cert352) (Interval.thenDo cert368 cert384)) (Interval.thenDo (Interval.thenDo cert400 cert416) (Interval.thenDo cert432 cert448))))) (Interval.thenDo (Interval.thenDo (Interval.thenDo (Interval.thenDo cert464 (Interval.thenDo cert480 cert496)) (Interval.thenDo (Interval.thenDo cert512 cert528) (Interval.thenDo cert544 cert560))) (Interval.thenDo (Interval.thenDo cert576 (Interval.thenDo cert592 cert608)) (Interval.thenDo (Interval.thenDo cert624 cert640) (Interval.thenDo cert656 cert672)))) (Interval.thenDo (Interval.thenDo (Interval.thenDo cert688 (Interval.thenDo cert704 cert720)) (Interval.thenDo (Interval.thenDo cert736 cert752) (Interval.thenDo cert768 cert784))) (Interval.thenDo (Interval.thenDo (Interval.thenDo cert800 cert816) (Interval.thenDo cert832 cert848)) (Interval.thenDo (Interval.thenDo cert864 cert880) (Interval.thenDo cert896 cert912))))))

set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 200000 in
theorem check921 : Zone 921 1133 := by
  have cert921 : Zone 921 937 := verify (eval% generateList ledger 921 [
      (234,23,1,0xd0704f4c2cec0dac09e9868381e8c04a606d6059d80c9402bc025303d18064a02b2015e0192805640325),
      (237,7,2,0x3cf01ddc0eee079e),
      (558,7,3,0x0),
      (239,5,2,0x638813e809f40c71002d800680034005b),
      (234,31,1,0x406c19fa0e690734833f420360a4103c8c21e80d9007df0238c1e46148206c8043d011c60fbe),
      (581,37,2,0x0),
      (551,227,1,0x0),
      (234,29,1,0xe2906d6038a417ca0dac071482f941c520ac303c441e221586052d01cfc0fdc057803f7013080e7e0a5a02bc01fb8098407ee02440032c01960488),
      (232,13,1,0x4440218410c208880430815a80d0002a00333008200ad4086102aa809d805b00069015001a0005400208013b0155404100666010400a80016c0069003480b6000d200b60034800a800540069),
      (551,197,1,0x9c3722b15158b386e),
      (242,7,2,0x467013c409e208ce),
      (551,211,1,0x5c501ea00f500b8a0),
      (551,181,1,0x0),
      (551,191,1,0x0),
      (551,223,1,0x36e10ceb8675c6dc2),
      (551,193,1,0x0)]) (by decide +kernel)
  have cert937 : Zone 937 953 := verify (eval% generateList ledger 937 [
      (551,199,1,0x0),
      (551,179,1,0x6e0f1e974f4badc1e),
      (551,167,1,0x3914899204c907229),
      (605,17,2,0x0),
      (551,157,1,0x873aac80964050e75),
      (239,7,2,0xb0184b7825bc1603),
      (235,5,2,0x5780253012980af0),
      (551,173,1,0x0),
      (551,163,1,0x6f6d1f1a91d401f333e3537b683e668ea0),
      (551,151,1,0x0),
      (551,139,1,0x0),
      (551,149,1,0x721422a19150ce428),
      (240,5,2,0x6eb01af4125208a30451824a40dd606bd035e837580d7a06eb02bc00738039c0578),
      (237,211,1,0x0),
      (237,197,1,0x2f538701c380e5ea7),
      (551,137,1,0x526a275593aaca4d4)]) (by decide +kernel)
  have cert953 : Zone 953 969 := verify (eval% generateList ledger 953 [
      (237,199,1,0x414c12a8095408298),
      (237,193,1,0xa63cc73ea39f54c79),
      (240,7,2,0x26800dc806e404d0),
      (551,131,1,0x57c297488ba44af85),
      (237,191,1,0x0),
      (237,173,1,0x74928bcac5e56e925),
      (235,7,2,0xbde021e81e140e5b072d83c2810f417bc),
      (618,13,2,0x0),
      (237,181,1,0xb22c219590cad6458),
      (237,179,1,0x95b52648532432b6a),
      (234,41,1,0x1ae80acf859b010d1163785348567c35d00e930534829a42c6f0a690749821a22cd8086883138189c10d1),
      (551,127,1,0x0),
      (231,13,1,0x70801068199808e304e000fc01332030c04718333011c606270348013b00c4e08e3027601a4008340e1001f80270007e0030c018602664061803f0),
      (237,157,1,0x33840dcc86e646708),
      (236,7,2,0x0),
      (237,167,1,0x0)]) (by decide +kernel)
  have cert969 : Zone 969 985 := verify (eval% generateList ledger 969 [
      (599,7,3,0x0),
      (298,7,2,0x97981658132403cf0498016580ca2059602cb04bcc0b2c093002cb01944079e0992),
      (231,11,1,0x37c81a4c0d2606f9034800f780b9a048302b500ad4090605cd01ef01a40056a056a013b006040302027600318008c00460063),
      (237,163,1,0x7762a15350a9aeec5216d86aa4355242db),
      (237,151,1,0x6f7b094a49f42294a14a513e844a52def6),
      (237,149,1,0x7a3a251adc02acb076583b805528d6f4744a359a25cd12e946b344b8ed7876bc6897),
      (234,43,1,0xfdf854a8355215d60aeb06aa42a541fbf012d006b8035c025a),
      (231,17,1,0x95102e6021780ee0085e0114420d00c4e0770042f01c8c0d9806cc03918191a085e0627041a0173012a2042f032340f8a03330228842f008a20333019981f14066604510199806e803740333),
      (237,139,1,0x635d1f464fa32c6ba),
      (584,7,3,0x0),
      (585,7,3,0x0),
      (241,7,2,0x27d00e04070204fa),
      (298,5,2,0xc4e041002080189c03c28120c0906078501110071c038e0222),
      (598,7,3,0x222a8fbe47df24455),
      (237,127,1,0x0),
      (234,47,1,0x524019b40cda0a48)]) (by decide +kernel)
  have cert985 : Zone 985 1001 := verify (eval% generateList ledger 985 [
      (237,131,1,0x5ff2957e0abf0bfe5),
      (237,23,1,0x10d88520833360cfd0b7481be4290421b1067e8666c1590064a04b7810680df216e9032502b200834096f),
      (604,7,3,0x1d7a0df2e6f973af4194a2ca51),
      (237,113,1,0x0),
      (237,31,1,0x60a226f7159d8acec4dee30510cb70516028b0196e),
      (512,7,2,0x11cd032dc208a04fb065b88e6809f61045),
      (359,7,2,0xdf706d7c36be1bee010d8044c0226021b),
      (237,19,1,0xcfd041a020d019fa062701f2c0f960c4e),
      (620,7,3,0x0),
      (331,7,2,0x8ff0336819b411fe),
      (245,7,2,0x3bb803dc0b2204c902648164401ee0777),
      (625,7,3,0x0),
      (237,29,1,0x153d8a41054f623af14820a9ec475e2a7b1024867e833f4204905f2820d017ca07230471811ac10680be5039182f9408d608e3),
      (383,7,2,0x113a065b832dc227407d9027b818e2051604f703ec80a2c0c71),
      (418,7,2,0x10810816440b22102),
      (234,37,1,0x15540471850f01720116e84a603cb40d020dac052082f9416a80b900a1e02e4010680b5405f2829041b58094c08b74246c0b2108e30aaa020d017200834034081c54050f0681079681a0410680590848d80a1e0e2a)]) (by decide +kernel)
  have cert1001 : Zone 1001 1017 := verify (eval% generateList ledger 1001 [
      (565,7,4,0x0),
      (237,41,1,0x285c1037481ba50b815dc87cec4b780fb90f9d8aee41f7225bc),
      (237,137,1,0x82d73e4e1f27105ae60541859968f0b09a584d2d1e16134a8935449ac268ca4a12bb30b3302a025766525),
      (504,7,2,0x270c0aca876ac153115951386056542a4d1595031c4549a2b2a0a988ed5818e22b2a),
      (554,151,1,0x37bd8e738739c6f7b),
      (237,37,1,0x1ffe06aa4796822b0174a873f05b0e1383148207b0c475e21fc11580f2d04560189c10fe08ebc3d8629040e7e0ba5435523ffc0c4e08ac03138138309c18b61c2706189c),
      (554,149,1,0xab1e33f259f93563c),
      (554,139,1,0x0),
      (512,5,2,0x834037c81be41068060b00a5c0c1602ca01650182c059400af014b83058027600af005780b28015e013b),
      (554,131,1,0x0),
      (554,127,1,0x0),
      (622,13,2,0x948945ba25224ebad8b744a44a2dd0a50a8b741ce1e293694f175d6ca449a680b8d85c6c34d014a1516e8528525c4d2e26a50a4a78c526ce70f16e8),
      (242,137,1,0x961cab14a0608f73e7b9f40c1158a52c39),
      (554,113,1,0x772e1b094d84aee5c),
      (242,139,1,0xa6ef4650a32854dde),
      (242,131,1,0x8f483f53627a2925a7ea6c7a4124b513d1)]) (by decide +kernel)
  have cert1017 : Zone 1017 1033 := verify (eval% generateList ledger 1017 [
      (242,127,1,0xada25679ab3cd5b447d041ca6538d02d25394cbe8205a4a9c68),
      (242,19,1,0x168f067e84e3421c510e289c6833f42d1e090602db81f480d8206c103e9016dc120c),
      (242,113,1,0x0),
      (554,137,1,0xb72d573a2b9d16e5a7b9f3b005d802f73e),
      (605,11,2,0x6b878f5c8f3943deb2ff990d9c86ce5ff31ef59e7287ae4d70f0cc8812e809741991),
      (238,127,1,0x5f7f898cc4c66beff),
      (238,113,1,0x0),
      (594,11,2,0x871415818ac0d0e282b030f32479925606),
      (238,67,1,0x38658b7345b9a70cb),
      (239,67,1,0x6f3b26ee5a5e471964ddcb79d8e32cd2f22c3b05f447c6a0d160be8961d81a2c3e35),
      (239,113,1,0x8c96b7fc9bfe5192d),
      (235,47,1,0x5c128db68c0c6512628931818c6db4b825101086a4035202021),
      (240,53,1,0x5d7994c95559a43ad47bc9be5cdf2e8f792992aebcc875aaacd17e9836241b122fd3),
      (238,71,1,0x6ac71311570de575d356398448c2246ac72baeae1bc988ad58e23e38c224611247c7),
      (238,73,1,0x45dd0c79cb892402920149712463ce8bba),
      (239,71,1,0x709a19c5961566cb83c2f0f0bcd970b0ab361517fe8ce2ce1342ffd1b0a8785e785e1d1f0bff45ffa3a3e)]) (by decide +kernel)
  have cert1033 : Zone 1033 1049 := verify (eval% generateList ledger 1033 [
      (558,47,1,0x10108264813242021),
      (240,59,1,0x57faa93254992aff54cb32052d029699663eeb18704c3827dd6195a0ad4056a032b4),
      (554,79,1,0x0),
      (242,17,1,0x168f0b34c59a62d1e1669856a055501923147407f8048301b120ff8859083fc028e80ff0056a03d5c14740f57047b8362424180c918aaa02c841ff10ad40b34c2b501fe00ad4047b82b500cc00a3a07ab825fc07d208f707ab823dc15a806c481188198015a803e904bf808c40d8901d380c08060403a7),
      (242,79,1,0x568f85cf82e7cad1f),
      (239,73,1,0x67cc066a997c643de63ce27ec13f60c79c42ba20ef9077c857428c70afa887bccbe315f5146383354cf980cd504cc8266419aa),
      (235,53,1,0x6996344b9a65873f0689734cb15158761241370ade8ec24a8ac39f834cb0cc884d6e2dc1104dc9adc6644209b96e0856f4826e0e140628c31461c28),
      (235,59,1,0x4f06214d90a6c9e0c),
      (558,53,1,0x210487dc83ee44209),
      (240,61,1,0x7742abfd569b6731757fabba15223a3456398bad36cdd9a5d3e2e9f1bb3468ac911d),
      (558,59,1,0x5159224851242a2b243c20ac44878405c31588a1e100b8643c2),
      (236,43,1,0x32a794be8a5f4654f1fea08d18468c3fd4),
      (242,73,1,0x68ac31d818ec0d1584e6b12cc91f7083be41df23ee0c79c259925992735857d40f0a12cc98f381e142bea),
      (554,83,1,0x38bd0ac445622717a0fe3051b428da1fc6),
      (558,61,1,0x8c1c2dde96ef51838085702eb4175a10ae),
      (236,53,1,0xfbc06e2437121f78)]) (by decide +kernel)
  have cert1049 : Zone 1049 1065 := verify (eval% generateList ledger 1049 [
      (236,47,1,0x30d603e581f2c61ac),
      (242,83,1,0x0),
      (238,79,1,0x318f8fa947d4a631f103382b34159a2067),
      (240,67,1,0x7ba9bce89e744f75340c6944d8bade4cb3289b2063499665d6f),
      (239,79,1,0x197582f86658732c3892e41e3717c332eb043e4138d0f1b925c8271a21f2),
      (298,47,1,0x85a83ffc1ffe10b5),
      (235,67,1,0x44b39de20ef10896739d707c94de765cf82e7c1bcec3e4a73ae0d59053ac29d61ab2),
      (236,59,1,0x58522538929c4b0a420440579450aa19fa0cfd0a1542bca4088023080ce806740461),
      (298,43,1,0xb5682a54152a16ad0102004b4025a0204),
      (298,41,1,0x2ed8886886ba00c7e19398434449fe16e710d1176c42dce24ff08688c9cc18fc35d0),
      (558,67,1,0x4ef49007c803e9de9),
      (235,61,1,0x3c0c061386414215c10ae0c828309c7818),
      (238,83,1,0x60748e86cc2883d471ea3985107436c0e9),
      (298,59,1,0x5aa52633552ca86d34c66ad5290da6a9651aa90b3c46a7a14f916788d54829f2353d),
      (240,71,1,0x7b8e88bc94a0a64ce32672941445e4f71d0aad845e422f2155b),
      (235,71,1,0x0)]) (by decide +kernel)
  have cert1065 : Zone 1065 1081 := verify (eval% generateList ledger 1065 [
      (239,83,1,0x0),
      (236,61,1,0x884437c81be411088),
      (554,89,1,0x3b9f8e9a074d0773f),
      (242,89,1,0x63c70c550a09e221218aa31e384424504f0d8904c7c263e1b1204de01e980f4c09bc),
      (558,71,1,0x957d1ab1e046a7a4f4abea1f990fcc957d3d27c08d4d58f2afa2a4b8e98474c25497),
      (235,73,1,0x95b521dcda72c314665cd0d8b97b42a28a51452f6850ee72b6a23540d8b86c5ccb9a1b1711aa0628cd396),
      (558,73,1,0x61cf1177572b46fc837e42e5688bbac39e),
      (236,67,1,0x5bfe8a1e1029422cf143c2dff4459e814a),
      (239,17,1,0x6b0c2c14173e04718582835861221060b0470e118e1045082283d5c12fe0cb201b58305824420b39024f826640fff097f07ab8238c2e7c08e301c70231c238707ff84cc8127c1672038e047180dac196400770016c00b600ee),
      (590,11,2,0x472804f6827b48e50),
      (298,67,1,0x9e35aa985d8aa4ec76ce034369a1b4d9c05530cf1ad28ca5f442fa2251949d8eec55),
      (298,53,1,0x56f40ade9531e83e141f0aa63c90ec34cb1a65921d856f4ade80f768585c2c2e1eed),
      (238,89,1,0x0),
      (240,79,1,0x0),
      (236,71,1,0x21010b0a4585242021271837781bbc24e3),
      (241,47,1,0x4e1e9e5a0f2d09c3d2f8d0ba285d145f1a096f021c810e412de)]) (by decide +kernel)
  have cert1081 : Zone 1081 1097 := verify (eval% generateList ledger 1081 [
      (241,43,1,0x3d51991c8c8e47aa325a007ba03dd04b40),
      (236,73,1,0xb8a3c347a1a3d7147),
      (298,71,1,0xa8e726a85447e8ff74d50d47391feea23f1aa90c22461123552),
      (239,89,1,0x21fbc52be43cb07ff8dfe46ff235310a57ca57d0fde248103ffc52be6a620fff21e581ffe4902),
      (235,79,1,0xa769c0ce2950245ba819c53b4da3b097364b9b34760bbcc3e5622dd52a047cac5de6137104a10250826e2),
      (558,79,1,0x16ae83c7c1e3e2d5d),
      (240,73,1,0x9d024ac4256213a0475a09c32daf28c59d66a80afa98b3ad79459d31f5e0faf0b3a63865bad04c4c2229720ef85a3c6900323019180d20057d4cd50114b989842d1e41df),
      (241,59,1,0x6aea2d0e96874d5d444e90621ce1dc4f8327c19c3b8310e89d2),
      (554,97,1,0x4b97894884a44972f),
      (240,83,1,0x592910eb4875ab25218f708064403231ee),
      (298,73,1,0xaea8aea7e6ec8267f95b53be21df112b6a69c0922dd905cc59d62ceb20b9753f5d515d4fae56972b4ba9f3d2a9077c916ed38120ef9e9544cff3764133f8732c3996267f),
      (242,13,1,0xfa407ae43d721f480f5c84f6832b414f90a7c8656827b41eb909c6838e0271a0906071c04e3419c80c4e062703390120c138d02cb00e38071c059600c08026801340181),
      (242,97,1,0x7f14b3b89b4226de267713f8a587ca8d5e4b3217ae91abcc3e536f136844bd749664),
      (241,41,1,0x67241356d98ca5fc62fe3331949ab6ce48),
      (235,83,1,0x4d2a094c04a609a54),
      (558,83,1,0x870994564a2b30e13)]) (by decide +kernel)
  have cert1097 : Zone 1097 1113 := verify (eval% generateList ledger 1097 [
      (241,53,1,0x685810aa91db419282155342c04c302155121d87dc842aa26180fb9090ec32508eda),
      (236,79,1,0xb48737b861b6ceefc777e436d9bdc3690e2bf9959a0acd057f3),
      (298,79,1,0x263044749984acc2548e9331820e0a84dc426e21c15),
      (241,67,1,0xb1b52b9315c99636a4e410a88c9c822fa217d11390454469c82),
      (237,107,1,0x3a840d2a869547508),
      (554,101,1,0x0),
      (238,97,1,0x0),
      (242,101,1,0x71650e4d4726ae2ca),
      (512,43,1,0x6f901dfb931b4899144c8a6368efdcdf20205586edc376e40ab),
      (239,97,1,0x8f3a33b89c224af0e6771479d15e1ce1124f9221279093c9f24308015380a9c06100),
      (236,83,1,0x9bdc35e6df34c7b346bcdcdee0f668f9a626f70f6687b344dee),
      (237,109,1,0x1dce06b4c6a721ec30f618d4e435a63b9c),
      (512,47,1,0x78299de14ef0af053369e8c33c619e6d3d),
      (554,103,1,0x777036eb9b75ceee06c6e8fca88cd20e5b1f95363741cb64669072d838541c2a0e5b),
      (298,61,1,0x97e7a4422371c3cc38cf1b3fcde370b54a67f9c678d864e79865aa53c6e122112fcf48841e618f30cc3273cc32442079871b8e),
      (242,103,1,0x55e6a0c39061cabcd)]) (by decide +kernel)
  have cert1113 : Zone 1113 1129 := verify (eval% generateList ledger 1113 [
      (558,89,1,0x0),
      (238,101,1,0x9dd01b9e1a3c8257b373c4ee80b18a52da296d163144af6d1e4),
      (241,61,1,0x91ff13a75ea8c8e7e66329470923fe58de473f3d518b74838b62c6f247fca384cc65274ec8ff8716c5ba4),
      (359,47,1,0x0),
      (512,53,1,0x9e614e7167984ade89ce2cf30a5c4cc9db7e812c46dbb76ac7564edcb899874a4137588dbf4095bd13cc2563ab76ed32cc74253a12a6598826ec3a5),
      (554,107,1,0x0),
      (238,103,1,0x1c2a038541c2a3854),
      (512,59,1,0x768931f458fa2ed12344b987ccc3e66897),
      (239,103,1,0x0),
      (512,61,1,0xbe5ab635ae13f0fef8c26a6ee61fdf709f6c6b5f2d5684824754ddcc6134961e320a190512c3c48eab424),
      (242,107,1,0x95372714938a52a6e),
      (554,109,1,0x0),
      (239,101,1,0x60a91b9e0dcf0c152),
      (359,43,1,0x94e7ac70e0e5ee6f5737ac1cbd9de0875a58e1ca73d60bc2e314e8693fd10eb4cef027fa27434815634a31a51902ac5c62b05e0677824f4127a0cef),
      (359,41,1,0x93fc3b755ff54d1a576eac9fe1a34affaa50289ca0d3d1c0c553da91e140f0a07b523941a814418aa9e8e),
      (242,109,1,0x372383f981fcc6e47)]) (by decide +kernel)
  have cert1129 : Zone 1129 1133 := verify (eval% generateList ledger 1129 [
      (238,107,1,0x0),
      (512,41,1,0x8955c0be605f312ab54152308d1846a82a3e0e8ab0ce4b454152fa5869b4a82a725a15619f07434da5f4b),
      (331,47,1,0x6f0412a291abc268e2feb05f289514de081347235782f945fd6),
      (245,47,1,0x494105d8466d023a0190f8b5645ab2321f11d00cda02ec2928205c880df412ba08d5046a8257406fa0b91)]) (by decide +kernel)
  exact (Interval.thenDo (Interval.thenDo (Interval.thenDo cert921 (Interval.thenDo cert937 cert953)) (Interval.thenDo (Interval.thenDo cert969 cert985) (Interval.thenDo cert1001 cert1017))) (Interval.thenDo (Interval.thenDo cert1033 (Interval.thenDo cert1049 cert1065)) (Interval.thenDo (Interval.thenDo cert1081 cert1097) (Interval.thenDo cert1113 cert1129))))

set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 200000 in
theorem check1133 : Zone 1133 1175 := by
  have cert1133 : Zone 1133 1149 := verify (eval% generateList ledger 1133 [
      (239,107,1,0x97132f8b60ea4e1b470da41d499c5879365f16cb898f26cce2c),
      (235,89,1,0x2c3e491be87ef1bfc97d2cbe9648df587c8dfe50fde),
      (238,109,1,0x732fa923569ea74365246b997ce86cb4f5),
      (359,53,1,0xbf4c1dc2ef3ab495bb0b5b503692b779d59bcaa2a4e395670cb6a06d85ad7300b6305b182e601152737953b85dfa60ee1622973865c72ac9f6a168f114b9dc2c2d1e4fb5),
      (331,53,1,0x9e98150398a307b2f3d97b1460a81d3d3018040a81c540e3008),
      (331,43,1,0x5bf69cf1935427ea63f5326a84e78cb7ed247306824341248e6),
      (245,43,1,0x6fb327aed3d76df662fdf0d3a469d25fbe176103fd41fea2ec2),
      (245,41,1,0x8c89bcc923226bfb579924644de6489c2771c72f6857f6b19135ed0b8e39384ef32444778f960da346a8135409b468c1b6410629148285c820c60db1f2c223bc142e5229),
      (383,47,1,0x85150e698aabe0cda1cd3428a819b4555f),
      (359,31,1,0x162528edf4f41a7a0d1dbeb1292e9f12a6095305d3e24068cc886644480d0cb701aa40d52196e),
      (245,53,1,0x7be8b02fda1604eac605fbdf453cea43e92756342c087d29e7509d581f2c0f9613ab),
      (331,41,1,0x20830618980db9e309c72a2cd8701c116acfdc025283c61406dcc313041823af116ac8b56e03822d591d78701c0802166c38e544a507ee0059b02cd81004380e),
      (603,7,2,0x186787e2c3f1630cf),
      (590,7,2,0x55459539ced3043602a73aaa2ca8702c0621b01da60580c5438),
      (383,43,1,0x9701126fe08b432dc62ef080d94a96876243b12952c937f2e022473028b065b9045a101b31778145848e6),
      (240,89,1,0x95aa927f9f0b817b55db196f20b790bb6324ff4ad547ab819910cc88f5702f6af85c074d02de416f20e9a)]) (by decide +kernel)
  have cert1149 : Zone 1149 1160 := verify (eval% generateList ledger 1149 [
      (418,47,1,0x61c12df1d6f8ec382),
      (241,37,1,0x621c1470974506a605b6a9030140be558845cf0ef58fb905e5636b71a0e0d4c0ba28341c1b5b8c7fe0f522f2b1f720ab10a05f28e1310e08180b6d51deb22e781ea463ff),
      (359,29,1,0x553ea82fd417eaa7d4f4c0f939378696644de1a0b5d2cc89bc348f0a1279093c91e1416ba6f0cc63e4b3229be8d4849664631f1f2727a606a42537d15ce87850573a1a2b0f0a0ae7434562b9d),
      (331,31,1,0x50871421cede457cb2da70ce2caf9676f22843a843867165b4e),
      (418,43,1,0x6d4eab0ad5856da9d4ffb27aed3d769ff612e58468c234625cb07a482bac15d60f49),
      (418,41,1,0xaee44644e32275dc879bfab7b5b53a2fe35ebba1d555bdaf37f4e138e0390eaabd772cd805348a82a1c0727fd85348701c9c2717f1b6a74380e54150a69166c029a44ffb),
      (383,41,1,0x8b041a10e26fa811669f52308d1846d3ea408b44df4d087160831a6166c0b360634c),
      (239,109,1,0xb1bc42a6aa94135f8aa50355226bf154a09aa149a224d113542854d58de1d0f4bf9a6aa455281aa90bf9a6aa412a0d7f34e87a5fcd355212a0c6a723539254189506d54811750166c0b3622ea),
      (245,31,1,0x385e93128989470bd1fc98c14460a23f9317610406c5c08210f10878b81020362ec206e701e840f420dce),
      (512,37,1,0x7a3a16435d36abd316cc616a959cc875f065e523a9d7a62e9b54f3098a31359683864d659095d22108386488419d5d22103c204753b2f2916e8689741c326b2d070c91083ca99ce30ebe0ce6439c61e54cd12e8b7433aba4420c5189e612d52b6630b21af474212ba6b2c78409108),
      (288,43,1,0x38700b9705cb870e0)]) (by decide +kernel)
  have cert1160 : Zone 1160 1170 := verify (eval% generateList ledger 1160 [
      (359,37,1,0x754e18705bd287f30537791e2d2cc870cb43918b9f105ae7c9c3f9837a50fe605a3c3e4e20b5ce196966430e0baa70c38241c32d1e1fcc0b478478b23c5a9bbc8f165a3c20e1987045cf88723),
      (288,41,1,0x64e6203b501dac9cc),
      (245,37,1,0x79921953dcd5883d071d1b4dcda6e6e3a358819b8915a024a254dee1d395273e78dc43cca049107a0e6ac409221e64f1b8939f3a72a6f70e6ac654f37122c40cca9ef32432a79cd58944aad0113390474023a02672),
      (245,29,1,0x50b6a6f7142da87994dee285b50f32a16d3d5798ad8c56c7aaf30c483cdc5a661f2c0f960b4cc1e6e6189),
      (418,31,1,0x1a7d48c2368afaa36576aabb55546cb457d1846d3ea3e0f9237cdc645828337712034b0506e32246f9f07c901a66ee),
      (331,37,1,0x7bb419c59d5708620651a9af6160144b7253d42878143c0a7a84f4c1dbc913f4836843103aae106d089fa3b7927a60d7b0ca35338b3dda096e4b00a143c0818040c02878),
      (581,43,1,0x62a4a8659432cc549),
      (602,7,2,0x4ad708ce110f26c9f364fa21e4d5d42a4d15269aba8549a105a119c256b820b42a4d),
      (581,41,1,0xa5ec1f1c6919e9a129a268e03a2e791096884b45cf1342548cf3e38d2f60f6a43da91ed49ed48701d344d),
      (418,29,1,0x611e96a95702ab1bc5c0aa6a856378b8154d50ae05505ae197d2d52b08f46716238c19c587bb458de2a7b153d8b1bc4f4c13d311c60ce2c3dda338b0cbea0b5c27a627a6)]) (by decide +kernel)
  have cert1170 : Zone 1170 1175 := verify (eval% generateList ledger 1170 [
      (383,37,1,0x843c1b8c9f5d08f607b36a4df9b04e73485e1714299667041c354c41fc992ebc69f549bf3d9b526fc8c7847b03eba118f0937e3f932a620e690d8273719421e0d3ea975e28532f0b88386b338153107d743eba2a62),
      (240,13,1,0x18f0082a047800e70119882cb0415031e00e8083c2826ac1275093a84d581e141d010785035a01ce023c0073802cb01c46072906b403c28165823310596039c010c2055503948388c0aaa0861),
      (564,41,1,0x28cb3465956532a1c150e0aca63da9150e0a8707b52),
      (596,7,2,0x81563babddd5f02ac317a91abc8d5e62f5),
      (418,37,1,0x97c243a422a88738787f7c07f61d212f8487481aa920e18965080fec3fbd8a92548d60dd9fef16378854d4d50a4d112ca1070c4b281aa9126889aa142a6ac6f0ff78c1bb3f3b8bbe4f5b450f039c3c5510d5490e90355225940d548548d35520bbe4a91ac5492a469aa90a1e07ada177c9f9dc5df26aa4)]) (by decide +kernel)
  exact (Interval.thenDo (Interval.thenDo cert1133 cert1149) (Interval.thenDo cert1160 cert1170))

set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 200000 in
theorem check1175 : Zone 1175 1195 := by
  have cert1175 : Zone 1175 1184 := verify (eval% generateList ledger 1175 [
      (635,7,2,0x70bd1421ca10ee17a),
      (288,31,1,0x6f680cb709666389a1c4d12ccc65b8ded014e3898944c4a29c7),
      (288,37,1,0x932a1ea8e2e789f9088561f1bdac8e855468b69670579588d815212a71513f21173c4e2a290951b02bcac42aa3591cf8df10ac3d51c9950b382d16d1c2f0a38451c2385e),
      (589,7,2,0x7f928dfc97afc8bdd45eeaf5f8aca6369d1bf93fc946d3a5653),
      (288,29,1,0x1df3aef9d75ebb18f98c7cebd761b4af2b186d2a4255e5630da5484ac3694a419ddf8eefc948337e78ec78763c6fcf1b5b896f05f280d0712de0dadc1a0e2f9403e880f18078c07d1),
      (564,37,1,0xa43a2236e6f38b21074da990a5a5189de95b96ab9d16421379c573a2dcb53bd2d28c446dd21d111b65c113214ba6d4b82288db),
      (606,7,2,0x8f2c21b390d9d1e583a7994e24a71274f3),
      (504,37,1,0xcbb6251aed5289713abfe31242a74cedc180fe9ba45db8353a674362b94594b04ea0651ab0251892157fc624822dd18128ca355728ba1b12e276a944a35e5db116e8c49045ba1ba4516e84ea03748c07f4dd228b742750329609d408b74),
      (504,31,1,0x22396dccd7a7cbd3e5d55c50876e66c472d2034734839a424068d3ea3a1b2843baab8743669f5)]) (by decide +kernel)
  have cert1184 : Zone 1184 1191 := verify (eval% generateList ledger 1184 [
      (630,7,2,0x8879185ecc2f710f2160304114208a2c06),
      (482,31,1,0x0),
      (600,7,2,0x6ff92952d4a96dff237fc96404cc0a408b2c809bfe481166605),
      (504,29,1,0x7a05af2e9e172e86c785cb28d5d0d8f0b9651abc2e590b292795e5d3d02d79749e984f4c2f2e924f2c85925aa8d73c86ce2e7c21b38a1c46b9e4b55173e10d9c50e24367027d81298094c04fb),
      (416,31,1,0x26402f6c788e5c472ded8f320150872036108f63377406c28438d3ea508728439a7d466ee847b0b81032dc196e1702),
      (637,7,2,0x82ec210498c087fab420941760ff56c6042ac40f74c7ba65588),
      (416,29,1,0x911d353261a1703c48685b87fe07890d0b70ffc342da993223a25aa8cfd096aa2d3319fa12d545a664b55)]) (by decide +kernel)
  have cert1191 : Zone 1191 1194 := verify (eval% generateList ledger 1191 [
      (504,23,1,0x17dd674364ffb105a109e4416840e989e0ce86cbeeb37079b83c82d09ff620b4213c86aea173e13c1a074c4026173e0b9f0d5d42e7c2013),
      (416,23,1,0x81e22fcc1cce6d2696ab0a0789a4d2e6735f9840f1147086ef5488c8b0a503c4d561377aa8e10bf3019fa242e8a384777e19fa1614a44645852262f1470921744c5e2c290cfd17e6033f43bbf),
      (504,19,1,0x2b688bc84ab7251a428d2156e48b742c2920788e86c743640f1179095b44585245ba10e280f3c079e21c5)]) (by decide +kernel)
  have cert1194 : Zone 1194 1195 := verify (eval% generateList ledger 1194 [
      (618,19,1,0xa896bc35e5fdb1dbe92a1aa36642b4d3738edf4bfb6215c56c385d9367ede1af512d6cfdc2ec9a6e7215a546cc950d2e267a763d3b25c4cf4ec47183aa71292ce498138d32d515f34af9a65aa2b61c42b8997c46af25259d5388e307a762357932f88d5e2d591c930d4446a22392616ac91abc510c16580b2c0a218271a724c)]) (by decide +kernel)
  exact (Interval.thenDo (Interval.thenDo cert1175 cert1184) (Interval.thenDo cert1191 cert1194))

set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 200000 in
theorem check1195 : Zone 1195 1345 := by
  have cert1195 : Zone 1195 1196 := verify (eval% generateList ledger 1195 [
      (618,17,1,0x285bcc58f9330bc9ba13c8cf3084f20a935ff5461c1793749985d538aff56798427919e608cc463b5a13c98ed6748b62c7d0b7965eeb2f757fabaa71517a68754fda9bd291988cf3046621d22d198852e04662102fd174c2599427931dacffaa40bf3db98cb54e916c76b3a45a3310de949fb5343aaa2f4c382ffaa30e089c68a5c08cc4205fa3310817e7fd51fd78a4d465aa7b731526c2790526a3faf138d187044b328ba60f1b8664433221e37)]) (by decide +kernel)
  have cert1196 : Zone 1196 1212 := verify (eval% generateList ledger 1196 [
      (717,3,2,0x5e800e0015000900048002a0007e0038001c002f40070003f),
      (718,2,4,0xa8004ec02760150003f000c00060007e),
      (722,5,3,0x0),
      (718,5,2,0x26101220091004c2),
      (917,5,3,0x0),
      (723,5,2,0x39181b300d980723),
      (726,3,3,0x15180578038400bd00af00a8c017a01c2),
      (721,5,4,0x0),
      (718,269,1,0x0),
      (718,241,1,0x4e341e988f4c49c68),
      (718,313,1,0x0),
      (718,271,1,0x80172116108b1002e),
      (718,283,1,0x0),
      (718,251,1,0x0),
      (718,239,1,0x0),
      (718,257,1,0x0)]) (by decide +kernel)
  have cert1212 : Zone 1212 1228 := verify (eval% generateList ledger 1212 [
      (718,379,1,0x0),
      (718,263,1,0x0),
      (718,233,1,0x0),
      (718,373,1,0x777a21a210d10eef4),
      (718,229,1,0x0),
      (718,359,1,0x0),
      (718,307,1,0x0),
      (718,331,1,0x0),
      (718,383,1,0x0),
      (718,281,1,0x0),
      (718,211,1,0x0),
      (718,389,1,0x0),
      (718,311,1,0x7b4e9af60dd1a471835ec3da748e306e8d),
      (718,353,1,0x0),
      (718,349,1,0x0),
      (923,5,3,0x18448a314518a3089)]) (by decide +kernel)
  have cert1228 : Zone 1228 1244 := verify (eval% generateList ledger 1228 [
      (718,397,1,0x0),
      (718,293,1,0x69de8a1e050f0d3bd),
      (718,367,1,0x0),
      (718,199,1,0x0),
      (718,347,1,0x0),
      (718,227,1,0x404987ee03f708093),
      (726,5,2,0x4ec013240fc003480264827600992037201b901324069007e0),
      (718,277,1,0x0),
      (718,223,1,0x0),
      (718,337,1,0x1e14083a441d23c28),
      (718,317,1,0x0),
      (788,23,2,0x0),
      (719,11,3,0x0),
      (920,17,2,0x4f38274793a3c9e70),
      (908,5,3,0x23310cb20659046620520809a004d00a41),
      (784,5,4,0x0)]) (by decide +kernel)
  have cert1244 : Zone 1244 1260 := verify (eval% generateList ledger 1244 [
      (837,5,4,0x0),
      (858,19,2,0x0),
      (718,19,1,0x67e815e00d2004280344012b40af00cfd025681a2008500690),
      (839,5,4,0x0),
      (718,17,1,0x59401dc0154004a604ec01be40ee00b28037c827600dd002d802ec00604094c0aa0016c01ba0030205d8),
      (844,23,2,0x5e058d5486aa4bc0b),
      (723,3,2,0xd2005a002d001a40078001f800fc00f0003f0015000a8007e),
      (718,29,1,0xb54057802d5013080af005aa0261016a8032c011800b54057802bc016a808c00658),
      (742,3,3,0x6c48207c103e0d8902d4809b404da05a900af0021c010e015e),
      (718,31,1,0x834030701930071c060e041a00e380c98),
      (718,7,2,0x0),
      (723,2,3,0xc400498024c01880069001e000f000d2),
      (899,5,4,0x0),
      (723,257,1,0x0),
      (723,233,1,0x1ef206f9037c83de4),
      (723,7,2,0x4c900e1007080992)]) (by decide +kernel)
  have cert1260 : Zone 1260 1276 := verify (eval% generateList ledger 1260 [
      (723,239,1,0x795e2aa815540f2bc),
      (723,227,1,0x0),
      (723,197,1,0x85e61dbc8ede50bcc3b4106ed037687682),
      (723,193,1,0x0),
      (723,251,1,0x0),
      (723,241,1,0x754e2de4d6f26ea9c),
      (723,263,1,0x0),
      (914,7,3,0x0),
      (977,17,2,0x76d43aeb5d75aeda817fe875683ab42ffd),
      (723,229,1,0x0),
      (944,17,2,0x18e701b580dac31ce),
      (915,7,3,0xc91845ac22d61923),
      (723,191,1,0x0),
      (723,211,1,0x0),
      (723,167,1,0x30ed0834041a061da),
      (723,223,1,0x0)]) (by decide +kernel)
  have cert1276 : Zone 1276 1292 := verify (eval% generateList ledger 1276 [
      (723,173,1,0x0),
      (723,181,1,0x89df138d09c6913be),
      (723,199,1,0x0),
      (723,157,1,0x0),
      (723,179,1,0x885921c51795868e2438a442c8d1c4bcac),
      (723,163,1,0x5f821aa90f4801abe35522fc10357c7a40),
      (925,13,2,0xf1b80d481964036b01b5832c806a41e37),
      (723,151,1,0x1fda0842042103fb4),
      (725,7,2,0x126002f4017a024c),
      (723,139,1,0x5f0522dd116e8be0a3eb68483024187d6d),
      (718,13,1,0x6040241816c00b2c059602d80165807380483030200e700b2c038e00d2008f003e901f4811e00690071c01040034801a402080046000e00070008c),
      (718,11,1,0x51d00ee00c08057802bc0181009a00268021c00ad407700a3a015a810e004d004d000dc0057802bc01b8),
      (723,31,1,0x153106e7037382a620c4e048a825c80aaa091506270155412e4),
      (723,29,1,0x10fe0834043f81c8c1068087f0391821fc0cea05320299019d40570022e413080690045c82b800d200984),
      (960,7,3,0x0),
      (956,7,3,0x0)]) (by decide +kernel)
  have cert1292 : Zone 1292 1308 := verify (eval% generateList ledger 1292 [
      (723,23,1,0xff005588396c08fc0d7a041a02ac41fe0092a0165020d01af405a900a1011f81cb60450014200b281254028402280078c033c019e00f1805080b52),
      (971,7,3,0x6123a12290914c247),
      (968,7,3,0x6ae0202810140d5c),
      (723,19,1,0xa640348020a8090606900532015d203d404ec018f0120c1054031e0276007a80ae9),
      (840,7,2,0x8ce0278819c804c904f10467009920ce4),
      (742,7,2,0xb6d059942cca16da01ea004ec027603d4),
      (981,7,3,0x0),
      (991,7,3,0x9d6eba855d42b3add),
      (804,7,2,0x1603096f04b782c0603bb8031001880777),
      (992,7,3,0x0),
      (995,7,3,0x0),
      (801,5,5,0x0),
      (996,7,3,0xa050303c181e140a),
      (999,7,3,0x0),
      (723,137,1,0x6dc92fe81a2b0c76063b0345617f40db9246a421b710db88d4822c90fff07ff84592),
      (840,5,2,0xd89039c0345618ec0c76068ac1ce01b12056a0106809d80339020d02b50082a0214019c813b00528009a010a0105401340294)]) (by decide +kernel)
  have cert1308 : Zone 1308 1324 := verify (eval% generateList ledger 1308 [
      (943,13,2,0x752da1f993614865e43f33a96d0cbc9b0a152681298238c04c9026484718094c2a4d),
      (726,173,1,0x0),
      (726,167,1,0x49638c4e0627092c7),
      (726,157,1,0x0),
      (726,163,1,0x8f4327fd96ec0281d4ffb47a18503ab760),
      (924,7,4,0x0),
      (726,151,1,0x966914eb0bf1c318c29d64b34863185f8e189c0b0f4587a3138),
      (982,13,2,0x279c057802bc04f3805f10071c038e0be2),
      (726,149,1,0x92ac2c8696435255832ed83138ae9c375f1baf95d38189c65db),
      (726,139,1,0x8e87b44b9a25d1d0f),
      (722,157,1,0x44b01266093308960),
      (722,31,1,0x80d833f41cd20e69067e8406c14820791843d01b200fbe047183c8c29040d90087a0238c1f7c),
      (726,131,1,0x70d59def8ef7ce1ab),
      (726,127,1,0x730c95158a8ace619),
      (722,151,1,0x94a40c63063192948),
      (726,23,1,0x1b63067245fa020131588835e850dc189c10098bf4036fc085e0ce48db18325014370c4e0a1b8286e1928087d80f1820b4033306bd0ac4419e0078c042f06df80f180cf002d48136809b405a901e3043ec0666105a)]) (by decide +kernel)
  have cert1324 : Zone 1324 1340 := verify (eval% generateList ledger 1324 [
      (726,113,1,0x3ab514db4a6da756a),
      (932,11,2,0x47c71d8a8ec548f8e1b2d8b018580c365b),
      (722,139,1,0x847c29b31a2161e145366423e0517204ec0f0a3442c09d828b9),
      (722,23,1,0x1a0e09e9859d81b5813d30d0703d18094c0dac0b3b01928057804a607a300c94056402bc032500ac8064a),
      (722,29,1,0x1c520dac071482f941b580e2905f2838a41586078883c442b0c0cda03fe429680e7e07fc866d01fb80af007ee026101cfc14b4057803f7013080fdc048800658032c0910),
      (722,137,1,0x78503ade1d6f0f0a075bc38311c188eb78),
      (722,131,1,0x7fee1ca81f57c850c42863eaf8e540ffdc),
      (722,127,1,0x4e229dc40ee209c45),
      (972,3,3,0xf1a86d4436a21e350d890675c33ae1b1209990218410c21332),
      (804,5,2,0xf76875d03ae81eed0c71027d013e818e2005b000d0006800b6),
      (726,19,1,0x115e071c03e5813b00e3808af031380b220c3f0362427601f2c0762025681b12187e06ae01a401644189c04ad03b100d200d5c02df012b40a6402760256816f804ec053200ab0042802140156),
      (722,19,1,0xd3f81430269811c6095a03e58238c134c0834029901f2c12b40532041a00a181a7f),
      (950,11,2,0x64c317c054c1098324c1929820be02c986),
      (722,113,1,0x7b980dcb5e140a9f154f8bc2806e5af7301b968a4105208372d),
      (723,11,1,0x6930253012980d260483020d01068090603de018100e70039c032880dc00c0807bc0226010680834044c01ce01ce006e00651),
      (726,137,1,0xa4adc7dc27bc4a4d49d024ac4256213a048fb85256dd914d98c6cc63b229ac346ca369f6329299494d3ec526a4f788d946d61a342d97fe8bff4685b)]) (by decide +kernel)
  have cert1340 : Zone 1340 1345 := verify (eval% generateList ledger 1340 [
      (723,13,1,0x8880430821841110086102b501b580a410680015001998041005f282d5016a80be5056a04308155404ec0520836b00b60033302d8003480a800d0002a00104009d80aaa020803330082005400199816c002d800d20069016c001a4016c00690015000a800d2),
      (723,149,1,0x6cc616a959518558f61c81daf13cc2628c45ba1a25cf2a6738c3b5e30e40e7187953344ba2dd0c5189e612d52b6630ab1eca8c1d1a093a849d43a34),
      (725,3,4,0x0),
      (992,5,3,0x7b2bac6f16378f6571c6c836241b1238d9),
      (725,31,1,0x2a810843c989412751b8c8bff45ffa371910879540841640627093a931281cd208f7047b839a40c4e20b2)]) (by decide +kernel)
  exact (Interval.thenDo (Interval.thenDo (Interval.thenDo cert1195 cert1196) (Interval.thenDo cert1212 (Interval.thenDo cert1228 cert1244))) (Interval.thenDo (Interval.thenDo cert1260 (Interval.thenDo cert1276 cert1292)) (Interval.thenDo cert1308 (Interval.thenDo cert1324 cert1340))))

set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 200000 in
theorem check1345 : Zone 1345 1464 := by
  have cert1345 : Zone 1345 1361 := verify (eval% generateList ledger 1345 [
      (1001,5,3,0x29040652c32965208),
      (987,5,3,0x15e64abb155d8abcc9137689bb42fa915588aac85f51e528cbc465e23ca5),
      (722,17,1,0xeb285e1037c812980d4802e7c2f081d650af004a6025301be4094c057802288071c05cf86a400e381144),
      (964,5,3,0x6c1b0f618d08631a61ec3360d8634c6843),
      (966,3,3,0x13320410024ea0514089d014ac20802664082002f401cb6054605e80410017a0051402a30396c0a56113a028a049d40a280bd0),
      (725,29,1,0x263b9275098ee403b24ea131dc8ebc289b202b0c17c80764c771d0e8bb0860be405617610e8745136475e0f4b036242ad20ec40762055a41b121e96),
      (919,5,2,0x144d856a037580d7a0ad40a26c24a4114608a304948207c062706eb035e81af41bac06bd0375815e0039c0313840f80c4e030201ef0039c07380af001810189c01ce03de),
      (726,17,1,0x12a205cc042f01dc010bc0228841a0189c104503bc43b8021780e4606cc036601c8c0c8d042f0313820d00b980951024ea09f6085e064681f140666078503bc41de2208a077883c2813ec12750451085e011440666037c809d80ccc0f8a0333022880ccc037401ba0199804ec06f9),
      (725,23,1,0x22970918c794a24ea149e8323449d43ca51231914b8389a127509b402d4824ea1c4d06468a4f416a41368),
      (998,5,3,0x62701a5e151ce78a53c52aa39cd2f0c4e0),
      (725,59,1,0x5cc3a8729542c975950e52e61d2eb2aa163ec11a724d3927d82142a818e40c722855),
      (913,59,1,0x41141b6d0db688228),
      (725,37,1,0x39960bff4da883e70344b9095ca7b2342c28f988c7c93a8375f22e7843ec84ae6897212b8fef480763d2c1fde9095c7ce06d441e96100ec79683a891d448f2d06ebe49d41a1614f645ffa732c118f947cc385e0999087d9173c1848087004cc870bc10e00c24),
      (725,61,1,0x6193a3fdd6848370b47fbb0c9cc31e3db724ea064147b6e618f1cf3850106e16b4240c8292750280839e7),
      (913,61,1,0x44e808c1c460e89d0),
      (724,59,1,0x64d48dd41560424a545ba1d628eb148b74387704d70913240882044122646ea0c9a91252aac0826b870ee)]) (by decide +kernel)
  have cert1361 : Zone 1361 1377 := verify (eval% generateList ledger 1361 [
      (976,5,3,0x0),
      (724,61,1,0x781827511b1ac9ff64ffb363593a88f03007260280814040e4c),
      (722,149,1,0xb54a25c4ea3288e99a2f831791d0d8ae51651ab02518bc945f062f222dd18128ca355728ba1b12e276a94474cd465116e8c5e445ba13ca09e508b74),
      (725,67,1,0x6b2ca1979ac34b55f5aafb58690cbcd659),
      (913,67,1,0x2fa206698334c5f44),
      (725,113,1,0x9c09c293e149f3813635124ea12750c6a2),
      (725,71,1,0x54e7217d50beaa9ce),
      (990,5,3,0x0),
      (726,13,1,0xe10020d0333019230ccc04718324619980c91840f82e4413470a4f03504270007e009a385c882664061808e306660238c0c4e081f0648c1ffe076206a0852781a4009d806270471813b00d200444004ec10681c2003f004e000fc0061803b103ffc0c301332030c01f800444013b009d8222002760222009d801f800fc013b),
      (725,73,1,0x0),
      (724,67,1,0x4ddc9ab210eb436f6356426ee4cc241b7b2a878d5486dec875a1aa91543c494820fa107d0929036f66612),
      (913,71,1,0x4aa621f990fcc954c21d60bad05d6843ac),
      (1000,5,3,0x66052308d1846cc0a),
      (722,83,1,0x6866134a934a82e7c2695343305cf89a54),
      (913,73,1,0x31e717ed0bf6863ce),
      (913,113,1,0xad08134fd8d44396c269fd68409a7e396c1cb631a8872d84d3f)]) (by decide +kernel)
  have cert1377 : Zone 1377 1393 := verify (eval% generateList ledger 1377 [
      (956,11,2,0x8860b820dc10710c16baaac4fd627ed755),
      (985,5,3,0x0),
      (724,71,1,0x802216e19baa468d640111d1f0e8f88022346b37548b70d00441f1005d302e983e20),
      (726,11,1,0x9dc837c8271a049206f904ee41be40d2606c4831381a4c0df2069001ef0189c0d8905cd0241815a8056a04d5809a0120c0b9a03de034800ce406270313819c80ad40ad4027600c080924138d0181013b004d009ab006300118008c00c6),
      (726,89,1,0x43ad0f35ccc6c32101e6ba1d6864206636),
      (725,79,1,0x36010dd7c865e3c2d1e1690cbc6ebe6c02),
      (930,5,2,0x189c082004aa60eee10400c4e01e14090607770954c120c0f0a022200e38071c0444008880138009c0111),
      (722,89,1,0x6158278bd3c5ec2b04f179aa90d5489e2f),
      (724,73,1,0x53d60ef8877c4a7ac),
      (913,79,1,0x82282de756f3b0450316012e6c973662c0),
      (914,43,1,0x37fc96ed8b76c6ff9),
      (724,19,1,0x19fa0834051a4168f11ec8444841a033f40e7906aa4381c17610d54873c831380f960bb0870382d1e28d2088908f641f2c189c),
      (914,47,1,0x7d4db1c41a81a651063883ea6d0de22df03288350345be086f1134702df016f8268e),
      (724,79,1,0x3ea51dbc8ede47d4a3b79159a0acd076f21371033d819ec26e2),
      (725,83,1,0x77f8af6adb8f07d825ed5bbfc523cc375f3ec1371e06ebe91e617d48230451b41a430d218a36811822fa9),
      (913,83,1,0x0)]) (by decide +kernel)
  have cert1393 : Zone 1393 1409 := verify (eval% generateList ledger 1393 [
      (914,59,1,0x8d29935c18678a48e524730cf0cb465a582d2c1968c9ae11a53),
      (914,53,1,0x8d9c302fde40abfca605fc6ce17f94f2055b4d238191c0cb69a1164079bc3cde22c8),
      (914,61,1,0x97c937fca16b4c67d6ff94be498cfb0b5a),
      (840,47,1,0x62f52a1c150e0c5ea17220388c1c462e44),
      (742,47,1,0x7972a1bc5847a643e4378bcb94c87cc23d2c5690860843058ad06e283138189c0dc5),
      (742,43,1,0x61009fbf0fdf8c2013dba8ac4456227b75054a81e3c0f1e0a95),
      (840,43,1,0x69462e31178ec2a545c6234a311a3024f43aca1a518ea9c60143616153f8d28c7594300a1d538a9fc6c2c19de0a87054a8bc76150e0cef049e88d18),
      (724,83,1,0x9c991cefdcefc45ba510e0f618e77f393222dd39df87b0ca21c16b2074b83a5c2d64),
      (726,97,1,0x40cb07f503fa88196),
      (914,41,1,0x178b046a15d4f95dc96404b2024e7a2274113a09cf43da917afcbd7e7b522bb92ea7c8d42bc5821a20b7c05be043440fb206018300c1f64),
      (840,59,1,0x66442b19158c8cc88),
      (742,59,1,0xad6dac989a25cb04f593156b6d609ed12e54b2874283a14a965),
      (725,89,1,0x76202bce15e70ec404ca892c6096309951),
      (914,67,1,0x4773099e4ee2a4aa625531dc544cf28ee6),
      (722,97,1,0x0),
      (742,41,1,0x791430a5d852ef2284195976c4e2682f2b2ed8a0cac5e5671340f6185014280a1ec3087d0342c1a1610fa)]) (by decide +kernel)
  have cert1409 : Zone 1409 1425 := verify (eval% generateList ledger 1409 [
      (913,89,1,0x8848375d5baeb10902481089d044e84902),
      (840,61,1,0x90290f032404d05f482fa48099e2489974694620c3982f845c84cba3c491061cd28c22e4305f078192052),
      (742,61,1,0xb4243af9aca432bfda2a0bbfc658785bbd95fed9485dfe3454175f35a120c102215c2ddecb0f0b77a43ad21d696ef442b860810ab903c0c1e061572),
      (840,41,1,0x654ca29718aa049fe61c116e71870451a4452e32a64c5506040302018aa0b738c38228d230e0893fcc550),
      (840,67,1,0xa7584969a938944d8a26c527124b4d4eb0565e1b1212b68284e3e4a19910d890acbc33221f2508818271a1427256d04e34440c),
      (724,89,1,0x552d14dc13fec2d3229b82a9685a649ff6),
      (726,101,1,0x4ffb23e711f389ff643770e7fc73fe86ee),
      (914,71,1,0x87e61867a046a7cce6ff932f6597b2dff23e67408d4cb04460e30cf43f308c1c6582),
      (742,53,1,0x8f8e35d561fdebc667ce4bb791dbc8f9c96f9f2e035aeab1f1c61d2a60ad78cd0fef5c06b7cf95888982b4c15b0e953056ac442ffd10d2486925ffa),
      (742,67,1,0xa1380cf49960e52712938b2c1c6dec317719e9509c062ee36f6),
      (722,101,1,0x7e401618198bcaf2c579633178b0c0fc8023821092084904704),
      (840,53,1,0x841620b5df2886edc71de168f1a6584fb5647611f095a28392648760b47911b635d4416bc20b0ddb8f944323b16d50b6a864762d1e38ef09f6ad32c23e1323b07f88120c1c932b4506ba888db168f243b048e01fe20ff1091c0302016c60b630604024183fc4),
      (840,71,1,0xa4be0ba61c99e45e4240e0ea9c8bc8e4cf1d53920705d31497c),
      (726,103,1,0x5cf10d891411256e83d8f06f90d60c17612b7428224a35a0e461e2d031386c48b9e20df21ec782ec26b060723146b4189c3c5a),
      (767,11,2,0x0),
      (722,103,1,0x168802d1016882d10)]) (by decide +kernel)
  have cert1425 : Zone 1425 1441 := verify (eval% generateList ledger 1425 [
      (720,53,1,0x1fe205b1852d0243b121d8a5a03fc41cfc0e7e07f882d8c3fc4),
      (720,61,1,0xc828418720c399050830e12cc89665061c0bea042b8215c17d4),
      (914,73,1,0x4adaa3e391f1c95b5),
      (720,59,1,0x743630f9987cce86c50aa0f6187b0ca154),
      (804,47,1,0x656f9e3711abc28643c6e32b7cf1b86d3d369e9e370aec85126289315d9050c88d5e09a38249012481347),
      (742,37,1,0x5ffa13fed6c38681045df95bd1112a3a893d8617124dd226a3b3586997d0d4766e9134082d870d02049d432fa1ac34ca58618f30c7994b0b8927b0c2b7a22efc9ff6bff424ea1a04093a83a891d44a2254751249d4177c83ffc28780e1007ff8bbe41c20143c),
      (804,43,1,0x45511c630e3188aa21d6508e3047183aca0f1e038701c381e3c02aa812d009680555),
      (726,107,1,0x0),
      (1007,5,3,0x52f61638cb1c6a5ec),
      (804,61,1,0xca8a305827328a712821a2882182c1951460b0288214e2539945104410d14410c1601776042b8215c2eec),
      (724,17,1,0x1b580a4105f282d5016a80be5053ac1be414820dac041a01be40f618426837c829d60df20834033cc0aaa0c16014b821341ec3060b0165015ea0a3a05550679814740af502ca030580b28015e0297060b004ec015e00af0165002bc0276),
      (724,97,1,0x6bfd0d43123c24b062583247846a18d7fa),
      (726,109,1,0x0),
      (722,107,1,0x3ee79d650eb287dcf2ed015f18af8c5da0),
      (913,97,1,0xad3922a5115295a72406a18678c33c80d40d4300f5007a81a86),
      (972,5,2,0x204a8c8ec6476409516c389efc56a0120c14c1050dc4f7e2d870dbd867a433d21b7b0a7581474298214370a1b8a608286e14c109060ad4020d0056a02b5041a00a3a14eb)]) (by decide +kernel)
  have cert1441 : Zone 1441 1457 := verify (eval% generateList ledger 1441 [
      (804,59,1,0x8e30346e9e3fce85078dc32ef1d0a0f1fe70ee2cf11a3751c6065de3c6e16788e1dc387718330c19870ee238c0efb077d8471804a601f580fac094c),
      (725,101,1,0x77f8b5da9d57ebc436bb53bfc57886eabf),
      (913,101,1,0x0),
      (804,41,1,0x749815dc9ce1c6c446dde330299814dbbc3e760b360d888e70e2bb93a4c08f8010a821a2059b059b07cec0b3610d10215047c00471811f008f808e3),
      (725,97,1,0x773ba11ed84c22fbe56bfa811d408ead7f423dbb9dc5f7cc261),
      (1005,5,3,0x0),
      (722,109,1,0x17d80b2d4596a2fb0),
      (1093,11,2,0x987f0771d08b052b7295ba11603b8f30fe0db5045c822e41b6a),
      (922,7,2,0x3a661c9d8e4ec74cc0c71046142c06047e08c28638808fc1603023f0119c08ce047e),
      (725,103,1,0xb006ae24a2da651365c568a7597125600d4398144d8b9e251362d43849d4a26d16d3289b21cc0a26c5cf114eb2e2b424ea5a87),
      (913,103,1,0x9f40493a249d13e808fa32a4d152691f46),
      (1003,5,3,0xa22897124b8934451),
      (724,103,1,0x9ff6124ea6b9c5a3c85c7a436121b10b8f324b05208b47935ce249d4ffb0873010e60a411925821cc4398),
      (725,107,1,0x6db7b2c1d960edb6f5f1697fe8bff4be2d),
      (804,53,1,0x73f00e7e0d39667cc33e61a72c73f0e7e01588096b852781d7412d70ac403ae8293c),
      (913,107,1,0x4c9012494924a9920)]) (by decide +kernel)
  have cert1457 : Zone 1457 1464 := verify (eval% generateList ledger 1457 [
      (725,109,1,0x0),
      (804,31,1,0x3c4e1196cd5484eb6292c0e690a3b82e36275b1aa908cb6789c21e8054c473485258171b147702a6243d001b20071c038e0364),
      (913,109,1,0x0),
      (724,101,1,0xbd6021242651b06c283614ca35c1c460a9424f09f2509217ac0354318db0c6d86a863054b83884f92849e),
      (915,47,1,0xb16f46e9e374f62de1cea844e8268e113a089d0e75422741347),
      (915,43,1,0x566b8f12d0c1420bb1e25ab35c4176860a),
      (1010,7,2,0x7524205f964043f9346c092b5d02fcea4840bf1fb9d02fc25533f73a05f8a2b218e7256ba360495ae14eb1fc9ac8084aa6817e0c739456429d64ad7)]) (by decide +kernel)
  exact (Interval.thenDo (Interval.thenDo (Interval.thenDo cert1345 cert1361) (Interval.thenDo cert1377 cert1393)) (Interval.thenDo (Interval.thenDo cert1409 cert1425) (Interval.thenDo cert1441 cert1457)))

set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 200000 in
theorem check1464 : Zone 1464 1500 := by
  have cert1464 : Zone 1464 1478 := verify (eval% generateList ledger 1464 [
      (840,37,1,0x5dd8138d1642065c05908180754ddea26c513629bbd32cc51d0471814f290b18393c3c28168f0e0c45e3036e497f40d15863b032e02c840c76068ac300eac840c03a44942fe81b724bc6070622d1e1e140a7948e3028e8265989c68bbb0271a0d2708928601d224a062dc7278858c1a4e138d05136246c12360a26c48d81e350f1a891b0316e4494),
      (921,7,2,0x71482b1115888e290368d0e460da34336f287b8e75473aa50f71c8c1b46866de6d1a0b1a01c8c0e46163402c6808280414058d),
      (919,43,1,0x9de94549a35623f7e8a934ef49a748376e695132015967c582f6402b4a898b105a895bb60ec8160bc9de957faa407944847f7d4ef4ac179203caff53fbea8908b8c42a542d44b1620b05ecb3e26cd0fca87efd1ab11f95136687640b76c1bb734e9054a85c62),
      (915,41,1,0x216070b0375b733ae1a4e4d19768cbb49c99d70eb6e3273113a089d064e6178b0902456221c07139e8675c48122f160e038ac4433ae273d),
      (753,43,1,0xb3e51fbf253009fe85aa5251f160bc1e3c4ff44a60128f8b54a476305e10fdf967ca0f1e2c1782f088ec6),
      (966,5,2,0x24ea0c30084f21f141e5a05340666015541860127505dd8233114eb059404a88173011988bbb04662168f0f8a109e439181b300d98072302e6025440b4788cc42d1e0d890b280a7582aa833300a680f2d01b12168f0333015540aaa0666),
      (917,43,1,0x6ff92ddb1bc7294265d4fa63696ed8dff24c6d2ea7d284cde39093d020ec20ec0bc205e1041d81076127a),
      (918,7,2,0x5b4d181153614726f3937a6c28c08ab69a23508b2bc595e46a10d9f8396c2f7807a1072d86cfc0f4217bc),
      (919,47,1,0x946fbf2a1f95128df6d832cef5b4f46b615c7d92d19677adb0635b0b69e8c0c63c2825a32e3ec78506063),
      (917,41,1,0x2f1612eb29cf41d6de6e1291be97595e2c2515d28ae6605246f9237d370948df33028eb6f39e83adb95888e0384c902b111d6dc9920701c246f8daf86d7c48df),
      (993,7,2,0x4c9020bb121748dd546eaa42e905d8992012a98134c37aa17ed0bf686f54113a059102c88227409a62553),
      (1093,7,2,0x7910b3e299f14f221619e106f942547ea13f50a84a8e4ec403d2b0307770837cc33c201e9c9d8807a22d6201e869a845ac403d0eee158183bb81b120d890777034d4403d),
      (915,37,1,0x865e1bfe5fde891b061d29e6f17e6e51f35622204cd38302a7e4d65a52e52bbe8ebc4a5ca6b2d2360fef4475e2577d1b488895444aa36910266ac443cde30e94dff30cbc28f9afcdc83861665153f2706038a813b00b329070c27601c54),
      (753,41,1,0x98781c96a5c4c8d9479b81aa054af839044c3c1c0711b292e26392d4c3c0e03898783540bcdc094c01b3a1c82295f036744a60)]) (by decide +kernel)
  have cert1478 : Zone 1478 1489 := verify (eval% generateList ledger 1478 [
      (804,37,1,0x6ee8171b1b318ce646cc6212b9a4e0784067323663185605ee95ea817e456a9460b04eea10e9135f8663047181aa91095cd98c3dda1d740f080d2703ae81eed0d5488e30331826bf0ca582594312410300c160b54a2fc8af540bdd2c2b02e3637740aaa0259421d2277508180624812ca194b04b2855500b6002878143c16c0),
      (929,7,2,0x49a22414920a493442cfb10108808459f60de0816a80b541bc102d5016340b5403d402c6816a807a805aa),
      (1002,7,5,0x0),
      (917,37,1,0x954c1f1aa3690a1e07a05a08a1a8ec5b0e5fb423e394d0c9e9850f046d2143c072d84f4c29a191f1cbf6841143d02cfef44de73e354aa60e5b0a1e0396c16c38e5b029a0319308da4b61cd4762d871cb609bce7f7a14d01cb6046d26326),
      (926,7,2,0x85692a33958887f26546742b493ad89a464d23275b0fe4cac44273d0c6987c6a196e18d3139e83b56060e0cb70f8d40c1c1dab0307017bc0bde060e),
      (752,41,1,0xbb62510c2ed88ff9caa681ff3aa3649e3ca2185db128860d034a2181c1ba308d03c481e246119ff3976c4681a510c16d2853204f1e546c8ff9d54d03837510c0db180d7429902da501ae86d8c),
      (753,31,1,0x59a61fc9916e866ee3f932cd30d6183c6e337722dd0a9882e7c24068573078dc6b0c173e153102b98480d0a4b0253012981496),
      (919,41,1,0x93fc1bbf64a86896a92a19e9d993e8c0c66063327d17d2c3a2349fe2418120c093fc44b54950cf4ed2543377ec9fe07446be960d6803a4c285c0604074986b400d7406040302050b80c0806ba),
      (919,31,1,0x748da5f69b04e99664cb33609d2fb4e91b480d0f5710eb463e73c9b92a98ede44d4233f30ea9cc7ce875a30200ffc0ba7c24182b3b0f570a7d62dc626a11dbc8954c79371ff8181007ab8901a1eae159d8754e67e61d53897205b8c53eb12e40ea9c48305d3e0f4201ff80ffc1e84),
      (753,37,1,0xa2f81daf25f08dd2291081e37226609d4087dc2f8d1da247e706e914be11ba446f906732161d17c690fb85cf822dd143889a104f38274793a8113304e8f279c13420a1c445ba2e7c0fce0ed123c6e48840ed7945f037c837488b0e8ce64194b0b9f05cf83296),
      (987,7,2,0x57992aec55762af32)]) (by decide +kernel)
  have cert1489 : Zone 1489 1495 := verify (eval% generateList ledger 1489 [
      (919,37,1,0x8e923ecca3310754e858c26281ff5477887d9947491cc327ab86aa41f6bd99ec7f8864291576968f0875a5449a35213a0495884c5042c612b109d0246a42a24d0eb4b4783fc4333d8fb5ed5483d5c39864ef10ffaa3aa746620ea9c4eea2d1e0ca58abb4c85227751d538652c5a3c1642018480c242c84),
      (753,29,1,0x675eb1e718f38cebd604a2e7c18128a1c45cf8302514388c0941e220ac306bd8253015860f1104a6035ec1298035ec1af6253001fe00ee0077003fc),
      (752,31,1,0x88e5929817a381de94dee1cc28ef48438a398526f70a988406c25304472c9340438a21c51de90871449a0203615310406c13600ef4af47026c020360934028b014581268),
      (752,37,1,0xa21821c526720afc097091c93211ec8d507ea823cf9cd5862dc67e826f71807433f45a662b0c169989f4657e04ce415860b4cc4fa32d33137b8cfd04ce421c511e7cfd5046a8423d90e294430438a26720e4992e12316e39ab067e8c03a),
      (930,31,1,0x8f413e62a26fab3767cc547a09b56498da59bb44df53fec76114c6d36ac8f70856763d6511544ec229ff62b3b1ee108aa27aca1dab032dc6e322aa815540dc64196e3b56),
      (752,29,1,0x6b9e33f41ae78b4cc67e835cf1836c2f945a6635cf1188c1f2c2d330a64093a821661e220a6405f28c1b617610a05053205a6614c80f11050282ec210b3127503e588c46)]) (by decide +kernel)
  have cert1495 : Zone 1495 1500 := verify (eval% generateList ledger 1495 [
      (1037,7,2,0x89b1a414a1048eb36828a174f9d66d082469eb1bc114adc9de94ef4a95b93bd228e84bcc067992b5c5401482944d8d051476ac3b5620a28de08d3d636be06798ba7d05142a00a56b86d7c19e61474277a433cc97980cf31b5f033cc36be),
      (930,37,1,0xa65c22a8a8ca53596a32931c167ed4b54a9dd42d1826b2d465287f7a4421e47496b8765f195d9d0f499486aa427fd98e0b46525f7c2b19d731cb0b85aa54fda96a94abfe5a304eea16170b98e5633afbe157fcb54a4ffb355213290e87a4be10e1792d70f23a49b61848122110fef4551532e0fff0385e32bb3b2f8c240936c1c2f25f0870bc7ff8143c03cb444400f2d07968a1e01e5a2220),
      (919,29,1,0x7360abc39a7acb54a5fb9261fd7ca04ac45d752d1e175d49d025aa534f5968f0baea57d9953495e1ce6c1578727c91417e44324f922bc393a04baea4c3fafdc91c1c724c3ffc1c594ede45a3c3b7913a04e4988e0e38b29ffe0de9442c62d1e1dbc8a9a4afb327409dbc89588be502219282fc858c6f4a1a2b0906048303456),
      (1019,7,2,0x8edf36be1b5f11dbe5aeb1b5f14e945de343478f1a8dc6e417636be2d758bbc6a74a20bb1b8dc78d4868f),
      (840,13,1,0x1f480f5c87ae43e901eb909ed0656829f214f90cad04f683d72138d071c04e34120c0e3809c683390189c0c4e067202418271a059601c700e380b2c0181004d002680302)]) (by decide +kernel)
  exact (Interval.thenDo (Interval.thenDo cert1464 cert1478) (Interval.thenDo cert1489 cert1495))

set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 200000 in
theorem check1500 : Zone 1500 1515 := by
  have cert1500 : Zone 1500 1506 := verify (eval% generateList ledger 1500 [
      (788,31,1,0x65b830bd985eccb705e5622d0921a851c245a12f2b0c8884b7828e124350a3844b9028e10b050972051c225c80e4ec96f064441c9d92e406f6832dc196e0ded0582851c2),
      (752,23,1,0x5c2e2a151556867e8542a2e1711a78881e440f234f106e25b70416816310e828235433f42aad0b6e083712c6220b40a608336f19b794c104b78111211aa1d0502fcc147c0a3e05f98222425bc),
      (1172,7,2,0x9b29b30ee49b4629d906031c41a0e23d72661dcd94d900a368d63884830102122cca34a30a794ca203d72314ec93688af63d721f480b3287ae4d0711eb9194407ae4457b1b46b20145994810916650fa405994289b14f29a51851362cca),
      (998,7,2,0xc50db2f65b9ccd87b6c3db739997b38a1b5aeb17ca10de260633031a1bc4be50b5d6043f816f80b7c087f),
      (930,29,1,0x748b1b319b9ccd5486e732e639aa90dce65cc7373994fc487144e8107a5911005278438a29f88d98ce916293c22200a4f04c202610149e07bb42aa817ca05f285a3c08e315540f7683d2c9d020be50be5011c62d1e),
      (1074,7,2,0xc0bf597d6ec6740beb2fae05fa817d76339a461b8c9ad84748b61c12ea7d753ec38259941d22d067068203a45b5b08e916b32837194d230d04083382102102c881644204)]) (by decide +kernel)
  have cert1506 : Zone 1506 1510 := verify (eval% generateList ledger 1506 [
      (930,23,1,0x679822bf5816ea43a5d4f8e9995e646aa455d8aa0c1539c691e54182aec54874c0b747b22224115facf30444823d90f5464aa63b9109108d548af32348f2a738a9ce389a29e50fb90954c7aa324ca841687dc853ca1d332ea7c713454e71c08082d05d70298214c10bae048847722105a0e040310e15060a830621c20b4499504b7813e80d7a041a027d025bc083406bd),
      (972,31,1,0xc1252c9ae8cb2bd7e9fc8bae0e6f6479378bdd10eb616067e5475c1cfe45b04e5c0a5ebf5196564d7824a59359cf8d20c05fe845ee8d89103625c0a3f2a42c0cf26f37b239f1ac9acbfd090602e053609cb81481b121d6c5ee8875a3f931fc990eb46c488bdd16e302ff44a9820df106f8953017fa2dc6021e806300318043d),
      (788,29,1,0x27ef93f7c8b9e345b60918fb90824636b71f721048c768c8a4f1b5b9048c68b6c5cf091e8325021df0fff07ff843be1928123d05278ed190536014200a100a6c),
      (920,31,1,0xb420baababddc617b96472e68e19e4beb97f2639a41d55d684173483f931a25c9a6566a09a4397d730cf25cd1cb23941245aa54d32b44b8fe4c45ba348733504c2f75eee2d52a82488b747f260f70837c81be41ee1)]) (by decide +kernel)
  have cert1510 : Zone 1510 1513 := verify (eval% generateList ledger 1510 [
      (972,29,1,0x9ee0c3fbe3af070268c2fc3ad230beeb8387f7cf7061d69185f834abbada0b5c94e3775b41a55d707185f6a8aaadc964d6875a55b9354554dde64294a71c16b90eb4b26b3813475e0d61a2b9d3214a9bbc9d0236241b1213a04573a6b0d0ad4045c822e415a8),
      (920,29,1,0xc60c6232f11978c18a23b1da6e41bd16e8906f3ca9a2dd120de8ac514d0e16925e56795348379b714b0a45cc7213c96148db8a502f9aba917203f8d42792e638ed37447635752817cbcad0b492d3310248a687158a28710df2086ce29d62049169987f1a8b901be41438853ac436712b103f7037c8134209a106f901fb8256202fd016500b2805fa),
      (972,23,1,0x6f2ea1d699f1454e765838f90d3cf82f704b9a8b8151b0243ad43ad37974eb366039301c9d66cb47814372c7907134a9cecf8a23940a608875a8d81201e887d87c86cb0717b8279f05c0a973514c111ca043ec403d0e26963c8286e5a3c)]) (by decide +kernel)
  have cert1513 : Zone 1513 1515 := verify (eval% generateList ledger 1513 [
      (920,23,1,0x21de0b5c17a0593179d66c5c0a728d22dd1bd4452475ba4236056b830ef04de50bda9203474fa46c0add2116e8e51a420921048e9f4901a301c85588b814eb362923b7a8898bcf40b262f053ac92a02ac417b526f2855884950100986df836fc20130ab1180e429d64c5e),
      (908,23,1,0x8f4d368461cdcb8c47b8925991dcf4745974cc2cf79c32c452e6d08c7a6971890e6e59ef3a661500433224e9d12cc92cc8f7123a2cbb9e8c5a81f722599274e88a5ce1962297078506eb02f2b19912a0085e563758114b876983ee462d40f0a114b83c280dd60ed308a5c1bac1e14)]) (by decide +kernel)
  exact (Interval.thenDo (Interval.thenDo cert1500 cert1506) (Interval.thenDo cert1510 cert1513))

set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 200000 in
theorem check1515 : Zone 1515 1521 := by
  have cert1515 : Zone 1515 1517 := verify (eval% generateList ledger 1515 [
      (858,23,1,0x99742f89a5da0cb238a453f1fa2182555a800726f71f8fd148a724c0e155a7b4cc2d6616b4f6996472ed0621c214997c4d32e8570f0d3f937b9000e4293310e0d71617e62aad44304a3e02fcc1c4d0666c70aae4981b630672469fcae1e17e6147c047b21eba0f5d08f64339236c60ccd8e2682fcc6b8b),
      (972,19,1,0x724c144d9bdc2799265839d3957e149c6855b91b12138d0bf0a4b84a22551dbe2ec2449421d69112a970943ad224a10eb43d3b3cc937b84e9cacb0736242adc8d58e5eda2f6d1ab1ca26ce498289b0cdbc92f4241823310f3247a76875a1e649198866de5136187e0207c5d848edf120c125e8449410b30e4983624224a04ad0859889281b121c93040f8c3f00eb205b702db81d64095a1125)]) (by decide +kernel)
  have cert1517 : Zone 1517 1519 := verify (eval% generateList ledger 1517 [
      (966,23,1,0xabb12cca20d969ff67f5aa76b5ae2cccd8666c35c596651576259598d98d3fed06cb4ed6bfad4fb5e5e56389a19f14cf8a7134310e13fecbcac7daf2f2b04920a830310e27fd988709ff62f2b266890e288c283e4321c5133447c8646141b31acacc621c5418179593fec24905e56),
      (920,19,1,0x7ea823cf97d2c88ef58521be411e7cfd5046a814eb115944cb34477afa590e28244237c82c290df202c2934170e238b0a42ec229d623540a75834fe26f7116e899668aca22dd137b8777e0c781c471a0b869fc53ac17611614858526f90122121c501f2c07cb063c0eefc0f960f96)]) (by decide +kernel)
  have cert1519 : Zone 1519 1521 := verify (eval% generateList ledger 1519 [
      (908,19,1,0x70cb20789900ab6e061c12a3657e149c685b9a1b5996dc0c805546cb0e0938d0bf0a452e1556903c4e19636b32dcd0d44461c1336f156e4c3826a222d1e0e498ab7266de2aad229709c68438a23540921887144e341c93168f0490c46a80b6e03e581f2c16dc),
      (925,23,1,0xa95b406de826311b691ff2c6f23c4f18508d812bcca30a11e2788db504c6036f52b6804c308f59f14c23d66329f1a98d1c3c6e611ec0261847acf8a611e9aba96a948afd58de48ff95e651b0246c09795915fab54a3e3533194d5d4c23d2f2b23604a384238c23f0020b478dcc68e147088c28471851c211850a384167606d6041691f800dac0b3b)]) (by decide +kernel)
  exact (Interval.thenDo cert1515 (Interval.thenDo cert1517 cert1519))

set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 200000 in
theorem check1521 : Zone 1521 1525 := by
  have cert1521 : Zone 1521 1523 := verify (eval% generateList ledger 1521 [
      (972,17,1,0x6aa41f6bd99ec7f886601ac86d7028a3a05c0a23dc170282f7b5a3c21d696436cc03567614fad51268d4851d02e05144d879d14e81256212b109d0249368db251ee0b81447b8185d11a90a893450797029141e50af43ad2d1e10eb44cb33fc4333d8fb5ed5483d5c15a80f3a2a26c30ba23dc0c2e850af30ba0e580b8148a0f2b501eae0aaee233129f5ab3b0a15e8a0f2857985d09ff60bbb2659a1d6878dc23311cb0185d06d92926d18100a7585ef6b81417bd88cc453ac302013b90094c4662557711988f1b846622f7b119884bf82d1e0d89097f08cc41b12168f05dd93fec07bc0253012989dc804a603de),
      (966,19,1,0x89efb14360574bdab70e32e361aa2a7bb4654f1ffe18a1b13df5ed5c0ae971b0e1c65be38fb293fec485d4120937b8fff0ca9e3dda35454da3445782ffd0f324adac2aa826f72090490ba9ff6231189bdc8af06d1a21c503ffc7d94b7c71f650e75479925ffa1cea8fb285d842b6b15b58bb08555056d6137b9188c438a0fff0a64025681ffe438a07ff8871412b414c8045781b040d8208af)]) (by decide +kernel)
  have cert1523 : Zone 1523 1524 := verify (eval% generateList ledger 1523 [
      (908,17,1,0x70cb3807dc03ee196700f9b121aa907daf667b1fe2199109f605a3c21d6951268d484fda9bd293ec0cc884fb01b1213a0495884cb31991132cc59a64ac4274091a90a89343ad2d1e0ff10ccf63ed7b5520f0a066443c280ff00de949fb536243807cd8909f60362416698d8903fc0362408b74cc88996633221e140bdec271a2cd326598b34c6c4823cb08b74875a15ea1fe01e1407f806c48138d17bd845ba6c48116e91e5845ba2116108b08b742bd443ad092183c281e141243)]) (by decide +kernel)
  have cert1524 : Zone 1524 1525 := verify (eval% generateList ledger 1524 [
      (925,19,1,0x994336bc9b5e5328667e82a36551b2cfd03eb71ce1cf324654f39c39f5b8d548438a32a79e6488b88404221c51aa90808445c419fa0c0f8607c33f4094701b040d82128e)]) (by decide +kernel)
  exact (Interval.thenDo cert1521 (Interval.thenDo cert1523 cert1524))

set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 200000 in
theorem check1525 : Zone 1525 1528 := by
  have cert1525 : Zone 1525 1526 := verify (eval% generateList ledger 1525 [
      (966,17,1,0x1e47496b8786db1969dfe2817e743d26521b318c1606cc60e075aa909ff6689713fed8cb4f0db60b0366317df0ac675cc72c2e167ca5bb6585c2e63958cebef851949b3193fecd5484ca43a1e92d70f23a4a71a042524da926d4507955dd02fceff140bf10bc1021294e33ffc0f1b8e4841ec3366328ca4d12e3c6e32808a65cc66c58832ddb2cf94b10663362abba283c9ff6d12e27fd87ff885e0817e1e371ffe078dc68971c0eb6630703a299714cb99404532e381d14cb859c83ffc4ffb0f619c9082ce42997)]) (by decide +kernel)
  have cert1526 : Zone 1526 1527 := verify (eval% generateList ledger 1526 [
      (972,13,1,0x4d580b4792f307c6a4ad0187e1198861c13e3525e60f8d443ad35a00ad40d326218433220bf40c3f095a030fc0f324c3828cc430e090eb4ae744e812b818b4789d02573a24180d890875a7c6a21d698704799261f81e6487f5c7404375f1baf8e8086c48483017e8199105c521e61168f26ac05a3c5703168f0a0e056a06b4015a80861054d2157b141c0b4784308699310c20ad403fae3cc90f308b8a43cc211c10c9183ffc2af62a6908e0879841ffe19230241807bc03de0483)]) (by decide +kernel)
  have cert1527 : Zone 1527 1528 := verify (eval% generateList ledger 1527 [
      (925,17,1,0x22dd0703a85cf37191d394c4d4743616379cb4487146e3242e7989a8e9ca626a238c16a9478dc58d195f195e647ff85423271054564a2b24e20aa11932cc5ef64718313511c6078dc471817bd910443a4c438a39688fff0af323f7a088b8f1b8b54a3c6e238c0e07516e8381d0b8d8bff44ffb2f7b26598bdec8e302c6f3a1b0b1bc238c2be32c68ca35c3a4c27fd97fe880203a4c1d2622088749851ae1d26100407498280a171b1c0e850143a4c1298060b0471858de11171fbd03058253002530071c038e04a6)]) (by decide +kernel)
  exact (Interval.thenDo cert1525 (Interval.thenDo cert1526 cert1527))

set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 200000 in
theorem check1528 : Zone 1528 1532 := by
  have cert1528 : Zone 1528 1529 := verify (eval% generateList ledger 1528 [
      (977,19,1,0xc3dd3ef4ef7f0d6ddb11b15356916c8edf939f3c6e246ea6039847b29d61f7a787ba78dc49cf9adbb7bf869fc1f609a25c5ea1654f0d98d7a84176153ac423d9388a54d5476fd22d908f646233ec134fe0fb044f7d3a729a25ce31c37c8344b9d394c07323752f50b44b8a9ab62362a6aa71149efa7d822311a11ec6f90718e1b31b2a78585214eb0bb0af50829d62c2905ad8235411aa0b5b)]) (by decide +kernel)
  have cert1529 : Zone 1529 1530 := verify (eval% generateList ledger 1529 [
      (950,19,1,0xb9bbb2a7aa4c2c2d3a1aba182a3d1eea9c8edf2d1e2259ca419754e47a3d9f148007654f5cddd85a752615c7da179168f11dbe520cc4b390eb455b9430550d5d0c1440ab42f22e3ed000ecf8a3aa71953cd3f836c932a79d538c24e45ba2adca1d68a3480d8922dd1849c8156860a1b649a7f0449417610e4981f2c2ec2224a06c4946900f961c93)]) (by decide +kernel)
  have cert1530 : Zone 1530 1532 := verify (eval% generateList ledger 1530 [
      (1172,5,2,0x875a2cb0171f6a82a59ef15e6565810eb454152e3ed1ef2710a3b8a9c11ce2148f7938239dc54b3de57992bccacf78af3259ef295b8c6848e301776233110c208610466219c804830634252b70bbb11c602eec138d09c685dd824183390),
      (950,17,1,0xb1bc345e666e2bf4c99663bc425990e196901a22f7631eaeb78875a32c1e0b5cf9387c9c416b9de2132cc7788289b1d706e04c75bc463d5cc329966730ca19e5c32d2cc870cb1ff55c098eb8368bcd8de1960f0eb45fa64cdc568f099665a3c17e8144d8ef105136219e544d85fa04cb33986532ccb47847388ea9d17bb2034433cb98650cf2a26c4279071f4ffaae1962fd02d1e0bf40a26c213c87ab8754e8e710f57109e43d5c07850e3ea13c81b12078503c287ab80f0a0d8903c281be40df20785)]) (by decide +kernel)
  exact (Interval.thenDo cert1528 (Interval.thenDo cert1529 cert1530))

set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 200000 in
theorem check1532 : Zone 1532 1652 := by
  have cert1532 : Zone 1532 1548 := verify (eval% generateList ledger 1532 [
      (1199,5,4,0x0),
      (1198,2,5,0x0),
      (1198,5,2,0x4c202440122009840096001c000e0012c),
      (1235,5,3,0xc8d0639c31ce191a0bf6815180a8c17ed),
      (1201,5,4,0x3a921d0d8e86c7524),
      (1251,3,3,0x2a300af00708017a015e0151802f40384),
      (1256,2,4,0x24180dc007e003b101d880fc006e0048300bd002400120017a004800118008c0090),
      (1228,5,4,0x57db2b9455ca2afb6),
      (1247,19,2,0x0),
      (1249,17,2,0x0),
      (1243,5,4,0x0),
      (1256,5,2,0x723036601b300e4603d4007080aaa02d8016c01554038407a8),
      (1255,7,3,0x0),
      (1251,7,2,0xe5b02a3025e60e8c074604bcc15181cb6032880630062000fc00c60194401f80310),
      (1251,5,2,0xab48519028c8156909d8026481f80069004c904ec0132406e40372026480d200fc00151808c0046002a3),
      (1200,7,2,0xa2804fa027d0145008ff029202370089d0524047f8113a11b801ea00320019003d4006400310018800c8)]) (by decide +kernel)
  have cert1548 : Zone 1548 1564 := verify (eval% generateList ledger 1548 [
      (1198,181,1,0x0),
      (1198,167,1,0x54ce238c11c60a99c413c0af0057808278),
      (1198,193,1,0x0),
      (1198,191,1,0xb132b3f419fa1626517e007d583eac2fc0),
      (1298,7,3,0x3ed795c5cae2e7daf),
      (1198,197,1,0xb28827a6287811cba8e5d50f013d31651019028444022203205),
      (1198,179,1,0x7dc822f614cd47b1045ec3ee40f620a66a),
      (1297,7,3,0x10bf844c02260217f),
      (1198,157,1,0x0),
      (1198,173,1,0x0),
      (1201,7,3,0x0),
      (1198,151,1,0x72d8339c99ce4e5b0),
      (1301,7,3,0xa0c83d401ea01419),
      (1198,163,1,0x7f58238c1460023a847183fac04750a300),
      (1198,139,1,0x8e87989c1d5202c4c539e06040c4e11d0f16263aa403020a73c),
      (1198,137,1,0x5e302cf4167a0bc60)]) (by decide +kernel)
  have cert1564 : Zone 1564 1580 := verify (eval% generateList ledger 1564 [
      (1203,7,2,0x158883f481fa42b11024c005e802f40498),
      (1198,131,1,0x644c1a9c0d4e0c898),
      (1204,5,5,0x0),
      (1341,13,2,0x60dd9fef0ff78c1bb122100ff01e78041a020d03cf007f82442),
      (1198,127,1,0x3e8217d00be807d04),
      (1202,7,2,0x17ed046503cf01ddc0eee079e035fa0f6c08ca0bf681ed81afd02df004b0025805be009600498024c012c),
      (1198,19,1,0x1167853c038e00f960cfd02bc02d8004d30a7808b3c1f2c1c700690021401a20095a0578067e812b40d100428034800c7803f0026985b0007e0063c),
      (1198,23,1,0x165f0914048a02cbe11f8057803ee41db00ed807dc830e007700af008fc00ee0187002840114008a005080192808c004600325),
      (1268,7,4,0x0),
      (1272,7,4,0x0),
      (1198,17,1,0xb9801cfc2ca00ee00b28011442a80094c09d8037c81dc016500734826c01be413b006e8016c01760030204d8039a412981540039f85cc00d04033002d8037400b60045102288594008a205b0019801a0806600302018102ec006040330),
      (1235,3,3,0xd89040f8207c1b12069781b5816a404da046500ec40dac0d2f026d02d48076208ca015e00438021c02bc),
      (1235,7,2,0x23e3869785b682cca16650b6d034bc47c7044e807080f500276013b01ea00384089d00e1006e4037201c2),
      (1348,5,3,0x3296090884844652c),
      (1256,3,2,0x1d880460069002d0016800d2003c000fc009d80460023003b1008c004ec01f801e0007e002a0015000fc),
      (1352,5,3,0x69932616130b0d3262e0516d3cb69e5c0a21d68dac086c41e141b5810eb43d8607380f0a10d880f0a056a039c07b0c0ad40785)]) (by decide +kernel)
  have cert1580 : Zone 1580 1596 := verify (eval% generateList ledger 1580 [
      (1197,13,1,0xb4001a402b50103e0a7582ca025440b98083403138207c15a80723036601c7009d806cc03918199805e80627041a0173012a20594053ac150007e004ec038e00fc00a80034805a000bd00ccc01d4005e802f403a8),
      (1370,13,2,0x1b31817e82db40627031385b680bf43663),
      (1384,5,3,0x7b0c2ea7d753ef61857721e0793fec4b32441d9fc990eb43b153f93220ecf03caee436631afa4d7d26cc631831842cc21663062eec12cc896649ff6259917760762a875a),
      (1343,3,5,0x0),
      (1336,5,3,0x2c6f06c10360858de),
      (1198,113,1,0x62e00b0917ca0b336599b2f940ea60222e329608ac0aaa0238c22dd094c06d60290417ca0b5405aa02f94161231700584820d014820dac04a6045ba11c6155404560652c11171d4c041a02c24),
      (1198,13,1,0xc08048302d8016580b2c05b002cb00e700938026b82418181008880238c1f7c0d900738059601c70069006c803ef819280a1005780238c14200c9404d7049c011e007d204718444011c60af003e9023c00d200e3802080069003480410008c001c000e00118),
      (1198,11,1,0xa3a01dc023e00c5507850084018aa11f0060402bc015e00c0804d00134010e0056a03b8051d00d200604030201a400ad4087002680268006e002bc015e00dc004200f0a),
      (1256,131,1,0x967227ea22dd0598d4fd44b390b31b16e8),
      (1253,3,4,0xd7283234191a1ae5),
      (1256,127,1,0x5dc323b811dc0bb86),
      (1253,7,2,0x29580c7d4891c432f21979123863ea52b005be00ec407620b7c),
      (1198,149,1,0x91081e3721c207214826027941da247e7061c81643573e08b7450e2268413ce09d1e4f28413013a3c9e704d082871116e8b9f03f383b448f1b92210390a43840b21ac390),
      (1256,113,1,0x9450108da3af10cd18668c75e1b580a58752c3b6b00846d28a0211b0c4e062704236),
      (1285,3,4,0x1950089d044e832a0),
      (1381,11,2,0x7cc527f09b1e6adda56ed363cd4622389a4fe13e628cd223d081e8419a447134a31116b00276013b02d60)]) (by decide +kernel)
  have cert1596 : Zone 1596 1612 := verify (eval% generateList ledger 1596 [
      (1256,67,1,0x28d4057f088182aa81554110302bf851a8),
      (1256,71,1,0x6aa425db92edcd54828c50cc206610518a189c0c22461123138),
      (1256,73,1,0x0),
      (1308,11,2,0x788714741d5d2c22461123aba4c0c658dc2c6e1818ca3a0f10e22bd8d8906c48457b),
      (1256,79,1,0x6f90275893ac4df20),
      (1251,47,1,0x294f10b5093a84042216a14a78808449d405820276013b00b04),
      (1251,59,1,0x837b9ca71e3fc42605827a04414eb08d0c468629d610220b04f3c7f86270e53906f72b8f135c0aaa01af726b815c7884c0f1fe0d7b95540313878ff0c4e060cc3066189c),
      (1200,43,1,0x497ca19810cc092f93f7e152a0d54857582bac1aa90a9507efc04b401ae00d700968),
      (1200,47,1,0x58200e755414a50c8292006e28a190a0a51ceaac100524019b40dc51490033682920),
      (1333,3,4,0x366c136689b346cd820ad8e658785016261ccb1056c459c19d70ceb88b382c4c3c2808dc040f8207c11b8),
      (1251,53,1,0x72d82b111b31896b863ea2f9417ca0c7d45622396c1390879bc4b5c36630f3789c84286e090ec999035d41aea13320487650dc0ee806858342c1dd0),
      (1328,5,3,0x1d330e4ec7280aa231c9d8e99868b6b1dd18ee8d16d5bd22de915118e501286e10fb087d850dc11c6086c44362238c),
      (1441,5,3,0x9e5cb9211c9093cb932898b4785a3c6513),
      (1200,53,1,0x5fb40cf086784bf681090073f039f821200ade83ba01dd015bd),
      (1256,83,1,0x40d80c4e0627081b0122805d6030a210680bac0914020d01851),
      (1251,67,1,0x5b681dc54f4f820fa3b8aadb40cc243ffc1ffe1984841f47a7c)]) (by decide +kernel)
  have cert1612 : Zone 1612 1628 := verify (eval% generateList ledger 1612 [
      (1200,59,1,0x5cf8272e1483079ae4e5c2e7c0f35ca41836b00e678733c6d60),
      (1200,61,1,0xa020346c1a36140400988035601ab01310),
      (1350,3,4,0x23ce8f5887ac4479d),
      (1251,71,1,0x71342ca716538e2683d279323099187a4f244c905d082e84899),
      (1251,73,1,0x0),
      (1256,89,1,0x74d02f7497ba4e9a0442410b0085808848),
      (1200,67,1,0x5a3c12521103024a424a42d1e049488818),
      (1288,5,2,0x1c188bc606c481ce01a2b0c76067b017c318ec0d1585e30383114740664439c036240cc88a3a02f8633d80ad4020d028d2042804ec019c8106815a80415010a00ce409d80294004d0085014690214020a802680528),
      (1256,17,1,0x15e0083404c20244012200984042f0165010680af003fc00df20f3c078dc3cf008e30f1b879e03b1014eb0c4e035202ca021780a75876202970088808c40120c1c700aaa06f907f801a90189c0555038e011c61e780444052e009061188),
      (1198,101,1,0x334a071c038e06694),
      (1200,71,1,0xb585c2022c6f0fc62ae5154de2ab607a08a9bc5728a4e308bc884045ac2df8c56378556c26d4136a0aad845e449c60f41155b00af0026d4136a15e0),
      (1436,5,3,0x4be10d8cd1c7c8d1d468ea38f86c6697c2),
      (1251,79,1,0xa7583b04e880d3fec9ff65101a68e1051282894d1c1ec84adac7609d3ac15b58f6423601189c0c4e06c022cca140f0a0785994),
      (1200,73,1,0x6fc813f609fb0df90136405cf82e7c26c8),
      (1198,103,1,0x3058163acb1d660b0),
      (1200,41,1,0x6ba02b3e166c0434458de14d215f903345567c35d0130f08c234be10d021184698783ffc0d548e9305348344b8df20ba5439f829a42c6f0a690749829040f6188ebc43f821fc11d788688b36021a20c4e07b0c52081cfc174a86f9068971aa91ffe0681097c219a2abf2062704344)]) (by decide +kernel)
  have cert1628 : Zone 1628 1644 := verify (eval% generateList ledger 1628 [
      (1256,97,1,0x56640a9c054e0acc8),
      (1251,83,1,0x9ff63f391f9c93fec614412751527c6f0437822a4f893a8c2881fc602eb06cf0230411820d9e017583f8c),
      (1200,79,1,0xb9f04193a0c9d73e07404184d4c26ae80819ec04520229033d8),
      (1198,107,1,0x0),
      (1256,101,1,0x87141aed567d04d544cef0aaa0d76b0e2826aa2cfa0555099de),
      (1198,109,1,0x2ed60604030205dac),
      (1389,5,3,0x9f8d3286594333f1a4f7d276dd3b6e9efa42a68a218b220214014432153442805910),
      (1256,103,1,0x7bec120c1ac1873e039f035830a0f0106824183df6020d05078),
      (1255,47,1,0x8d5e21b01ed8050f770739c4617ed02de659f60f5010d811abc388c3839ca1eef6c01ea02cfb066d00f5016f32fda01ea03368),
      (1203,43,1,0x8d184623231191a308446a4ea1921e50284a130ceb92751088d47fb9d7a8ebd48ff728143243c78f01c0e1d65049d4675c942619d70a95054a833ae1518075943f7e09d80eb28a8c0381c3c78093a8eb2813b01fbf),
      (1203,47,1,0x7d82369e9b4f4fb04421803b10f7da643e375f1818cd0324042321f1efb4c0c66ebe20211a064210c0ec40762210c01d881086),
      (1329,5,3,0x8733ae9f20d008ca0709a2837174f90e67506e384d119410680),
      (1255,53,1,0x9bff437e21bf137fe85fc121d890ed0bf817300a25051282e60),
      (1296,7,2,0x5aeb10b308598b5d621660da347e5433f41b4690b3067e83f2a0eee00f702c88132409920591007b81ddc),
      (1256,107,1,0x2c83936a09b505907),
      (1255,43,1,0x91f71e3e19b86bc205e103370d2a987a484a1319321096478f83d2425530f1f123ee3c7c212c8c9909426)]) (by decide +kernel)
  have cert1644 : Zone 1644 1650 := verify (eval% generateList ledger 1644 [
      (1252,7,2,0x32dc0ed58951447f823fc12a288ff033681dab196e066d047f8),
      (1256,109,1,0x0),
      (1256,13,1,0x120c06c4845ba12981110086104308222010c2056a036b014820d890906034000a800ccc020802f9416a80b5405f282b5021840aaa0276029041b58094c08b741ad00bbb05dd835a016c0066605b00069015001a0005400208013b0155404e00071c10401998041002a000ccc0b60030c009d805b001a4013b01860038e09c000d202d80034802d800d2002a0015001a4),
      (1370,7,2,0x630daa739753e448e54e73186ce364218422472ea7c72d816da1b90086105d84245e12f30861048bc2ec210c21c6c84308372010c2097982db4396c09f4019980ccc13e8),
      (1203,53,1,0xb65b3febeb1110266a32938852894139089c8451282577d1d788ebc4aefa07c04a88813356221ff5f6cb675632da69c42946525b4d3ab18e65850be29ec921d8a17c732c254440f8093a84876243b14f6490ec49d4165c09c844e422cb8),
      (1256,11,1,0xf5702ca036b0101d0d2604a6027d00bbb094c0693024181068083404830203a1b5807bc030201ce0073806540207c194406e0060403de0177613e8059407ab811300834041a02260103e0ca8039c039c00dc00ca20294010680834052800c0802a001500181005400134009a00a8)]) (by decide +kernel)
  have cert1650 : Zone 1650 1652 := verify (eval% generateList ledger 1650 [
      (1287,5,2,0x1eed0eba075d03dda1cd18c6a070622f181a2b0c76063b0345618e204fa0635039a3178c0e0c449d409d809f40c71013b024ea00b6001a000d0016c),
      (1202,53,1,0xb22044d6a26b56440826e32b91cb60cae465724137195c8e5b052e926b113588a5d218d80ade856f431b0)]) (by decide +kernel)
  exact (Interval.thenDo (Interval.thenDo (Interval.thenDo cert1532 cert1548) (Interval.thenDo cert1564 cert1580)) (Interval.thenDo (Interval.thenDo cert1596 cert1612) (Interval.thenDo cert1628 (Interval.thenDo cert1644 cert1650))))

set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 200000 in
theorem check1652 : Zone 1652 1691 := by
  have cert1652 : Zone 1652 1668 := verify (eval% generateList ledger 1652 [
      (1202,47,1,0xa1ee2cfb205f885a859f650f710de2388c42d440bf0f6c0294f3b1e16080b040763c1ed809a38711886f114a79ed804d1c3db0),
      (1320,5,3,0x0),
      (1203,31,1,0x5f5c9f0f95408421e5488a99894cc4a9114c4a093a8f87cbeb9375f146f4dc645ffa319693320bff46e322a810bff4a37a6ebe266418cb4843caa0420b2031387404153117fe9540849d498940e69047b82a623a0208f707348189c4164),
      (1202,43,1,0xa54b43b121d894a9681562a5417cf47efc54a840ab13fec8304418227fd8fdf8be7a3dba97840bc207b75070e0285014280e1c),
      (1254,7,2,0x44e8196e0cb7089d020a282aa07d9027b818e2051604f703ec80a2c0c7101550414502f781260093005ef),
      (1255,37,1,0x777018e21c5408180619e1a0817044638854fc12361324072d8429c1fb810300e2a03f70214e0e5b09920341030cf0c710eee031c42e088c7102a7e246c2a7e054fc6388),
      (1203,37,1,0x732c17fe9c746794a6d441f381a25c84ae5e21991a1716c346b53d91a16147cc463e4c0b1faf527506ebe45cf087d9095cd12e42571fde900ec7a583fbd212b8fd7a98163e7036a20f4b080763cb41d448f294e3a33a891e5a0dd7c93a8342c29ec8c8d0bc432ffd39960b892410a231f28f9882145c491c2f04cc868d6b8b610fb22e78309010e009990e17821c01848),
      (1354,3,4,0x0),
      (1381,3,3,0x1e350da886d443c6a1b120ceb8675c36241684868d84cc810c20e8083c28346c2d0909ab0207c21842664078507404103e1356),
      (1203,41,1,0x9148b0c49e4505acf77f89c1b9c968afb6618948a455f6ce4b454e72970d4b86a9ce51478ab48e0dceff12d67bc8a0a5ec270628d70fb047d8251ae156928a3c4e0c52f6127506018300c24ea01d8803480276010e0087004ec01a403b1),
      (1470,5,3,0xb3e5593bec9df67ca832b2d0b5dfe270cb5a16c195964d6149e46621c32ce196eff13865a3310293cb26b),
      (1251,61,1,0x88b48dcf20868bff47818125917fe904345511042f14dde393c50101a45519883aa742b810158ffaa3bc43e8c989c0d22aa020333d8ff10c4e07d192d1e10eb49d024ac4269a06ac095884e8124b23c0c0875a5a3c202b215c07f88667b1de21ff54754e8cc41c9e29bbc6e7911690d58134d02178aa220262004ec027604c4),
      (1334,7,2,0x6e0f2f2b17958dc1e42042059102c884083a7990b50b1a0338b216a1d3cc671658d012a980f5031c40514028a063880a2804fa027d0145007a82553),
      (1202,41,1,0xa17040dd21a2064e6854d1f3b206e942e057721f3b12de03ee43e7642a68f9d8aee4327343440c9cc49d424ea193987dc896f0),
      (1255,41,1,0x1f6405e2c7c6a1d261ec3047c776ac3b561a8ec48d8599412a9933808d424936938611a8499c04137144a0e930f8d4396c15888c7d45f282f9418fa8bc58fb202cd80f500ac4472d82894209b89c30926d25532cca091b0d47623e3bd8607a8059b0),
      (1304,5,6,0x0)]) (by decide +kernel)
  have cert1668 : Zone 1668 1682 := verify (eval% generateList ledger 1668 [
      (1293,7,2,0x6e0f143717a3885265c2e29d294e94b85c42932f470a1b8dc1e0eee054182a0c1ddc),
      (1202,31,1,0x1a7d48a0c60a226f7159d8acec4dee305111418d3ea3d8616b48cb7051602f3a0d548b5a47b0c28b0196e06aa45e740e9a056382b1c1d34),
      (1351,3,4,0x527824b4125a0a4f),
      (1202,37,1,0x7ff81aa91e5a08ac068971be4174a873f05b0e1383148207b0c475e21fc11580f2d04560189c10fe08ebc3d8629040e7e0ba5437c8344b8da8842c635523ffc0c4e08ac0313813830a9f81e5a27062d8709c18627021631b5103cb454fc),
      (1333,7,2,0x7404158896f62623147ee0d59cc462b7b12b113a0206ace8fdc15a807c083e042b500ca20207c103e194401bd80b7c05be037b016f8094804a402df),
      (1345,3,4,0x748d95c0cae06e91b1baf85b8c2dc6375f),
      (1202,29,1,0x72301812953d8a41054f623af14820a9ec475e2a7b1024867e8409216998cfd08124338b15690c094e460302506f90b4cc81242ad219c589a382feb1f0e0ade86cc02b9d17f5934705f2820d017ca07230573a366015bd0f870471811ac10680be5039182f940df218128366004c208d608e3009841b30),
      (1353,7,2,0x7a0596699ab384c4a65839a5190eb481334099a1d68d28ccb0730cf07788b34cf40b2625356703bc4619e0d0402178227404fb06e40270c13860dc8042f0682009f6113a),
      (1370,3,3,0x2dfc0b2d499902080165a96fe049d40a28113a02958448e11c6104013320410017a00ec403ffc396c0a8c0bd0082002f400a280b6d02664238c224707ff8762015181cb6052b089d0145024ea051405e80133216da),
      (1352,7,2,0x8397982b9bfe488db55b91b5f14f28a43a521d29e51456436c9446db7fc908244a1f36be2adc8c15d072f250fa10486d92a2b21810089d044e830200fca819c819440672033907e540ce40ca20339019440ca20672),
      (1358,3,4,0x0),
      (1348,7,2,0x9c302b2a25739259e92cf4ae71dab054c456544e1815950a93456540c7115268aca84c7795d912cc88f8e47c725990aec898ef2a623b5608f2c2a1c18e22b2a054384796104501a900d48208a035201a080d0406a4),
      (1335,7,2,0x926d2f50a23bceb6e8860990c9d6dd11de6b6127be97a8524da4f7d35b08c86510c12f5f937b89bdc5ebf16650172842cc1cb60e8c02568396c216604ad074600b942cca),
      (1203,19,1,0x3db30bd1cd06855502ec20ec40aaa0683424ea0859892f4289b1d88176105e8e7b661626070385136497a14430582c502813b010b312750381c2c4c0b058a21827602814089d0381c1f2c07620703844e80ec40f96020100c78063c0402)]) (by decide +kernel)
  have cert1682 : Zone 1682 1688 := verify (eval% generateList ledger 1682 [
      (1290,7,2,0x8ac5197d122f04c20410605e2cdf9e6bf435fa1bf3cd7e84d1c32fa456289a386bf42610245e02f16820c),
      (1251,13,1,0x1c20041a066603246199808e30648c33301923081f05d2a1cfc172209a3852781a82148207b0c4e000fc013470b9104cc80c3011d7887f04718333011c60627043f823af103e0c9183ffc0ec40f618a41039f82e950d410a4f0348013b00c4e08e3027601a400888026642220027608340e1001f80270007e0030c01d881ffe06180999018600fc004cc8444008880276013b0444004ec0444013b003f001f80276),
      (1350,7,2,0x55458c9192f9253a34aef920a4ac44224729d1a5f24a56032462414a577c8c46368d1c6c8c9186d1a462319232aa2c648c52b019230e364648c242d12168c918448e56220eee0266413321ddc),
      (1260,37,1,0xb32825532a7e0c240a59146f5249b49c308dea52c8a09b8a2507f7a1b511cb60ac4468100e2a18fa8be50612054fc17ca0c7d45622396c144a104dc4e18493692a996650410a1379cda88fef426f3a08507150d020),
      (1289,7,2,0x94571b3f1c2f4ae60675c262515cc0e17a4c4a33ae0d9f928ae2f160ee50954c1e841dca178b048a813240f4212a9826482454),
      (1251,11,1,0x13b906f904e3409240df209dc837c81a4c0d890627034981be40d2003de031381b120bb085b702e68120c0b6e05d842b500ad409c68249026ac04d00979829402418173407bc0690019c80c4e06270339015a815a8052804bcc13b00604049209c681248138d03020276009a0135600c6002300118018c)]) (by decide +kernel)
  have cert1688 : Zone 1688 1691 := verify (eval% generateList ledger 1688 [
      (1336,7,2,0x607c2f4717a38c0f85576986b0dea85aeb30d62abb4b5d66f54122f01db016f8076c03b6091780ed80b7c03b601d180e8c076c),
      (1384,7,2,0xb32851402945b1b02a280599428a005be09b849c90a36054a2d630630859842cc60c5ebf0df70e48537092fda09858b7c145002df00df707e5437dc1bee2f5f86fb85be01bee0fca85fb41ddc130b17ed04aa6079e0eee0bf680f3c255303cf01ddc0eee079e),
      (1203,17,1,0x37e611640d61a475e323416500c8d019e6313812750c33c2cd32ca0191a0ab48519028c815690969c323424ea189c08ebc6b0d22c81bf306ebe1de219910a26c64684b4e174f04cc85ab42346168f0b34c5a3c13b916699867859a62d1e144d8cc88468c2d5a0ef10dd7c33cc64680cf304cc829d6076209dc8b47826642e9e09990679826640a5c05cf82b0815840b9f052e04cc80ec414eb03b1017e80bf40762)]) (by decide +kernel)
  exact (Interval.thenDo (Interval.thenDo cert1652 cert1668) (Interval.thenDo cert1682 cert1688))

set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 200000 in
theorem check1691 : Zone 1691 1703 := by
  have cert1691 : Zone 1691 1696 := verify (eval% generateList ledger 1691 [
      (1235,31,1,0x2879ca7df9eefb3c4a43cce9ca8dae1b8ca06c503627f260f619d39521e671d1af0b99e253ddf5e1738e8d7124883b53efd0f3931287a1046d713fed1076b8923d0826250dc651b5c27fda36b87b0cfe4c196e03840579c205513128373840aa2bce07080cb701b9c2625),
      (1288,31,1,0x96643a46e4068cc88748dcb321a7d42af86644480d1879e82c85f7f9ec2168f085344f41874e115104e34429a2d1e10590c3cf3d842fbfce69051d037f20f420a3a07348271a22a209c6832601e841bf9064c04e34157c34fa855f02a6215310abe051600aa80e9c27a0c155028b0),
      (1324,7,2,0xa5169e52a3754c7b98a453ebbdf5df148a63dcc6ea93b0023384aa61a478f2954a2d348f2553059941f89119c2760046700b520fc48b32816a42338),
      (1288,29,1,0x99d63a5a2163092b382d70f0a1fb8063b07c9c3c281f270d15878503e4e1d488711874b44ceb1d2d0d4306a183a5a1a2b0f93853d429bbd4ddea7a84f4c1e1413d3068ac4959c2c6109145dd83c2827a60e230ea44345627a60c760fdc02eec212288e300f0a22e40c0807c9c3c281e14416b878503e4e18101172051d013420b2c04e34271a165809a10a3a01e144718),
      (1235,29,1,0xab48241be51168d367f713d861fdc4d61a7b0c3fb89ec30631f76f221d69ac34fee260db26f71836c87994dee306d9354280764837d5a4120de29d6469b4a22d0f32c1b643ad3b79100ec9aa131f518c7cc63ef618318f98fa8ba54413723af0c4e08ebc2ad2209b974a87ff835521aa90fff06aa41a82189c11d7855a4475e14eb241bc519007230d410d5480e4628c8)]) (by decide +kernel)
  have cert1696 : Zone 1696 1699 := verify (eval% generateList ledger 1696 [
      (1381,5,2,0x4095191d8f3a240f836240d28cc8ec812a2d8713df8ad40241829820a1b89efc5b0e26cd0d3a481f079d11b7b0cf486d9221781a749366869466c481a518979867a436f6185d049d453ac0a3a14c10a1b850dc530414370a6084e34233112f30d28c483056a0119889c6842f036c9106802b5024ea30ba093a828e824ea090605cd00ad415a820d0051d0a758147412750483049d4056a0b9a),
      (1235,23,1,0x88ef203b5de20a05f753f2c9adaeaa436265131ec3164d6ea7e502fbbc4133444dee44bb0a7590fb064a04076c4778fb9065133d8632898dc1e65e232f11b83cca267dc8325021f60a9ce12de28e103ffc9bdc99a221b135d54816025bc1c4d0627053ac897612de102c0389a18420c4e0e26830841c4d096f1539c1ffe51c2),
      (1288,23,1,0x82d0167bd8b5078505a3c0dd6159e6a34851a42b3cd31f037f943340a3a0fb903c283c28316a0e8b259082cf7c1680b21074592788064a08a5c2eb8226007dc878507dc81bfca63e06eb0b478175c114b851d086680fb911300375817b80c9413c402f701bac037580d20069006eb)]) (by decide +kernel)
  have cert1699 : Zone 1699 1701 := verify (eval% generateList ledger 1699 [
      (1287,29,1,0x9b64244224d111c6093443dda238c126887bb449a21a2b028c848844db20f7304001293c0e38093444718238c126888e30149e20009ee607ee01fb81c70149e067500f111464345603f703f700a4f11c601e2233a8),
      (1288,19,1,0x5a3c19fa138d087144941245a122d09282476f8f0a11d00336f438a271a0da3420a833f42d1e0a640392624180b6e08fb0336f1f480d82078508edf1e140724c724c53201b040fa4066de8e8019b791f605b70483010541b46839263c280cfd02260113019fa)]) (by decide +kernel)
  have cert1701 : Zone 1701 1703 := verify (eval% generateList ledger 1701 [
      (1235,19,1,0x56d6238c1437047b24dee189c11c60adac3d860dea8f5384ed23d3b10eb4f12c5aeb35c58ccd8cdbc1f2c313826f70b5d678962d6c12980adac4ffb2a151188c9ff656d627691ea7094c05ad824ea0bb088f64a1b82311950a8875a7a762166083406f547b0c199b1ae2c5d8449d4171e87d28558014c8106810b303e942e3d0f9619b78396c17610cfd031382ec21cb60a640ab00189c19fa0357014c80a6406ae),
      (1287,23,1,0x8a5c446da236d14b8807a36be1f0d638c874cc238c1c9d8e0407134230a1c080e4ec6d7c403d198cac0f8607c33195470863884f6c0c1611c60e9984614389a0f54671c038e01ea8ce2684b7831c428e1096f071341c643e1ac60b09ed8175c0638841681c080e04082d031c42eb8047e015e00af008fc)]) (by decide +kernel)
  exact (Interval.thenDo (Interval.thenDo cert1691 cert1696) (Interval.thenDo cert1699 cert1701))

set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 200000 in
theorem check1703 : Zone 1703 1710 := by
  have cert1703 : Zone 1703 1705 := verify (eval% generateList ledger 1703 [
      (1370,5,2,0x49d4186011616505642790f8a0fff03e353ee407134f2d029a037fc8b328ddd0415b33300aaa0c30093a82eec11988a7582ca0282b22c2c95102e602331177608cc42d1e20ad9bba07c6a7ff81f1a8b3287c5084f21c8c0d9806cc03918173012a205a3c4662168f06c4859946ff916650f8d4594053ac155419980534079680e269f72036242d1e066602aa815540ccc0199803a801d40333),
      (1235,17,1,0x5d2a1cfc14eb094c053ac0aca948207b0c515912ad52980a7584a60189c11d7887f043f823af0fef47ada3ec114eb0f618a4103d6d1fde8e7e0ba54313825300c4e053ac31380ee00c4e011442e248c738a7587d8229d6189c09b641ffe259912ad4956aa2b2255a92cc89240488424421248091080f8a1dc0189c07524208a18e7171245654a758159507ff8488410bc116e8313841be1eae10450ea483ffc4db20fff0aca83ffc11440f570837c2288627008a207ff821782442085e010681f144884062708b740ec4041a020d042f008340762)]) (by decide +kernel)
  have cert1705 : Zone 1705 1707 := verify (eval% generateList ledger 1705 [
      (1288,17,1,0x5a3c2cd316698b47859a615a815540648c51d01fe013ed48cc848301b12119909f6a3fe216420ff00a3a03fc015a80f57051d03d5c11ee0e9c033223a0d19a20db243138362424180d8904cb333441d068c918aaa02c841ff10ad40b34c2b501fe00ad4047b82b500cc00a3a07ab826599b12097f01f4823dc1eae08f7056a020240422c6c48118819911d380660056a019440543862706d92132405a3c3e904bf80b47899202a1c328808c40d89021164048074e0302018100e9c028e80ee00770051d),
      (1287,19,1,0x7cec35409ea70af286a813e7615e50f538546c91c615130563e532021c513d3037f6438a29900b6d04dee2d590cda0ac7ca8982aa80d820a9d03cc926f716da08e30a8d91e64953a06fec9e981be80cda06c10555019b416ac866d037d017a38746053202698134c0a6403a302f47)]) (by decide +kernel)
  have cert1707 : Zone 1707 1710 := verify (eval% generateList ledger 1707 [
      (1441,3,3,0x4b84a225529c65955444aa5c250eb481334099a1d68bff45dd82ffd0a794bbb05ffa2caaa538c8cb21a2b1f2186abc64681ef014f297fe83de032340d578f90c34564659078a83c281e140f150785017340b9a0f0a),
      (1253,23,1,0xacf32d7be5e72b89273399d3959c623ec165e225bc171252f395af7d67992de0cbc446c097124e9cae67330840e268b8928d812a73893a87d82ce311c4d1842049d454e703b1016a40b520762),
      (1249,23,1,0x2b3cd16e898bc2e7c251b06db48b745679a2b30be0585a4bf161ff54c5a87e2c42d25e8c0bcac67dc0fce196465f9862d43fea97c0b15985e563d18173e13178580c2c060db6928d8357519280c9406aea2fcc32c8c7e70cfb81562092a049502ac4114b87e803f402297)]) (by decide +kernel)
  exact (Interval.thenDo cert1703 (Interval.thenDo cert1705 cert1707))

set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 200000 in
theorem check1710 : Zone 1710 1715 := by
  have cert1710 : Zone 1710 1711 := verify (eval% generateList ledger 1710 [
      (1287,17,1,0x1ac30b0505db121a2173e04718582835861221060b0470e118e114403c6e43442ed89045082283ffc16a94f5704bf832c806d60c16091082d529ffe0b39024f826640fff097f07ab825fc04e348f700df2238c2e7c08e301c70231c238707ff84cc81e372288064241fb8127c167203f7032120fdc06bd838e047180dac1964035ec1fb809c692fe01be447b8060b02220182c03b804440305807700c1601dc005b002d803b8)]) (by decide +kernel)
  have cert1711 : Zone 1711 1714 := verify (eval% generateList ledger 1711 [
      (1339,23,1,0xaf503acdaa1c091479de918b5250f8b4788a5c1c4d21d685304759b57a81a6a03f4064ce0f57179585a3c5a3c4a1f1228f50e03e4306eb0ed3025bc389a452e0cf8a461433900bcacc5a93bd22f700dd60b478bcac298243ad09060452e230a19f148a5c48301fa034d407ab8c99c1bac17b805e56672014c108e504b78769811ca0a60837587c86),
      (1470,3,3,0x5ffa145015fea6993524404718d326aff52e2489664b89219642b110675ca280bff428a00ec40932a1f8923e386978865e11c61e3703234762051401d8806590762011c612cc971243f1249950d2f11f1c33ae56220cb21712432c83b1008e329220238c432f08e30ec40238c06db06468f1b80db611c6),
      (1253,19,1,0x824135521e5286b8b74e524ea1aa9104825c4914dfd6fd4763b4f3a99bc1349a2ec249d43a72910886f903b1dadfa8df208844375f1188cd716f2943378279d4c864313829bfae2488c466ebe201007cb062706432176126934542a19fa137b849d43e5840200cfd0a85424ea26f7050281f2c0f960a05)]) (by decide +kernel)
  have cert1714 : Zone 1714 1715 := verify (eval% generateList ledger 1714 [
      (1249,19,1,0xa57c39cc5fd701c937ec4267b9ce634af86e66973e13df428604cf73f62115d04b68423d973e0df2046a8378413df4cfd05cf82e7c37334b9f0847b2e7c19fa09efa6f0825b422ba08d506f90143027be850c01c930e49bfae0392628600a640299014c814c8)]) (by decide +kernel)
  exact (Interval.thenDo cert1710 (Interval.thenDo cert1711 cert1714))

set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 200000 in
theorem check1715 : Zone 1715 1719 := by
  have cert1715 : Zone 1715 1716 := verify (eval% generateList ledger 1715 [
      (1339,19,1,0x9496288621d689bdc754e32a79c93090606de1b6871b438dbc367e832c1d960ecfd0654f3aa71849c4e605b0e25c2567386342585219b794431292c4dee43ad12e12b61c483039260f96055b93c018a870d8904494336f2c290c684b39c2eec14430ab727cb02886177609cc0c24e26f70d10089286c4820a802b5068804dee19b78a87060400c3f150e1e00c5438336f137b833902db8063c067209bdc187e3020056a105400c7816dc)]) (by decide +kernel)
  have cert1716 : Zone 1716 1717 := verify (eval% generateList ledger 1716 [
      (1253,17,1,0x8bbf2b7a20bf2c22b7d8237c81f60840bf7b0c2e249be40fb046f9024ea1ac34cbe865f435869845705f95f9bae11d78867d825c493d861708ebf3756f445df92750df2049d41f6092750594049d406798fb04bc433ec124ea0e9162ffd38b0960bcdb606cc636631b6c0d98c174f2ca024ea0b05e71612bed8c33c817efb04205f8bff46cc6191a186795f6c5ffa748b17fe902fc5ffa19e60cf324ea033cc2ffd0c8d0d98c323406270ba79b31824ea0ef10778849d4162606270313864680c4e0b13)]) (by decide +kernel)
  have cert1717 : Zone 1717 1718 := verify (eval% generateList ledger 1717 [
      (1339,17,1,0x8e3029e521d690cf2867943ad219e481f07ff825b49fb1eafa07ab82fd01e140b47873481bf91c188bc606dc92fe81b120a26c6bd81c099a2b0c76063b0345617f4c858c5fd036e497e80f5705fa0207c178c0e0c45c0a1eae170286b945a3c3c28168f0664457d03f63d5ea04cb35713a67314f291c605136362413398ae274b693ffc1235487f443fa246a90eb4490c42c62fe9903e10cf240f82fd0103e06b9440f813200f570b81438fa0bbb0e04cd7b037f239a40d728b81435ca207c0cc88b478289b069309c683aa72659abd40990081f025e607e549218875a1d53938d05dd871f40fca92f30349851360af504830241815ea)]) (by decide +kernel)
  have cert1718 : Zone 1718 1719 := verify (eval% generateList ledger 1718 [
      (1341,19,1,0xbb624fe0edfa906bcac7c3f3927f0776c497c22253a1c50aaa0835e5bf51f9c958f87cb032a79a888754e654f3e5818074a4c456d619fa155410e285262300e922f05ca046ea8c711129d2f8441501d538fff0510c3aa735110ea9c82a03aa7134c0cfd0adac2ec20cfd0b940917829dc13470a2187ff826981d5389a3853b821c50fff07ff8438a1f2c0e79073c83e5819fa1761063888dd5085003e581f2c10a0)]) (by decide +kernel)
  exact (Interval.thenDo (Interval.thenDo cert1715 cert1716) (Interval.thenDo cert1717 cert1718))

set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 200000 in
theorem check1719 : Zone 1719 1722 := by
  have cert1719 : Zone 1719 1720 := verify (eval% generateList ledger 1719 [
      (1341,17,1,0x2824908789ff62b2a26bf0cc608e30355222dd06aa4843c50491eed0eba077ee1e921d740f7686cc624421aa911c606a951a551a25c8e30679816a9598c135f8619e30cf1702871f456544ffb1595059404ffb1595130b029044884366311c60d12e43560ddd1089076043d243bf70ec088448399617fe8e3e8b81435ca053acd54916e835520aaa0d2a8d52a2ffd1ccb0b8d845512d52b3cc0b280aca82b2a27fd896362f9422a8971b06ee886ac17ca12c6c5f28287115541aa905208985814388be5029d66b940910816500b28122102ca0088804440594)]) (by decide +kernel)
  have cert1720 : Zone 1720 1721 := verify (eval% generateList ledger 1720 [
      (1339,13,1,0x63c020a817760b8565c2b2eec170ac771c5490246f930387dd64b321c32d237ca92047800e7011abc1ca446620b2c106565b9c416b9f2710540c7803eeb26070f93882d73b8e2e158ea9c55503aa70d890e8083c283865a5990bec841c32dce20cacaaa0754e2751085709ab049d424ea1356083865f641f4808cc47d2009061e141d010785035a01ce023c0073802cb01c46072906c48754e1b1209c686b403c281aa903e906946189c165823310596039c0138d0d89046623e9010c20555042b84ea20e52235783948388c0e5207118388c1ca40c4e0d28c2aa8218407d20d5481f48090604830fa40120c0fa4048301c70120c05b0048300e700e38090602d80241807380906)]) (by decide +kernel)
  have cert1721 : Zone 1721 1722 := verify (eval% generateList ledger 1721 [
      (1500,5,2,0xaff52eec2a85f43fca1fe550be236c6d7c7ed836a75ed48e038701c3da91b53afdb06583ad3f17e9896b85dd857fa969f8cb074b5c2fd311988355236be446d8bbb059602cb017760b1bc55f02af816378898018101ffe0a7946aa48cc41a8886c1053ca3ffc10c201f48360835110c08113000fa4218403e9008f0047807d2)]) (by decide +kernel)
  exact (Interval.thenDo cert1719 (Interval.thenDo cert1720 cert1721))

set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 200000 in
theorem check1722 : Zone 1722 1802 := by
  have cert1722 : Zone 1722 1738 := verify (eval% generateList ledger 1722 [
      (1535,5,3,0x5e8017700bb80bd0),
      (1536,5,4,0x81b14054e02a70362),
      (1544,5,3,0x236906120777018e218678682042f0213410a707ee0426821780fdc08538341030cf0c710eee0309046d208dc02328119411b8),
      (1539,2,5,0x0),
      (1534,5,2,0x984048802440130808f003e901f4811e00690013240c4004c902648348009920620012c00380023000e000700096001c00118),
      (1546,7,3,0x3246116b08b58648c),
      (1548,7,3,0x0),
      (1539,7,2,0x1324038401c202648052b0230011800a56),
      (1579,3,3,0xb71822e015180578045c05b8c0e1002f402bc02a3005e80708),
      (1565,7,3,0x4b691a208d10496d2),
      (1570,7,3,0x7f4910b308598fe92),
      (1533,5,5,0x0),
      (1545,7,4,0x0),
      (1534,2,6,0x36000fc007e006c0),
      (1539,5,2,0xe4606cc036601c8c07a800e10155405b002d802aa807080f5001c20054002a00384),
      (1535,7,2,0x145009f404fa028a011fe0524046e0113a0a4808ff02274237003d400640032007a800c80062003100190)]) (by decide +kernel)
  have cert1738 : Zone 1738 1754 := verify (eval% generateList ledger 1738 [
      (1587,13,2,0x58980ddd06ee8b130182c0154028a0057802bc051400aa03058),
      (1538,7,2,0x2b1107e9071b22ba415d20e3643f485622097981290126002f4025204bcc05e80930),
      (1588,11,2,0x0),
      (1538,3,4,0xd728253030ba18100c08061742f40046e04a606b940dec03f0023705e8007e006f6),
      (1584,3,6,0x0),
      (1590,5,3,0x514c947cca3e6a299),
      (1620,5,3,0x8cc432c81964119883584149a8a4d46b08207c080e8520809a0101d103e013402904),
      (1595,3,5,0x0),
      (1570,5,3,0x611228c514628c2243a921d0d8e86c7524),
      (1534,53,1,0x62701b2c5324029683d979d380e9c07b2f3658b1380d0b00d2014b426480350017300b9806a001a406858069002e6017300d20),
      (1579,5,2,0x15690a32051902ad213b004c903f000d200b7c01518264827600992037201ffe088806e404c901a401f80044403ffc0a8c16f802a30118008c00546),
      (1534,59,1,0x4a601f580fac094c0),
      (1576,3,4,0x269f91e088f044d3f22548a98876200b131ae50646854c444a90c8d0d72822ce09d805898ec4013b01167),
      (1534,61,1,0x5010092c84964a020),
      (1606,3,5,0x3fea9c3d4e1ea7fd5),
      (1534,67,1,0x5b9a2648137721fe04c902dcd0fdc025f336700754057f015e012f99fb803fc09bb90ea81b3802bc02bf8)]) (by decide +kernel)
  have cert1754 : Zone 1754 1770 := verify (eval% generateList ledger 1754 [
      (1534,23,1,0x2cbe1228094c03d182450165f08fc02bc01f720ed807a304a601db00fb90730035751aba8e60061c00ee015e011f804ec025bc12de09d801dc030e005d702d8016c00bae05080228011400a1003250118008c0064a),
      (1615,3,5,0x8284bce8a082c30b379d14142461670416),
      (1534,71,1,0x8e30327a193d11c60),
      (1579,2,4,0x8180246c1b120a5005e802c4c16260bd0056a0134014a00d89048d840c00b600249026802b5008dc01b00124816c00360046e00d80034801a401b0),
      (1588,2,5,0xff00664433221fe0),
      (1534,73,1,0x5bd219280c940b7a4),
      (1534,19,1,0x22cf0a78071c01f2c19fa05780604020a816c00269853c0459e137b80c80415030200f960e380348010a00d1004ad02bc033f4095a0688021401a40063c01f80134c2d8003f0031e0064026f7),
      (1534,79,1,0x9a4c1b5825300d1d868ec4a600dac1349825300d1d868ec4a60),
      (1651,5,3,0xa4103e351f1a948207498280a16b48a98854c42d6914050e93042042059102c884082664098584c2c4cc8),
      (1534,83,1,0x938538e023040e26871c049c29c4d1182062701c5e8e2f4c4e01036057802bc0206c),
      (1539,47,1,0x9108418b20c59221069c011599818c60f059f60b7c1068040423078303188accd380202120d005be0b3ec11e684440222023cd),
      (1539,59,1,0xa15416201be40bc105e0837c8142a820d03a1419d00ce8074282c4050aa041a0a154106808110408820d0),
      (1539,43,1,0x7428318d18c68e850582f285014280b05e40ab120c0fff068d034681ffe0c5884b40270d90f40968062c424182055890603aca21e81386c759448300bc204ec027601784),
      (1539,53,1,0x72d80f871a160a2505128342c07c38e5b017d8066304f8022c8116409f0033182fb009d80459022c813b0),
      (1650,11,2,0x295b8c4e0627052b7),
      (1534,17,1,0x20d00565477ee25a01730039f859401dc01650022885500129813b006f904b403bf70f5004a603b802ca00e6904d8037c827600dd002d802ec006040aca906802b2a0b6009b00734825302a80094c07a801cfc2e6006820198016c01ba005b00565416c008a204d00181011442ca0045102d800cc00d040330018100c0817600302026800c080660)]) (by decide +kernel)
  have cert1770 : Zone 1770 1786 := verify (eval% generateList ledger 1770 [
      (1534,97,1,0x3ca0118008c00794),
      (1587,2,5,0x11100648c39c019230e70037dc324622200c91873802e400a1e0af0037dc1bee1ce006fb85780143c1720),
      (1547,3,3,0x1b12081f040f836240f960381c34bc0dac0b52026d023280762070387cb01b581a5e04da05a900ec4119402bc0087004380578),
      (1539,41,1,0x77f88f3c1ae8050b86aa418fc1a5e03d865b0e0f9c150e05e2c4cc80fff0fb0442f038e015dc8df98459031f835520c4e049d42f162a1c0aee471c02ad214640a32055a4285c35d0093a8627022c81bf3085e07d821ffe266407ce0b61c1ec334bc079e0eff1),
      (1539,37,1,0x66601554184806f0053ac165013ba855504a881730123603e7041a0189c0e4606cc0378030900d9807230313820d00b98095102ca029d60aaa0ccc02aa827750aaa0246c25f0883407ce091b012361554041a04be1),
      (1577,5,3,0xa1314b39259c94262919b3d27a43f631b67a4f48cd9b83c9e7c57db2b9455ca2afb653bd893a93cf8dc1e18db487ec49d4a77b),
      (1661,3,4,0x6cd826cd14c3a78504d9a366c1056c732c40f806174f0a0a61d3c280b130e65882b62b818cc888b3833ae19d7116706644570316261e1404c9215a811b8081f040f823700c2ea07c02b502649),
      (1534,89,1,0xbd502fc8ad528c1609bc03f4626bf0cc608e3035521fa3137807bb43ae81d740f7686aa44718198c135f860b05aa517e457aa03cd710680834079ae),
      (1576,7,2,0x6baa93c6980f68bba52b018fa91774c07b448e219790cbc891c31f5295809e34d7550ceb815182df0076203b105be00a8c19d702a3014ac0a560546),
      (1575,7,2,0x5ef010f4109a05fb43c281cb60e5b078502fda2134087a0bde0189a89f40619e2fd017e80c33c5d80150e13e80c4d42a1c2ec00a8702ec01760150e),
      (1650,7,2,0x69461356166506d7c4ef499c8104502bd436be2cca0d3503b4c3390277a4cd302b2f26ac34a309ab01cb61da61a6a071b2302018100e36457a88228159799a604d001b9012a9835a0396c4d580dc809a001ad02553),
      (1677,3,4,0x4cc80732d1e747ac43d6223ce8e0dc5acf2d679c1b85a7e19980e65a664033302d3f),
      (1579,43,1,0xb05e31382b8f1294e94a7571e218286ae08446bc781e3c1088d62c4113a189c160bc5ffa274e13a70bff44a131c380e1c0942635704305089d0c58811a3076203b102346),
      (1539,61,1,0xad783ffc203a04b327ff856bc1e060370b6f4a13141ab008c1c5dd8138d14d9883404cb3147411c6053ca460e356010680a6cc3c28168f0e0c45e3036e497f40d15863b031d81a2b0bfa06dc92f181c188b478785029e5238c0a3a09966271a2eec098a0de942599407406e16f030),
      (1571,7,2,0x7a762a1c150e0f4ec44e01e878f43c89c02c88122f091785910),
      (1647,7,2,0x8412389a1f1a85b687134420913bd283404ef4977612f302cb041a0277a4e2b03b5637fc96f80bbb09de92df01bfe4b6d0f8d42648079e093002cb021978e38076ac71581c7010cbc65102cb016650126059609798165812600596032880f3c1324009302cca)]) (by decide +kernel)
  have cert1786 : Zone 1786 1795 := verify (eval% generateList ledger 1786 [
      (1579,41,1,0xc1b64106285c079149ff6257a278d05c498895176a20831836c74089ae81ccb05ffa5e21991a15540832b53d91a1612bd13fec49d41baf90656aaa0403b1e960f4b080763c8a50b80dd7c93a8367414eb0d740e811342c29ec8c8d0bc432ffd39960bb51112a2e24cf1a0a7586ce8189c080204ec021a210d109d8040103138),
      (1691,3,4,0x64680969d27508dc046e024ea07656217812d3b234042f03b2b),
      (1592,3,4,0x7e902b111788657db56223f480afb6bc430e65831c418e21ccb),
      (1579,37,1,0x99901ffe246c0a6807d8221781dc706f4a765f1ffe1d39499c86fcc22c81b5105da8627024ea161d0a9f855a428c8153f0b0e8534048d814640ab4850f0270613830a1e04ce43a7292750c4e0470414b691640df9842f03ec10fff133203ffc3b2f8fff036a23d8615ae0de94ee382ed436a20ad707b0c296d238209f90389a25940666071344fc81b511ffe040c016800ccc12ca02d002060),
      (1579,31,1,0x8a0c1d39601aec6d87f26296a1c560582865b80c4e18db100d756a0174f94b50fe4c51bd041a127506cfc3a72c5060e2b03ffc367e24ea0ba7cad402c1438ac07ff871581bf90b9a06270cb7017340dfc843d006270bf4039a420d0a37a083402b981cd217e80573041a00c4e21e8),
      (1682,3,4,0x70380a85484422568150ab81c04ad04221),
      (1535,37,1,0xada245742aa808e30a1e02e4022dd094c08ae856d120e188e3079681a041b580a4105f282d501720143c05c8020d016a80be50520836b01298116e848d8164211c615540471841c311c603cb441a02e401068068103f3b8dac0e2a0287834083cb40d02083402c84246c079688e301b581f9dc50f07150),
      (1579,29,1,0x8124404ae025702487c9c21d69da7870f86b0d1fb8197d0c4e065f42ad2189c0cbe8627013d317ca06c4855a432fa150905859524419c5935f07cb043ad3e4e105ae6c483f7035868f9609af8387c3b4f0d890be50362420b5cce2ca4882c2caa1209e98c4e020a00d158723027601a2b1050065f43138189c0cbe84ec039180fdc03624285c1338099c050b81b121fb8),
      (1535,31,1,0x245e0730a80d833f41e596af70734839a419fa101b057b83cb2d4820791843d01b200fbe047183c8c29040e61522f0364021e808e307df01275074403a2024ea)]) (by decide +kernel)
  have cert1795 : Zone 1795 1802 := verify (eval% generateList ledger 1795 [
      (1572,7,2,0x69460c94064a0d28c13e807020381027d0),
      (1535,29,1,0x8b5631541f392e5b07ce4af941cb60f9c9714836b01c520be506d6038a418aa116ac5f283e7257ca0e29056181e2210d9c84d0426821b38f110ac3033680ff90a81c52d0296815038a5a039f81ff219b407ee02bc01fb80984073f052d01c520dac06d6038a415e00fdc04c203f7012200196041a013d309e9883400cb02440),
      (1688,7,2,0x9de91d0121978a43a6838a8011867841be5fe811cd148750cbc5002341c53cf858f23a024ef48e8082b112c79279f08e68bfd022bd84410837cc33c1ce00a5605622740414ac0e70043600ad40882115ec15a821b0025200f5007a804a401ea00c60063003d4),
      (1621,7,2,0xa2b21de2271e7218890c44e3ce39a065b85a3c2b1115888b478411409f60ef11456432dc47340afb64a60253015f6c8c7028f6231007e5451ec463813ec208a03f2a46200fca8462024c00d0408c407e541a081260),
      (1579,23,1,0x6d8c19c917e80804c56220d7a14fd67d2850dc189c133443e5849d4179591b02859842cc236050098bf403e9429facea7e5f2836fc085e0d35065e2339236c60cbc469a8325014370c4e0a1b82f941d4fcbcac93a8286e1928091322a682297056a087d80f1820b4033307cb099a21af42b11067801e3015341226442f06df80f180cf002d4813680ad4114b826d016a4078c10fb019984168),
      (1620,7,2,0x9457354820e5eabe06fb836be1b5f0df706a904a2b98bd47118617417afd603062d455f041cbd01d02fda388c317a8c5a8b0182f5fb0ba07c6a165817ed203a05a3c1d18150e022603a302d1e0e8c0724c39261d180b2c0f8d421b00898044c0a870113010d8044c021b010d80898),
      (1535,23,1,0x6fdb2d641a0e09e985ac837ed967bc3cf059d81b5813d30d0704e9d251c128e09d3a3d18094c0dac0b3b01e782cf7879e0389a1c4d0f3c064a015e012981e8c0325015900af00c9402b20192807dc82bc015e00fb9)]) (by decide +kernel)
  exact (Interval.thenDo (Interval.thenDo cert1722 (Interval.thenDo cert1738 cert1754)) (Interval.thenDo cert1770 (Interval.thenDo cert1786 cert1795)))

set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 200000 in
theorem check1802 : Zone 1802 1809 := by
  have cert1802 : Zone 1802 1804 := verify (eval% generateList ledger 1802 [
      (1539,13,1,0x24180d8908b742530222010c208610444021840ad406ea01d0a1b580a4106c4848301a000540066601aa91998041005f282d50179d0a2c05aa02f9415a810c20555013b014820dac051602f3a12de078c04a6045ba106806aa43c6025bc0e850dd4035a017760d548ccc0355220d00bbb06b402d800ccc0b6000d202a0034000a800410027602aa809c000e3820803330082005400199816c00618013b00b6003480276030c0071c138001a405b00069005b001a40054006180230011800c3002a00348),
      (1579,19,1,0x45781c700f9604ec03c4b15d20e9ca313838e022bc0e31c5cf831380b220c3f036242e7c1c638b69450b82ba41e258a1705b4a27601f2c082ec16f8207c0e498762025681d640a854724c40f81b12187e06ae01a40189c1d39459106270150a8eb204ad03b100d200d5c02df041760b7c04ad0299009d8095a05be013b014c802ac010a008500558)]) (by decide +kernel)
  have cert1804 : Zone 1804 1805 := verify (eval% generateList ledger 1804 [
      (1539,11,1,0x1eae059406d60203a1ae8093fc69302530168f018c04fa0177612980d26049fe35d0120c0834041a02418101d0dac03de018100e70039c032a0103e0ca20370030201ef00bbb09f402ca03d5c09d804830241813b00898041a020d01130081f065401ce01ce006e00651014a00834041a029400c602d1e01810054002a0030200a80026801ce00b000580039c01340150)]) (by decide +kernel)
  have cert1805 : Zone 1805 1807 := verify (eval% generateList ledger 1805 [
      (1538,29,1,0xb1ed2a5d2ad204367a093af94263b9275098ee403b24ea131dc93a81dbca4ea030258ebc289b21c6c8a3480ac305f201d931dc7b6626a85d0e8bb0860be405617ca141275d843a1d152e963da5136475e13542f6cc451a438d8f4b036243b7949d40c3c04e812ad20ec409d0261e021b3d5a4086ce323421a504830762055a41b121e96064684367191a0c09464681af61812c9d40604a323413d302a3035ec3234090610d28151827a6),
      (1579,17,1,0x4a8817301188c46a842f01dc010bc0228841a0189c104503bc43d8f1c2a0ee0085e039181b300e1507b1e36601c8c0d4302fbe32ab07aa0c8d042f0313820d00bf4029d62e6025440b6d05aa52db406aa4b54a5b682c4c0fb0493a827d823542311885e064681f60962607c5019981e140ef10778882281de20f0a069300d8917df1a86055501ffe14eb17e804fb049d4114421780451019980fff0aaa03d5065560df20276035525b680ccc0f8a0333022880ccc037401ba0199806c48d26013b01be4)]) (by decide +kernel)
  have cert1807 : Zone 1807 1809 := verify (eval% generateList ledger 1807 [
      (1688,3,3,0x3c6a1b510da8878d4362419d70ceb86c482d090d1b0999021841d010785068d85a121356040f843084cc80f0a0e80836d8138d09c686db0207c26ac),
      (1538,23,1,0xa45226ada3dc0c0728a5c246321049026681334209204cc50dc794a24ea180e51ee0536d0a27149e832344d5b522912de0794a4b4e0d5d52750f29448c6452e0f29496f0389a12750cbc416a4310e04cc8a1b9026626d00b52093a871341abaa5a706468a4f416a4136805138a6da10fb074703a3821f60b52197882664621c)]) (by decide +kernel)
  exact (Interval.thenDo (Interval.thenDo cert1802 cert1804) (Interval.thenDo cert1805 cert1807))

set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 200000 in
theorem check1809 : Zone 1809 1815 := by
  have cert1809 : Zone 1809 1811 := verify (eval% generateList ledger 1809 [
      (1544,23,1,0x9f60357527150ede48f8e167621b9a5b6886c429041ec309d3a76f24e2a1d7aedea86f543af5daba93ec0666c19fa186d29e985ba40df216030a9ce54e72c06148210d884f4c30da53a74f618420919fa0e268192833f433360cfd0841233f4170b8cfd047b22e1719fa0b6d10dcd2db41539cb3b11f1c2b200c940a9ce5b6825bc083408f6467e81be42dd2064a0564012de0816041a04b78102c096f032507134),
      (1579,13,1,0x384008340d8905136344b8df20ccc0648c333011c60c91866603246103e0ba5439f82e4413470b22c1c48293c0d410a4103d86289b1b1209c001f80268e172209990186023af10fe08e306660238c0c4e087f0475e207c192307ff81d881ec31482073f05d2a1be41a25c6a0852781a4009d8068820dc8189c11c605070233113b00d20046622838111004cc8444004ec10681c2003f004e000fc0061803b103ffc0ea001554389059160c301332030c01f800999088802490076206e40d1041b9005550444013b00ec4124802aa875000aaa0dc802760888009d808880276007e003f004ec)]) (by decide +kernel)
  have cert1811 : Zone 1811 1814 := verify (eval% generateList ledger 1811 [
      (1684,3,3,0x5bf8165a9332041002cb52dfc093a814502274052b0891c238c20802664082002f401d8807ff872d8151817a0104005e80145016da04cc84718448e0fff0ec402a30396c0a56113a028a049d40a280bd0026642db4),
      (1650,5,2,0x5449a352144d856a04e8125621371047494ac4274091a90a8933d5c132ccdd6035e82b50289b0a870135626599eae09290451823a4a6e208b901b12228c1252081f0189c1e9d831e0754e2bc01d5387d206eb035e81af41bac06bd0375815e00ea9c57800e700fa40ea9c3b1013560d8911720313840f80c4e0302030fc0c7809ab150e026ac1d8807bc00e701ce02bc0063c0f4ec18f0187e06040627007380f78),
      (1538,19,1,0x7dba26935ed985e8e68342aa81761076205550341a154aa8b744d26bedd1275042cc497a144d921e65b8c45ba2a954ec40bb0836d81953cca9e6db03118889d0c2e855b92f473db30b71890f32d460b424b130381c2adc985d0a26c92f428860b058a0502760216624ea070385898168496a30582c510c13b0140a044e86231113a070383e580ec40e07089d01d881f2c0402018f00c780804)]) (by decide +kernel)
  have cert1814 : Zone 1814 1815 := verify (eval% generateList ledger 1814 [
      (1579,11,1,0x2e05085e0a410305727d505a209dc837c8271a049208f2c217821dc0c1ec777023311be413b906f9034981b120c4e0693037c81a4007bc062703624183d90ee060ae52081810036245d842db81734090605b702ec215a8056a04e3412481356026804bf0185d12f30528048302e6811988eee042f05c0a10bc11e5842f02116108b085e03de034800ce406270313819c80c2e897e02d104faa0ad40ad40294025e609d80302024904e34092409c681ef00c4e06c48c080189c0f78060404ec0134026ac0241807e00630011800fc0120c03f000e7008c00c6001ce01f8)]) (by decide +kernel)
  exact (Interval.thenDo cert1809 (Interval.thenDo cert1811 cert1814))

set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 200000 in
theorem check1815 : Zone 1815 1820 := by
  have cert1815 : Zone 1815 1817 := verify (eval% generateList ledger 1815 [
      (1544,19,1,0x939f3c6e1f3a4cc8878dc49cf9d6b275f867e820d019910f9d2647d245e185a6520851a4168f13df41e484c1321a2122f0c8fa47b2111210d10982641a033f40ebf0eb5939e41aa90e0705d84368d09920d54873c831380f960c3f046232ec21c0e0b478a348290430b4c8c4661f8222423d907cb0627016dc085984c906d1a10b30b6e03c909efa),
      (1538,17,1,0x6fcc22c81ac348ebc69349a7f191a0b28064680cf3189c093a8619e16699715aa8fc5940323415690a320547e2e2b54640ab484c008b7f12d38646849d4313811ee03ec1475e358691640df98375f0ef10d3f8d2693322144d8c8d0969c2e9e09990b568468c2d1e16698b47827722cd330cf0b34c5a3c289b1991099660bd0234616ad07ff82ffd1f60a3dc077886ebe19e6323406798266417fe8fff05bf8980114eb03b104ee45a3c1332174f04cc833cc1332052e02e7c15840ac205cf82970266407620a7581d880bf405fa03b1017a04cb3007e0021c010e00fc)]) (by decide +kernel)
  have cert1817 : Zone 1817 1819 := verify (eval% generateList ledger 1817 [
      (1647,5,2,0x667b1fe2189c082005f7c2b19d731cb0b8585c2e63959d294f85633afbe151268d484e81256212b109d024aa60eee129f0ace946a42a24d0400c4e03fc4333d8deda6af8375f07620d5f06f6d31c405b688aa224f81e14090607770954c127c1154448303c280ec41baf82db463880888038e01c7011100222004e002700444),
      (1544,17,1,0x80d421d15e744bdd876d43aeb5d75aeda86d60290419230c76b63b5b24618ed657a85f282d5017bb0f3a25eec1f6096a80be50582f234614eb06f90520836b01478495d84fb0116e930b097134c2c0b1bd2e2698584aec28f0927506897468c2c1790e8b01a841c30b46106806f903ec12f760f618426837c829d60df20834037740b8d8d12e93a833cc0aaa0c16014b82f508f960af50c76b2bd405a3c9ff6305826bf0cc608e30355222dd27d8084d07b0c1f2c17a847bb43ae81d740f7686aa44718198c135f860b04ffb182c059405c6c6ee8168c20e1858de985815ea0a3a05550679814740af502d1e57a80b280c1602ca005780a5c182c013b0057802bc059400af009d8)]) (by decide +kernel)
  have cert1819 : Zone 1819 1820 := verify (eval% generateList ledger 1819 [
      (1581,17,1,0x2ffd0cf30b695a16a2b3b0c65aa93426d92a294f228a7581ffe23b9883e87eb438851f1406cc6791454529db50ebad76d411545d75aeda875243a921ccb0a329710a3f5a19e617fe86660182c18cb559d8632d2f3a17fe867985e74319696da0313853ac182c14652e6584e3426d9136c952684db2271a10b516d2b41f4477310230191a3ffc53ac0fff03330377414cb8d98cf8a033cc2ffd0c160ccc0305829d60bbb05c0a2eec03e28b8145dd829971bba0954c09d82442066608aa2eda819981ffe06270b6d00ccc122103234811807c51776013b04aa6)]) (by decide +kernel)
  exact (Interval.thenDo cert1815 (Interval.thenDo cert1817 cert1819))

set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 200000 in
theorem check1820 : Zone 1820 1853 := by
  have cert1820 : Zone 1820 1821 := verify (eval% generateList ledger 1820 [
      (1588,13,1,0x845831a11f480f5c87ae43e901eb909ed0748dac141ae60bc4a68dd32b41960eb6d06568346e995a0a7c865681a9e98d0908b060552e9417894d7305dd81870574a0c0aa5b6832c1d60a0e91b5695254c14f90cad04f683d72138d071c04e34120c12a60ad2a452e1bac0f9602a743c2818704e3809c68375822970d4f4cad0349816a94ce406270313819c80c4a0560630e0aeec0c38278502d529a4c0ac0c62502418271a081980cb01f95086c06644253017760ad4059601c7016580483056a02eec153a1f2c04a60332210d80fca838e02cb009060b2c0196040cc06040134009a00c08)]) (by decide +kernel)
  have cert1821 : Zone 1821 1837 := verify (eval% generateList ledger 1821 [
      (1723,5,4,0x0),
      (1725,5,4,0x0),
      (1730,7,3,0x43080ebd075e88610),
      (1736,7,2,0x1045055003a8004fa0aa00822809f41d40),
      (1736,2,7,0x0),
      (1726,2,6,0xa2002f4017a0144002e00078c03c605c0),
      (1727,2,6,0x10e004ec0276021c0),
      (1749,5,3,0x6a3b12361a5509cbd599412a99397ad2a849369386104dc5128323418e70c7d45f2831ce191a0bf6815182f9418fa8a250826e270c249b4954cb328246c351d86a501a5e0d2f0d4a02a305fb4),
      (1758,2,5,0xc3003ffc1ffe1860),
      (1742,3,5,0x0),
      (1731,3,4,0x1ae504a606174302018100c2e85e8008dc094c0d7281bd807e0046e0bd000fc00dec),
      (1751,3,5,0x8d6f37009b8051ade69348eb6875b4d269),
      (1743,3,7,0x0),
      (1758,3,3,0x16e3045c03de019d70d2f02bc033ae1ef00a8c02bc022e02dc60708017a015e01a5e05780546015e0076203b102bc00bd00e10),
      (1759,2,6,0x25200ad406eb0284015a8129005080375803c2819000c800785),
      (1773,5,3,0x6c661b5112d38956a4ab525a711f1c1fa436a2363303f488f8e)]) (by decide +kernel)
  have cert1837 : Zone 1837 1853 := verify (eval% generateList ledger 1837 [
      (1738,5,3,0x746020789baf852b040f13a300a560dd7c29580a410520852b0),
      (1726,5,2,0x1c8c0d9806cc039181ad00bbb05dd835a017300ade85ac00c0815bd0b9804ec00e5b0f5001c202aa80b6009300396c1cb62760072d8498018102d6005b0055500e101ea0038400a80069002a0015001c2005400348),
      (1772,2,6,0x2be00ccc0666057c00d54819000c801aa9),
      (1773,3,4,0x4d3f23c111e089a7e44a9153110cf22e7c3ce89e140f0a079d13b1005898d72832342a622254864686b94173e219e4459c13b00b131d880276022ce),
      (1737,7,2,0x5fb411940f3c077703bb81e780d7e83db035280ceb88ca0bf681ed81afd0675c6a5019d70af00578033ae0b7c012c0096016f8025801260093004b0),
      (1736,47,1,0xc16057642bb2182c08d00172222b308340808420501f536ccc066603ea6d0681159840a040420b9111a0017de05b002d802fbc),
      (1736,43,1,0x759435c01ae00eb28555022f013fd03fc04c6d1c7011780aaa038e026368a9503fc01fe027fa07f8054a8),
      (1770,2,6,0x41a014564e58042f02d5285b00a2b2834021781cb004d800e690b6016a94268003b8076202d001cd226c005a003b1007701340),
      (1736,37,1,0x88801c702178049b6818025001be40770069381c70184805340578020d01308091004a0040c012200984041a02bc00ee00df2038e044400e380d27038e00c240ca582bc029a030900936d0bc018481c7005780652c),
      (1740,3,4,0x654022741788641145545aa1c150e0aa8b52b007c0913a0ca80208a2f10c822835ca1ae51045061741b900f8129580372030ba),
      (1736,31,1,0x65b813b0131282f4041a018380c98038e0307020d009d80cb701c70193005e80989410f402300118021e804600136009b008c0),
      (1761,2,6,0x402012b40f960604030201f2c0bb0839c025682010073805d84),
      (1736,41,1,0xa3a02ceca7fd851408f801ae8238c085408ca0148222460bb407c7139d01e5a0534073a03e389ae803c8a6660155417681123059d951d014eb059404a88173010a811c6041a0189c0e4606cc036601c8c0d7411f00313820d00b98095102ca029d60aaa0ccc029a03cb40a411194028a04ffb07914d740),
      (1736,29,1,0x63ea261016a80af005aa0261015e00b5404c2031f513080b540494814f00d7b06a4035201af60c78013b029e024a406580230016a80af0057802d5011800cb0034800fdc09d818f001fb81a40),
      (1759,7,2,0x999012f320bb103e081f041761a5188980597b9d38157c02648507006d7d19c04f1044c034a3105141b203a702cbdcce4026482788233809799332018e2047804c90abe0132419c804c9004200dafa83803640828a08f00c71008402648),
      (1749,7,2,0xa49c38b0a62f0afb68f8e1a5e1ff7092c77161524e17afc91785b682cca16650b6d057db4c5e143dc5c8850dc1b83d3ef04d854963bfee122f0bd7e3707a86e0d2f11f1c2e44287b89b0a9f7826c29068083404d851f9503de044e807080f50027601ef03f2a07bc0396c1cb60f7804ec07a800e102274038401b900dc80708)]) (by decide +kernel)
  exact (Interval.thenDo cert1820 (Interval.thenDo cert1821 cert1837))

set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 200000 in
theorem check1853 : Zone 1853 1865 := by
  have cert1853 : Zone 1853 1859 := verify (eval% generateList ledger 1853 [
      (1755,2,6,0x4da016a4106e221402d4826d0042808371),
      (1772,7,2,0xb0184b7825bc1603069c0a2881a518af0069461f48189c016f85f10081655e00d28c4aa61ea011440d3813e9034a30f500954c1ddc0188040b2be200b7c313800c403bb8),
      (1726,31,1,0xab3a42482a620dce098941d88212415674726f11b81b9c153106cfc0578189c091504c900fe4d2e40555048a83138108787d203e90210f0ec4131283b10087a0aaa09720254c0f7808dc0e4de1fc9a64807bc04a98196e0348043d076200af0367e02bc00e880744057801a4032dc),
      (1726,29,1,0x95df3918238c03b7987f041a021fc0e460834043f81c8c12bbe723043f81b7b07da06b0d196019d40a640532033a8143889f604fb0287112b4078883ed036f60f11095a032c035868ae0045c826100d2008b90570021fc10680834043f81dbcc718069004c2013b005f2835d019a00cd006ba02f942760),
      (1749,3,3,0x39378ae60d89040f8207c1b1207cb01c0e1a5e06d605a90136815cc1c9bc46500ec40e070f96036b034bc09b40b5201d8823280578010e008700af000bd004600230017a),
      (1726,23,1,0x863a3678215c0f69f7f802ac41ed3f0ae072d811f81be40b7486cf0431d1af40834067c52eb8189c07dc85e562c88175c0cf8a5ba437c816440bcac56402817d5620ff00502fab2013c40389a4e2a1fb8125402ca0467021f610fb08ce041a035e80fdc09c543ee431380ec407134389a1d880ce4037582d48050808fc0e5b022800a10071349e201bac19c80594092a014201140046142220111008c283c6019e00cf0078c028405a90096f034801a4012de03250078003c0064a)]) (by decide +kernel)
  have cert1859 : Zone 1859 1862 := verify (eval% generateList ledger 1859 [
      (1726,19,1,0x686d1f68155405d8453201a401419074604dee1068127181aa04830187e111001cf24150120c0fb40d0da3cdc1ae80e9ca09603a3028320dac026f735d01e6e0d200a64030fc24180bb08aaa02ba407a809d8031e027300e070906082a020d026f7070384e6018f013b004dee6d6012b405e803d4057480e79222003540938c0bd0095a012c074e5),
      (1805,2,5,0x2fd0132cc99665fa00b478118008c0168f),
      (1726,17,1,0x6270102fd67ca70e0578020d013080910048802610116402b7a42f0165010bc019e641a02bc00ff0037c83cf01e370f3c0238c3c6e1e780ec4053ac38702cf94c4e035202df00df20b28085e02b3b0e880a75876202970088808c40120c205fb1380817e22201d10159d871c02aa81be41fe006f905be01a90189c056f48b2015540e3804e18132011c61e78045ba15e0111014b80444040bf11100679839c0120c0cf32178033cc22200af008b742640270c0990048302418462009060738024181320)]) (by decide +kernel)
  have cert1862 : Zone 1862 1865 := verify (eval% generateList ledger 1862 [
      (1803,2,5,0x41c311580ccc04b692b5012da4ad4029e525b49998096d256a022b020e188ac01e5a20d00a79453ca56a014f29068043d00ba00f2d11580174021e8),
      (1759,5,2,0x724c13981c188bc606dc92fe81b120738068ac31d819ec05f0c63b0345618940ac0c5fd036e4978c0e0c456063128147406644514009c6920c034a347491b280e700d890365023a48ccc019c8332228e80be18cf602b5008340a87009a028d2042809cc0e49821b00d28c694690601a5190d8069461b8013b0067204e34a280106815a80415010a00dc00d28c339066600ce409d80339009a00a5001340214051a40850082a0181009a004d0150e0134019c804d00302009a014a0),
      (1727,19,1,0xae0b3458238c09bdc81e21b581e140a34871c00c0f9a7f0286068b05705985a60fa060b00a2194690f0a04dee4718134c08e304ad01f2c11c609a6041a014c8105405d843e5825680dac103c42ec220a80b5d61ea0299020d007cb02760181f38e00510cc160143034fe04ec03e580f5016bac2140057807d030b4c0af010a0)]) (by decide +kernel)
  exact (Interval.thenDo cert1853 (Interval.thenDo cert1859 cert1862))

set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 200000 in
theorem check1865 : Zone 1865 1907 := by
  have cert1865 : Zone 1865 1867 := verify (eval% generateList ledger 1865 [
      (1772,5,2,0x7ec7abe81eed0eba075d03dda1d0c0cb54734631a81c188bc606e7319601b724bfa068ac31d8196a8e86063b0345618e204fa0635039a31887064a05fd036e4978c0e0c459b01d2615f40fd8f55500f8d52750276043d00b050e930b36032c037398c940c43827d031c409f403e351f1aaaa807c6a4fa0160a21e804ec093a80f3c02d801c700b6005b0079e016c00e3802d800680034005b0),
      (1727,17,1,0xa4101afa689b0fd209e704e8f274793ce095e9af082184109e484f24308213c874e07e9051361fa40a75875942f081cfc048766f9025301be402b2a6a40173e189c08b745e104af4d7840eb285780253014eb0fd205366280814040a6cc4c90173e12980df204a602bc01203460e045ba31381144038e03f1614c80e9c109e43a7007850d7d3482035f48e380c1c0901a2e7c35200b9f0992029901f8b090ece7e0208a07f8071c08a201c701afa471c02b2a1810078505654df2015950e3803fc041140ff0078503c2874e00f0a0c0803c281fe0)]) (by decide +kernel)
  have cert1867 : Zone 1867 1883 := verify (eval% generateList ledger 1867 [
      (1825,7,3,0x0),
      (1826,2,8,0x0),
      (1827,2,7,0x0),
      (1828,5,3,0x17a005dc04b3213400bb80bd0026802599),
      (1828,2,7,0x7d000e0007000fa0),
      (1825,2,7,0x154004114208a2a80),
      (1831,3,6,0x0),
      (1832,3,5,0x3b539b580dac076a7),
      (1836,2,7,0x0),
      (1830,2,6,0x1e6008dc046e03cc008a0016a40b521140),
      (1839,5,3,0x8da418481ddc06388619e1a0810bc084d0429c1fb8109a085e03f70214e0d040c33c31c43bb80c2411b48237008ca0465046e0),
      (1840,2,7,0x0),
      (1827,7,2,0x4c900e100ff807dc13ee09ff00c33c3fc02be003bb87f80619e1c202648062001cb614ac08c00460029580e5b0c4001ddc57c0),
      (1845,2,7,0x796829a01acc07a8053403cb40f500d6601be405a002d0037c8),
      (1839,2,6,0x32a00ec40762065400e60025bc12de1cc0),
      (1849,2,7,0x0)]) (by decide +kernel)
  have cert1883 : Zone 1883 1899 := verify (eval% generateList ledger 1883 [
      (1830,7,2,0x72d815181b6c063884bcc1d18124da5fa041d00599502c0580c3a3025e60c710db602fd0249b4b01881602a30396c093002b111f020d20069003e04194403180562249800fff0620031001ffe0c4001f802cca83a006300ca2018c00b7c05be031800fc01880),
      (1854,2,7,0xa88c4b6025b0151187dc8276013b00fb9046701260093008ce0),
      (1828,7,2,0x56e01a9b145646a40514027d013e80a2804920063891fe0524046e0113a0d4d8adc0352028ac8a4808ff02274237003d4006400c71249000c801ea00320018800c400640),
      (1830,3,3,0x2dc608b807bc033ae1a5e05780675c3de0168489880546015e013100b42445c05b8c0e1002f402bc034bc0af00a8c02bc00ec407620578017a01c20),
      (1835,7,2,0xac441fa429220954c71b22ba4184208412574838d912a99491046080bea50824c2103f4856220ba0c4ec027601741899200fd225e604a405ffa24c017d4a304049802ffd126002f4025204bcc0948044e82274129007e91324017a024c0),
      (1861,2,6,0x6f60207c14c1078c040f837b00f180a6083c2813b009d8078501fa0053042d1e12c00a608fd002580168f),
      (1830,5,2,0x57f0178e15690a32051902ad2141c08cc44ec0132411988a0e04590209b910402418413722c80fc0034803b100ac44de40594c2f2b06780bc70afe02df005460b2986f20264827600992037201ffe088806e404c901b900ac4469007e0015889d88056223720120c2208044403ffc10bc07f803fc021780cf0179582a305be00a8c046002a3007e008c00546013b007e003f0054600fc009d8),
      (1869,2,9,0x0),
      (1870,2,8,0x0),
      (1872,2,8,0x54801ce1ce70ea900),
      (1873,2,8,0x0),
      (1877,2,7,0x0),
      (1876,2,8,0x0),
      (1882,2,7,0x1ec00701c5dc00a800e038f60015002ee0),
      (1880,2,7,0xa7f5b8e01c7014feb3fc00c33c619e7f80),
      (1887,3,4,0x7f5a99281ae504a606174302018100c2e85e8008dc0c940feb5253035ca06f601f80149102d8046e0bd000fc00dec016c02922)]) (by decide +kernel)
  have cert1899 : Zone 1899 1907 := verify (eval% generateList ledger 1899 [
      (1887,2,6,0x5b201a940d4a0b6401b200d14068a0364019e0043ec21f633c0062000bd005e80c40),
      (1890,2,6,0x97e02c4c162612fc03720085fcac801c4d10bf9b900389a5640),
      (1892,2,9,0x0),
      (1891,2,10,0x0),
      (1893,2,9,0x0),
      (1895,2,8,0x26800bd005e804d00),
      (1902,2,10,0x82001ea8cf54704003d5197000b8007aa3),
      (1903,2,11,0x0)]) (by decide +kernel)
  exact (Interval.thenDo (Interval.thenDo cert1865 cert1867) (Interval.thenDo cert1883 cert1899))

theorem upper_all : Zone 0 1907 := (Interval.thenDo (Interval.thenDo (Interval.thenDo (Interval.thenDo check0 (Interval.thenDo check921 check1133)) (Interval.thenDo check1175 (Interval.thenDo check1195 check1345))) (Interval.thenDo (Interval.thenDo check1464 (Interval.thenDo check1500 check1515)) (Interval.thenDo (Interval.thenDo check1521 check1525) (Interval.thenDo check1528 check1532)))) (Interval.thenDo (Interval.thenDo (Interval.thenDo check1652 (Interval.thenDo check1691 check1703)) (Interval.thenDo check1710 (Interval.thenDo check1715 check1719))) (Interval.thenDo (Interval.thenDo check1722 (Interval.thenDo check1802 check1809)) (Interval.thenDo (Interval.thenDo check1815 check1820) (Interval.thenDo check1853 check1865)))))

def pointers : ℕ := 0x48f00e2067403ad03a0035104cd03ff04e2026f059b03ee037000e3000000e1021203b7056100e005e602cc065f06dc0210049504f3018f045401aa0612027f06f002bc031a01d605a9049f063501da02110356052702b8033c00df074c05fa02140233070e02c8037e03f006ae02c503460684058e035503a800de000000dd020c01af05cc045a051e021504c80463037400dc06960237020b06ad06eb02cb05c101d4067601b70213027306f7017e05e201bf0312022105ae00d9060f0626020f019304ea00db044d044c070900da0700025f032605ad047201d7077202bb037205e405a200d80594019104c501b6020d00d6000004a603f801ac0610047e034402b505b40557059300d706370220020a05e003150260062e00d40749019c051a00d506b001940491035804bd01e405b50238032a01d9046f0590076000d302080478052b00d2033001cd06a4058b03f6028004f100d105bf0461073302c3051f01b3030b05df044b00d0071f00cf0205068f05b10184033e02b90000019605f103e5065e02c9020703ba04c00272058902170554034a020e0236074005a7020301a9031300cb000000ca066904880209018106b700cc020605b60701021e05e800ce031f03b803a500cd06fb023b059501a6058601c8031c04a5075d05b20201026206c500c90404047d04cf0180052101e5030f018c036202c706f800c805db067f05bd02b003350281065a03f1020200c707520471047601a4073f02ab059d00c6031905f901fa044906e900c401fe01900668023d069e00c3060d03bb01f9021604f203e204f705af060500c505d9017805ac039003f902aa076d00c201fd03fd030904e9032803f504c205e705c2027404ed02ae01fc03be061301db067100c106ba01a701ff00c00707016401f6035205dd00bf0663049d06f2044402040179065900bd051701ad0657026105bb00bc031106fd048500be06e60275036d048a05a402190520040004ca0198044804a3067500bb01f7034b07680168057f02c005d501ae0371027c000001c9045c05fc030000b9034000b8072e035d01fb00b504eb048203fa051904cb00b7069c00b405c6018303aa015e07410433046e05ab052f01b5033200b604d1059a043b02ad07060263037f043c061600b3033f043f030a034f01f30225071202b703a3019705b004a706fc00b2073403f3060700b104f602a601f0058406c70239034100b005320443039f04a10000016301f40192030700ae069a00af069d05a3046c047004ee01d301f1017d074b00ad052304ab05a003c2044100ac063a00a9037a05b7030500aa05ce016606cb045e03a902a3072d00ab043804a204d60516032c00a8030805ee036500a7076a00a2043e03c3058300a6052501ce0653046d046200a504fc046a03a706d9060e00a40587026405e503f4047c048306fe00a304d9017a069900a1033d009f06e4057d01ef01b406b8021c0592016904c400a006c4036b0306017501f502770000049e01ed034e02fc04a0033a009d0665017c0373021a0651029f04660604073a02a505ec009e053305a605d8009c066e015d01e80434030201c306a0009b061a043701f201570697027801ec04f506e30282033603dc057c03bf01ee009a076b009705ca017b02fe023a0337045d06b305bc01e902af0678009801e6018807040460000002a80301016d036a01ca066b026701dc06b202f80223057402410770016a01eb00950650043001df049a069f009306580096061903670431014d06e800910484056205340090066702a004d7052403a6026604fa009405eb036606e20388033b045b030e038a04530092073d021801dd016205d00143034201d50615068a0375024306b402ca03ab03c904b7008f052602a206c6051401de021b0000015404730354058202b60579027904c9015503fc042e0711023f042f0153070302990572008e02fb064901ea008c066401b805f5014c02f3008a053c04a4073c015c01e302c60682008d01e1069504c30160032f021d030404740617029d0000008801d003cd059601d205d2008b064e0361044a00890693015f01d80152075b04ac072901b902f6017601e704500661008703b103530640029a05d60086061805d10429027a064c0085037d0440066c02a1032b049702f4057e01d105c9075600830469045602fa01510691008406a701650378008104ff049b01c4058a063900800343007f0690045804790082000004e001bd03f702f9007c056f02bf07360357051d046704ef026801c2014a064d01cc0529007e05d403c70464023c072000790563068702fd007a05ea042404ce042801c700780000007b03ac047506e001500338007d058d05c503680269065d024001a10559057102bd0666022407050131042b01ba04f00158043d035c06060076068e007502f5013c01ab0138077103d7019b04270648040103250071068306b50493007204f9029803840465071d0074052a016b02f7014603b20073071802a9042005e902ed055e0329006e06dd01410380006f07370070045903ce04b902ac05e10498053a035b01bc029406e504680513014502ef006c06bc024604c6045f019e013d06b6006904210570075e006a031b006d059803cf01bb049606ff02b40385014402f2026b05730436061b05f304510068068801be0195011c04d40137067e006b056b041d05f80265074300670187061105d700650333029206d1012103ae03940680014201890452061c01c0056a023102ea072a018604a906fa02910185012505a80063063c01a50759054b018e029c04fe024705cb037904b8022204de013b03030457043900640000026d042a0117061401300327006104b503600552019d0501027e048e05fb06da005c068c005e059f04990171005f065204180446056705a5005d0564006006f90115018d04dd064302290182044f064a024a031d029004d8057603b3005b0761005a037b048b05cd03d406f6011e04be01190177022806d30059016c0359061e013e0339049002ee046b05f000620702005703b503d202e5005503230056074a0689016e028e04fd04260425011d067a02c406a20058057504350174041406e70053016103810591028f062503fe04bc03ec041e0054071601b0054501390773029e05cf01490560036401730244071b00520170044202e10489052d02c20621011f05c800500620004d015a06d006a3037c0320029b058c012b018b0051075c048d0419041302df004c055c03d304ba035f0411013504fb004a05c4049c071e004f067b004b02ec05c3016f004e064b021f038b05f6055d00480317011b0738010f017201a800000049043a010906ab041c056e004705d3055b0376022c06ee01c1015903da02e2024c059e028c06c10113042d02ba050204a8014705c006d80043062f004602e9040b03b401320753028a01560118058001c605ef024b06cd0577014e004406850045038d010c04b602970599054005c700ff038e0270076902b303b9055802dd012c05da004104bb050e0382029306470042013a03d806f40230031e00400631034d040f019a06410123013f01080578028806f3003e06d6048704470492050001c5014805ed0645003c0334003d0556061f014f003f0000003b05f4042c02da003a032d012404bf067c050f0039068603c101330104073b0412058f02c102de01020542025906f500360409058102dc02a7032e01b1070a00fb015b022b0719014003bd041f04c100350553028602eb05ba041b04080744003301360107068102be0588028d04d20539012d03ca05040034036f055506320250056c03490585010304100038072501a30481010002d8012905e3022d0766035003860032053e002f041a05b804d5003106f1024f056900fe03c5003006ef0407012e035e02db047b0551028906af04860128011206c00296013400fa0748002d030d019f02e006b1011a002e063f02b10601040605de002c057a010e066204170403002a068b028b040e036e0679011004da002802e800f90387047a076c02260127054302e30027057b002b06440363011402b206b90522011100f60660028306a6002905500101012f0477063e0253047f06d2062a0025030c002406d403dd052e002606420295050300f404c701cb0322012602e705f20369025507320287010a042202d70402067701b206a500f3038900200506001e050b05970757001f0318022f055f040c01220023070801050106048c054d0251062c02a4065b054f010b040a051b0284011600f8065c02320670001d02e40455041502850746018a038f037705b9001b033104dc066d00f700fd001c0731001a010d050c065604aa0316001805b3036c05aa0022063d00190416044e02d9019905660016074f042304050017066a048000fc054c04d0048f067403a004cd04e2059b037000000212056105e6065f021004f30454061206f0031a05a9063502110527033c074c0214070e037e06ae0346058e03a8071a020c05cc051e04c803740696020b06eb05c10676021306f705e2031205ae060f020f04ea044d07090700032604720772037205a2059404c5020d06a903f80610034405b405930637020a0315062e0749051a06b0049104bd05b5032a046f07600208052b033006a403f604f105bf0733051f030b044b071f020505b1033e06aa05f1065e020704c005890554020e07400203031306ac0669020906b70206070105e8031f03a506fb05950586031c075d020106c5040404cf0521030f036206f805db05bd0335065a020207520476073f059d031901fa06e901fe0668069e060d01f904f204f7060505d905ac03f9076d01fd0309032804c205c204ed01fc0613067106ba01ff070701f605dd066306f2020406590517065705bb0311048506e6036d05a4052004ca0448067501f70768057f05d503710714045c03000340072e01fb04eb03fa04cb069c05c603aa0741046e052f033204d1043b0706037f0616033f030a01f3071203a305b006fc0734060704f601f006c703410532039f070c01f40307069a069d046c04ee01f1074b052305a00441063a037a030505ce06cb03a9072d043804d6032c03080365076a043e058305250653046204fc03a7060e058705e5047c06fe04d90699033d06e401ef06b8059204c406c4030601f5071501ed02fc033a0665037306510466073a05ec053305d8066e01e8030206a0061a01f2069701ec06e30336057c01ee076b05ca02fe033706b301e9067801e6070405f70301036a066b01dc02f80574077001eb065001df069f06580619043106e804840534066704d703a604fa05eb06e2033b030e0453073d01dd05d003420615037506b403ab04b7052606c601de074704730582057904c903fc0711042f0703057202fb01ea066405f502f3053c073c01e3068201e104c3032f03040617070f01d0059605d2064e044a069301d8075b072902f601e7066103b1064005d606180429064c037d066c032b02f401d10756046902fa069106a7037804ff01c40639034306900479071001bd02f9056f0736051d04ef01c2064d052905d404640720056302fd05ea04ce01c706a803ac06e00338058d0368065d01a1057106660705042b04f0043d0606068e02f501ab0771019b064803250683049304f90384071d052a02f703b20718042002ed032906dd03800737045904b905e1053a01bc06e5051302ef06bc04c6019e06b60421075e031b059801bb06ff038502f20573061b04510688019504d4067e056b05f80743018705d7033306d103ae06800189061c056a02ea018606fa018505a8063c0759018e04fe05cb04b804de030304390742042a0614032704b505520501048e06da068c059f01710652044605a5056406f9018d06430182064a031d04d803b30761037b05cd06f604be017706d3016c061e033902ee05f0070203b502e50323074a016e04fd0425067a06a20575017406e701610591062504bc041e07160545077305cf05600173071b017002e1052d062105c80620015a06a30320058c018b075c041902df055c04ba041104fb05c4071e067b02ec016f064b038b055d03170738017206a1043a06ab056e05d3037606ee015902e2059e06c1042d0502014706d8062f02e903b407530156058005ef06cd014e0685038d04b6059905c7038e076903b902dd05da04bb03820647013a06f4031e0631040f0641013f057806f306d6044705000148064503340556014f071305f402da032d04bf050f06860133073b058f02de054206f5040902dc032e070a015b071903bd04c1055302eb041b074401360681058804d2012d0504036f0632056c058504100725048102d805e307660386053e041a04d506f1056903c506ef012e02db055106af012806c001340748030d02e0011a063f060105de057a06620403068b040e067904da02e80387076c012702e3057b0644011406b90111066006a60550012f063e047f062a030c06d4052e0642050304c7032202e703690732010a02d7067706a503890506050b07570318055f012207080106054d062c065b010b051b0116065c067002e404150746038f05b90331066d00fd0731010d0656031605b305aa063d041602d90566074f0405066a00fc04d0058a03430458071703f7056f035704ef014a052903c70720068705ea0428071a0475033805c5065d05590666013104f0035c068e013c07710427032506a904f90465052a0146071805e903290141073703ce05e1035b06e5014506bc045f06aa0570031b03cf06ff0144057305f30688011c067e041d074306110333012106800452056a072a06fa0125063c054b04fe037904de0457076d011703270360050105fb068c049906520567056401150643044f031d05760761048b0714011906d303590339046b070203d20323068904fd011d06a2043506e70381062503ec070c013905cf0364071b0442052d011f062006d00320012b075c0413055c035f04fb049c067b05c3064b05f60317010f07150109056e055b06ee03da059e0113050205c0062f040b0753011805ef05770685010c059900ff0769055805da050e064703d8031e034d0641010806f30487050005ed0334061f0747042c032d067c06860104058f010206f50581032e00fb070f041f055305ba074401070588053905040555056c01030725010005e30350053e05b8071000fe06ef035e0551048606c000fa030d06a8063f0406057a0417068b036e04da00f9076c0543057b036306b900f606a60101063e06d2030c03dd064200f4032205f207320422067700f3050605970318040c0708048c062c054f051b00f80670045507460377033100f70742050c0316036c063d044e05660423066a054c064a04d8076105cd04be06d3061e02ee070202e5071a04fd067a057506e7059104bc07160773056006a902e10621062006a3058c075c02df04ba04fb071e02ec064b055d073806a106ab05d306ee02e206c1050206d802e90753058006cd068504b605c7076902dd04bb064706f406310641057806d6050006450556071302da04bf0686073b02de06f502dc070a071904c102eb070c068104d2050406320585072502d80766053e04d5056906ef02db06af06c0071502e0063f05de0662068b067902e8076c02e3064405f706600550063e062a06d4064204c702e7073202d706a505060747055f0708054d065b051b065c02e4070f05b9066d0731065605b3063d02d9074f066a04d0011b0717041c037603da06c104a806a8013205800577038d05400769012c038203d80631012306f304920645061f06aa01240686041205420581070a01400553040806810539036f034907420129038605b80569040705510112074807140601010e068b01100387054306440522070c0477062a03dd050301260732040203890597055f010506a1040a065c0455038f04dc073104aa05aa044e074f04800647031e064106f3050003340713032d0686058f06f5032e070f0553074405880504056c072505e3053e071006ef055106c0030d063f057a068b04da076c057b06b906a6063e030c0642032207320677050603180708062c051b06700746033107420316063d0566066a0412071701b103bd05ba071a03ca056c01a3076606a903c5047b06c0019f060104170679047a057b0522055006d2052e01cb073201b2050b040c054d040a0713018a066d050c05aa0199070c04d206320725076604d506ef06af0715063f06620679074206440660063e06d404c7073206a507470708065b065c070f066d0656063d074f04d00717035e06c006a8057a036e076c036306a606d2064206aa067705970708054f067003770742036c0566054c07480601068b03870644070c06a9050307320389055f06a1065c038f073105aa074f0406040e022607130477052e070f070c022f062c023205b9050c04160480076c05f7063e0642073205060708051b070f0742063d066a0717025306a8042207570251067004dc05b304230550052e0742050b054d0713066d05aa070c03dd0732059706a104550742044e06d407320713065b070f0656074f0717050b02a4074704aa040506770708067006a105660717048c041506a9066a055f065c0731074f040c0713050c070c062c05b904160717028505aa0708070f063d071706a8074f067005b3054f0742054c066d070c066d06a1074202840713070f074f050c0747040505aa06a107170415066a042307420713070c05b9071705aa070f0717074705b306a10480066a07420713074f071705aa0717066a0742070c0717070f074706a1066a07130717071706a107170717066a071706a107170717071707170000

def large : List (ℕ × ℕ) := [
  (1584,0x32731bbf542e04d583624189c0a3a0693037c80dc00d2003de01f951944097985f643214ac8409ab06270362415298c1ec87702d1e182b948201a40302006c4854385ebf16f811250bb085b701d8817340906044942db8176104ec056a015a805cd0a26c181010c2138d0492012c026ac04d0053884bf0185d0fca897986510126012f3052803b10241817340604048301ef00fca88cc4777020df10bc170283f2a217823cb0606c42f021160c0d8845842f0171b1056c7d2039961f481e7445c6c3e9020ad85dd87d2019231b800f780d20030201ef0120c051363b101b120a26c6c483b100d890d8903de031a11a781dc7048303390189c090606270339014e20c2e897e01167185d04a4054382df02f5f8b1085a209f5413b00ad40ad401ef015a80ad404980294025e604d00528015a80a5009d80302024181248271a043082490271a06c483de0362409ab07bc031381a400d891810024181b120c0805dd832463e9009ab062703de017340c08144d82940181013b00483030201b1209a0056a052800c080ad4039c02580134026ac049d42520875a08b384a40617408f70948028e8103e12900483030201ce015a8022603840090608f7051d04a40103e0906094800e70120c03f00108018c00460044c024183840073803f004830069007e001ce00d200ad4042002100118018c003480210015a80690039c03f0),
  (1872,0x41a0238c1998055504718189c0c65a8dae3d080ea9d19883e9039e422bc144306aa443f823af0ea9c861057fa8a051048229903c54207c1923036d83ffc0ec40d5487b0c520818cb4f4208dae25531ddc0b32870bc3b2fb49c0d54873f05d2a12654e2685a9035521be41a25c344e36eb8e7c0be506a08527810400d2004ec00d661a208372055503138238c07ff8627027fd8a410c4e02c6f0db617fe838e049952d481c4d0954c59943bb814394ae3ca5f01c70155409240362428381198893a84ffb4cc80fff09ff66270208013b00d2001bba24f8076d471c049202aa80d8908cc4507010e0111004cc809c0222002760820041a0708007ff87ff824901e000fc01380027001f800c300754e3e9046620db6076207ff805400ea001554344e1cf81b75c292239960af80dc987120b22c1aa90d98d73e0249019980ccc05e8030c04cc809c0061803f000b600c300333029041637989c0502829904120887004cc844400fff092407ff80db6124803b102aa81ffe0e3806ee83b6a49f00db6071c0bff415540e3807ff835981b903441027d037200aaa0b600666061800e380ccc04440292215f01ccb026642be00aaa071c04440333008880888027601b6c0ec4124802a0015543a8004fa02aa8372009990555057c0138009d822200222013b0111001d40276007e00555049201a400aaa0690049200ea007e009d8),
  (1980,0x6583b8131d70665106c481a5198768c8ec812a1f6098a748b74168f30e085b68858c5b0e27bf08980ad4024181e9d956e492f425bc29820a1b8858c4f7e2d870b8c49b3434e91e9d925e8ab723ec122dd18a74664445ba20df0c15c875a3d861991106f88b74226020d009ab07e9040f83ce88c15c7b0c43ad156e4e9ca724c24ea1d010b47855b939261d3949d086dec33d20e9c0db2442f0189c1b1206c485c6234e926cd0ca2069466c480fca8d28c4bcc274219e90dbd829e530e08b6d0459c6174127505dc0c15c181016f817afc672049d42d1e1d01078505a3c26ac04fb0a75814741da614c10a1b84b78286e29820769850dc29820d5489c68466222601356106803c2826ac168f07e544bcc34a3113009060ad401aa9119889c68307021f790bc074e042f036c90c1c085e043ef0a50106802b502d1e203a0f6185a3c3d86203a0c4e06c486c4813560d8906c482df019c817afc302033900d890672062701e14168f0b6d1870429e516da1870430ba2c4c0e8088b3849d4617408f7093a828e8103e127504830216624bd095a067203c2831380c2e87404589812900e808604030201b1219c803c283624120c0bb806040c15c12900c08074040a8c173402b5052802b5041a009f6051d0a75811ee0a3a093a8216612b4125e840f8241824ea0785048303624029403de00af00a8c056a0b9a00a50057807bc),
  (2160,0x410a3cb41112a6e4076201cb60a988e4de2b98186f1b260669f3c283624103e0875a6583a6ac09600bd002760216617610a05042722c4c14c3a6f9f5358217c909c8a61d589810eb544d8483042cc281417610875a4d5832c1cd28c9ab04099896f11b0226d044b3a35520fa0562244e819d703e0489d00fd220851112af2d037cfa17c94d60334541eb0dac0f0a081f06c481a51902669ab019fa1f2c070386e40396c3b10089d072d8295807e90dd7c20d0189c1a5e06d60562233ae22740c378669f6c9810680c4e0546016da17fe8666023f02d4809b40a9885730726f07ff8aaa0224720d015180c4e044e829581cb6096004ec05e800cfd095a04623127512750546043ad2418289b036b046500ec40cfd08c464ad00bdd909c832a02a301d880ec40348038400ec40cfd070387cb019a28dac107ac31381b581a5e03d8636b012750b6d066605ffa116e8c8d05fa022dd17e80c8d049d42a3024ea096f04da08d8111f809b40b5201ec312750dac0313824ea106807ff8448e55500fd208340dd7c189c1068093a83e041fa444e8051003f481a40058987e9017a01b580ec41194034801d881c20041a03b1013b00a20069003f4817bb0ca8109c816261950062701f802bc00870083404ec03b10039c089800ec416260c4e0ca802c4c17a01fa403f0021c02bc0039c01d8844c0038402f4011800708046002f4),
  (2340,0x6c483ed79ffe096d27daf289b1572af7145f9894501e5a0534042a6ba3a521d8a71273aa30318ac44dff22cca1e141bba082b66108372fdf72076f26716212290a9acd144ce79450199805550485d32a795b58bd00618049d409600c300276029c49818ce7541d882ffd079e0ab955f98bdc50f0a0bbb046622153564d6a9ec52082c6f1ffe06aa458de1ec312174adac654f2153553d8b26b28a029d60b28096d251363ed7934fca0ac8b0b112393fec49d442a6a673d9a2851404a88173010a9a90ec74749e1411988bbb0271a23310b47876f24245338b0a280834031381e141056cddd03bb81f1a9ffe04aa63e3516650f0a07c5084f21aa90f618b1bc28a01c8c0d980514036601c8c08e306aa42db414500c4e0834028a0173012a2047182db41aa909c685a3c46620bbb0b47836242b1116651bfe44aa62cca1f1a8a280594053ac14500aaa0ccc01518155405ffa0c302aa803138a2805340796814500a4111940258013b01860030c027600f3c0891c49d44ffb0b6d07ff83ffc1d880f3c17fe830c01e7813b0038e03cf00fff0e0407134fb9017760d890b4782a3017fe955402be022470e38071c03ffc3cf008e307ff82aa815f00e380891c20d019980aaa047182aa81ffe08340555033300aaa0aaa0313818600c4e2aa802aa8189c155402490313809d801c2033300750092404ec06270070803a80666),
  (2376,0x3f7cb2ca122e25e5c5a121a360bd7eb32834c9a4bd160b0cdbc4b4e29d61d9587ab853ac27720e808a26c49d41eae13b90a758294027600b9a08ff74e343ce887d209990218417afd2f3071b23a0224ea144d87ef948b8b2ca10eb491057b0c09d8120c0289b336f2311912505898459c1b120cdbc892846230ec4103e040f811671e744483032463aa70db606c4874041e1407080e8081ce01f531c7a0922e5ebf38d925e606e4071b21ef016260d8908b3824181b120b9a05ebf34c9acca0bcb868d85a1218a74c8d1141e2f5f991a1ad844851323418d085c0a6468199112144c68464682e9f17fa1f78252802e682760090605cd036240a26ca26c2e681b121356093a81e1426ac081f06c4849d426ac0fa98922e71e8213190e61ddfc3e90218426640762040f840f80b9a081f040f81b900f780e3641ce01ef0081f06c483c283a0207bc0762024181b120db61d53832461b6c1d5383ffc36d8138d0b81466446468144d8b9a0a26c1d011734093a84ec0289b483006c48513624180fff09c686db01d0112750b9a0459c24183ce887bc048303b100d89090605136150e120c0675c3c28207c26ac0738040f83de00906081f02b50138d0f150666038401ce03a020543833ae241809c6866603c54120c0ad4081f00ad40d8902f400c601290034802b5017a01b12027602f400ad40630034804a4009d8056a05e8),
  (2448,0x3b10323410bc02664646809b656500c4e0834013b017e8053ac4b4e2f10d91a0b2805cc04a8809966b81428e822dd16da0b54a19e62db406aa497685ad834fe116e8b54a5b681ae5162607d824cb32bd41cc32619e4e181d49126d89acb899811ee127504fb04422235423118762042f032340943881b12b98168b8fea0775b35ca1f609626023dc3ec1094c058527cb017610bf40f8a033302bd41e140ef1072d83bc441140af5077883c28168b8eeb67f5030cf1d49138604a6037c817e80349869300d8909108c16026d9253017e80df205a2e2fbe350c09438573040d88cf30aaa03ffc276014eb17e8029d629d60bf40996651d05c0a11ee09f6093a80d7292d3839604440228842f0052e0451019980bf4085e042f01fad104dda16033cc1ffe155403b803fc010bc0ee707aa0caac0ceb8ea4839601dc01c2008b74253037c809d80cf306aa4b6d019e60d3419fe62fd019981f14052e03330228807c50666026d90c300ccc0374013ec19980565453ac2fd029d60b0a45d847cb00df20a7584a602664136cb2340488426d9305807c504db2333011ee094c0fb041be412980a7583b8022dd1c200770042f03fc0094c085e02ca01ae50e5812d3833ae1cb01d4904ee439601b120646872c01be418600dd00ccc034981b12349804ee436241cb0094c0594042f013ec0aca8ccc0253013b01be4032341be41cb0),
  (2496,0x41c341c3115809c68754e2cb00d7b8dd403a14238c1b580a410648c3624241809a606c102e500a000d0002a00266419980bff440f8333012da4627066601aa907e00ccc02080266417fe8ccc047182f9416a80843c5e7428b0134c0b9406c10238c16a80be504e342cb01d538a0e056a043080f150ad404b69135615a8053ca24902aa809d808e30520836b010878a2c05e7418e213e80777047fba66420e80621c4b781e30103e096d266601e2a12da4ad404718253022dd08386456041c3070bc8ac01e5a1554106806aa4241820d00a794621c3c6025bc0c71077704fa01af70e850dd4024181ad00bbb06270355233300aaa06aa441a0120c0bbb06b40168016c0066600d002d800348055505550186014000a800d0001a001500082004d5829e52b500906053ca41a0049209ff612c0249013b0155400e002700038e036d84cc80ea005d70958018871860111008880160a21e805d007e00410066600d000820054000b8010400310e3fc82032c4b0070bc3cb445600b40066605b0015540c300aaa01248186004ec036d81d402664033303a800e38095807300310e175c0c4392b002e001887208004ac0310e1cc00b0505d0087a00b600b6003480249013b018600492025804ffb0700038e09c000ccc071c075001a000d202d8002d801a4016c00270034800a80071c0618023000e3808c00618013800a800d20),
  (2574,0x3ed7a7fd95fea7bb44e812b9d0bff496d23aa70fe8525ac4539416ba472dc594596048301b1207ff88cc423311f9510eb4f8d43aa721d6987046c483ffc2bfd43cf07daf0fa41b040f324c3f01c931e6487f5c6c6b3af9b63585cee75f3190517fe8ea9c96d2271a1d538c91852443a021baf8a4886ebe3a021b1acdc2d32ab2cb01b12120c0596032462aa809c68648c3aa716580bf40cc882d5297bd9cc320d682eec0362466945c521e6116580b47935602922168f15c0c3cf02d1e141c0a50056a06b400d680ad40430813471534855ec3aa729e513fec96d2513657fa8bff4a26c3aa71e78141c0b4783aa727fd94f282d1e4ffb0bbb0fff08cc48cc41923119888cc43fa1229ca4b5881f0430869930d680861056a00fa410c20466221841ffe09c68724c3fae3cc90cd2879845c520f630f30847043aa71db53f8a45ffa3aa7289b06c48648c1ffe173b8c828ebe62a69157b350344d1c2af62a690792c55ec2a690f258a9a455ec275b13fb2fae44308271a1ffe07b1847043cc20fa408cc48610138d119885dd836241ffe192307cec3f6ca0510f3c07d20fb5e168f0bbb13fec271a1776119882eec2eec0d8906b403624bbb00bbb06c485dd810c20d89055501ce01b1208880283836240ad4086105550362406b40a0e01c700e38120c03de039c022201b12050702b503624071c03de048300d68071c0a0e),
  (2640,0x51a430fc1c930a56e5e883e0954eb0b9f0837c2a0a971f70d1056862d6ce612080e85a3c290415180ad40a26c1a51950e07e5412f32a1c04d5880e852082d1e115bca2f06aeda599142451170313826ac0f0a091054cc845d3116e899667ab81a2c125208a3020d02418090608ade47494dc4065f48b901b121a2c1146092901734207c06270459c3f48144d8d28c7e5454380f500fca844c0072d9f9501ce0187e3d3b063c0c4e078504d581d394eb2156e434a31d5398e2047803aa715e006fb8754e1f481b648df2132cc27881bac0d7a064a035e8375809e206bd0375810eb4c4e05a3c21d6968f0c4e02d1e2d1e0ce408f0057803aa706e00af001ce01e14157c0a41037dc2a481237c785052082af811670a26c7e900e80944d83de037dc246f952408340483048300ce40906048301ea011300fca837dc1f481d53840f83b1013560e700754ef3c0197d0d89117202d1e19c8168f04074339014820b9a0627081f00ad40c4e030201644187e063c04074290419c8097984d58a870103e09ab076200d891356039c03d861ef070cb074043de0513606c487bc01e1407080f7801ce037001ce02bc0061f831e07a760b22063c061f815a80c080c4e01b120f0a0f78018101e140690072d839c0fca80d89073809ab00e1007380f78018100d200f0a015e01a40060402bc024180dc005780370024180af006040690),
  (2736,0x52624ce415a02e0e28e08419758f0115e071c03838a0cbb1c1055b9404ad87e082417ff8231191d00f9604ec0262f9e258ae90549c3b3a196205d8474e5189c18f00e3808af026f71c638b9f0542a381c1a4d2a8546934b81c0ab72cdbc2db80ab0199802b6b549c32c41d9d0933f64f82ea0ca640c4e02c882adc987e1012b30fc30fc0d890b3045e384e51d267eba8364f826f7173e0e31c3fe72da5142e05ffa5b2d9b041317cae9078961b4695d2082ec52622b40667207fce50b82da511d009d807cb020905188cfff0140a2311853206d1a41762ba40574882ec16f8160b103e0724c29901f2c0d5c040203b1012b408b3875902a15160b0e49881f01f5b9c38c93e061f8362430fc0bff46c105b2d8a218d8202b6b29901ab80f9602f8035700d200bb08627074e50bb08bb0835702adc96dc19b7853202c88313808b38542a3ac80783ca8542010201012b40ec403570256812b407d6e49f038718968493e02b6b10a011d004ad01e0f1c0e08dc05d8435702ec20be0069006ae00f960bb0853202ba416f820bb03a302df012b40ab0056d6ccc014430adacd82025a115b5927c050282990462307cb053202ec208e80a6402760214012b411d003a30256816f8053204ad018f00f0788dc070381e0f1008150a81c0e201007cb0532031e0256808e804ec053200e0707cb080400d200ab0042801a4010a00ab0),
  (2808,0x2d003a800bd00c87c73aa456608dc0e658249027fd9ac34cbe862703552266407ff86aa424ea15b58d068799227fd997d0d61a5a7e30ba25b4852445ffa162613fecb8927b0c1bfe56650865e58902cb52dfc09ff656f445df93feca7589ce2a3af13e18f76830c027600ec4028324e618a560fff093a86aa409d81275028a0149123fdc55505056458597d604fa089d014ac0fff11238471837fca197966507e0041004cc809c0082002f4015540fff06db0289b1e2a0d32661803b102760071c076201ffe09f40e5b02a3037191c562530e555036d81ffe0a26c69933c540ca80ccc039960750199801d8861803138546005ffa5ffa1b6c14158beb08b0b2d0017a01d4004e002f402080075005e80249009600bd0028a011c616da04cc852442c4c2ffd01f8057c007ff94ae4a9b10b421b6c13320999046e0249039960750049202f4008880924026641ffe11c61123838e01ffe1d8806540399633300bff46db05ffa0a488db602c4c1ffe17fe8aaa03e762cd8159f07cec567c2cd814910aaa11fee1ffe15540bff44fa02a30396c0a0c852b09cc313e80a56113a00eee14ac03ffc4ec028a049d40960051405e8011c609990b6d022201332124802aa826640ccc05550333026640666066601d8814910b130db601f800fff2be003bb81ffe2958075003b10ccc00ccc0762066600af80ec402f4015f00bd00ec4),
  (2970,0x5bd8b71ba0256bc43689749f5d32ccd12e629d24415960eb8924cb3314e9a25c672062701d0117bb0c2e8b6b9a38c17fe8bbb0271a2ffd0a7948e305dd82ffd1220ab8926583a95b9655529c6375f2b8190eb475c6527126dd8af50a45b32341275144d851364549a7aedd19c97984ef4d1360bd7e9de938d91d71936eca4e21a1aa48b86ebe43ad488292cc846509105120c0c5a919643456375f21d695c0c5a3c43ad1d010ebe6830e709687788fb041eae2c791f218f294316a3e430d578e268794a7c86163c8f2947c8627fd9d538d32667203a0231380b478740443ad17afce3649de933901b12207c067203586c5c809ff669933aa715ea0c8d0a45b1a90191a07bc01ef03138081f0875a60ae2e2489664c15c289b21d697124c15c4e3429e52ffd093a8513651360e808a26c5136120c13560513643ad25992441491504a987de089ab093a82d1e21d69123a4a8641552189bacc86a403de032340d0d46ebe922e0d728dd7c3d5c185d1baf86c4862d4355e3e430c5a868ac8cb213560b47893a82599144d982b84830289b26ac05a3c51361b12119409061220a07e911670207c3de0207c3138077883d5c7d820d7287ab86ebe0b9f0f57032342aa81e2a0f0a055503c281e2a056a078501734185d0d890dd7c2d1e1b12144d82e7c191a1eae056a02e683c2803de05cd010680fd2081f116700f7808340b9a),
  (2992,0x116ebfea846209c687fc42c8409adcff1027dab9c01fe0147404c803fc015a80b8147ab83986520c0f57051d0207c1eae08f7017763d5c05ef6604074e0199114bb8e83466882e051cc32f5702e0536c90c4e0bf406c484830106f8d8904cb32fa59a34b30f052ee33441d068921866442e7c15ac6cbfc80382fd0192315540490c2e7c199109c6859083fe215180ad40b34c264015a80ff0039602b5011ee05a0056a01980120c0a3a07ab812981474051d02d4a27a0cd520837c4cb33624074e097f01f48207c11ee0f570396023dc15a804ee447b817028be968cf03da908091012021163e171f9c2b7685f4b3da9233c0a55a79423678132ccdf20664429569b3c0f2842178362408c40b5286a904f4198100cc88e9c0265999910df20332233220e9c0b400660056a009c30ca202a1c2e05189c1b6484ee42e0523dc041be5c0a118812980a3a0a3a01d3814740a3a04d6e27dabfc404e184c90168f07e548f2c23101d380fa412fe025fc1f480bdec0c083e9003058cc8874e0664412430e9c05cf82eec17bdbd5c04bf82f7b1f48092185cf83a7013860b4789920270c150e1944045ba23107fd5085e046206c48106f88c40b8141f95118811e5830362310108b08090422c80900c0d88458462012980e9c0604027b61c700dd604f6c37581c70094c060403a700604051d01dc00c080770051d018100c163e90),
  (3060,0x6f90475e21fc0ef658cd24cf2dbe410fe08ebc1a90217806f905ea1423d9c638b3e58446b4e918678fef47ada12a0dfaae4ca449d43ec114eb0df207b0c520818678f5b47f7a189c1de2068976f9039f82e950df20732fdec817a84e31c847b2cf95a749088d205fb15248748b28062704a6010bc0c4e053ac1a40189c07700111031380451059a65c4918e7154aab0a4af57a4ea14eb0fb0442f029d6189c040bf532e115453860a2b2a75818679456475241de226d907ff86d924b32255a91f1c956aa2b21b6492ad4966435202490122106a404884249003cf091080f8a173e116e87788205f9e47496b85cf83bc422dd0d2007700627018678ea48a2b21cb61d490822840bf3a1e93290d4806f9085e0102fcd5484ffb31381a25dde2059a631ce2e248817e5cc72c2e102fcb0b85cc72aa8159529d6033cc2b2a0fff0778853ac29d6102fc9ff66aa4129813ec053ac4a8326523f55c817e4ca43a1e902fc96b8791d0f3c1221042f0173e22dd06270817e4551532e102fc8748c549168f106f87ab8396c208a1d49077883ffc4db20cf307ff856540f3c0fff045102d1e1eae106f839602cd31298094c053ac4fb00b9f0a75837c81cb012980b34c444022886270079e045103ffc0f3c085e0910807f810bc020d03cf01f14488405cf837c829d60b9f062708b74072c0762020d00ff0083410bc01cb010680ec4),
  (3120,0x4369c52412264b1bc88b833451f6bd0eb4b478303e21c50e7904e13c34415dc8fc00820062700c801040034802ffd1ffe0eff13d863ffc10a9a4ec07ff814501f6bcff10ccf62ffd1dfe2fff058de3b791c520a54b761132dc181f0e79087142c6f1c520ede461c137dc24a86a58c6f6d357c0732cdd7c1d8832461b1214f2852c6357c1bdb45b686aa4189c16378cd1488b82952d96e0ec221fc9b2dc0843c7c6a6388255305994c71016da1ea8d795896f058de2e7c2b9449c27577243440d548a41042a6a490130814b5946c0a5bc24ca87aa34b782f2b0f8d4954c638821b4d22651490210222a8893e05a3c43081d538f618854d7ff81aa910a9aa4101f481e140906072d83bb84aa60b478754e43080e100e3803ffc08201c70020d0355235520f3c0c8006900820010400d20051402db4189c1aa90118030c004718448e5ffa12480f3c0aaa05550276014501ffe0410028a01a400840849f045510fa40906078501fc99087996e038401ffe1c7006aa43cf0355205b6879e0189c1ccb0ec41baf82cca16da31c401ffe2db408880891c49205ffa07ff89240238c15e01110071c02bc01c701110038e038e010680b6d0627079e0118008e3186001ffe11c6124803ffc22202db40820041a0e3800e380834071c00c30106803480238c1e780af0047182bc01e7802580444009c00c30069008340096004e00888),
  (3168,0x4d5831381b120a94c60f643b8168f0c15ca4100d201810036242a1c2f5f8b7c089285d842db80ec40b9a04830224a16dc0bb084e342bfd618404ec056a015a805cd0a26c181010c2138d0492012c026ac04d0053884bf0185d0fca897986510126012f3052803b10241817340604048301ef00fca88cc4777020df10bc170283f2a217823cb0606c42f021160c0d8845842f0171b1056c7d2039961f481e7445c6c3e9020ad85dd87d2019231b800f780d20030201ef0120c051363b101b12036b070cb0e10144d8d89076201b121b1207bc0634234f03b8e0906067203138120c0c4e0672029c4185d12fc022ce30ba09480a8705be05ebf16210b4413ea82bea1674e5a404ec02b502b5007bc056a02b5012600a5009798134014a0056a0294027600c080906049209c6810c2092409c68067210eb41a4036241ef01b1204d583de0189c0d2006c48c080120c0d89060402eec19231f4804d5831381ef00b9a06040a26c14a00c0809d80241818100d8904d002b5029400604056a01ce012c009a01356024ea129043ad0459c252030ba047b84a401474081f09480241818100e700ad4036b01c203865822603840090608f7051d04a40103e0906094800e70120c03f0033901a4043ad02100318008c008980483070800e7007e0090600d200fc0039c01a4015a8084004200230031800690042002b500d20073807e0)]

def witness : ℕ := 0xc8d0bff433cc0dd017e8037c840196e051141e418b5b4ad0b50b54ab1cdaf6a176ab59d8632d25532a4d09b646e44d4529e4507c50a7581ffe16a953cc2628c1f2523b9883e85aa545ba1a25d00658a0f5c0a16e08fd68710a19981f1406cc65aa53ca99ce30dc897914545292210f1b853ac2d529db50ebad21ab3b6a08aa2b54a75d6bb6a16650ea4875242d529ce30f2a645ed399614652b704710a3f5a0ba78d98c32342d529a25d16e8646833cc2ffd059406660182c176aac65aacec240698cb4bce85aa53146279845d3c5ffa19e616a94bda8b1cda406979d0c65a17e82db4062706e805940217812210a75878dc155414eb060b045ed28ca5ccb02e9e51948c160e3e89c684db22553136c9526838fa26d9138d060b048841f140dd0085e0594020c590b516d2b3e4a20fa23b9818ae408c06468f8a07ff8a7580bf40fff0333030581f14122106e8037c85fa0086ac6ee8299719980d98cf8a01b319b3187c505d3c33cc2ffd0ba7864686cc616500c160ccc02aa8182c14eb042792eec170281eae5dd807c5109e4b8145dd821ab14cb8ddd009c3255302760305848840ccc10d588aa2eda81b318f8a0d98c174f1f140646848843663182c0bf4066607ff817e80c4e16da02e9e182c28ca4488430581b31860b0333048840c57064690230174f0c8d0f8a01eae0f8a2eec0270c13b04aa6

set_option maxHeartbeats 100000000 in
theorem below : 79 ≤ numSols 111384 := lower_bound (w := witness) (by decide +kernel)

set_option maxHeartbeats 100000000 in
theorem multiples : excludes ledger 1907 pointers large 3182 = true := by decide +kernel

theorem conclude (all : Zone 0 1907) :
    ¬ (∀ n t : ℕ, Odd n → IsLeast {u : ℕ | 1 ≤ u ∧ numSols u = n} t → 35 ∣ t) := by
  have bounds := all (start (by decide +kernel))
  have hi := bounds 1820 (by decide)
  rw [show target ledger 1820 = 111384 by decide +kernel,
    show cap ledger 1820 = 79 by decide +kernel] at hi
  exact refute (Nat.le_antisymm hi below) (no_exact bounds multiples)

end Reciprocal79

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a355814.main) :=
  Reciprocal79.conclude Reciprocal79.upper_all
