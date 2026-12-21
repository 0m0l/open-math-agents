import OMAReductions.R_oeis_a225551_R2

namespace UC

def gi (x y : Int) : Nat := ((x + 9) * 19 + (y + 9)).toNat
def cx (s : Nat) : Int := ((s / 19 : Nat) : Int) - 9
def cy (s : Nat) : Int := ((s % 19 : Nat) : Int) - 9
def cheb (x y : Int) : Nat := max x.natAbs y.natAbs

def core (x0 y0 : Int) : Int × Int :=
  if cheb x0 y0 ≤ 8 then (x0, y0) else
  let x := x0.natAbs
  let y := y0.natAbs
  let u := min x y
  let v := max x y
  let uv : Nat × Nat := if u ≤ 4 then (u, 12) else if v - u ≤ 4 then (16, 16 + (v - u)) else (11, 21)
  let ab : Nat × Nat := if x < y then (uv.1, uv.2) else (uv.2, uv.1)
  ((if x0 < 0 then -(ab.1 : Int) else ab.1), (if y0 < 0 then -(ab.2 : Int) else ab.2))

def nothingCls : List (Int × Int) := [(-21,-11),(-21,11),(-11,-21),(-11,21),(11,-21),(11,21),(21,-11),(21,11)]
def grid19 : List (Int × Int) := (List.range 19).flatMap fun (i : Nat) => (List.range 19).map fun (j : Nat) => ((i : Int) - 9, (j : Int) - 9)
def ringSquares : List (Int × Int) := grid19.filter (fun z => cheb z.1 z.2 == 9)

def idxIn (c : Int × Int) : List (Int × Int) → Nat
  | [] => 0
  | a :: l => if a == c then 0 else idxIn c l + 1

def slotOf (c : Int × Int) : Nat :=
  if cheb c.1 c.2 ≤ 8 then gi c.1 c.2 else
  match ringSquares.find? (fun z => core z.1 z.2 == c) with
  | some z => gi z.1 z.2
  | none => 361 + idxIn c nothingCls

def isLocal (s : Nat) : Bool := s < 361 && cheb (cx s) (cy s) ≤ 8
def isRing (s : Nat) : Bool := s < 361 && cheb (cx s) (cy s) == 9
def isNoth (s : Nat) : Bool := 361 ≤ s && s < 369
def slotOK (s : Nat) : Bool := s < 369
/-- class value at a slot (the attack point used by the table) -/
def clsOf (s : Nat) : Int × Int :=
  if s < 361 then (if isRing s then core (cx s) (cy s) else (cx s, cy s)) else nothingCls.getD (s - 361) (0, 0)

def DX : List Int := [1,0,-1,0,1,-1,1,-1]
def DY : List Int := [0,1,0,-1,1,1,-1,-1]
def dxa (a : Nat) : Int := DX.getD a 0
def dya (a : Nat) : Int := DY.getD a 0

/-- queen at q attacks r, blocker w (strictly between) -/
def att (wx wy qx qy rx ry : Int) : Bool :=
  let dx := rx - qx
  let dy := ry - qy
  if dx == 0 && dy == 0 then false
  else if dx != 0 && dy != 0 && dx.natAbs != dy.natAbs then false
  else
    let sx := if dx > 0 then (1 : Int) else if dx < 0 then -1 else 0
    let sy := if dy > 0 then (1 : Int) else if dy < 0 then -1 else 0
    let k := max dx.natAbs dy.natAbs
    !((List.range k).any fun j => j ≥ 1 && qx + j * sx == wx && qy + j * sy == wy)

-- all far representatives within radius 40, by slot
def far40 : List (Int × Int) := ((List.range 81).flatMap fun (i : Nat) => (List.range 81).map fun (j : Nat) => ((i : Int) - 40, (j : Int) - 40)).filter (fun z => cheb z.1 z.2 > 8)
def farSlots : Array (List (Int × Int)) := far40.foldl (fun acc z => let s := slotOf (core z.1 z.2); acc.modify s (z :: ·)) (Array.replicate 384 [])
def repsOf (s : Nat) : List (Int × Int) := if isLocal s then [(cx s, cy s)] else farSlots.getD s []

def dedup (l : List Int) : List Int := l.foldl (fun acc x => if acc.contains x then acc else x :: acc) []
/-- slot differences d - s of the destination slots d of target slot s after Black step a (captures dropped) -/
def destDiffs (s a : Nat) : List Int :=
  dedup ((repsOf s).filterMap fun u =>
    let v := (u.1 - dxa a, u.2 - dya a)
    if v.1 == 0 && v.2 == 0 then none else some ((slotOf (core v.1 v.2) : Int) - s))
def destTab : Array (Array (List Int)) := (Array.range 8).map fun a => (Array.range 384).map fun s => if slotOK s && !isRing s || isRing s then (if slotOK s then destDiffs s a else []) else []
/-- the sigma list of direction a with its target-slot pattern -/
def slotBits (f : Nat → Bool) : Nat := (List.range 384).foldl (fun acc s => if f s then acc ||| (1 <<< s) else acc) 0
def sigmas (a : Nat) : List (Int × Nat) :=
  let all := dedup ((List.range 369).flatMap fun s => (destTab.getD a #[]).getD s [])
  all.map fun σ => (σ, slotBits fun s => ((destTab.getD a #[]).getD s []).contains σ)

def NB : Nat := 138624
def FULL : Nat := (1 <<< 138624) - 1
def ps (x : Nat) (d : Int) : Nat := if d ≥ 0 then x >>> d.toNat else (x <<< d.natAbs) &&& FULL
def rowWise (g : Nat → Nat) : Nat := (List.range 361).foldl (fun acc P => acc ||| (g P <<< (384 * P))) 0
def REP : Nat := rowWise fun _ => 1
def rep (pat : Nat) : Nat := pat * REP

-- codes (coarse, L = H = 3)
def LL : Nat := 3
def HH : Nat := 3
structure Code where
  E : Nat
  oL : Nat
  oR : Nat
  oD : Nat
  oU : Nat
deriving BEq, Repr, Inhabited
def validC (c : Code) : Bool :=
  !(c.E < LL && ((c.oL < HH && c.oR < HH && 2*c.E + c.oL + c.oR < 17) || (c.oD < HH && c.oU < HH && 2*c.E + c.oD + c.oU < 17)))
def allCodes : List Code :=
  (List.range (LL+1)).flatMap fun E => (List.range (HH+1)).flatMap fun a => (List.range (HH+1)).flatMap fun b =>
    (List.range (HH+1)).flatMap fun c => (List.range (HH+1)).filterMap fun d =>
      if a != 0 && b != 0 && c != 0 && d != 0 then none else some ⟨E, a, b, c, d⟩
def codes : Array Code := (allCodes.filter validC).toArray
def codeIdx (c : Code) : Nat := (codes.findIdx? (· == c)).getD 0

def stepO (o : Nat) (dl D : Int) (o2 : Nat) : Bool :=
  if o < HH then (o2 : Int) == min ((o : Int) + dl - D) HH else min ((HH : Int) + dl - D) HH ≤ o2 && o2 ≤ HH
def stepE (E : Nat) (D : Int) (E2 : Nat) : Bool :=
  if E < LL then (E2 : Int) == min ((E : Int) + D) LL else E2 == LL || (D == -1 && E2 == LL - 1)
def dEa (c : Code) (a : Nat) : Int :=
  min (min ((c.oL : Int) + dxa a) ((c.oR : Int) - dxa a)) (min ((c.oD : Int) + dya a) ((c.oU : Int) - dya a))
def succ (c : Code) (a : Nat) : List Nat :=
  let D := dEa c a
  (List.range codes.size).filter fun i =>
    let c2 := codes.getD i default
    stepE c.E D c2.E && stepO c.oL (dxa a) D c2.oL && stepO c.oR (-dxa a) D c2.oR && stepO c.oD (dya a) D c2.oD && stepO c.oU (-dya a) D c2.oU

def lo (E o oo : Nat) : Int := let b : Int := E + o; if E < LL && oo < HH then max b (17 - ((E : Int) + oo)) else b
def insideC (c : Code) (x y : Int) : Bool :=
  if c.E ≥ LL then true else
  (c.oL ≥ HH || -((c.E + c.oL : Nat) : Int) ≤ x) && (c.oR ≥ HH || x ≤ ((c.E + c.oR : Nat) : Int)) &&
  (c.oD ≥ HH || -((c.E + c.oD : Nat) : Int) ≤ y) && (c.oU ≥ HH || y ≤ ((c.E + c.oU : Nat) : Int))
def onbk (c : Code) (rx ry : Int) : Bool :=
  !((rx == -1 && c.E == 0 && c.oL == 0) || (rx == 1 && c.E == 0 && c.oR == 0) || (ry == -1 && c.E == 0 && c.oD == 0) || (ry == 1 && c.E == 0 && c.oU == 0))
/-- White target box: proven sides extended by p and (if ql) q -/
def onbX (c : Code) (px py : Int) (ql : Bool) (qx qy tx ty : Int) : Bool :=
  let L0 := max (lo c.E c.oL c.oR) (max (-px) (if ql then -qx else 0))
  let L1 := max (lo c.E c.oR c.oL) (max px (if ql then qx else 0))
  let L2 := max (lo c.E c.oD c.oU) (max (-py) (if ql then -qy else 0))
  let L3 := max (lo c.E c.oU c.oD) (max py (if ql then qy else 0))
  (decide (-L0 ≤ tx)) && decide (tx ≤ L1) && decide (-L2 ≤ ty) && decide (ty ≤ L3)

-- masks
def pOK (c : Code) (P : Nat) : Bool := P < 361 && 2 ≤ cheb (cx P) (cy P) && cheb (cx P) (cy P) ≤ 8 && insideC c (cx P) (cy P)
def qOK (c : Code) (s : Nat) : Bool := slotOK s && (!isLocal s || (!(cx s == 0 && cy s == 0) && insideC c (cx s) (cy s)))
/-- Black-to-move validity (as G in t15) -/
def qPat (c : Code) : Nat := slotBits (qOK c)
def validB (c : Code) : Nat := let qp := qPat c; rowWise fun P => if pOK c P then (if isLocal P then qp &&& ((1 <<< 384) - 1 - (1 <<< P)) else qp) else 0
def attOrow : Array Nat := (Array.range 361).map fun P => slotBits fun s => slotOK s && (let q := clsOf s; att (cx P) (cy P) q.1 q.2 0 0)
def attO : Nat := rowWise fun P => attOrow.getD P 0
def valid0 (c : Code) : Nat := validB c &&& (FULL ^^^ attO)
/-- Black step a illegal (code independent part): adjacent to White king, or attacked and not a capture -/
def illBase (a : Nat) : Nat := rowWise fun P =>
  let rx := dxa a
  let ry := dya a
  if P < 361 && cheb (rx - cx P) (ry - cy P) < 2 then (1 <<< 384) - 1 else
  slotBits fun s => slotOK s && !(isLocal s && cx s == rx && cy s == ry) && (let q := clsOf s; att (cx P) (cy P) q.1 q.2 rx ry)
def capM (a : Nat) : Nat := rep (slotBits fun s => isLocal s && cx s == dxa a && cy s == dya a)
def inWin (a : Nat) : Nat := rowWise fun P => if P < 361 && cheb (cx P - dxa a) (cy P - dya a) ≤ 8 then (1 <<< 384) - 1 else 0
def insFail (c : Code) : Nat :=
  let qp := slotBits fun s => isLocal s && !insideC c (cx s) (cy s)
  rowWise fun P => if P < 361 && !insideC c (cx P) (cy P) then (1 <<< 384) - 1 else qp
def ALLS : Nat := (1 <<< 384) - 1
def LOCm : Nat := slotBits isLocal
def R19 : Nat := (List.range 19).foldl (fun acc i => acc ||| (1 <<< (19 * i))) 0
def clampK (k : Int) : Nat := (max (min k 10) (-10) + 10).toNat
/-- local slots with qx ≤ k / qx ≥ k / qy ≤ k / qy ≥ k (closed forms on the 19x19 slot grid) -/
def cLE (k : Int) : Nat := LOCm &&& ((1 <<< (19 * clampK k)) - 1)
def cGE (k : Int) : Nat := LOCm &&& (((1 <<< 384) - 1) ^^^ ((1 <<< (19 * clampK (k - 1))) - 1))
def rLE (k : Int) : Nat := LOCm &&& (((1 <<< min (clampK k) 19) - 1) * R19)
def rGE (k : Int) : Nat := LOCm &&& ((((1 <<< 19) - 1) ^^^ ((1 <<< min (clampK (k - 1)) 19) - 1)) * R19)
def SOK : Nat := slotBits slotOK
def LOC : Nat := slotBits isLocal
def bitAt (x y : Int) : Nat := 1 <<< gi x y
def kingOK (c : Code) (d : Nat) : Nat := rowWise fun P =>
  let px := cx P
  let py := cy P
  let nx := px + dxa d
  let ny := py + dya d
  if !(pOK c P) || cheb nx ny < 2 || cheb nx ny > 8 then 0 else
  let a1 := if min (-(lo c.E c.oL c.oR)) px ≤ nx then ALLS else cLE nx
  let a2 := if nx ≤ max (lo c.E c.oR c.oL) px then ALLS else cGE nx
  let a3 := if min (-(lo c.E c.oD c.oU)) py ≤ ny then ALLS else rLE ny
  let a4 := if ny ≤ max (lo c.E c.oU c.oD) py then ALLS else rGE ny
  (SOK ^^^ bitAt nx ny) &&& a1 &&& a2 &&& a3 &&& a4
/-- local fill targets in direction d: the directional box (q-independent) -/
def boxD (c : Code) (d : Nat) : Nat := rowWise fun P =>
  let px := cx P
  let py := cy P
  LOC &&& (if dxa d ≤ 0 then ALLS else cLE (max (lo c.E c.oR c.oL) px)) &&&
    (if dxa d ≥ 0 then ALLS else cGE (-(max (lo c.E c.oL c.oR) (-px)))) &&&
    (if dya d ≤ 0 then ALLS else rLE (max (lo c.E c.oU c.oD) py)) &&&
    (if dya d ≥ 0 then ALLS else rGE (-(max (lo c.E c.oD c.oU) (-py))))
def boxF (c : Code) : Nat := rowWise fun P =>
  let px := cx P
  let py := cy P
  LOC &&& cLE (max (lo c.E c.oR c.oL) px) &&& cGE (-(max (lo c.E c.oL c.oR) (-px))) &&&
    rLE (max (lo c.E c.oU c.oD) py) &&& rGE (-(max (lo c.E c.oD c.oU) (-py)))
/-- empty squares for queen paths: local, not p, not O -/
def emp : Nat := rowWise fun P => slotBits fun s => isLocal s && s != P && !(cx s == 0 && cy s == 0)
def locStart : Nat := rep (slotBits isLocal)
/-- ring squares whose class line runs in direction d (inward) -/
def ringStart (d : Nat) : Nat := rep (slotBits fun s => isRing s &&
  (farSlots.getD s []).all fun u => (let dx := cx s - u.1; let dy := cy s - u.2; let k : Int := max dx.natAbs dy.natAbs; dx == k * dxa d && dy == k * dya d))
def qd (d : Nat) : Int := dxa d * 19 + dya d
def empA (d : Nat) : List Nat :=   -- A_1, A_2, A_4, A_8, A_16
  let e1 := ps emp (qd d)
  let e2 := e1 &&& ps e1 (qd d)
  let e4 := e2 &&& ps e2 (2 * qd d)
  let e8 := e4 &&& ps e4 (4 * qd d)
  let e16 := e8 &&& ps e8 (8 * qd d)
  [e1, e2, e4, e8, e16]
def fill (Gt : Nat) (d : Nat) (A : List Nat) : Nat :=
  let g := ps Gt (qd d)
  let r2 := g ||| (A.getD 0 0 &&& ps g (qd d))
  let r4 := r2 ||| (A.getD 1 0 &&& ps r2 (2 * qd d))
  let r8 := r4 ||| (A.getD 2 0 &&& ps r4 (4 * qd d))
  let r16 := r8 ||| (A.getD 3 0 &&& ps r8 (8 * qd d))
  r16 ||| (A.getD 4 0 &&& ps r16 (16 * qd d))

end UC

/-! Fast (Nat-only, closed-form) masks. Coordinates X = x+9, Y = y+9 in 0..18; slot/row index 19*X+Y. -/
namespace UF
open UC (Code)
def NB : Nat := 138624
def FULL : Nat := (1 <<< 138624) - 1
def ALLS : Nat := (1 <<< 384) - 1
def rpr (s : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (rpr s k <<< s) ||| 1
def bit (s : Nat) : Nat := 1 <<< s
def bitsOf (l : List Nat) : Nat := l.foldl (fun acc s => acc ||| bit s) 0
/-- full rows a ≤ P < b -/
def imask (a b : Nat) : Nat := ((1 <<< b) - 1) ^^^ ((1 <<< a) - 1)
def ROWS (a b : Nat) : Nat := imask (384 * min a 361) (384 * min b 361)
def box (x1 x2 y1 y2 : Nat) : Nat :=
  if x1 ≤ x2 && y1 ≤ y2 then ROWS (19*x1+y1) (19*x1+y2+1) * rpr 7296 (x2+1-x1) else 0
def sbox (x1 x2 y1 y2 : Nat) : Nat :=
  if x1 ≤ x2 && y1 ≤ y2 then (imask y1 (y2+1) * rpr 19 (x2+1-x1)) <<< (19*x1) else 0
/-- rows with Y in [a,b) -/
def rowsY (a b : Nat) : Nat := imask (384 * min a 19) (384 * min b 19) * rpr 7296 19
def REP : Nat := rpr 384 361
def rep (p : Nat) : Nat := p * REP
def DIAG : Nat := rpr 385 361
def LOC : Nat := sbox 1 17 1 17
def SOK : Nat := (1 <<< 369) - 1
def R19 : Nat := rpr 19 19
def cLT (k : Nat) : Nat := LOC &&& ((1 <<< (19 * k)) - 1)
def cGE (k : Nat) : Nat := LOC &&& (ALLS ^^^ ((1 <<< (19 * k)) - 1))
def rLT (k : Nat) : Nat := LOC &&& (((1 <<< min k 19) - 1) * R19)
def rGE (k : Nat) : Nat := LOC &&& ((((1 <<< 19) - 1) ^^^ ((1 <<< min k 19) - 1)) * R19)
def rep19 (p : Nat) : Nat := p * rpr 384 19
/-- 2D: qX < X + e -/
def TcLT (e : Nat) : Nat := (List.range 19).foldl (fun acc X => acc ||| (rep19 (cLT (X + e)) <<< (7296 * X))) 0
/-- 2D: qX ≥ X + e - 1 -/
def TcGE (e : Nat) : Nat := (List.range 19).foldl (fun acc X => acc ||| (rep19 (cGE (X + e - 1)) <<< (7296 * X))) 0
def TrLT (e : Nat) : Nat := (List.range 19).foldl (fun acc Y => acc ||| (rLT (Y + e) <<< (384 * Y))) 0 * rpr 7296 19
def TrGE (e : Nat) : Nat := (List.range 19).foldl (fun acc Y => acc ||| (rGE (Y + e - 1) <<< (384 * Y))) 0 * rpr 7296 19
def SX : List Nat := [2,1,0,1,2,0,2,0]
def SY : List Nat := [1,2,1,0,2,2,0,0]
def sx (d : Nat) : Nat := SX.getD d 1
def sy (d : Nat) : Nat := SY.getD d 1
def lo (E o oo : Nat) : Nat := if E < 3 && oo < 3 then max (E + o) (17 - (E + oo)) else E + o
def xmin (c : Code) : Nat := if c.E ≥ 3 || c.oL ≥ 3 then 0 else 9 - (c.E + c.oL)
def xmax (c : Code) : Nat := if c.E ≥ 3 || c.oR ≥ 3 then 18 else min 18 (9 + c.E + c.oR)
def ymin (c : Code) : Nat := if c.E ≥ 3 || c.oD ≥ 3 then 0 else 9 - (c.E + c.oD)
def ymax (c : Code) : Nat := if c.E ≥ 3 || c.oU ≥ 3 then 18 else min 18 (9 + c.E + c.oU)
def insB (c : Code) : Nat := sbox (xmin c) (xmax c) (ymin c) (ymax c)
def prows (c : Code) : Nat :=
  box (max 1 (xmin c)) (min 17 (xmax c)) (max 1 (ymin c)) (min 17 (ymax c)) ^^^
  box (max 8 (xmin c)) (min 10 (xmax c)) (max 8 (ymin c)) (min 10 (ymax c))
def qp (c : Code) : Nat := (SOK ^^^ LOC) ||| ((LOC &&& insB c) ^^^ bit 180)
def validB (c : Code) : Nat := prows c &&& rep (qp c) &&& (FULL ^^^ DIAG)
def DN (d : Nat) : Nat := let t := 19 * sx d + sy d; if t ≥ 20 then DIAG <<< (t - 20) else DIAG >>> (20 - t)
def kingOK (c : Code) (d : Nat) : Nat :=
  let a := sx d; let b := sy d
  let kr := prows c &&& (box (2 - a) (18 - a) (2 - b) (18 - b) ^^^ box (9 - a) (11 - a) (9 - b) (11 - b))
  let a1 := if a = 0 then ROWS (19 * (10 - lo c.E c.oL c.oR)) 361 ||| TcLT 0 else FULL
  let a2 := if a = 2 then ROWS 0 (19 * (9 + lo c.E c.oR c.oL)) ||| TcGE 2 else FULL
  let a3 := if b = 0 then rowsY (10 - lo c.E c.oD c.oU) 19 ||| TrLT 0 else FULL
  let a4 := if b = 2 then rowsY 0 (9 + lo c.E c.oU c.oD) ||| TrGE 2 else FULL
  kr &&& (rep SOK ^^^ DN d) &&& a1 &&& a2 &&& a3 &&& a4
def bxE (c : Code) : Nat := rep (cLT (10 + lo c.E c.oR c.oL)) ||| TcLT 1
def bxW (c : Code) : Nat := rep (cGE (9 - lo c.E c.oL c.oR)) ||| TcGE 1
def bxN (c : Code) : Nat := rep (rLT (10 + lo c.E c.oU c.oD)) ||| TrLT 1
def bxS (c : Code) : Nat := rep (rGE (9 - lo c.E c.oD c.oU)) ||| TrGE 1
def boxD (c : Code) (d : Nat) : Nat :=
  rep LOC &&& (if sx d = 2 then bxE c else FULL) &&& (if sx d = 0 then bxW c else FULL) &&&
    (if sy d = 2 then bxN c else FULL) &&& (if sy d = 0 then bxS c else FULL)
def boxF (c : Code) : Nat := rep LOC &&& bxE c &&& bxW c &&& bxN c &&& bxS c
def insFail (c : Code) : Nat :=
  (FULL ^^^ box (xmin c) (xmax c) (ymin c) (ymax c)) ||| rep (LOC ^^^ (LOC &&& insB c))
def capM (a : Nat) : Nat := rep (bit (19 * (8 + sx a) + 8 + sy a))
def inWin (a : Nat) : Nat := box (sx a) (16 + sx a) (sy a) (16 + sy a)
def emp : Nat := rep (LOC ^^^ bit 180) &&& (FULL ^^^ DIAG)
def locStart : Nat := rep LOC
def RDT : List (List (List Nat)) := [[[351], [189], [9], [171], [360], [18], [342], [0]], [[351], [208], [9], [190], [359], [37], [343], [19]], [[352], [189], [10], [171], [341], [37], [343], [1]], [[351], [170], [9], [152], [341], [17], [323], [1]], [[350], [189], [8], [171], [359], [17], [323], [19]], [[352], [208], [10], [190], [360], [56], [344], [0]], [[352], [170], [10], [152], [322], [18], [342], [2]], [[350], [208], [8], [190], [358], [18], [342], [38]], [[350], [170], [8], [152], [360], [16], [304], [0]]]
def RSL : List (List Nat) := [[5, 6, 7, 8, 9, 10, 11, 12, 13], [95, 114, 133, 152, 171, 190, 209, 228, 247], [347, 348, 349, 350, 351, 352, 353, 354, 355], [113, 132, 151, 170, 189, 208, 227, 246, 265], [0, 1, 2, 3, 4, 19, 38, 57, 76], [266, 285, 304, 323, 342, 343, 344, 345, 346], [14, 15, 16, 17, 18, 37, 56, 75, 94], [284, 303, 322, 341, 356, 357, 358, 359, 360]]
def ringStart (d : Nat) : Nat := rep (bitsOf (RSL.getD d []))
def isL (X Y : Nat) : Bool := 1 ≤ X && X ≤ 17 && 1 ≤ Y && Y ≤ 17
/-- local squares beyond (X,Y) in direction (a,b) -/
def rayL (X Y a b : Nat) : Nat → Nat
  | 0 => 0
  | f+1 => if isL (X + a - 1) (Y + b - 1) then bit (19 * (X + a - 1) + (Y + b - 1)) ||| rayL (X + a - 1) (Y + b - 1) a b f else 0
/-- blocking terms: King at each local square p on the ray kills everything beyond p -/
def blk (X Y a b rd : Nat) : Nat → Nat
  | 0 => 0
  | f+1 => if isL (X + a - 1) (Y + b - 1) then
      ((rayL (X + a - 1) (Y + b - 1) a b 17 ||| rd) <<< (384 * (19 * (X + a - 1) + (Y + b - 1)))) ||| blk (X + a - 1) (Y + b - 1) a b rd f
    else 0
def tX (t : Nat) : Nat := if t = 0 then 9 else 8 + sx (t - 1)
def tY (t : Nat) : Nat := if t = 0 then 9 else 8 + sy (t - 1)
def rdOf (t d : Nat) : Nat := bitsOf ((RDT.getD t []).getD d [])
def arow (t : Nat) : Nat := (List.range 8).foldl (fun acc d => acc ||| rayL (tX t) (tY t) (sx d) (sy d) 17 ||| rdOf t d) 0
def att2 (t : Nat) : Nat :=
  rep (arow t) ^^^ (List.range 8).foldl (fun acc d => acc ||| blk (tX t) (tY t) (sx d) (sy d) (rdOf t d) 17) 0
def attO : Nat := att2 0
def illBase (a : Nat) : Nat := att2 (a + 1) ||| box (7 + sx a) (9 + sx a) (7 + sy a) (9 + sy a)
def LR : Nat := box 1 17 1 17
end UF

namespace UC
def lrep (k : Nat) : Nat := (List.range k).foldl (fun acc j => acc ||| (1 <<< (NB * j))) 0
def fullK (k : Nat) : Nat := (1 <<< (NB * k)) - 1
def psK (F x : Nat) (d : Int) : Nat := if d ≥ 0 then x >>> d.toNat else (x <<< d.natAbs) &&& F
/-- shift with a literal direction: (true, n) = bit i reads bit i - n; (false, n) = bit i reads bit i + n -/
def psB (F x : Nat) (z : Bool × Nat) : Nat := cond z.1 ((x <<< z.2) &&& F) (x >>> z.2)
def pullB (F x : Nat) (sg : List ((Bool × Nat) × Nat)) : Nat := sg.foldl (fun acc z => acc &&& (z.2 ||| psB F x z.1)) F
def fillB (F Gt : Nat) (d : Bool × Nat) (A : List Nat) : Nat :=
  let g := psB F Gt d
  let r2 := g ||| (A.getD 0 0 &&& psB F g d)
  let r4 := r2 ||| (A.getD 1 0 &&& psB F r2 (d.1, 2 * d.2))
  let r8 := r4 ||| (A.getD 2 0 &&& psB F r4 (d.1, 4 * d.2))
  let r16 := r8 ||| (A.getD 3 0 &&& psB F r8 (d.1, 8 * d.2))
  r16 ||| (A.getD 4 0 &&& psB F r16 (d.1, 16 * d.2))
def stepK (F vB v0 attO anyL locS bF lanesOK : Nat) (ill capN king bD RS : List Nat) (EA : List (List Nat))
    (sig : List (List ((Bool × Nat) × Nat))) (KS QS : List (Bool × Nat)) (inp : List Nat) (legal : List Bool) : Nat :=
  let bl := (List.range 8).foldl (fun acc a => cond (legal.getD a false)
    (acc &&& (ill.getD a 0 ||| (capN.getD a 0 &&& pullB F (inp.getD a 0) (sig.getD a [])))) acc) F
  let G := vB &&& (((F ^^^ anyL) &&& attO) ||| (anyL &&& bl))
  let ks := (List.range 8).foldl (fun acc d => acc ||| (king.getD d 0 &&& psB F G (KS.getD d (false, 0)))) 0
  let qs := (List.range 8).foldl (fun acc d =>
    acc ||| (locS &&& fillB F (G &&& bD.getD d 0) (QS.getD d (false, 0)) (EA.getD d [])) ||| (RS.getD d 0 &&& fillB F (G &&& bF) (QS.getD d (false, 0)) (EA.getD d []))) 0
  lanesOK &&& v0 &&& (ks ||| qs)
end UC

namespace KU
open UC (Code)
inductive Tr where
  | leaf (x : Nat)
  | node (l r : Tr)
deriving BEq
def tget : Nat → Tr → Nat → Nat
  | _, .leaf x, _ => x
  | d+1, .node l r, i => cond (Nat.beq ((i >>> d) % 2) 0) (tget d l i) (tget d r i)
  | 0, .node _ _, _ => 0
def tofList : Nat → List Nat → Tr × List Nat
  | 0, l => (.leaf (l.headD 0), l.tail)
  | d+1, l => let p := tofList d l; let q := tofList d p.2; (.node p.1 q.1, q.2)
def mkTr (l : List Nat) : Tr := (tofList 8 l).1
abbrev Ly := List (List Nat)
def E0 : Ly := []
def lget (L : Ly) (c : Nat) : Nat := (L.getD (c / 32) []).getD (c % 32) 0
def NB : Nat := 138624
def FULL : Nat := UF.FULL
def LN : Nat := 32
def FK : Nat := (1 <<< (NB * 32)) - 1
def RK : Nat := UC.lrep 32
def pairUp (k : Nat) : List Nat → List Nat
  | x :: y :: r => (x ||| (y <<< k)) :: pairUp k r
  | [x] => [x]
  | [] => []
/-- pack 32 planes into lanes (balanced: 5 levels) -/
def packL (l : List Nat) : Nat :=
  pairUp (138624 * 16) (pairUp (138624 * 8) (pairUp (138624 * 4) (pairUp (138624 * 2) (pairUp 138624 l)))) |>.headD 0
def splitL (k : Nat) (m : Nat) : List Nat → List Nat
  | x :: r => (x &&& m) :: (x >>> k) :: splitL k m r
  | [] => []
/-- unpack 32 lanes (balanced) -/
def unpackL (R : Nat) : List Nat :=
  let m (j : Nat) : Nat := (1 <<< (138624 * j)) - 1
  splitL 138624 (m 1) (splitL (138624 * 2) (m 2) (splitL (138624 * 4) (m 4) (splitL (138624 * 8) (m 8) (splitL (138624 * 16) (m 16) [R]))))
/-- A Black step shifts the king row as well as the queen slot. -/
def SIGL : List (List ((Bool × Nat) × Nat)) := (List.range 8).map fun a =>
  (UC.sigmas a).map fun z =>
    let shift := z.1 - UC.qd a * 384
    ((decide (shift < 0), shift.natAbs), z.2)

def QS : List (Bool × Nat) := [(false, 19), (false, 1), (true, 19), (true, 1), (false, 20), (true, 18), (false, 18), (true, 20)]
def KS : List (Bool × Nat) := QS.map fun z => (z.1, 384 * z.2)
def clearMasks (F e : Nat) (q : Bool × Nat) : List Nat :=
  let e1 := UC.psB F e q
  let e2 := e1 &&& UC.psB F e1 q
  let e4 := e2 &&& UC.psB F e2 (q.1, 2 * q.2)
  let e8 := e4 &&& UC.psB F e4 (q.1, 4 * q.2)
  let e16 := e8 &&& UC.psB F e8 (q.1, 8 * q.2)
  [e1, e2, e4, e8, e16]
/-- code-independent lane constants: [ATT, LOCS, CAPN0..7, RS0..7] -/
def CONST : List Nat := [UF.attO * RK, UF.locStart * RK] ++ (List.range 8).map (fun a => ((FULL ^^^ UF.capM a) &&& UF.inWin a) * RK) ++ (List.range 8).map (fun d => UF.ringStart d * RK)
def EAC : List (List Nat) := (List.range 8).map fun d => clearMasks FK (UF.emp * RK) (QS.getD d (false, 0))
def SGC : List (List ((Bool × Nat) × Nat)) := SIGL.map fun l => l.map fun z => (z.1, (FULL ^^^ UF.rep z.2) * RK)
def ILB : List Nat := (List.range 8).map UF.illBase
abbrev Ent := Nat × Nat × List (Bool × Nat × List (Nat × Nat × Nat))
def entry (i : Nat) : Ent :=
  if i ≥ UC.codes.size then (0, 99, []) else
  let c := UC.codes.getD i default
  let moves := (List.range 8).map fun a =>
    let successors := (UC.succ c a).map fun j =>
      let e := (UC.codes.getD j default).E
      (j, e, 7 - 2 * e)
    (UC.onbk c (UC.dxa a) (UC.dya a), (UC.dEa c a + 1).toNat, successors)
  (c.E, 7 - 2 * c.E, moves)

def GD : List (List Ent) :=
  (List.range 8).map fun g => (List.range 32).map fun i => entry (32 * g + i)

/-- per group packed masks: [vB, v0, bF, anyL, king0..7, bD0..7, ill0..7] -/
def packGroup (ilb : List Nat) (cs : List Code) (gd : List Ent) : List Nat :=
  let cs' := cs ++ List.replicate (32 - cs.length) (⟨9, 9, 9, 9, 9⟩ : Code)
  let real (i : Nat) : Bool := i < cs.length
  let lane (f : Nat → Code → Nat) : Nat := packL ((List.range 32).zip cs' |>.map fun (i, c) => if real i then f i c else 0)
  let leg (i a : Nat) : Bool := match gd.getD i (0, 99, []) with | (_, _, as) => (as.getD a (false, 0, [])).1
  let illc (i : Nat) (a : Nat) : Nat := if real i && leg i a then ilb.getD a 0 else FULL
  [lane fun _ c => UF.validB c, lane fun _ c => UF.validB c &&& (FULL ^^^ UF.attO), lane fun _ c => UF.boxF c,
   packL ((List.range 32).map fun i => (List.range 8).foldl (fun acc a => acc ||| (FULL ^^^ illc i a)) 0)] ++
  (List.range 8).map (fun d => lane fun _ c => UF.kingOK c d) ++ (List.range 8).map (fun d => lane fun _ c => UF.boxD c d) ++
  (List.range 8).map (fun a => packL ((List.range 32).map fun i => illc i a)) ++ [lane fun _ c => UF.insFail c]
def groupCodes (g : Nat) : List Code := (UC.codes.toList.drop (32 * g)).take 32
def INSL : List Nat := UC.codes.toList.map UF.insFail
def laneInp (wi j : Nat) (Ls : List Ly) (INS : Tr) (x : Bool × Nat × List (Nat × Nat × Nat)) : Nat × Bool :=
  match x with
  | (lg, dec, ss) =>
    if !lg then (0, false) else if ss.isEmpty then (0, true) else
    if Nat.blt (j + 1) (2 * dec) then (ss.foldl (fun acc s => acc &&& tget 8 INS s.1) FULL, false) else
    let jx := cond (Nat.ble (j + 1 - 2 * dec) 26) (j + 1 - 2 * dec) 26
    (ss.foldl (fun acc s => match s with
      | (c2, E2, j02) => acc &&& cond (Nat.blt jx j02) (tget 8 INS c2) (lget (Ls.getD (jx + 2 * E2 + 3 - wi) E0) c2)) FULL, false)
def groupStep (wi : Nat) (Ls : List Ly) (INS : Tr) (C : List Nat) (EA : List (List Nat)) (SG : List (List ((Bool × Nat) × Nat)))
    (pg : List Nat) (gd : List Ent) : List Nat :=
  let lanes := gd.map fun e => match e with
    | (E, j0, as) => (Nat.ble (2 * E) wi && Nat.ble (j0 + 2 * E) wi && Nat.ble wi (26 + 2 * E), wi - 2 * E, as)
  let live := packL (lanes.map fun z => if z.1 then FULL else 0)
  if live == 0 then List.replicate 32 0 else
  let li := lanes.map fun z => (List.range 8).map fun a => if z.1 then laneInp wi z.2.1 Ls INS (z.2.2.getD a (false, 0, [])) else (0, false)
  let inp := (List.range 8).map fun a => packL (li.map fun r => (r.getD a (0, false)).1)
  let ns := (List.range 8).map fun a => packL (li.map fun r => if (r.getD a (0, false)).2 then FULL else 0)
  let vB := pg.getD 0 0 &&& live
  let bl := (List.range 8).foldl (fun acc a => acc &&& (pg.getD (20 + a) 0 |||
      (C.getD (2 + a) 0 &&& (UC.pullB FK (inp.getD a 0) (SG.getD a []) ||| ns.getD a 0)))) FK
  let anyL := pg.getD 3 0
  let G := vB &&& (((FK ^^^ anyL) &&& C.getD 0 0) ||| (anyL &&& bl))
  let ks := (List.range 8).foldl (fun acc d => acc ||| (pg.getD (4 + d) 0 &&& UC.psB FK G (KS.getD d (false, 0)))) 0
  let qs := (List.range 8).foldl (fun acc d =>
    acc ||| (C.getD 1 0 &&& UC.fillB FK (G &&& pg.getD (12 + d) 0) (QS.getD d (false, 0)) (EA.getD d [])) |||
      (C.getD (10 + d) 0 &&& UC.fillB FK (G &&& pg.getD 2 0) (QS.getD d (false, 0)) (EA.getD d []))) 0
  let R := (pg.getD 1 0 &&& live &&& (ks ||| qs)) ||| (pg.getD 28 0 &&& live)
  unpackL R
/-- Ls = [L(wi-3), L(wi-2), L(wi-1) (this sweep), L(wi), L(wi+1) (previous sweep)] -/
def layerStep (wi : Nat) (Ls : List Ly) (INS : Tr) (C : List Nat) (EA : List (List Nat)) (SG : List (List ((Bool × Nat) × Nat)))
    (PG : List (List Nat)) : Ly :=
  ((List.range 8).map fun g => groupStep wi Ls INS C EA SG (PG.getD g []) (GD.getD g []))
def chOf (a b : Ly) : Nat := (List.range 256).foldl (fun acc c => cond (Nat.beq (lget a c) (lget b c)) acc (acc ||| (1 <<< c))) 0
end KU

namespace KS
open KU
/- Reversing a segment of length n with h < n ≤ 2h starts by
exchanging the two end blocks of length n-h, a distance h apart.
It remains to reverse each of the three resulting blocks separately.
The same five passes work for every row, column and antidiagonal. -/
def lowerHalf (i n h : Nat) : List Nat → Bool
  | [] => false
  | k :: ks =>
    let b := n - k
    if k == h then i < b
    else if b == 0 then lowerHalf i n h ks
    else if i < b then lowerHalf i b h ks
    else if i < k then lowerHalf (i-b) (k-b) h ks
    else lowerHalf (i-k) b h ks

def powers : List Nat := [16, 8, 4, 2, 1]

def swapMask (stride h : Nat) (row : Bool) : Nat :=
  let mask := (List.range 361).foldl (fun a i =>
    let x := i / 19
    let y := i % 19
    let lo := x + y - 18
    let pos := if stride == 18 then x - lo else if stride == 19 then x else y
    let len := if stride == 18 then min 18 (x+y) + 1 - lo else 19
    if lowerHalf pos len h powers then
      a ||| (if row then UF.ROWS i (i+1) else 1 <<< i)
    else a) 0
  if row then mask else UF.rep mask

abbrev TL := List (Nat × Nat)

def swaps (stride : Nat) (row : Bool) : TL :=
  powers.map fun h => (swapMask stride h row, h * stride * (if row then 384 else 1))

def tXr := swaps 19 true
def tXs := swaps 19 false
def tYr := swaps 1 true
def tYs := swaps 1 false
def tTr := swaps 18 true
def tTs := swaps 18 false

def pass (p : Nat) (L : TL) : Nat := L.foldl (fun x z =>
  let diff := (x ^^^ (x >>> z.2)) &&& z.1
  (x ^^^ diff) ^^^ (diff <<< z.2)) p

/-- image under (t, fx, fy): apply t first, then fx, then fy -/
def img (t fx fy : Bool) (p : Nat) : Nat :=
  let p1 := if t then pass (pass p tTr) tTs else p
  let p2 := if fx then pass (pass p1 tXr) tXs else p1
  let p3 := if fy then pass (pass p2 tYr) tYs else p2
  p3 &&& UF.rep ((1 <<< 361) - 1)
def codeImg (t fx fy : Bool) (c : UC.Code) : UC.Code :=
  let (l, r, d, u) := if t then (c.oD, c.oU, c.oL, c.oR) else (c.oL, c.oR, c.oD, c.oU)
  let (l, r) := if fx then (r, l) else (l, r)
  let (d, u) := if fy then (u, d) else (d, u)
  ⟨c.E, l, r, d, u⟩
end KS

namespace KU
open KS

/-- The order of the eight symmetries is transpose, then the two reflections. -/
def imageCode (gi ci : Nat) : Nat :=
  UC.codeIdx (codeImg (gi % 2 == 1) (gi / 2 % 2 == 1) (gi / 4 == 1) (UC.codes.getD ci default))

def representative (ci : Nat) : Nat :=
  (List.range 8).foldl (fun k gi => min k (imageCode gi ci)) ci

def REPS : List (List Nat) :=
  let rs := (List.range UC.codes.size).filter fun i => representative i == i
  [rs.take 23, rs.drop 23]

def gdOf (c : Nat) : Ent := (GD.getD (c / 32) []).getD (c % 32) (0, 99, [])
def PGR : List (List Nat) := REPS.map fun cs => packGroup ILB (cs.map fun c => UC.codes.getD c default) (cs.map gdOf)
def GDR : List (List Ent) := REPS.map fun cs => cs.map gdOf
def sgOf (c : Nat) : Nat := match gdOf c with
  | (_, _, as) => as.foldl (fun a2 x => match x with | (_, _, ss) => ss.foldl (fun a3 s => a3 ||| (1 <<< s.1)) a2) 0
def SGAR : List Nat := REPS.map fun cs => cs.foldl (fun a c => a ||| sgOf c) 0
def liveAt (wi : Nat) (e : Ent) : Bool := match e with
  | (E, j0, _) => Nat.ble (2 * E) wi && Nat.ble (j0 + 2 * E) wi && Nat.ble wi (26 + 2 * E)
def repK (L : TL) : TL := L.map fun z => (z.1 * RK, z.2)
def TTR : TL := repK tTr
def TTS : TL := repK tTs
def TXR : TL := repK tXr
def TXS : TL := repK tXs
def TYR : TL := repK tYr
def TYS : TL := repK tYs
def TTL : List TL := [TTR, TTS, TXR, TXS, TYR, TYS]
def PADM : Nat := FULL ^^^ UF.rep ((1 <<< 361) - 1)
abbrev IE := Nat × Nat × Nat × Nat
/-- Only images read by a representative need to be materialized between sweeps. -/
def imageSources : List IE :=
  let needed := SGAR.foldl (· ||| ·) 0
  (List.range UC.codes.size).filterMap fun ci =>
    let r := representative ci
    if ci == r || !needed.testBit ci then none else
    let pos := REPS.flatten.idxOf r
    let gi := ((List.range 8).find? fun gi => imageCode gi r == ci).getD 8
    some (ci, pos / 23, pos % 23, gi)

def IMGG : List (List IE) :=
  let imgs := [4, 2, 6, 1, 5, 3, 7].flatMap fun k => imageSources.filter fun z => z.2.2.2 == k
  (List.range ((imgs.length + 31) / 32)).map fun j => (imgs.drop (32*j)).take 32

def ASM : List (Nat × Nat × Nat) := (List.range 256).map fun ci =>
  let r := REPS.flatten.idxOf ci
  let i := IMGG.flatten.findIdx fun z => z.1 == ci
  if r < REPS.flatten.length then (1, r / 23, r % 23)
  else if i < IMGG.flatten.length then (2, i / 32, i % 32)
  else (0, 0, 0)

def selK (k : Nat) (z : IE) : Bool := Nat.beq ((z.2.2.2 >>> k) % 2) 1
def IGM : List (List Nat × List Nat) := IMGG.map fun grp =>
  let fl (k : Nat) : Nat := if grp.all (selK k) then 1 else if grp.any (selK k) then 2 else 0
  ([fl 0, fl 1, fl 2], (List.range 3).map (fun k => packL (grp.map fun z => if selK k z then FULL else 0)) ++
    [packL (grp.map fun z => UF.insFail (UC.codes.getD z.1 default) &&& PADM)])
def stage (fl M : Nat) (A B : TL) (X : Nat) : Nat :=
  cond (Nat.beq fl 0) X (cond (Nat.beq fl 1) (pass (pass X A) B) (pass (pass (X &&& M) A) B ||| (X &&& (FK ^^^ M))))
def imgGroup (wi : Nat) (TT : List TL) (RL : List (List Nat)) (grp : List IE) (fm : List Nat × List Nat) : List Nat :=
  let X := packL (grp.map fun z => (RL.getD z.2.1 []).getD z.2.2.1 0)
  let live := packL (grp.map fun z => cond (liveAt wi (gdOf z.1)) FULL 0)
  let fl := fm.1
  let ms := fm.2
  let X1 := stage (fl.getD 0 0) (ms.getD 0 0) (TT.getD 0 []) (TT.getD 1 []) X
  let X2 := stage (fl.getD 1 0) (ms.getD 1 0) (TT.getD 2 []) (TT.getD 3 []) X1
  let X3 := stage (fl.getD 2 0) (ms.getD 2 0) (TT.getD 4 []) (TT.getD 5 []) X2
  unpackL ((X3 &&& (UF.rep ((1 <<< 361) - 1) * RK)) ||| (ms.getD 3 0 &&& live))
abbrev L3 := Ly × Nat × List (List Nat)
def Z3 : L3 := ([], 0, [])
def asmLayer (RL IL : List (List Nat)) : Ly :=
  (List.range 8).map fun g => (List.range 32).map fun l => match ASM.getD (32 * g + l) (0, 0, 0) with
    | (k, h, i) => cond (Nat.beq k 1) ((RL.getD h []).getD i 0) (cond (Nat.beq k 2) ((IL.getD h []).getD i 0) 0)
def finishL (wi : Nat) (TT : List TL) (IG : List (List Nat × List Nat)) (RL : List (List Nat)) (o : Ly) (full : Bool) : L3 :=
  let IL := (IMGG.zip IG).map fun z => imgGroup wi TT RL z.1 z.2
  let nw := asmLayer RL IL
  (nw, cond full ((1 <<< 256) - 1) (chOf nw o), RL)
def layerStep3 (wi : Nat) (Ls : List L3) (INS : Tr) (C : List Nat) (EA : List (List Nat)) (SG : List (List ((Bool × Nat) × Nat))) (PG : List (List Nat)) (TT : List TL) (IG : List (List Nat × List Nat)) : L3 :=
  let chIn := Ls.foldl (fun a z => a ||| z.2.1) 0
  let o := Ls.getD 3 Z3
  let lys := Ls.map (·.1)
  let need := (List.range 2).map fun h => !(Nat.beq (SGAR.getD h 0 &&& chIn) 0)
  cond (need.any id)
    (finishL wi TT IG ((List.range 2).map fun h => cond (need.getD h false)
        (groupStep wi lys INS C EA SG (PG.getD h []) (GDR.getD h [])) ((o.2.2).getD h (List.replicate 32 0))) o.1 false)
    (o.1, 0, o.2.2)
def layerInit3 (wi : Nat) (PG : List (List Nat)) (TT : List TL) (IG : List (List Nat × List Nat)) : L3 :=
  let RL := (List.range 2).map fun h => ((GDR.getD h []).zip (List.range 32)).map fun (e, l) =>
    cond (liveAt wi e) ((((PG.getD h []).getD 1 0 ||| (PG.getD h []).getD 28 0) >>> (NB * l)) &&& FULL) 0
  finishL wi TT IG RL [] true
end KU


namespace KU
open KS

/-- Untrusted data only. The kernel will compare every lane of every layer
with an unsymmetrized Bellman step using the actual successor relation. -/
def proposed : List Ly := Id.run do
  let INS := mkTr INSL
  let C := CONST
  let EA := EAC
  let SG := SGC
  let PG := PGR
  let TT := TTL
  let IG := IGM
  let mut L : Array L3 := (Array.range 34).map fun w =>
    if w < 7 || w > 32 then Z3 else layerInit3 w PG TT IG
  for _ in [0:9] do
    for w in [7:33] do
      let g (k : Nat) := L.getD k Z3
      let row := layerStep3 w [g (w-3),g (w-2),g (w-1),g w,g (w+1)] INS C EA SG PG TT IG
      L := L.set! w row
  let cs := UC.codes.toList
  let reps := REPS.flatten
  let same (a b : UC.Code) := a.E == b.E && a.oL == b.oL && a.oR == b.oR &&
    a.oD == b.oD && a.oU == b.oU
  let mut R : Array Ly := Array.replicate 34 []
  for i in [0:256] do
    let c := cs.getD i default
    let mut src : Nat × Nat := (999,0)
    if i < cs.length then
      for r in reps do
        for k in [0:8] do
          if src.1 == 999 && same (codeImg (k % 2 == 1) (k / 2 % 2 == 1) (k / 4 == 1) (cs.getD r default)) c then
            src := (r,k)
    let k := src.2
    let pad := UF.insFail c &&& PADM
    for w in [7:33] do
      let a := lget (L.getD w Z3).1 src.1
      let p := if a == 0 then 0 else img (k % 2 == 1) (k / 2 % 2 == 1) (k / 4 == 1) a ||| pad
      R := R.modify w fun t => if i % 32 == 0 then t ++ [[p]] else t.modify (i / 32) (· ++ [p])
  return (R.toList.drop 7).take 26

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def planes : List Ly := eval% proposed

end KU


namespace KU
open UC (Code)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def realCodes : {x : List Code // x = UC.codes.toList} := ⟨_, by conv => rhs; reduce⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def realIns : {x : Tr // x = mkTr (realCodes.1.map UF.insFail)} := ⟨_, by conv => rhs; reduce⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def realIll : {x : List Nat // x = ILB} := ⟨_, by conv => rhs; reduce⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def moves0 : {x : List Ent // x = GD.getD 0 []} := ⟨_, by conv => rhs; reduce⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def masks0 : {x : List Nat // x = packGroup realIll.1 ((realCodes.1.drop 0).take 32) moves0.1} := ⟨_, by conv => rhs; reduce⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def moves1 : {x : List Ent // x = GD.getD 1 []} := ⟨_, by conv => rhs; reduce⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def masks1 : {x : List Nat // x = packGroup realIll.1 ((realCodes.1.drop 32).take 32) moves1.1} := ⟨_, by conv => rhs; reduce⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def moves2 : {x : List Ent // x = GD.getD 2 []} := ⟨_, by conv => rhs; reduce⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def masks2 : {x : List Nat // x = packGroup realIll.1 ((realCodes.1.drop 64).take 32) moves2.1} := ⟨_, by conv => rhs; reduce⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def moves3 : {x : List Ent // x = GD.getD 3 []} := ⟨_, by conv => rhs; reduce⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def masks3 : {x : List Nat // x = packGroup realIll.1 ((realCodes.1.drop 96).take 32) moves3.1} := ⟨_, by conv => rhs; reduce⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def moves4 : {x : List Ent // x = GD.getD 4 []} := ⟨_, by conv => rhs; reduce⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def masks4 : {x : List Nat // x = packGroup realIll.1 ((realCodes.1.drop 128).take 32) moves4.1} := ⟨_, by conv => rhs; reduce⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def moves5 : {x : List Ent // x = GD.getD 5 []} := ⟨_, by conv => rhs; reduce⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def masks5 : {x : List Nat // x = packGroup realIll.1 ((realCodes.1.drop 160).take 32) moves5.1} := ⟨_, by conv => rhs; reduce⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def moves6 : {x : List Ent // x = GD.getD 6 []} := ⟨_, by conv => rhs; reduce⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def masks6 : {x : List Nat // x = packGroup realIll.1 ((realCodes.1.drop 192).take 32) moves6.1} := ⟨_, by conv => rhs; reduce⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def moves7 : {x : List Ent // x = GD.getD 7 []} := ⟨_, by conv => rhs; reduce⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def masks7 : {x : List Nat // x = packGroup realIll.1 ((realCodes.1.drop 224).take 32) moves7.1} := ⟨_, by conv => rhs; reduce⟩
def movesAll : List (List Ent) := [moves0.1,moves1.1,moves2.1,moves3.1,moves4.1,moves5.1,moves6.1,moves7.1]
def masksAll : List (List Nat) := [masks0.1,masks1.1,masks2.1,masks3.1,masks4.1,masks5.1,masks6.1,masks7.1]
end KU

namespace KU
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def cC : {x : List Nat // x = CONST} := ⟨_, by conv => rhs; reduce⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def cE : {x : List (List Nat) // x = EAC} := ⟨_, by conv => rhs; reduce⟩
def patterns : List (List ((Bool × Nat) × Nat)) := eval% SIGL
def shifted := patterns.map fun l => l.map fun z => (z.1, (FULL ^^^ UF.rep z.2) * RK)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def cS : {x : List (List ((Bool × Nat) × Nat)) // x = shifted} := ⟨_, by conv => rhs; reduce⟩

def atLayer (w : Nat) := if w < 7 then E0 else planes.getD (w-7) E0
end KU
namespace OMA.KQK.UB
def FULL : ℕ := (1 <<< 138624) - 1
/-- bit i of the result is bit i + d of x (zero outside [0, NB)) -/
def ps (x : ℕ) (d : ℤ) : ℕ := if 0 ≤ d then x >>> d.toNat else (x <<< d.natAbs) &&& FULL
end OMA.KQK.UB
namespace OMA.KQK.Upper
abbrev P := Int × Int
def wedge (x y : Int) : P :=
  if x ≤ 8 then (x,y)
  else if y ≤ 4 then (12,y)
  else if x-y ≤ 4 then (16+(x-y),16)
  else (21,11)
def core (x y : Int) : P :=
  let p := if |y| ≤ |x| then wedge |x| |y| else (wedge |y| |x|).swap
  (if x < 0 then -p.1 else p.1, if y < 0 then -p.2 else p.2)
end OMA.KQK.Upper
namespace OMA.KQK.UpperSound2
open OMA.S_oeis_a225551 OMA.KQK.UB
abbrev V := ℤ × ℤ
abbrev Layers := ℕ → KU.Ly
def dir (a : ℕ) : V := (UC.dxa a, UC.dya a)
def qcore (v : V) : V := OMA.KQK.Upper.core v.1 v.2
def fastSlot (v : V) : ℕ :=
  let ax := v.1.natAbs
  let ay := v.2.natAbs
  let m := max ax ay
  if m ≤ 8 then UC.gi v.1 v.2 else
  if m = 21 then 361 + UC.idxIn v UC.nothingCls else
  let trim (z : ℤ) : ℤ :=
    if z.natAbs ≤ 4 then z else
    let d : ℤ := if z.natAbs = m then 9 else 25 - m
    if z < 0 then -d else d
  UC.gi (trim v.1) (trim v.2)
def slot (u : V) : ℕ := fastSlot (qcore u)
def unionBits {α : Type} (xs : List α) (f : α → ℕ) :=
  xs.foldl (fun acc x => acc ||| f x) 0
def initial (c : UC.Code) := _root_.UF.validB c &&& (_root_.UF.FULL ^^^ _root_.UF.attO)
def depth0 (r : ℤ) (z : V) := min (min z.1 (r-z.1)) (min z.2 (r-z.2))

def centerCode (r : ℤ) (z : V) (E : ℕ) : UC.Code :=
  let clip (s : ℤ) := min 3 (s-depth0 r z).toNat
  ⟨E,clip z.1,clip (r-z.1),clip z.2,clip (r-z.2)⟩

def cutRow (v : ℕ) (p : V) := (v >>> (384*UC.gi p.1 p.2)) &&& _root_.UF.ALLS

def codeKey (c : UC.Code) := (((c.E*4+c.oL)*4+c.oR)*4+c.oD)*4+c.oU
def proposedIndex : ℕ := eval% ((List.range 247).foldl (fun v i =>
  v ||| (i <<< (8*codeKey (UC.codes.getD i default)))) (0:ℕ))
def indexOfCode (c : UC.Code) := (proposedIndex >>> (8 * codeKey c)) &&& 255
def agrees (c d : UC.Code) := c.E == d.E && c.oL == d.oL && c.oR == d.oR &&
    c.oD == d.oD && c.oU == d.oU

def targetRow (t : Layers) (c : UC.Code) (p : V) (j : ℕ) :=
  cutRow (KU.lget (t (j+2*c.E)) (indexOfCode c)) p

def initialRow (c : UC.Code) (p : V) := cutRow (initial c) p

def allowed (r a i : ℤ) : Prop :=
  (r = 1 ∧ 1 ≤ i ∧ i ≤ 3) ∨ (r = 0 ∧ i ≤ 1-a)
instance (r a i : ℤ) : Decidable (allowed r a i) := by unfold allowed; infer_instance

def paidMask (r a : ℤ) (z : V) :=
  unionBits (List.range 33) fun j =>
    let i := (j:ℤ)-16
    if allowed r a i ∧ UC.cheb (i-z.1) (i-z.2) ≤ 8 then 1 <<< UC.gi (i-z.1) (i-z.2) else 0

def rareMask (r a b x : ℤ) (p : V) : ℕ :=
  if r = 1 ∧ a = b ∧ a ≤ 1 ∧ x = 0 then
    if p = (-2,-1) then _root_.UF.sbox 7 7 1 (3+a.toNat)
    else if p = (-1,-2) then _root_.UF.sbox 1 (3+a.toNat) 7 7 else 0
  else 0

def rowOK (t : Layers) (r a b x : ℤ) (p : V) (E : ℕ) : Bool :=
  let z : V := (-a-p.1,-b-p.2)
  let e := depth0 r z
  let c := centerCode r z E
  let i := indexOfCode c
  let j := min 26 (r-1+a-x-2*e+6).toNat
  let v := initialRow c p &&& _root_.UF.LOC
  let good := targetRow t c p j ||| rareMask r a b x p
  E < min 3 (9-r+e).toNat ||
   (i < 247 && agrees (UC.codes.getD i default) c && 7 ≤ j+2*E &&
    (v &&& good == v || (x == 1 && (v &&& paidMask r a z) &&& good == v &&& paidMask r a z)))

def gridTest (f : V → Bool) (d : ℕ) :=
  (List.range (2*d+1)).all fun i =>
    (List.range (2*d+1)).all fun j =>
      let p : V := ((i:ℤ)-d,(j:ℤ)-d)
      UC.cheb p.1 p.2 < 2 || f p

def localTest (t : Layers) (r a : ℤ) :=
  (List.range (a.toNat+1)).all fun b =>
    (List.range 2).all fun x =>
      (x == 1 && r == 0 && (b:ℤ) != a-1) ||
      gridTest (fun p => (List.range 4).all (rowOK t r a b x p))
        (if a = 0 ∨ (a = 1 ∧ r = 0 ∧ x = 1) then 6 else 2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem local0_0 : localTest KU.atLayer 0 0 = true := by decide +kernel
theorem local0_1 : localTest KU.atLayer 0 1 = true := by decide +kernel
theorem local0_2 : localTest KU.atLayer 0 2 = true := by decide +kernel
theorem local0_3 : localTest KU.atLayer 0 3 = true := by decide +kernel
theorem local0_4 : localTest KU.atLayer 0 4 = true := by decide +kernel
theorem local0_5 : localTest KU.atLayer 0 5 = true := by decide +kernel
theorem local1_0 : localTest KU.atLayer 1 0 = true := by decide +kernel
theorem local1_1 : localTest KU.atLayer 1 1 = true := by decide +kernel
theorem local1_2 : localTest KU.atLayer 1 2 = true := by decide +kernel
theorem local1_3 : localTest KU.atLayer 1 3 = true := by decide +kernel
theorem local1_4 : localTest KU.atLayer 1 4 = true := by decide +kernel
theorem local1_5 : localTest KU.atLayer 1 5 = true := by decide +kernel
end

theorem scanLocal {r a : ℤ} (hr : r = 0 ∨ r = 1) (ha : 0 ≤ a) (ha' : a ≤ 5) :
    localTest KU.atLayer r a = true := by
  rcases hr with rfl|rfl <;> interval_cases a
  · exact local0_0
  · exact local0_1
  · exact local0_2
  · exact local0_3
  · exact local0_4
  · exact local0_5
  · exact local1_0
  · exact local1_1
  · exact local1_2
  · exact local1_3
  · exact local1_4
  · exact local1_5

def interBits {α : Type} (xs : List α) (f : α → ℕ) :=
  xs.foldl (fun v a => v &&& f a) _root_.UF.ALLS

def slideRow (c : UC.Code) (p : V) :=
  if UC.cheb p.1 p.2 < 2 then 0 else
  _root_.UF.qp c &&& cutRow ((_root_.UF.FULL ^^^ _root_.UF.DIAG) &&&
    (_root_.UF.FULL ^^^ _root_.UF.attO)) p

def cover (t : Layers) (r m : ℤ) (z p : V) :=
  let e := depth0 r z
  let j := min 26 (m-2*e+6).toNat
  interBits (List.range 4) fun E =>
    if E < min 3 (9-r+e).toNat then _root_.UF.ALLS else
    let c := centerCode r z E
    let i := indexOfCode c
    if i < 247 && agrees (UC.codes.getD i default) c && 7 ≤ j+2*E && 2*e+j ≤ m+6 then
      (_root_.UF.ALLS ^^^ slideRow c p) ||| targetRow t c p j
    else 0

def vertSide (x : ℤ) := _root_.UF.sbox (x+9).toNat (x+9).toNat 6 12
def horizSide (y : ℤ) := _root_.UF.sbox 6 12 (y+9).toNat (y+9).toNat
def bothSides := vertSide 9 ||| vertSide (-9)
def bothEnds := horizSide 9 ||| horizSide (-9)

def shiftTo (v : ℕ) (d : V) : ℕ :=
  let A := if d.1 = 0 then 0 else vertSide (-9*d.1)
  let B := if d.2 = 0 then 0 else horizSide (-9*d.2)
  (ps v (-19*d.1-d.2) ||| A ||| B) &&&
    (ps v (-d.2) ||| (_root_.UF.ALLS ^^^ bothSides)) &&&
    (ps v (-19*d.1) ||| (_root_.UF.ALLS ^^^ bothEnds))

def afterSlide (t : Layers) (r m : ℤ) (z p : V) :=
  interBits (List.range 8) fun i =>
    shiftTo (cover t r (m-1) (z+dir i) (p-dir i)) (dir i)

def turnV (f : Bool) (v : V) : V := if f then v.swap else v
def aimSlot (f : Bool) (u j : ℤ) :=
  let v := turnV f (u,j)
  UC.gi v.1 v.2

def offsets : List ℤ := [0,1,-1,2,-2]

def possible (G : ℕ) (f : Bool) (u j : ℤ) (deep : Bool) :=
  (j == 0 || deep) && G.testBit (aimSlot f u j)

def ordinary (D G : ℕ) (f : Bool) (u : ℤ) (deep : Bool) :=
  offsets.any fun j =>
    possible G f u j deep &&
      (D.testBit (aimSlot f u j) || offsets.any fun l => j != l && possible G f u l deep)

def exceptional (D G : ℕ) (r a b x : ℤ) (z p : V) (f : Bool) (u v : ℤ) (deep : Bool) :=
  (v.natAbs ≤ 4 && D.testBit (aimSlot f u v)) ||
  (4 ≤ v.natAbs && deep && v != (turnV f p).2 &&
    offsets.any (fun j => G.testBit (aimSlot (!f) v j))) ||
  (r == 1 && a == b && a ≤ 1 && x == 0 &&
    ((a == 0 && z == (2,2) && 4 ≤ v.natAbs) ||
      (turnV f z == (1-a,2-a) && u == -9 && v == -2)))

def arm (D G : ℕ) (r a b x : ℤ) (z p : V) (f : Bool) (u : ℤ) (deep : Bool) :=
  ordinary D G f u deep ||
  (List.range 19).all fun i => exceptional D G r a b x z p f u ((i:ℤ)-9) deep

def compass (t : Layers) (r a b x l : ℤ) (w p : V) :=
  let z := w-p
  let m := r-1+a-x-l
  let D := cover t r m z p
  let G := afterSlide t r m z p
  let deep := decide (2 ≤ 9-r+depth0 r z)
  ([false,true].all fun f => [9,-9].all fun u => arm D G r a b x z p f u deep) ||
  (l == 0 && r == 0 && x == 1 &&
    (List.range 21).all fun i =>
      let j := -(i:ℤ)
      let q : V := (j-z.1,j-z.2)
      1-a < j || UC.cheb q.1 q.2 ≤ 8 || D.testBit (slot q))

def runEntry (t : Layers) (r a b x l : ℤ) (w p : V) :=
  let e := depth0 r (w-p)
  let f := r-1+a-x-l-2*e
  (r == 1 && x == 1 && -6 < e) ||
  (if UC.cheb p.1 p.2 ≤ 2 then decide (12 ≤ f) else
    if UC.cheb p.1 p.2 ≤ 5 then decide (15 ≤ f) else decide (17 ≤ f)) ||
  compass t r a b x l w p

def stripe (p : V) : Fin 4 :=
  ⟨(p.1+6).toNat % 4, Nat.mod_lt _ (by decide)⟩

def armsTest (t : Layers) (r a : ℤ) (k : Fin 4) :=
  (List.range (a.toNat+1)).all fun b =>
    (List.range 2).all fun x =>
      (x == 1 && r == 0 && (b:ℤ) != a-1) ||
      gridTest (fun p => stripe p != k || runEntry t r a b x 0 (-a,-(b:ℤ)) p)
        (if a = 0 ∨ (a = 1 ∧ r = 0 ∧ x = 1) then 6 else 2)

def follows (u x : ℤ) := (x < 3 || u == -1) && (-3 < x || u == 1)
def chaseTest (t : Layers) (r a : ℤ) (i : ℕ) (k : Fin 4) :=
  (List.range 3).all fun j =>
    let u := (i:ℤ)-1
    let v := (j:ℤ)-1
    gridTest (fun p => stripe p != k || UC.cheb p.1 p.2 < 5 || !(follows u p.1 && follows v p.2) ||
      runEntry t r a 0 1 1 (u-a,v) p) 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
mutual
theorem arms0_0_0 : armsTest KU.atLayer 0 0 0 = true := by decide +kernel
theorem arms0_0_1 : armsTest KU.atLayer 0 0 1 = true := by decide +kernel
theorem arms0_0_2 : armsTest KU.atLayer 0 0 2 = true := by decide +kernel
theorem arms0_0_3 : armsTest KU.atLayer 0 0 3 = true := by decide +kernel
theorem arms0_1_0 : armsTest KU.atLayer 0 1 0 = true := by decide +kernel
theorem arms0_1_1 : armsTest KU.atLayer 0 1 1 = true := by decide +kernel
theorem arms0_1_2 : armsTest KU.atLayer 0 1 2 = true := by decide +kernel
theorem arms0_1_3 : armsTest KU.atLayer 0 1 3 = true := by decide +kernel
theorem arms0_2_0 : armsTest KU.atLayer 0 2 0 = true := by decide +kernel
theorem arms0_2_1 : armsTest KU.atLayer 0 2 1 = true := by decide +kernel
theorem arms0_2_2 : armsTest KU.atLayer 0 2 2 = true := by decide +kernel
theorem arms0_2_3 : armsTest KU.atLayer 0 2 3 = true := by decide +kernel
theorem arms0_3_0 : armsTest KU.atLayer 0 3 0 = true := by decide +kernel
theorem arms0_3_1 : armsTest KU.atLayer 0 3 1 = true := by decide +kernel
theorem arms0_3_2 : armsTest KU.atLayer 0 3 2 = true := by decide +kernel
theorem arms0_3_3 : armsTest KU.atLayer 0 3 3 = true := by decide +kernel
theorem arms0_4_0 : armsTest KU.atLayer 0 4 0 = true := by decide +kernel
theorem arms0_4_1 : armsTest KU.atLayer 0 4 1 = true := by decide +kernel
theorem arms0_4_2 : armsTest KU.atLayer 0 4 2 = true := by decide +kernel
theorem arms0_4_3 : armsTest KU.atLayer 0 4 3 = true := by decide +kernel
theorem arms0_5_0 : armsTest KU.atLayer 0 5 0 = true := by decide +kernel
theorem arms0_5_1 : armsTest KU.atLayer 0 5 1 = true := by decide +kernel
theorem arms0_5_2 : armsTest KU.atLayer 0 5 2 = true := by decide +kernel
theorem arms0_5_3 : armsTest KU.atLayer 0 5 3 = true := by decide +kernel
theorem arms1_0_0 : armsTest KU.atLayer 1 0 0 = true := by decide +kernel
theorem arms1_0_1 : armsTest KU.atLayer 1 0 1 = true := by decide +kernel
theorem arms1_0_2 : armsTest KU.atLayer 1 0 2 = true := by decide +kernel
theorem arms1_0_3 : armsTest KU.atLayer 1 0 3 = true := by decide +kernel
theorem arms1_1_0 : armsTest KU.atLayer 1 1 0 = true := by decide +kernel
theorem arms1_1_1 : armsTest KU.atLayer 1 1 1 = true := by decide +kernel
theorem arms1_1_2 : armsTest KU.atLayer 1 1 2 = true := by decide +kernel
theorem arms1_1_3 : armsTest KU.atLayer 1 1 3 = true := by decide +kernel
theorem arms1_2_0 : armsTest KU.atLayer 1 2 0 = true := by decide +kernel
theorem arms1_2_1 : armsTest KU.atLayer 1 2 1 = true := by decide +kernel
theorem arms1_2_2 : armsTest KU.atLayer 1 2 2 = true := by decide +kernel
theorem arms1_2_3 : armsTest KU.atLayer 1 2 3 = true := by decide +kernel
theorem arms1_3_0 : armsTest KU.atLayer 1 3 0 = true := by decide +kernel
theorem arms1_3_1 : armsTest KU.atLayer 1 3 1 = true := by decide +kernel
theorem arms1_3_2 : armsTest KU.atLayer 1 3 2 = true := by decide +kernel
theorem arms1_3_3 : armsTest KU.atLayer 1 3 3 = true := by decide +kernel
theorem arms1_4_0 : armsTest KU.atLayer 1 4 0 = true := by decide +kernel
theorem arms1_4_1 : armsTest KU.atLayer 1 4 1 = true := by decide +kernel
theorem arms1_4_2 : armsTest KU.atLayer 1 4 2 = true := by decide +kernel
theorem arms1_4_3 : armsTest KU.atLayer 1 4 3 = true := by decide +kernel
theorem arms1_5_0 : armsTest KU.atLayer 1 5 0 = true := by decide +kernel
theorem arms1_5_1 : armsTest KU.atLayer 1 5 1 = true := by decide +kernel
theorem arms1_5_2 : armsTest KU.atLayer 1 5 2 = true := by decide +kernel
theorem arms1_5_3 : armsTest KU.atLayer 1 5 3 = true := by decide +kernel
theorem chase0_0_0 : chaseTest KU.atLayer 0 1 0 0 = true := by decide +kernel
theorem chase0_0_1 : chaseTest KU.atLayer 0 1 0 1 = true := by decide +kernel
theorem chase0_0_2 : chaseTest KU.atLayer 0 1 0 2 = true := by decide +kernel
theorem chase0_0_3 : chaseTest KU.atLayer 0 1 0 3 = true := by decide +kernel
theorem chase0_1_0 : chaseTest KU.atLayer 0 1 1 0 = true := by decide +kernel
theorem chase0_1_1 : chaseTest KU.atLayer 0 1 1 1 = true := by decide +kernel
theorem chase0_1_2 : chaseTest KU.atLayer 0 1 1 2 = true := by decide +kernel
theorem chase0_1_3 : chaseTest KU.atLayer 0 1 1 3 = true := by decide +kernel
theorem chase0_2_0 : chaseTest KU.atLayer 0 1 2 0 = true := by decide +kernel
theorem chase0_2_1 : chaseTest KU.atLayer 0 1 2 1 = true := by decide +kernel
theorem chase0_2_2 : chaseTest KU.atLayer 0 1 2 2 = true := by decide +kernel
theorem chase0_2_3 : chaseTest KU.atLayer 0 1 2 3 = true := by decide +kernel
theorem chase1_0_0 : chaseTest KU.atLayer 1 0 0 0 = true := by decide +kernel
theorem chase1_0_1 : chaseTest KU.atLayer 1 0 0 1 = true := by decide +kernel
theorem chase1_0_2 : chaseTest KU.atLayer 1 0 0 2 = true := by decide +kernel
theorem chase1_0_3 : chaseTest KU.atLayer 1 0 0 3 = true := by decide +kernel
theorem chase1_1_0 : chaseTest KU.atLayer 1 0 1 0 = true := by decide +kernel
theorem chase1_1_1 : chaseTest KU.atLayer 1 0 1 1 = true := by decide +kernel
theorem chase1_1_2 : chaseTest KU.atLayer 1 0 1 2 = true := by decide +kernel
theorem chase1_1_3 : chaseTest KU.atLayer 1 0 1 3 = true := by decide +kernel
theorem chase1_2_0 : chaseTest KU.atLayer 1 0 2 0 = true := by decide +kernel
theorem chase1_2_1 : chaseTest KU.atLayer 1 0 2 1 = true := by decide +kernel
theorem chase1_2_2 : chaseTest KU.atLayer 1 0 2 2 = true := by decide +kernel
theorem chase1_2_3 : chaseTest KU.atLayer 1 0 2 3 = true := by decide +kernel
end

lemma fourChecks {f : Fin 4 → Bool} (a : f 0 = true) (b : f 1 = true)
    (c : f 2 = true) (d : f 3 = true) (k : Fin 4) : f k = true := by
  fin_cases k
  · exact a
  · exact b
  · exact c
  · exact d

theorem scanArms {r a : ℤ} (hr : r = 0 ∨ r = 1) (ha : 0 ≤ a) (ha' : a ≤ 5) (k : Fin 4) :
    armsTest KU.atLayer r a k = true := by
  rcases hr with rfl|rfl <;> interval_cases a
  · exact fourChecks (f := armsTest KU.atLayer 0 0) arms0_0_0 arms0_0_1 arms0_0_2 arms0_0_3 k
  · exact fourChecks (f := armsTest KU.atLayer 0 1) arms0_1_0 arms0_1_1 arms0_1_2 arms0_1_3 k
  · exact fourChecks (f := armsTest KU.atLayer 0 2) arms0_2_0 arms0_2_1 arms0_2_2 arms0_2_3 k
  · exact fourChecks (f := armsTest KU.atLayer 0 3) arms0_3_0 arms0_3_1 arms0_3_2 arms0_3_3 k
  · exact fourChecks (f := armsTest KU.atLayer 0 4) arms0_4_0 arms0_4_1 arms0_4_2 arms0_4_3 k
  · exact fourChecks (f := armsTest KU.atLayer 0 5) arms0_5_0 arms0_5_1 arms0_5_2 arms0_5_3 k
  · exact fourChecks (f := armsTest KU.atLayer 1 0) arms1_0_0 arms1_0_1 arms1_0_2 arms1_0_3 k
  · exact fourChecks (f := armsTest KU.atLayer 1 1) arms1_1_0 arms1_1_1 arms1_1_2 arms1_1_3 k
  · exact fourChecks (f := armsTest KU.atLayer 1 2) arms1_2_0 arms1_2_1 arms1_2_2 arms1_2_3 k
  · exact fourChecks (f := armsTest KU.atLayer 1 3) arms1_3_0 arms1_3_1 arms1_3_2 arms1_3_3 k
  · exact fourChecks (f := armsTest KU.atLayer 1 4) arms1_4_0 arms1_4_1 arms1_4_2 arms1_4_3 k
  · exact fourChecks (f := armsTest KU.atLayer 1 5) arms1_5_0 arms1_5_1 arms1_5_2 arms1_5_3 k

theorem scanChase {r a : ℤ} (hr : r = 0 ∨ r = 1) (ha : a = 1-r) {i : ℕ} (hi : i < 3) (k : Fin 4) :
    chaseTest KU.atLayer r a i k = true := by
  subst a
  rcases hr with rfl|rfl <;> interval_cases i
  · exact fourChecks (f := chaseTest KU.atLayer 0 1 0) chase0_0_0 chase0_0_1 chase0_0_2 chase0_0_3 k
  · exact fourChecks (f := chaseTest KU.atLayer 0 1 1) chase0_1_0 chase0_1_1 chase0_1_2 chase0_1_3 k
  · exact fourChecks (f := chaseTest KU.atLayer 0 1 2) chase0_2_0 chase0_2_1 chase0_2_2 chase0_2_3 k
  · exact fourChecks (f := chaseTest KU.atLayer 1 0 0) chase1_0_0 chase1_0_1 chase1_0_2 chase1_0_3 k
  · exact fourChecks (f := chaseTest KU.atLayer 1 0 1) chase1_1_0 chase1_1_1 chase1_1_2 chase1_1_3 k
  · exact fourChecks (f := chaseTest KU.atLayer 1 0 2) chase1_2_0 chase1_2_1 chase1_2_2 chase1_2_3 k

end OMA.KQK.UpperSound2
namespace KU
def neighbors (w : Nat) :=
  [atLayer (w-3), atLayer (w-2), atLayer (w-1), atLayer w, atLayer (w+1)]
def fullStep (w g : Nat) : List Nat :=
  groupStep w (neighbors w) realIns.1 cC.1 cE.1 cS.1 (masksAll.getD g []) (movesAll.getD g [])
def sameGroup (w g : Nat) : Bool := fullStep w g == (atLayer w).getD g []
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok7_0 : sameGroup 7 0 = true := by decide +kernel
theorem ok7_1 : sameGroup 7 1 = true := by decide +kernel
theorem ok7_2 : sameGroup 7 2 = true := by decide +kernel
theorem ok7_3 : sameGroup 7 3 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok7_4 : sameGroup 7 4 = true := by decide +kernel
theorem ok7_5 : sameGroup 7 5 = true := by decide +kernel
theorem ok7_6 : sameGroup 7 6 = true := by decide +kernel
theorem ok7_7 : sameGroup 7 7 = true := by decide +kernel
end
theorem row7 (g : Nat) (h : g < 8) : sameGroup 7 g = true := by
  have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok7_0
  · exact ok7_1
  · exact ok7_2
  · exact ok7_3
  · exact ok7_4
  · exact ok7_5
  · exact ok7_6
  · exact ok7_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok8_0 : sameGroup 8 0 = true := by decide +kernel
theorem ok8_1 : sameGroup 8 1 = true := by decide +kernel
theorem ok8_2 : sameGroup 8 2 = true := by decide +kernel
theorem ok8_3 : sameGroup 8 3 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok8_4 : sameGroup 8 4 = true := by decide +kernel
theorem ok8_5 : sameGroup 8 5 = true := by decide +kernel
theorem ok8_6 : sameGroup 8 6 = true := by decide +kernel
theorem ok8_7 : sameGroup 8 7 = true := by decide +kernel
end
theorem row8 (g : Nat) (h : g < 8) : sameGroup 8 g = true := by
  have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok8_0
  · exact ok8_1
  · exact ok8_2
  · exact ok8_3
  · exact ok8_4
  · exact ok8_5
  · exact ok8_6
  · exact ok8_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok9_0 : sameGroup 9 0 = true := by decide +kernel
theorem ok9_1 : sameGroup 9 1 = true := by decide +kernel
theorem ok9_2 : sameGroup 9 2 = true := by decide +kernel
theorem ok9_3 : sameGroup 9 3 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok9_4 : sameGroup 9 4 = true := by decide +kernel
theorem ok9_5 : sameGroup 9 5 = true := by decide +kernel
theorem ok9_6 : sameGroup 9 6 = true := by decide +kernel
theorem ok9_7 : sameGroup 9 7 = true := by decide +kernel
end
theorem row9 (g : Nat) (h : g < 8) : sameGroup 9 g = true := by
  have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok9_0
  · exact ok9_1
  · exact ok9_2
  · exact ok9_3
  · exact ok9_4
  · exact ok9_5
  · exact ok9_6
  · exact ok9_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok10_0 : sameGroup 10 0 = true := by decide +kernel
theorem ok10_1 : sameGroup 10 1 = true := by decide +kernel
theorem ok10_2 : sameGroup 10 2 = true := by decide +kernel
theorem ok10_3 : sameGroup 10 3 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok10_4 : sameGroup 10 4 = true := by decide +kernel
theorem ok10_5 : sameGroup 10 5 = true := by decide +kernel
theorem ok10_6 : sameGroup 10 6 = true := by decide +kernel
theorem ok10_7 : sameGroup 10 7 = true := by decide +kernel
end
theorem row10 (g : Nat) (h : g < 8) : sameGroup 10 g = true := by
  have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok10_0
  · exact ok10_1
  · exact ok10_2
  · exact ok10_3
  · exact ok10_4
  · exact ok10_5
  · exact ok10_6
  · exact ok10_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok11_0 : sameGroup 11 0 = true := by decide +kernel
theorem ok11_1 : sameGroup 11 1 = true := by decide +kernel
theorem ok11_2 : sameGroup 11 2 = true := by decide +kernel
theorem ok11_3 : sameGroup 11 3 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok11_4 : sameGroup 11 4 = true := by decide +kernel
theorem ok11_5 : sameGroup 11 5 = true := by decide +kernel
theorem ok11_6 : sameGroup 11 6 = true := by decide +kernel
theorem ok11_7 : sameGroup 11 7 = true := by decide +kernel
end
theorem row11 (g : Nat) (h : g < 8) : sameGroup 11 g = true := by
  have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok11_0
  · exact ok11_1
  · exact ok11_2
  · exact ok11_3
  · exact ok11_4
  · exact ok11_5
  · exact ok11_6
  · exact ok11_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok12_0 : sameGroup 12 0 = true := by decide +kernel
theorem ok12_1 : sameGroup 12 1 = true := by decide +kernel
theorem ok12_2 : sameGroup 12 2 = true := by decide +kernel
theorem ok12_3 : sameGroup 12 3 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok12_4 : sameGroup 12 4 = true := by decide +kernel
theorem ok12_5 : sameGroup 12 5 = true := by decide +kernel
theorem ok12_6 : sameGroup 12 6 = true := by decide +kernel
theorem ok12_7 : sameGroup 12 7 = true := by decide +kernel
end
theorem row12 (g : Nat) (h : g < 8) : sameGroup 12 g = true := by
  have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok12_0
  · exact ok12_1
  · exact ok12_2
  · exact ok12_3
  · exact ok12_4
  · exact ok12_5
  · exact ok12_6
  · exact ok12_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok13_0 : sameGroup 13 0 = true := by decide +kernel
theorem ok13_1 : sameGroup 13 1 = true := by decide +kernel
theorem ok13_2 : sameGroup 13 2 = true := by decide +kernel
theorem ok13_3 : sameGroup 13 3 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok13_4 : sameGroup 13 4 = true := by decide +kernel
theorem ok13_5 : sameGroup 13 5 = true := by decide +kernel
theorem ok13_6 : sameGroup 13 6 = true := by decide +kernel
theorem ok13_7 : sameGroup 13 7 = true := by decide +kernel
end
theorem row13 (g : Nat) (h : g < 8) : sameGroup 13 g = true := by
  have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok13_0
  · exact ok13_1
  · exact ok13_2
  · exact ok13_3
  · exact ok13_4
  · exact ok13_5
  · exact ok13_6
  · exact ok13_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok14_0 : sameGroup 14 0 = true := by decide +kernel
theorem ok14_1 : sameGroup 14 1 = true := by decide +kernel
theorem ok14_2 : sameGroup 14 2 = true := by decide +kernel
theorem ok14_3 : sameGroup 14 3 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok14_4 : sameGroup 14 4 = true := by decide +kernel
theorem ok14_5 : sameGroup 14 5 = true := by decide +kernel
theorem ok14_6 : sameGroup 14 6 = true := by decide +kernel
theorem ok14_7 : sameGroup 14 7 = true := by decide +kernel
end
theorem row14 (g : Nat) (h : g < 8) : sameGroup 14 g = true := by
  have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok14_0
  · exact ok14_1
  · exact ok14_2
  · exact ok14_3
  · exact ok14_4
  · exact ok14_5
  · exact ok14_6
  · exact ok14_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok15_0 : sameGroup 15 0 = true := by decide +kernel
theorem ok15_1 : sameGroup 15 1 = true := by decide +kernel
theorem ok15_2 : sameGroup 15 2 = true := by decide +kernel
theorem ok15_3 : sameGroup 15 3 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok15_4 : sameGroup 15 4 = true := by decide +kernel
theorem ok15_5 : sameGroup 15 5 = true := by decide +kernel
theorem ok15_6 : sameGroup 15 6 = true := by decide +kernel
theorem ok15_7 : sameGroup 15 7 = true := by decide +kernel
end
theorem row15 (g : Nat) (h : g < 8) : sameGroup 15 g = true := by
  have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok15_0
  · exact ok15_1
  · exact ok15_2
  · exact ok15_3
  · exact ok15_4
  · exact ok15_5
  · exact ok15_6
  · exact ok15_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok16_0 : sameGroup 16 0 = true := by decide +kernel
theorem ok16_1 : sameGroup 16 1 = true := by decide +kernel
theorem ok16_2 : sameGroup 16 2 = true := by decide +kernel
theorem ok16_3 : sameGroup 16 3 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok16_4 : sameGroup 16 4 = true := by decide +kernel
theorem ok16_5 : sameGroup 16 5 = true := by decide +kernel
theorem ok16_6 : sameGroup 16 6 = true := by decide +kernel
theorem ok16_7 : sameGroup 16 7 = true := by decide +kernel
end
theorem row16 (g : Nat) (h : g < 8) : sameGroup 16 g = true := by
  have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok16_0
  · exact ok16_1
  · exact ok16_2
  · exact ok16_3
  · exact ok16_4
  · exact ok16_5
  · exact ok16_6
  · exact ok16_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok17_0 : sameGroup 17 0 = true := by decide +kernel
theorem ok17_1 : sameGroup 17 1 = true := by decide +kernel
theorem ok17_2 : sameGroup 17 2 = true := by decide +kernel
theorem ok17_3 : sameGroup 17 3 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok17_4 : sameGroup 17 4 = true := by decide +kernel
theorem ok17_5 : sameGroup 17 5 = true := by decide +kernel
theorem ok17_6 : sameGroup 17 6 = true := by decide +kernel
theorem ok17_7 : sameGroup 17 7 = true := by decide +kernel
end
theorem row17 (g : Nat) (h : g < 8) : sameGroup 17 g = true := by
  have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok17_0
  · exact ok17_1
  · exact ok17_2
  · exact ok17_3
  · exact ok17_4
  · exact ok17_5
  · exact ok17_6
  · exact ok17_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok18_0 : sameGroup 18 0 = true := by decide +kernel
theorem ok18_1 : sameGroup 18 1 = true := by decide +kernel
theorem ok18_2 : sameGroup 18 2 = true := by decide +kernel
theorem ok18_3 : sameGroup 18 3 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok18_4 : sameGroup 18 4 = true := by decide +kernel
theorem ok18_5 : sameGroup 18 5 = true := by decide +kernel
theorem ok18_6 : sameGroup 18 6 = true := by decide +kernel
theorem ok18_7 : sameGroup 18 7 = true := by decide +kernel
end
theorem row18 (g : Nat) (h : g < 8) : sameGroup 18 g = true := by
  have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok18_0
  · exact ok18_1
  · exact ok18_2
  · exact ok18_3
  · exact ok18_4
  · exact ok18_5
  · exact ok18_6
  · exact ok18_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok19_0 : sameGroup 19 0 = true := by decide +kernel
theorem ok19_1 : sameGroup 19 1 = true := by decide +kernel
theorem ok19_2 : sameGroup 19 2 = true := by decide +kernel
theorem ok19_3 : sameGroup 19 3 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok19_4 : sameGroup 19 4 = true := by decide +kernel
theorem ok19_5 : sameGroup 19 5 = true := by decide +kernel
theorem ok19_6 : sameGroup 19 6 = true := by decide +kernel
theorem ok19_7 : sameGroup 19 7 = true := by decide +kernel
end
theorem row19 (g : Nat) (h : g < 8) : sameGroup 19 g = true := by
  have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok19_0
  · exact ok19_1
  · exact ok19_2
  · exact ok19_3
  · exact ok19_4
  · exact ok19_5
  · exact ok19_6
  · exact ok19_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok20_0 : sameGroup 20 0 = true := by decide +kernel
theorem ok20_1 : sameGroup 20 1 = true := by decide +kernel
theorem ok20_2 : sameGroup 20 2 = true := by decide +kernel
theorem ok20_3 : sameGroup 20 3 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok20_4 : sameGroup 20 4 = true := by decide +kernel
theorem ok20_5 : sameGroup 20 5 = true := by decide +kernel
theorem ok20_6 : sameGroup 20 6 = true := by decide +kernel
theorem ok20_7 : sameGroup 20 7 = true := by decide +kernel
end
theorem row20 (g : Nat) (h : g < 8) : sameGroup 20 g = true := by
  have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok20_0
  · exact ok20_1
  · exact ok20_2
  · exact ok20_3
  · exact ok20_4
  · exact ok20_5
  · exact ok20_6
  · exact ok20_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok21_0 : sameGroup 21 0 = true := by decide +kernel
theorem ok21_1 : sameGroup 21 1 = true := by decide +kernel
theorem ok21_2 : sameGroup 21 2 = true := by decide +kernel
theorem ok21_3 : sameGroup 21 3 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok21_4 : sameGroup 21 4 = true := by decide +kernel
theorem ok21_5 : sameGroup 21 5 = true := by decide +kernel
theorem ok21_6 : sameGroup 21 6 = true := by decide +kernel
theorem ok21_7 : sameGroup 21 7 = true := by decide +kernel
end
theorem row21 (g : Nat) (h : g < 8) : sameGroup 21 g = true := by
  have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok21_0
  · exact ok21_1
  · exact ok21_2
  · exact ok21_3
  · exact ok21_4
  · exact ok21_5
  · exact ok21_6
  · exact ok21_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok22_0 : sameGroup 22 0 = true := by decide +kernel
theorem ok22_1 : sameGroup 22 1 = true := by decide +kernel
theorem ok22_2 : sameGroup 22 2 = true := by decide +kernel
theorem ok22_3 : sameGroup 22 3 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok22_4 : sameGroup 22 4 = true := by decide +kernel
theorem ok22_5 : sameGroup 22 5 = true := by decide +kernel
theorem ok22_6 : sameGroup 22 6 = true := by decide +kernel
theorem ok22_7 : sameGroup 22 7 = true := by decide +kernel
end
theorem row22 (g : Nat) (h : g < 8) : sameGroup 22 g = true := by
  have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok22_0
  · exact ok22_1
  · exact ok22_2
  · exact ok22_3
  · exact ok22_4
  · exact ok22_5
  · exact ok22_6
  · exact ok22_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok23_0 : sameGroup 23 0 = true := by decide +kernel
theorem ok23_1 : sameGroup 23 1 = true := by decide +kernel
theorem ok23_2 : sameGroup 23 2 = true := by decide +kernel
theorem ok23_3 : sameGroup 23 3 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok23_4 : sameGroup 23 4 = true := by decide +kernel
theorem ok23_5 : sameGroup 23 5 = true := by decide +kernel
theorem ok23_6 : sameGroup 23 6 = true := by decide +kernel
theorem ok23_7 : sameGroup 23 7 = true := by decide +kernel
end
theorem row23 (g : Nat) (h : g < 8) : sameGroup 23 g = true := by
  have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok23_0
  · exact ok23_1
  · exact ok23_2
  · exact ok23_3
  · exact ok23_4
  · exact ok23_5
  · exact ok23_6
  · exact ok23_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok24_0 : sameGroup 24 0 = true := by decide +kernel
theorem ok24_1 : sameGroup 24 1 = true := by decide +kernel
theorem ok24_2 : sameGroup 24 2 = true := by decide +kernel
theorem ok24_3 : sameGroup 24 3 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok24_4 : sameGroup 24 4 = true := by decide +kernel
theorem ok24_5 : sameGroup 24 5 = true := by decide +kernel
theorem ok24_6 : sameGroup 24 6 = true := by decide +kernel
theorem ok24_7 : sameGroup 24 7 = true := by decide +kernel
end
theorem row24 (g : Nat) (h : g < 8) : sameGroup 24 g = true := by
  have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok24_0
  · exact ok24_1
  · exact ok24_2
  · exact ok24_3
  · exact ok24_4
  · exact ok24_5
  · exact ok24_6
  · exact ok24_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok25_0 : sameGroup 25 0 = true := by decide +kernel
theorem ok25_1 : sameGroup 25 1 = true := by decide +kernel
theorem ok25_2 : sameGroup 25 2 = true := by decide +kernel
theorem ok25_3 : sameGroup 25 3 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok25_4 : sameGroup 25 4 = true := by decide +kernel
theorem ok25_5 : sameGroup 25 5 = true := by decide +kernel
theorem ok25_6 : sameGroup 25 6 = true := by decide +kernel
theorem ok25_7 : sameGroup 25 7 = true := by decide +kernel
end
theorem row25 (g : Nat) (h : g < 8) : sameGroup 25 g = true := by
  have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok25_0
  · exact ok25_1
  · exact ok25_2
  · exact ok25_3
  · exact ok25_4
  · exact ok25_5
  · exact ok25_6
  · exact ok25_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok26_0 : sameGroup 26 0 = true := by decide +kernel
theorem ok26_1 : sameGroup 26 1 = true := by decide +kernel
theorem ok26_2 : sameGroup 26 2 = true := by decide +kernel
theorem ok26_3 : sameGroup 26 3 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok26_4 : sameGroup 26 4 = true := by decide +kernel
theorem ok26_5 : sameGroup 26 5 = true := by decide +kernel
theorem ok26_6 : sameGroup 26 6 = true := by decide +kernel
theorem ok26_7 : sameGroup 26 7 = true := by decide +kernel
end
theorem row26 (g : Nat) (h : g < 8) : sameGroup 26 g = true := by
  have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok26_0
  · exact ok26_1
  · exact ok26_2
  · exact ok26_3
  · exact ok26_4
  · exact ok26_5
  · exact ok26_6
  · exact ok26_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok27_0 : sameGroup 27 0 = true := by decide +kernel
theorem ok27_1 : sameGroup 27 1 = true := by decide +kernel
theorem ok27_2 : sameGroup 27 2 = true := by decide +kernel
theorem ok27_3 : sameGroup 27 3 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok27_4 : sameGroup 27 4 = true := by decide +kernel
theorem ok27_5 : sameGroup 27 5 = true := by decide +kernel
theorem ok27_6 : sameGroup 27 6 = true := by decide +kernel
theorem ok27_7 : sameGroup 27 7 = true := by decide +kernel
end
theorem row27 (g : Nat) (h : g < 8) : sameGroup 27 g = true := by
  have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok27_0
  · exact ok27_1
  · exact ok27_2
  · exact ok27_3
  · exact ok27_4
  · exact ok27_5
  · exact ok27_6
  · exact ok27_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok28_0 : sameGroup 28 0 = true := by decide +kernel
theorem ok28_1 : sameGroup 28 1 = true := by decide +kernel
theorem ok28_2 : sameGroup 28 2 = true := by decide +kernel
theorem ok28_3 : sameGroup 28 3 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok28_4 : sameGroup 28 4 = true := by decide +kernel
theorem ok28_5 : sameGroup 28 5 = true := by decide +kernel
theorem ok28_6 : sameGroup 28 6 = true := by decide +kernel
theorem ok28_7 : sameGroup 28 7 = true := by decide +kernel
end
theorem row28 (g : Nat) (h : g < 8) : sameGroup 28 g = true := by
  have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok28_0
  · exact ok28_1
  · exact ok28_2
  · exact ok28_3
  · exact ok28_4
  · exact ok28_5
  · exact ok28_6
  · exact ok28_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok29_0 : sameGroup 29 0 = true := by decide +kernel
theorem ok29_1 : sameGroup 29 1 = true := by decide +kernel
theorem ok29_2 : sameGroup 29 2 = true := by decide +kernel
theorem ok29_3 : sameGroup 29 3 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok29_4 : sameGroup 29 4 = true := by decide +kernel
theorem ok29_5 : sameGroup 29 5 = true := by decide +kernel
theorem ok29_6 : sameGroup 29 6 = true := by decide +kernel
theorem ok29_7 : sameGroup 29 7 = true := by decide +kernel
end
theorem row29 (g : Nat) (h : g < 8) : sameGroup 29 g = true := by
  have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok29_0
  · exact ok29_1
  · exact ok29_2
  · exact ok29_3
  · exact ok29_4
  · exact ok29_5
  · exact ok29_6
  · exact ok29_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok30_0 : sameGroup 30 0 = true := by decide +kernel
theorem ok30_1 : sameGroup 30 1 = true := by decide +kernel
theorem ok30_2 : sameGroup 30 2 = true := by decide +kernel
theorem ok30_3 : sameGroup 30 3 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok30_4 : sameGroup 30 4 = true := by decide +kernel
theorem ok30_5 : sameGroup 30 5 = true := by decide +kernel
theorem ok30_6 : sameGroup 30 6 = true := by decide +kernel
theorem ok30_7 : sameGroup 30 7 = true := by decide +kernel
end
theorem row30 (g : Nat) (h : g < 8) : sameGroup 30 g = true := by
  have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok30_0
  · exact ok30_1
  · exact ok30_2
  · exact ok30_3
  · exact ok30_4
  · exact ok30_5
  · exact ok30_6
  · exact ok30_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok31_0 : sameGroup 31 0 = true := by decide +kernel
theorem ok31_1 : sameGroup 31 1 = true := by decide +kernel
theorem ok31_2 : sameGroup 31 2 = true := by decide +kernel
theorem ok31_3 : sameGroup 31 3 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok31_4 : sameGroup 31 4 = true := by decide +kernel
theorem ok31_5 : sameGroup 31 5 = true := by decide +kernel
theorem ok31_6 : sameGroup 31 6 = true := by decide +kernel
theorem ok31_7 : sameGroup 31 7 = true := by decide +kernel
end
theorem row31 (g : Nat) (h : g < 8) : sameGroup 31 g = true := by
  have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok31_0
  · exact ok31_1
  · exact ok31_2
  · exact ok31_3
  · exact ok31_4
  · exact ok31_5
  · exact ok31_6
  · exact ok31_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok32_0 : sameGroup 32 0 = true := by decide +kernel
theorem ok32_1 : sameGroup 32 1 = true := by decide +kernel
theorem ok32_2 : sameGroup 32 2 = true := by decide +kernel
theorem ok32_3 : sameGroup 32 3 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem ok32_4 : sameGroup 32 4 = true := by decide +kernel
theorem ok32_5 : sameGroup 32 5 = true := by decide +kernel
theorem ok32_6 : sameGroup 32 6 = true := by decide +kernel
theorem ok32_7 : sameGroup 32 7 = true := by decide +kernel
end
theorem row32 (g : Nat) (h : g < 8) : sameGroup 32 g = true := by
  have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok32_0
  · exact ok32_1
  · exact ok32_2
  · exact ok32_3
  · exact ok32_4
  · exact ok32_5
  · exact ok32_6
  · exact ok32_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem closed (w g : Nat) (lo : 7 ≤ w) (hi : w ≤ 32) (hg : g < 8) :
    sameGroup w g = true := by
  have : w = 7 ∨ w = 8 ∨ w = 9 ∨ w = 10 ∨ w = 11 ∨ w = 12 ∨ w = 13 ∨ w = 14 ∨ w = 15 ∨ w = 16 ∨ w = 17 ∨ w = 18 ∨ w = 19 ∨ w = 20 ∨ w = 21 ∨ w = 22 ∨ w = 23 ∨ w = 24 ∨ w = 25 ∨ w = 26 ∨ w = 27 ∨ w = 28 ∨ w = 29 ∨ w = 30 ∨ w = 31 ∨ w = 32 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row7 g hg
  · exact row8 g hg
  · exact row9 g hg
  · exact row10 g hg
  · exact row11 g hg
  · exact row12 g hg
  · exact row13 g hg
  · exact row14 g hg
  · exact row15 g hg
  · exact row16 g hg
  · exact row17 g hg
  · exact row18 g hg
  · exact row19 g hg
  · exact row20 g hg
  · exact row21 g hg
  · exact row22 g hg
  · exact row23 g hg
  · exact row24 g hg
  · exact row25 g hg
  · exact row26 g hg
  · exact row27 g hg
  · exact row28 g hg
  · exact row29 g hg
  · exact row30 g hg
  · exact row31 g hg
  · exact row32 g hg

theorem exactInputs (g : Nat) (hg : g < 8) :
    movesAll.getD g [] = GD.getD g [] ∧
    masksAll.getD g [] = packGroup ILB (groupCodes g) (GD.getD g []) := by
  have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨moves0.2, ?_⟩
    change masks0.1 = _
    rw [masks0.2, realIll.2, realCodes.2, moves0.2]
    all_goals rfl
  · refine ⟨moves1.2, ?_⟩
    change masks1.1 = _
    rw [masks1.2, realIll.2, realCodes.2, moves1.2]
    all_goals rfl
  · refine ⟨moves2.2, ?_⟩
    change masks2.1 = _
    rw [masks2.2, realIll.2, realCodes.2, moves2.2]
    all_goals rfl
  · refine ⟨moves3.2, ?_⟩
    change masks3.1 = _
    rw [masks3.2, realIll.2, realCodes.2, moves3.2]
    all_goals rfl
  · refine ⟨moves4.2, ?_⟩
    change masks4.1 = _
    rw [masks4.2, realIll.2, realCodes.2, moves4.2]
    all_goals rfl
  · refine ⟨moves5.2, ?_⟩
    change masks5.1 = _
    rw [masks5.2, realIll.2, realCodes.2, moves5.2]
    all_goals rfl
  · refine ⟨moves6.2, ?_⟩
    change masks6.1 = _
    rw [masks6.2, realIll.2, realCodes.2, moves6.2]
    all_goals rfl
  · refine ⟨moves7.2, ?_⟩
    change masks7.1 = _
    rw [masks7.2, realIll.2, realCodes.2, moves7.2]
    all_goals rfl

theorem fixed (w g : Nat) (lo : 7 ≤ w) (hi : w ≤ 32) (hg : g < 8) :
    groupStep w (neighbors w) (mkTr INSL) CONST EAC shifted
      (packGroup ILB (groupCodes g) (GD.getD g [])) (GD.getD g []) =
      (atLayer w).getD g [] := by
  have eq := closed w g lo hi hg
  unfold sameGroup at eq
  have e := beq_iff_eq.mp eq
  unfold fullStep at e
  obtain ⟨hm, hp⟩ := exactInputs g hg
  rw [hp, hm, cC.2, cE.2, cS.2, realIns.2, realCodes.2] at e
  exact e

end KU


/-! # Closed-form mask lemmas for the upper-bound checker (Math Bot)
Repunits, products with repunits (a pattern repeated with a fixed stride) and interval masks. -/

namespace OMA.KQK.UF

open _root_.UF (rpr imask)

theorem testBit_one_eq (i : ℕ) : (1 : ℕ).testBit i = decide (i = 0) := by
  cases i <;> simp [Nat.testBit_succ]

/-- x * rpr s k repeats the s-bit pattern x, k times -/
theorem testBit_mul_rpr {s x : ℕ} (hs : 0 < s) (hx : x < 2 ^ s) :
    ∀ k i, (x * rpr s k).testBit i = (decide (i / s < k) && x.testBit (i % s))
  | 0, i => by simp [rpr]
  | k+1, i => by
    have e : x * rpr s (k+1) = 2 ^ s * (x * rpr s k) + x := by
      have : rpr s (k+1) = 2 ^ s * rpr s k + 1 := by
        show (rpr s k <<< s) ||| 1 = _
        have h1 : (1 : ℕ) < 2 ^ s := Nat.one_lt_two_pow (by omega)
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow_mul_add _ h1, testBit_one_eq]
        by_cases hj : j < s
        · rw [if_pos hj]; simp [show ¬ s ≤ j by omega]
        · rw [if_neg hj]; simp [show j ≠ 0 by omega, show s ≤ j by omega]
      rw [this]; ring
    rw [e, Nat.testBit_two_pow_mul_add _ hx, testBit_mul_rpr hs hx k]
    rcases Nat.lt_or_ge i s with h | h
    · rw [if_pos h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; simp
    · rw [if_neg (by omega)]
      have h1 : i / s = (i - s) / s + 1 := Nat.div_eq_sub_div hs h
      have h2 : i % s = (i - s) % s := Nat.mod_eq_sub_mod h
      rw [h1, h2]
      cases x.testBit ((i - s) % s) <;> simp

/-- the repunit itself -/
theorem testBit_rpr {s : ℕ} (hs : 0 < s) (k i : ℕ) :
    (rpr s k).testBit i = (decide (i / s < k) && decide (i % s = 0)) := by
  have h1 : (1 : ℕ) < 2 ^ s := Nat.one_lt_two_pow (by omega)
  have := testBit_mul_rpr hs h1 k i
  rw [Nat.one_mul] at this
  rw [this, testBit_one_eq]

theorem testBit_imask {a b : ℕ} (hab : a ≤ b) (i : ℕ) :
    (imask a b).testBit i = (decide (a ≤ i) && decide (i < b)) := by
  unfold imask
  rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one,
    Nat.testBit_two_pow_sub_one]
  by_cases h1 : i < a <;> by_cases h2 : i < b <;> simp [h1, h2] <;> omega

theorem imask_lt {a b : ℕ} (hab : a ≤ b) : imask a b < 2 ^ b := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_imask hab]; simp; omega


lemma testBit_repeat {s a k x y v : ℕ} (hy : y < s) (hv : v < 2 ^ s) :
    ((v * rpr s k) <<< (s * a)).testBit (s * x + y) = true ↔
      a ≤ x ∧ x < a + k ∧ v.testBit y = true := by
  have hs : 0 < s := by omega
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  by_cases h : a ≤ x
  · have hax := Nat.mul_le_mul_left s h
    have e : s * x + y - s * a = y + s * (x-a) := by
      rw [Nat.mul_sub]; omega
    rw [e, testBit_mul_rpr hs hv, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt hy,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy, Bool.and_eq_true, decide_eq_true_eq]
    rw [and_iff_right (by omega : s * a ≤ s * x + y), and_iff_right h]
    exact and_congr_left' (by omega)
  · have : s * (x + 1) ≤ s * a := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega

theorem testBit_sbox {a b d e x y : ℕ} (hy : y < 19) (he : e < 19) :
    (_root_.UF.sbox a b d e).testBit (19 * x + y) = true ↔
      a ≤ x ∧ x ≤ b ∧ d ≤ y ∧ y ≤ e := by
  unfold _root_.UF.sbox
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hl : imask d (e+1) < 2^19 :=
      (imask_lt (by omega : d ≤ e+1)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [testBit_repeat hy hl, testBit_imask (by omega : d ≤ e+1)]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff]
    omega

lemma imask_translate {d e : ℕ} (h : d ≤ e) (k : ℕ) :
    imask (k+d) (k+e) = imask d e <<< k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_imask (by omega : k+d ≤ k+e), Nat.testBit_shiftLeft, testBit_imask h]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem testBit_box {a b d e x y j : ℕ} (hy : y < 19) (hj : j < 384)
    (ha : a < 19) (he : e < 19) :
    (_root_.UF.box a b d e).testBit (384 * (19*x + y) + j) = true ↔
      a ≤ x ∧ x ≤ b ∧ d ≤ y ∧ y ≤ e := by
  unfold _root_.UF.box
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have he' : 384*(e+1) ≤ 7296 := by omega
    have hde : 384*d ≤ 384*(e+1) := by omega
    have hl : imask (384*d) (384*(e+1)) < 2^7296 :=
      (imask_lt hde).trans_le (Nat.pow_le_pow_right (by decide) he')
    have eq : _root_.UF.ROWS (19*a+d) (19*a+e+1) =
        imask (384*d) (384*(e+1)) <<< (7296*a) := by
      unfold _root_.UF.ROWS
      rw [show 384*min (19*a+d) 361 = 7296*a + 384*d by omega,
        show 384*min (19*a+e+1) 361 = 7296*a + 384*(e+1) by omega]
      exact imask_translate hde _
    rw [eq, Nat.shiftLeft_eq, mul_right_comm, ← Nat.shiftLeft_eq,
      show 384*(19*x+y)+j = 7296*x+(384*y+j) by omega,
      testBit_repeat (by omega : 384*y+j < 7296) hl, testBit_imask hde]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff]
    omega

end OMA.KQK.UF

/-!
# Upper bound: abstract table soundness (Math Bot)

A table F : Code -> V -> V -> Option Int over states (edge code of Black, p = W - B, q = Q - B)
certifies, for every board n and every real position mapped to a finite entry f, a forced mate
within 2 e + f White moves, where e is Black's true distance to the nearest edge. The edge code
caps both e and the four side offsets above e at 3, as in UC.codes; the
change of e under a Black step is exact, Black's board test is exact, and White's targets use
proven lower bounds on the side distances (boards n >= 18).
The certificate condition SpecW is local (one White move, all Black replies).
-/

namespace OMA.KQK.UpperSound2

open OMA.S_oeis_a225551


structure Code where
  E : ℤ
  oL : ℤ
  oR : ℤ
  oD : ℤ
  oU : ℤ
deriving DecidableEq

def eT (n : ℕ) (bk : V) : ℤ := min (min bk.1 ((n : ℤ) - 1 - bk.1)) (min bk.2 ((n : ℤ) - 1 - bk.2))

def code (n : ℕ) (bk : V) : Code :=
  ⟨min (eT n bk) 3, min (bk.1 - eT n bk) 3, min ((n : ℤ) - 1 - bk.1 - eT n bk) 3,
    min (bk.2 - eT n bk) 3, min ((n : ℤ) - 1 - bk.2 - eT n bk) 3⟩

/-- proven lower bound on a side distance, using the opposite side when it is known exactly
(opposite sides sum to n - 1 >= 17) -/
def lo (E o oOpp : ℤ) : ℤ := if E < 3 ∧ oOpp < 3 then max (E + o) (17 - (E + oOpp)) else E + o

/-- White target squares that are surely on the board -/
def OnW (c : Code) (u : V) : Prop :=
  -lo c.E c.oL c.oR ≤ u.1 ∧ u.1 ≤ lo c.E c.oR c.oL ∧ -lo c.E c.oD c.oU ≤ u.2 ∧ u.2 ≤ lo c.E c.oU c.oD

/-- Black unit steps on the board -/
def OnBk (c : Code) (r : V) : Prop :=
  (r.1 = -1 → ¬ (c.E = 0 ∧ c.oL = 0)) ∧ (r.1 = 1 → ¬ (c.E = 0 ∧ c.oR = 0)) ∧
  (r.2 = -1 → ¬ (c.E = 0 ∧ c.oD = 0)) ∧ (r.2 = 1 → ¬ (c.E = 0 ∧ c.oU = 0))

def Small (m : ℤ) (u : V) : Prop :=
  -m ≤ u.1 ∧ u.1 ≤ m ∧ -m ≤ u.2 ∧ u.2 ≤ m

/-- exact change of e under a Black step r -/
def dE (c : Code) (r : V) : ℤ := min (min (c.oL + r.1) (c.oR - r.1)) (min (c.oD + r.2) (c.oU - r.2))

def stepO (o δ Δ o' : ℤ) : Prop :=
  (o < 3 ∧ o' = min (o + δ - Δ) 3) ∨ (3 ≤ o ∧ min (3 + δ - Δ) 3 ≤ o' ∧ o' ≤ 3)

def stepE (E Δ E' : ℤ) : Prop :=
  (E < 3 ∧ E' = min (E + Δ) 3) ∨ (3 ≤ E ∧ (E' = 3 ∨ (Δ = -1 ∧ E' = 2)))

def CodeStep (c : Code) (r : V) (c' : Code) : Prop :=
  stepE c.E (dE c r) c'.E ∧ stepO c.oL r.1 (dE c r) c'.oL ∧ stepO c.oR (-r.1) (dE c r) c'.oR ∧
  stepO c.oD r.2 (dE c r) c'.oD ∧ stepO c.oU (-r.2) (dE c r) c'.oU

def O : V := (0, 0)

/-- Black king move in relative coordinates (Black at the origin). -/
def ABMove (c : Code) (p q r : V) : Prop :=
  OnBk c r ∧ KAdj O r ∧ r ≠ p ∧ ¬ KAdj r p ∧ (r = q ∨ ¬ Attacked p q r)

/-- White move in relative coordinates. -/
def AWMove (c : Code) (p q p' q' : V) : Prop :=
  (q' = q ∧ OnW c p' ∧ KAdj p p' ∧ p' ≠ q ∧ p' ≠ O ∧ ¬ KAdj p' O) ∨
  (p' = p ∧ OnW c q' ∧ q' ≠ p ∧ q' ≠ O ∧ Reach (fun s => s = p ∨ s = O) q q')

def BlackOK (F : Code → V → V → Option ℤ) (c : Code) (p q : V) (g : ℤ) : Prop :=
  (Attacked p q O ∨ ∃ r, ABMove c p q r) ∧
  ∀ r, ABMove c p q r → r ≠ q ∧ ∀ c', CodeStep c r c' →
    ∃ f', F c' (p - r) (q - r) = some f' ∧ f' + 2 * dE c r ≤ g

def SpecW (F : Code → V → V → Option ℤ) (c : Code) (p q : V) (f : ℤ) : Prop :=
  1 ≤ 2 * c.E + f ∧ ∃ p' q', AWMove c p q p' q' ∧ Small 8 p' ∧ Small 8 q' ∧ BlackOK F c p' q' (f - 1)


-- translation invariance

lemma kadj_trans (t a b : V) : KAdj (t + a) (t + b) ↔ KAdj a b := by
  unfold KAdj
  simp only [Prod.fst_add, Prod.snd_add, ne_eq, add_right_inj, add_sub_add_left_eq_sub]

lemma slide_trans (t a b : V) (blk : V → Prop) :
    Slide blk (t + a) (t + b) ↔ Slide (fun s => blk (t + s)) a b := by
  unfold Slide
  constructor
  · rintro ⟨d, hd, k, hk, he, hfree⟩
    refine ⟨d, hd, k, hk, ?_, ?_⟩
    · simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at he ⊢
      constructor <;> linarith [he.1, he.2]
    · intro j hj1 hj2 hb
      apply hfree j hj1 hj2
      convert hb using 1
      simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add]
      constructor <;> ring
  · rintro ⟨d, hd, k, hk, he, hfree⟩
    refine ⟨d, hd, k, hk, ?_, ?_⟩
    · simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at he ⊢
      constructor <;> linarith [he.1, he.2]
    · intro j hj1 hj2 hb
      apply hfree j hj1 hj2
      convert hb using 1
      simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add]
      constructor <;> ring

lemma attacked_trans (t p q r : V) : Attacked (t + p) (t + q) (t + r) ↔ Attacked p q r := by
  unfold Attacked Reach
  rw [slide_trans]
  have : (fun s => t + s = t + p) = (fun s => s = p) := by
    funext s; simp
  rw [this]

lemma add_O (t : V) : t + O = t := by simp [O]

lemma reach2_trans (t p q q' : V) :
    Reach (fun s => s = t + p ∨ s = t) (t + q) (t + q') ↔
      Reach (fun s => s = p ∨ s = O) q q' := by
  unfold Reach
  rw [slide_trans]
  have : (fun s => t + s = t + p ∨ t + s = t) = (fun s => s = p ∨ s = O) := by
    funext s
    have : t + s = t ↔ s = O := by
      constructor
      · intro h; have h2 := congrArg (fun z => z - t) h; simp at h2; rw [h2]; rfl
      · intro h; rw [h, add_O]
    simp [this]
  rw [this]

-- board tests through the edge code

lemma lo_le {e s t : ℤ} (hs : e ≤ s) (ht : e ≤ t) (hst : 17 ≤ s + t) (he : 0 ≤ e) :
    lo (min e 3) (min (s - e) 3) (min (t - e) 3) ≤ s := by
  unfold lo; split_ifs <;> omega

lemma eT_facts {n : ℕ} {bk : V} (hb : OnBoard n bk) :
    0 ≤ eT n bk ∧ eT n bk ≤ bk.1 ∧ eT n bk ≤ (n : ℤ) - 1 - bk.1 ∧ eT n bk ≤ bk.2 ∧
      eT n bk ≤ (n : ℤ) - 1 - bk.2 := by
  unfold OnBoard at hb; unfold eT; omega

lemma onW_onBoard {n : ℕ} {bk u : V} (hn : 18 ≤ n) (hb : OnBoard n bk) (hu : OnW (code n bk) u) :
    OnBoard n (bk + u) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := eT_facts hb
  have a1 := lo_le h1 h2 (by omega) h0
  have a2 := lo_le h2 h1 (by omega) h0
  have a3 := lo_le h3 h4 (by omega) h0
  have a4 := lo_le h4 h3 (by omega) h0
  unfold OnBoard at hb ⊢
  unfold OnW code at hu
  dsimp only at hu
  simp only [Prod.fst_add, Prod.snd_add]
  omega

lemma onBk_iff {n : ℕ} {bk r : V} (hb : OnBoard n bk) (hr : Small 1 r) :
    OnBoard n (bk + r) ↔ OnBk (code n bk) r := by
  unfold OnBoard at hb ⊢
  obtain ⟨h0, h1, h2, h3, h4⟩ := eT_facts ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2⟩
  unfold OnBk code Small at *
  dsimp only
  simp only [Prod.fst_add, Prod.snd_add]
  have : eT n bk = 0 ∨ 1 ≤ eT n bk := by omega
  constructor
  · intro h; refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hr' hc <;> omega
  · intro h
    obtain ⟨g1, g2, g3, g4⟩ := h
    have q1 : eT n bk = 0 → bk.1 = 0 → r.1 ≠ -1 := fun a b c => g1 c (by omega)
    have q2 : eT n bk = 0 → (n : ℤ) - 1 - bk.1 = 0 → r.1 ≠ 1 := fun a b c => g2 c (by omega)
    have q3 : eT n bk = 0 → bk.2 = 0 → r.2 ≠ -1 := fun a b c => g3 c (by omega)
    have q4 : eT n bk = 0 → (n : ℤ) - 1 - bk.2 = 0 → r.2 ≠ 1 := fun a b c => g4 c (by omega)
    have : bk.1 = 0 → eT n bk = 0 := by intro h; omega
    have : (n : ℤ) - 1 - bk.1 = 0 → eT n bk = 0 := by intro h; omega
    have : bk.2 = 0 → eT n bk = 0 := by intro h; omega
    have : (n : ℤ) - 1 - bk.2 = 0 → eT n bk = 0 := by intro h; omega
    omega

lemma kadj_small1 {a b : V} (h : KAdj a b) : Small 1 (b - a) := by
  unfold KAdj at h
  obtain ⟨_, h1, h2⟩ := h
  unfold Small
  have := abs_le.mp h1; have := abs_le.mp h2
  simp only [Prod.fst_sub, Prod.snd_sub]
  omega

lemma min4_cap (a b c d x z : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h0 : a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0) (hx : -1 ≤ x ∧ x ≤ 1)
    (hz : -1 ≤ z ∧ z ≤ 1) :
    min (min (a + x) (b - x)) (min (c + z) (d - z)) =
      min (min (min a 3 + x) (min b 3 - x)) (min (min c 3 + z) (min d 3 - z)) := by
  omega

lemma dE_exact {n : ℕ} {bk r : V} (hb : OnBoard n bk) (hr : Small 1 r) :
    eT n (bk + r) - eT n bk = dE (code n bk) r := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := eT_facts hb
  have hz : bk.1 - eT n bk = 0 ∨ (n : ℤ) - 1 - bk.1 - eT n bk = 0 ∨ bk.2 - eT n bk = 0 ∨
      (n : ℤ) - 1 - bk.2 - eT n bk = 0 := by unfold eT; omega
  unfold Small at hr
  have key := min4_cap _ _ _ _ r.1 r.2 (by omega) (by omega) (by omega) (by omega) hz
    (by omega) (by omega)
  unfold dE code
  dsimp only
  rw [← key]
  have e1 : eT n (bk + r) = min (min (bk.1 + r.1) ((n : ℤ) - 1 - (bk.1 + r.1)))
      (min (bk.2 + r.2) ((n : ℤ) - 1 - (bk.2 + r.2))) := by
    unfold eT; simp only [Prod.fst_add, Prod.snd_add]
  rw [e1]
  generalize eT n bk = e at *
  rw [← min_sub_sub_right, ← min_sub_sub_right, ← min_sub_sub_right]
  have a1 : bk.1 + r.1 - e = bk.1 - e + r.1 := by ring
  have a2 : (n:ℤ) - 1 - (bk.1 + r.1) - e = (n:ℤ) - 1 - bk.1 - e - r.1 := by ring
  have a3 : bk.2 + r.2 - e = bk.2 - e + r.2 := by ring
  have a4 : (n:ℤ) - 1 - (bk.2 + r.2) - e = (n:ℤ) - 1 - bk.2 - e - r.2 := by ring
  rw [a1, a2, a3, a4]

lemma code_step {n : ℕ} {bk r : V} (hb : OnBoard n bk) (hr : Small 1 r)
    (hb' : OnBoard n (bk + r)) : CodeStep (code n bk) r (code n (bk + r)) := by
  have hd := dE_exact hb hr
  obtain ⟨h0, h1, h2, h3, h4⟩ := eT_facts hb
  obtain ⟨g0, g1, g2, g3, g4⟩ := eT_facts hb'
  have hz : bk.1 - eT n bk = 0 ∨ (n : ℤ) - 1 - bk.1 - eT n bk = 0 ∨ bk.2 - eT n bk = 0 ∨
      (n : ℤ) - 1 - bk.2 - eT n bk = 0 := by unfold eT; omega
  have hz' : (bk + r).1 - eT n (bk + r) = 0 ∨ (n : ℤ) - 1 - (bk + r).1 - eT n (bk + r) = 0 ∨
      (bk + r).2 - eT n (bk + r) = 0 ∨ (n : ℤ) - 1 - (bk + r).2 - eT n (bk + r) = 0 := by
    unfold eT; omega
  unfold CodeStep
  rw [← hd]
  unfold stepO stepE code Small at *
  dsimp only
  simp only [Prod.fst_add, Prod.snd_add] at *
  generalize eT n bk = e at *
  generalize eT n (bk + r) = e' at *
  omega

lemma eT_ge {n : ℕ} {bk : V} : (code n bk).E ≤ eT n bk := by
  unfold code; dsimp only; omega

-- soundness

theorem sound (F : Code → V → V → Option ℤ)
    (hF : ∀ c p q f, F c p q = some f → SpecW F c p q f) :
    ∀ m : ℕ, ∀ (n : ℕ) (wk q bk : V) (f : ℤ), 18 ≤ n → OnBoard n bk →
      F (code n bk) (wk - bk) (q - bk) = some f → 2 * eT n bk + f ≤ m → Win n m wk q bk := by
  intro m
  induction m with
  | zero =>
    intro n wk q bk f _ _ hfe hm
    have h1 := (hF _ _ _ _ hfe).1
    have := @eT_ge n bk
    push_cast at hm
    omega
  | succ k ih =>
    intro n wk q bk f hn hb hfe hm
    obtain ⟨_, p', q', hmv, hp', hq', hblk, hall⟩ := hF _ _ _ _ hfe
    have ewk : wk = bk + (wk - bk) := by abel
    have eq : q = bk + (q - bk) := by abel
    have cancel : ∀ {x y : V}, bk + x = bk + y → x = y := fun h => add_left_cancel h
    have cancelO : ∀ {x : V}, bk + x = bk → x = O := by
      intro x h; apply cancel; rw [h, add_O]
    refine ⟨bk + p', bk + q', ?_, ?_, ?_⟩
    · -- White move
      rcases hmv with ⟨hqq, hon, hk, hne, hne0, hnk⟩ | ⟨hpp, hon, hne, hne0, hr⟩
      · left
        refine ⟨by rw [hqq]; exact eq.symm, onW_onBoard hn hb hon, ?_, ?_, ?_, ?_⟩
        · rw [ewk]; exact (kadj_trans bk _ _).2 hk
        · intro h; apply hne; rw [eq] at h; exact cancel h
        · intro h; exact hne0 (cancelO h)
        · intro h; apply hnk
          have h' : KAdj (bk + p') (bk + O) := by rwa [add_O]
          exact (kadj_trans bk _ _).1 h'
      · right
        refine ⟨by rw [hpp]; exact ewk.symm, onW_onBoard hn hb hon, ?_, ?_, ?_⟩
        · intro h; apply hne; rw [ewk] at h; exact cancel h
        · intro h; exact hne0 (cancelO h)
        · have := (reach2_trans bk (wk - bk) (q - bk) q').2 hr
          rw [← ewk, ← eq] at this
          exact this
    · -- not stalemate
      rcases hblk with ha | ⟨r, hr⟩
      · left
        have := (attacked_trans bk p' q' O).2 ha
        rwa [add_O] at this
      · right
        obtain ⟨hon, hkr, hrp, hnk, hcap⟩ := hr
        have hs1 : Small 1 r := by
          have h := kadj_small1 hkr
          have e : r - O = r := Prod.ext (by simp [O]) (by simp [O])
          rwa [e] at h
        refine ⟨bk + r, (onBk_iff hb hs1).2 hon, ?_, ?_, ?_, ?_⟩
        · have := (kadj_trans bk O r).2 hkr; rwa [add_O] at this
        · intro h; exact hrp (cancel h)
        · intro h; exact hnk ((kadj_trans bk _ _).1 h)
        · rcases hcap with h | h
          · left; rw [h]
          · right; intro h'; exact h ((attacked_trans bk _ _ _).1 h')
    · -- every reply
      intro b hbm
      obtain ⟨hbon, hkb, hbw, hnkb, hcap⟩ := hbm
      have ebr : b = bk + (b - bk) := by abel
      have hs1 : Small 1 (b - bk) := kadj_small1 hkb
      have habm : ABMove (code n bk) p' q' (b - bk) := by
        refine ⟨(onBk_iff hb hs1).1 (by rw [← ebr]; exact hbon), ?_, ?_, ?_, ?_⟩
        · have : KAdj (bk + O) (bk + (b - bk)) := by rw [add_O, ← ebr]; exact hkb
          exact (kadj_trans _ _ _).1 this
        · intro h; apply hbw; rw [ebr, h]
        · intro h; apply hnkb; rw [ebr]; exact (kadj_trans _ _ _).2 h
        · rcases hcap with h | h
          · left; rw [h]; abel
          · right; intro h'; apply h; rw [ebr]; exact (attacked_trans _ _ _ _).2 h'
      obtain ⟨hrq, hsucc⟩ := hall _ habm
      refine ⟨fun h => hrq (by rw [h]; abel), ?_⟩
      have hb' : OnBoard n (bk + (b - bk)) := by rw [← ebr]; exact hbon
      obtain ⟨f', hf', hle⟩ := hsucc _ (code_step hb hs1 hb')
      have hd := dE_exact hb hs1
      rw [← ebr] at hf' hd
      apply ih n (bk + p') (bk + q') b f' hn hbon
      · have e1 : bk + p' - b = p' - (b - bk) := by rw [ebr]; abel
        have e2 : bk + q' - b = q' - (b - bk) := by rw [ebr]; abel
        rw [e1, e2]; exact hf'
      · push_cast at hm ⊢
        omega

end OMA.KQK.UpperSound2

namespace OMA.KQK.Upper

open OMA.S_oeis_a225551

abbrev Edge := Int × Int × Int × Int × Int

-- N is the largest coordinate. Depth is distance to the nearest edge.
def depth (N x y : Int) := min (min x y) (min (N-x) (N-y))

def key (N x y : Int) : Edge :=
  let z := depth N x y
  (min z 5,min (x-z) 4,min (y-z) 4,min (N-x-z) 4,min (N-y-z) 4)

def sample (z s i j : Int) : Prop :=
  0 ≤ z ∧ z ≤ 6 ∧ 0 ≤ s ∧ s ≤ 14 ∧ (z ≤ 5 → min 14 (16-2*z) ≤ s) ∧
  0 ≤ i ∧ i ≤ s ∧ 0 ≤ j ∧ j ≤ s ∧ (i=0 ∨ j=0 ∨ i=s ∨ j=s)

def clip (i s : Int) :=
  if i < 6 then i else if s-i < 6 then min s 14 - (s-i) else 6

lemma clip_spec {i s : Int} (hi : 0 ≤ i) (hs : i ≤ s) :
    0 ≤ clip i s ∧ clip i s ≤ min s 14 ∧
    min i 6 = min (clip i s) 6 ∧ min (s-i) 6 = min (min s 14 - clip i s) 6 := by
  unfold clip
  split_ifs <;> omega

lemma shift_bound {i j u t : Int} (h : min i 6 = min j 6) (hu : -1 ≤ u)
    (ht : t ≤ 1) (hi : t ≤ i+u) : t ≤ j+u := by omega

lemma depth_shift {N x y z M u v c dx dy : Int}
    (hw : depth N (x+dx) (y+dy) - z ≤ 1)
    (h1 : min (x-z) 6 = min (u-c) 6) (h2 : min (y-z) 6 = min (v-c) 6)
    (h3 : min (N-x-z) 6 = min (M-u-c) 6) (h4 : min (N-y-z) 6 = min (M-v-c) 6)
    (hx : -1 ≤ dx ∧ dx ≤ 1) (hy : -1 ≤ dy ∧ dy ≤ 1) :
    depth N (x+dx) (y+dy) - z ≤ depth M (u+dx) (v+dy) - c := by
  let t := depth N (x+dx) (y+dy) - z
  have a : t ≤ x-z+dx ∧ t ≤ y-z+dy ∧ t ≤ N-x-z+(-dx) ∧ t ≤ N-y-z+(-dy) := by
    clear h1 h2 h3 h4
    unfold t depth
    omega
  have b := shift_bound h1 hx.1 hw a.1
  have d := shift_bound h2 hy.1 hw a.2.1
  have e := shift_bound h3 (u:=-dx) (by omega) hw a.2.2.1
  have f := shift_bound h4 (u:=-dy) (by omega) hw a.2.2.2
  clear h1 h2 h3 h4
  unfold depth at *
  omega

lemma step_depth {N x y z dx dy : Int} (hz : z = depth N x y)
    (hx : -1 ≤ dx ∧ dx ≤ 1) (hy : -1 ≤ dy ∧ dy ≤ 1) :
    -1 ≤ depth N (x+dx) (y+dy) - z ∧ depth N (x+dx) (y+dy) - z ≤ 1 := by
  unfold depth at *
  omega

lemma key_level {z c w r : Int} (h : min z 6 = min c 6) (hw : -1 ≤ w-z)
    (he : w-z = r-c) : (0 ≤ w ↔ 0 ≤ r) ∧ min w 5 = min r 5 := by omega

lemma key_side {x z u c w r d : Int}
    (h : min (x-z) 6 = min (u-c) 6)
    (hd : -1 ≤ d) (hw : w-z ≤ 1) (he : w-z = r-c) :
    min (x+d-w) 4 = min (u+d-r) 4 := by omega

lemma representative_step {N x y z M u v c dx dy : Int}
    (hz : z = depth N x y) (hc : c = depth M u v) (hzc : min z 6 = min c 6)
    (h1 : min (x-z) 6 = min (u-c) 6) (h2 : min (y-z) 6 = min (v-c) 6)
    (h3 : min (N-x-z) 6 = min (M-u-c) 6) (h4 : min (N-y-z) 6 = min (M-v-c) 6)
    (hx : -1 ≤ dx ∧ dx ≤ 1) (hy : -1 ≤ dy ∧ dy ≤ 1) :
    let w := depth N (x+dx) (y+dy)
    let r := depth M (u+dx) (v+dy)
    w-z = r-c ∧ (0 ≤ w ↔ 0 ≤ r) ∧ key N (x+dx) (y+dy) = key M (u+dx) (v+dy) := by
  have hw := step_depth hz hx hy
  have hr := step_depth hc hx hy
  have he : depth N (x+dx) (y+dy) - z = depth M (u+dx) (v+dy) - c := by
    exact le_antisymm (depth_shift hw.2 h1 h2 h3 h4 hx hy)
      (depth_shift hr.2 h1.symm h2.symm h3.symm h4.symm hx hy)
  have hl := key_level hzc hw.1 he
  refine ⟨he, hl.1, ?_⟩
  simp only [key, Prod.mk.injEq]
  rw [show N-(x+dx)=N-x+(-dx) by omega,show M-(u+dx)=M-u+(-dx) by omega,
      show N-(y+dy)=N-y+(-dy) by omega,show M-(v+dy)=M-v+(-dy) by omega]
  exact ⟨hl.2, key_side h1 hx.1 hw.2 he, key_side h2 hy.1 hw.2 he,
    key_side h3 (by omega) hw.2 he, key_side h4 (by omega) hw.2 he⟩

/-- Every real position has one finite sample that works simultaneously
    for all eight Black steps. The zero step recovers the initial key. -/
theorem edge_cover {n : Nat} (hn : 17 ≤ n) {x y : Int} (hb : OnBoard n (x,y)) :
    let N := (n : Int)-1
    ∃ c s i j, sample c s i j ∧
      ∀ dx dy : Int, -1 ≤ dx ∧ dx ≤ 1 → -1 ≤ dy ∧ dy ≤ 1 →
        let M := 2*c+s
        let w := depth N (x+dx) (y+dy)
        let r := depth M (c+i+dx) (c+j+dy)
        w - depth N x y = r-c ∧ (0 ≤ w ↔ 0 ≤ r) ∧
        key N (x+dx) (y+dy) = key M (c+i+dx) (c+j+dy) := by
  intro N
  let z := depth N x y
  let S := N-2*z
  let c := min z 6
  let s := min S 14
  let i := clip (x-z) S
  let j := clip (y-z) S
  simp only [OnBoard] at hb
  have hn' : 16 ≤ N := by unfold N; omega
  have hz : 0 ≤ z ∧ z ≤ x ∧ z ≤ y ∧ z ≤ N-x ∧ z ≤ N-y ∧
      (x=z ∨ y=z ∨ N-x=z ∨ N-y=z) := by
    unfold z depth N
    omega
  have hi : 0 ≤ i ∧ i ≤ s ∧ min (x-z) 6 = min i 6 ∧ min (N-x-z) 6 = min (s-i) 6 := by
    have h := clip_spec (i:=x-z) (s:=S) (by omega) (by unfold S; omega)
    rw [show N-x-z = S-(x-z) by unfold S; omega]
    exact h
  have hj : 0 ≤ j ∧ j ≤ s ∧ min (y-z) 6 = min j 6 ∧ min (N-y-z) 6 = min (s-j) 6 := by
    have h := clip_spec (i:=y-z) (s:=S) (by omega) (by unfold S; omega)
    rw [show N-y-z = S-(y-z) by unfold S; omega]
    exact h
  have hs : sample c s i j := by
    have hcs : c = min z 6 := rfl
    have hss : s = min (N-2*z) 14 := rfl
    unfold sample
    refine ⟨by omega,by omega,by omega,by omega,by omega,hi.1,hi.2.1,hj.1,hj.2.1,by omega⟩
  refine ⟨c,s,i,j,hs,?_⟩
  intro dx dy hx hy
  have hc : c = depth (2*c+s) (c+i) (c+j) := by
    clear hi hj hz
    unfold sample at hs
    unfold depth
    omega
  exact representative_step (z:=z) rfl hc (by unfold c; omega)
    (by rw [add_sub_cancel_left]; exact hi.2.2.1)
    (by rw [add_sub_cancel_left]; exact hj.2.2.1)
    (by rw [show 2*c+s-(c+i)-c = s-i by omega]; exact hi.2.2.2)
    (by rw [show 2*c+s-(c+j)-c = s-j by omega]; exact hj.2.2.2) hx hy

-- One-dimensional tests used by inside, can_place and may_step.
-- x and N-x are the two actual side distances. p and q are outward
-- coordinates of pieces already on the board (use 0 for an omitted queen).
def allowance (z a b p q : Int) :=
  let l := if z < 5 ∧ b < 4 then max (z+a) (16-z-b) else z+a
  max l (max p q)

lemma placement {N x z p q : Int} (hn : 16 ≤ N)
    (hz : 0 ≤ z) (hx : z ≤ x) (hy : z ≤ N-x) (hp : p ≤ x) (hq : q ≤ x) :
    allowance (min z 5) (min (x-z) 4) (min (N-x-z) 4) p q ≤ x := by
  dsimp only [allowance]
  split <;> omega

lemma inside_side {x z t : Int} (ht : t ≤ x)
    (hz : min z 5 < 5) (ha : min (x-z) 4 < 4) :
    t ≤ min z 5 + min (x-z) 4 := by omega

lemma may_step_side {x z d : Int} (hz : 0 ≤ z) (hx : z ≤ x)
    (hd : -1 ≤ d) :
    (0 ≤ x+d ↔ ¬ (d < 0 ∧ min z 5 = 0 ∧ min (x-z) 4 = 0)) := by omega

end OMA.KQK.Upper

namespace OMA.KQK.Upper

-- Equality up to a threshold, with the two tails kept distinct.
def same (k a b : Int) : Prop := a = b ∨ (k < a ∧ k < b) ∨ (a < -k ∧ b < -k)

def matchQ (k : Int) (p q : P) : Prop :=
  same k p.1 q.1 ∧ same k p.2 q.2 ∧
  same k (p.1-p.2) (q.1-q.2) ∧ same k (p.1+p.2) (q.1+q.2)

lemma matchQ.negX {k x y u v : Int} (h : matchQ k (x,y) (u,v)) :
    matchQ k (-x,y) (-u,v) := by
  simp only [matchQ,same] at *
  exact ⟨by omega,h.2.1,by omega,by omega⟩

lemma matchQ.negY {k x y u v : Int} (h : matchQ k (x,y) (u,v)) :
    matchQ k (x,-y) (u,-v) := by
  simp only [matchQ,same] at *
  exact ⟨h.1,by omega,by omega,by omega⟩

lemma matchQ.swap {k x y u v : Int} (h : matchQ k (x,y) (u,v)) :
    matchQ k (y,x) (v,u) := by
  simp only [matchQ,same] at *
  exact ⟨h.2.1,h.1,by omega,by omega⟩

def HasRep (x y : Int) : Prop :=
    ∃ u v, -40 ≤ u ∧ u ≤ 40 ∧ -40 ≤ v ∧ v ≤ 40 ∧ matchQ 16 (x,y) (u,v)

lemma rep_wedge {x y : Int} (h : y ≤ x) (hy : 0 ≤ y) : HasRep x y := by
  refine ⟨min y 17 + min (x-y) 17, min y 17, by omega, by omega, by omega, by omega, ?_⟩
  simp only [matchQ,same]
  exact ⟨by omega,by omega,by omega,by omega⟩

lemma rep_quadrant {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) : HasRep x y := by
  rcases le_total y x with h|h
  · exact rep_wedge h hy
  obtain ⟨u,v,a,b,c,d,e⟩ := rep_wedge h hx
  exact ⟨v,u,c,d,a,b,e.swap⟩

lemma rep_right {x y : Int} (hx : 0 ≤ x) : HasRep x y := by
  by_cases hy : 0 ≤ y
  · exact rep_quadrant hx hy
  obtain ⟨u,v,a,b,c,d,e⟩ := rep_quadrant hx (show 0 ≤ -y by omega)
  exact ⟨u,-v,a,b,by omega,by omega,by simpa using e.negY⟩

theorem has_rep (x y : Int) : HasRep x y := by
  by_cases hx : 0 ≤ x
  · exact rep_right hx
  obtain ⟨u,v,a,b,c,d,e⟩ := rep_right (y:=y) (show 0 ≤ -x by omega)
  exact ⟨-u,v,by omega,by omega,c,d,by simpa using e.negX⟩

lemma same.shift {a b d : Int} (h : same 16 a b) (hd : -8 ≤ d ∧ d ≤ 8) :
    same 8 (a-d) (b-d) := by unfold same at *; omega

lemma matchQ.step {x y u v i j : Int} (h : matchQ 16 (x,y) (u,v))
    (hi : -1 ≤ i ∧ i ≤ 1) (hj : -1 ≤ j ∧ j ≤ 1) :
    matchQ 8 (x-i,y-j) (u-i,v-j) := by
  simp only [matchQ] at *
  refine ⟨h.1.shift (by omega), h.2.1.shift (by omega), ?_, ?_⟩
  · rw [show x-i-(y-j)=x-y-(i-j) by omega, show u-i-(v-j)=u-v-(i-j) by omega]
    exact h.2.2.1.shift (by omega)
  · rw [show x-i+(y-j)=x+y-(i+j) by omega, show u-i+(v-j)=u+v-(i+j) by omega]
    exact h.2.2.2.shift (by omega)



lemma wedge_eq {x y u v : Int} (hy : 0 ≤ y) (hx : y ≤ x)
    (h : matchQ 8 (x,y) (u,v)) : wedge x y = wedge u v := by
  simp only [matchQ,same] at h
  unfold wedge
  split_ifs <;> first | rfl | (congr 1 <;> omega)

lemma core_pos {x y u v : Int} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : matchQ 8 (x,y) (u,v)) : core x y = core u v := by
  have hl := h
  simp only [matchQ,same] at hl
  have hu : 0 ≤ u := by omega
  have hv : 0 ≤ v := by omega
  simp only [core, abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg hu, abs_of_nonneg hv,
    if_neg (not_lt.mpr hx), if_neg (not_lt.mpr hy), if_neg (not_lt.mpr hu), if_neg (not_lt.mpr hv)]
  by_cases he : y ≤ x
  · rw [if_pos he, if_pos (show v ≤ u by omega), wedge_eq hy he h]
  · rw [if_neg he, if_neg (show ¬v ≤ u by omega), wedge_eq hx (by omega) h.swap]

lemma core_right {x y u v : Int} (hx : 0 ≤ x)
    (h : matchQ 8 (x,y) (u,v)) : core x y = core u v := by
  by_cases hy : 0 ≤ y
  · exact core_pos hx hy h
  have hv : v < 0 := by have hl := h.2.1; dsimp [same] at hl; omega
  have e := core_pos hx (by omega) h.negY
  simpa only [core,abs_neg,if_pos (show y < 0 by omega),if_pos hv,
    if_neg (show ¬ -y < 0 by omega),if_neg (show ¬ -v < 0 by omega),Prod.mk.injEq,neg_inj] using e

theorem core_eq {x y u v : Int} (h : matchQ 8 (x,y) (u,v)) : core x y = core u v := by
  by_cases hx : 0 ≤ x
  · exact core_right hx h
  have hu : u < 0 := by have hl := h.1; dsimp [same] at hl; omega
  have e := core_right (by omega) h.negX
  simpa only [core,abs_neg,if_pos (show x < 0 by omega),if_pos hu,
    if_neg (show ¬ -x < 0 by omega),if_neg (show ¬ -u < 0 by omega),Prod.mk.injEq,neg_inj] using e

open OMA.S_oeis_a225551

def Local (p : P) : Prop := -8 ≤ p.1 ∧ p.1 ≤ 8 ∧ -8 ≤ p.2 ∧ p.2 ≤ 8

lemma same.symm {k x y : Int} (h : same k x y) : same k y x := by
  unfold same at *
  omega

lemma matchQ.symm {k : Int} {p q : P} (h : matchQ k p q) : matchQ k q p :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.1.symm,h.2.2.2.symm⟩

lemma matchQ.target {x y u v a b : Int} (h : matchQ 16 (x,y) (u,v)) (ht : Local (a,b)) :
    ((x,y) = (a,b) ↔ (u,v) = (a,b)) := by
  simp only [matchQ,same,Local,Prod.mk.injEq] at *
  omega

lemma matchQ.ray {x y u v a b : Int} {d : P} {k : Nat}
    (h : matchQ 16 (x,y) (u,v)) (ht : Local (a,b))
    (hd : d ∈ dirs) (hk : 1 ≤ k) (he : (a,b) = (x + k*d.1,y + k*d.2)) :
    ∃ l : Nat, 1 ≤ l ∧ (a,b) = (u + l*d.1,v + l*d.2) := by
  simp only [matchQ,same,Local,Prod.mk.injEq] at h ht he
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Prod.mk.injEq,mul_one,mul_zero,mul_neg,add_zero] at he ⊢
  · exact ⟨(a-u).toNat,by omega,by omega⟩
  · exact ⟨(u-a).toNat,by omega,by omega⟩
  · exact ⟨(b-v).toNat,by omega,by omega⟩
  · exact ⟨(v-b).toNat,by omega,by omega⟩
  · exact ⟨(a-u).toNat,by omega,by omega⟩
  · exact ⟨(a-u).toNat,by omega,by omega⟩
  · exact ⟨(u-a).toNat,by omega,by omega⟩
  · exact ⟨(u-a).toNat,by omega,by omega⟩

lemma matchQ.block {x y u v : Int} {d : P} {k l j : Nat}
    (h : matchQ 16 (x,y) (u,v)) (hd : d ∈ dirs)
    (he : (x + k*d.1,y + k*d.2) = (u + l*d.1,v + l*d.2))
    (hj : 1 ≤ j) (hj' : j < l) (hb : Local (u + j*d.1,v + j*d.2)) :
    1 ≤ k - (l-j) ∧ k - (l-j) < k ∧
      (x + ((k-(l-j) : Nat) : Int)*d.1, y + ((k-(l-j) : Nat) : Int)*d.2) =
      (u + j*d.1,v + j*d.2) := by
  have hx := h.1
  have hy := h.2.1
  clear h
  simp only [same] at hx hy
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Local,Prod.mk.injEq,mul_one,mul_zero,mul_neg,add_zero] at he hb ⊢ <;> omega

lemma matchQ.slide {x y u v a b : Int} {blk : P → Prop}
    (h : matchQ 16 (x,y) (u,v)) (ht : Local (a,b))
    (hl : ∀ p, blk p → Local p)
    (hs : Slide blk (x,y) (a,b)) : Slide blk (u,v) (a,b) := by
  obtain ⟨d,hd,k,hk,he,free⟩ := hs
  obtain ⟨l,h1,he'⟩ := h.ray ht hd hk he
  refine ⟨d,hd,l,h1,he',?_⟩
  intro j hj hj' hb
  obtain ⟨hp,hm,eq⟩ := h.block hd (he.symm.trans he') hj hj' (hl _ hb)
  exact free _ hp hm (eq.symm ▸ hb)

theorem matchQ.reach {x y u v a b : Int} {blk : P → Prop}
    (h : matchQ 16 (x,y) (u,v)) (ht : Local (a,b))
    (hl : ∀ p, blk p → Local p) :
    Reach blk (x,y) (a,b) ↔ Reach blk (u,v) (a,b) :=
  ⟨h.slide ht hl,h.symm.slide ht hl⟩

theorem queen_cover {x y : Int} (hne : (x,y) ≠ (0,0)) :
    ∃ u v, -40 ≤ u ∧ u ≤ 40 ∧ -40 ≤ v ∧ v ≤ 40 ∧ (u,v) ≠ (0,0) ∧
      matchQ 16 (x,y) (u,v) ∧ core x y = core u v ∧
      ∀ i j : Int, -1 ≤ i ∧ i ≤ 1 → -1 ≤ j ∧ j ≤ 1 →
        core (x-i) (y-j) = core (u-i) (v-j) := by
  obtain ⟨u,v,a,b,c,d,h⟩ := has_rep x y
  refine ⟨u,v,a,b,c,d, mt (h.target (a:=0) (b:=0) (by unfold Local; decide)).mpr hne,h,?_,
    fun i j hi hj => core_eq (h.step hi hj)⟩
  simpa only [sub_zero] using core_eq (h.step (i:=0) (j:=0) (by decide) (by decide))

end OMA.KQK.Upper

/-!
# Upper bound: table soundness with far-queen classes (Math Bot)

Same as UpperSound2, but the table is indexed by the queen class qcore (q - B) (exact for |q| <= 8,
Neon's 80 direction classes beyond). The certificate condition is checked on every representative u
with |u| <= 40; Astra's queen_cover / matchQ.reach transfer it to every real queen.
White moves: a king step (queen kept), or a queen move to a square within 8 of Black.
-/

namespace OMA.KQK.UpperSound2

open OMA.S_oeis_a225551


def BlackOK3 (F : Code → V → V → Option ℤ) (c : Code) (p u : V) (g : ℤ) : Prop :=
  (Attacked p u O ∨ ∃ r, ABMove c p u r) ∧
  ∀ r, ABMove c p u r → r ≠ u ∧ ∀ c', CodeStep c r c' →
    ∃ f', F c' (p - r) (qcore (u - r)) = some f' ∧ f' + 2 * dE c r ≤ g

def SpecW3 (F : Code → V → V → Option ℤ) (c : Code) (p u : V) (f : ℤ) : Prop :=
  1 ≤ 2 * c.E + f ∧
  ((∃ p', OnW c p' ∧ KAdj p p' ∧ p' ≠ u ∧ p' ≠ O ∧ ¬ KAdj p' O ∧ Small 8 p' ∧
      BlackOK3 F c p' u (f - 1)) ∨
   (∃ t, Small 8 p ∧ OnW c t ∧ t ≠ p ∧ t ≠ O ∧ Reach (fun s => s = p ∨ s = O) u t ∧ Small 8 t ∧
      BlackOK3 F c p t (f - 1)))

def Rep (u : V) : Prop := -40 ≤ u.1 ∧ u.1 ≤ 40 ∧ -40 ≤ u.2 ∧ u.2 ≤ 40 ∧ u ≠ O

lemma small_local {v : V} (h : Small 8 v) : OMA.KQK.Upper.Local v := h

lemma kadjO_local {r : V} (h : KAdj O r) : OMA.KQK.Upper.Local r := by
  have := kadj_small1 h
  have e : r - O = r := Prod.ext (by simp [O]) (by simp [O])
  rw [e] at this; unfold Small at this; unfold OMA.KQK.Upper.Local; omega

lemma O_local : OMA.KQK.Upper.Local O := by unfold OMA.KQK.Upper.Local O; decide

/-- transfer of a queen line between a queen and its representative -/
lemma reach_transfer {q u a : V} {blk : V → Prop} (h : OMA.KQK.Upper.matchQ 16 q u)
    (ha : OMA.KQK.Upper.Local a) (hl : ∀ s, blk s → OMA.KQK.Upper.Local s) :
    Reach blk q a ↔ Reach blk u a := by
  have := @OMA.KQK.Upper.matchQ.reach q.1 q.2 u.1 u.2 a.1 a.2 blk h ha hl
  simpa using this

lemma eq_transfer {q u a : V} (h : OMA.KQK.Upper.matchQ 16 q u) (ha : OMA.KQK.Upper.Local a) :
    q = a ↔ u = a := by
  have := @OMA.KQK.Upper.matchQ.target q.1 q.2 u.1 u.2 a.1 a.2 h ha
  simpa using this

lemma att_transfer {p q u r : V} (h : OMA.KQK.Upper.matchQ 16 q u) (hp : OMA.KQK.Upper.Local p)
    (hr : OMA.KQK.Upper.Local r) : Attacked p q r ↔ Attacked p u r := by
  unfold Attacked
  exact reach_transfer h hr (fun s hs => hs ▸ hp)

lemma abmove_transfer {c : Code} {p q u r : V} (h : OMA.KQK.Upper.matchQ 16 q u)
    (hp : OMA.KQK.Upper.Local p) : ABMove c p q r ↔ ABMove c p u r := by
  unfold ABMove
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hr := kadjO_local h2
    refine ⟨h1, h2, h3, h4, ?_⟩
    rcases h5 with e | e
    · left; exact ((eq_transfer h hr).1 e.symm).symm
    · right; rwa [← att_transfer h hp hr]
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hr := kadjO_local h2
    refine ⟨h1, h2, h3, h4, ?_⟩
    rcases h5 with e | e
    · left; exact ((eq_transfer h hr).2 e.symm).symm
    · right; rwa [att_transfer h hp hr]

/-- the class data of a real relative queen -/
lemma rep_of (v : V) (hv : v ≠ O) : ∃ u, Rep u ∧ OMA.KQK.Upper.matchQ 16 v u ∧ qcore v = qcore u ∧
    ∀ r : V, Small 1 r → qcore (v - r) = qcore (u - r) := by
  have hne : (v.1, v.2) ≠ (0, 0) := by intro h; apply hv; exact Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨u1, u2, a, b, c, d, hz, hm, hc, hs⟩ := OMA.KQK.Upper.queen_cover hne
  refine ⟨(u1, u2), ⟨a, b, c, d, by simpa [O] using hz⟩, hm, hc, ?_⟩
  intro r hr
  unfold Small at hr
  have := hs r.1 r.2 ⟨hr.1, hr.2.1⟩ ⟨hr.2.2.1, hr.2.2.2⟩
  simpa [qcore] using this

theorem sound3 (F : Code → V → V → Option ℤ)
    (hF : ∀ c p u f, Rep u → F c p (qcore u) = some f → SpecW3 F c p u f) :
    ∀ m : ℕ, ∀ (n : ℕ) (wk q bk : V) (f : ℤ), 18 ≤ n → OnBoard n bk → q ≠ bk →
      F (code n bk) (wk - bk) (qcore (q - bk)) = some f → 2 * eT n bk + f ≤ m →
      Win n m wk q bk := by
  intro m
  induction m with
  | zero =>
    intro n wk q bk f _ _ hqb hfe hm
    have hv : q - bk ≠ O := fun h => hqb (sub_eq_zero.mp h)
    obtain ⟨u, hu, -, hc, -⟩ := rep_of _ hv
    rw [hc] at hfe
    have h1 := (hF _ _ _ _ hu hfe).1
    have := @eT_ge n bk
    push_cast at hm
    omega
  | succ k ih =>
    intro n wk q bk f hn hb hqb hfe hm
    have hv : q - bk ≠ O := fun h => hqb (sub_eq_zero.mp h)
    obtain ⟨u, hu, hmq, hc, hsucc⟩ := rep_of _ hv
    rw [hc] at hfe
    obtain ⟨_, hmove⟩ := hF _ _ _ _ hu hfe
    have ewk : wk = bk + (wk - bk) := by abel
    have eq : q = bk + (q - bk) := by abel
    have cancel : ∀ {x y : V}, bk + x = bk + y → x = y := fun h => add_left_cancel h
    have cancelO : ∀ {x : V}, bk + x = bk → x = O := by
      intro x h; apply cancel; rw [h, add_O]
    -- common continuation: after White's move to relative (p', qv) with a matching representative
    have cont : ∀ (p' qv uv : V), Small 8 p' → OMA.KQK.Upper.matchQ 16 qv uv →
        (∀ r : V, Small 1 r → qcore (qv - r) = qcore (uv - r)) →
        BlackOK3 F (code n bk) p' uv (f - 1) →
        (Attacked (bk + p') (bk + qv) bk ∨ ∃ b, BMove n (bk + p') (bk + qv) bk b) ∧
        ∀ b, BMove n (bk + p') (bk + qv) bk b → b ≠ bk + qv ∧ Win n k (bk + p') (bk + qv) b := by
      intro p' qv uv hp' hm' hs' ⟨hblk, hall⟩
      have hpl := small_local hp'
      constructor
      · rcases hblk with ha | ⟨r, hr⟩
        · left
          have := (attacked_trans bk p' qv O).2 ((att_transfer hm' hpl O_local).2 ha)
          rwa [add_O] at this
        · right
          have hr' := (abmove_transfer hm' hpl).2 hr
          obtain ⟨hon, hkr, hrp, hnk, hcap⟩ := hr'
          have hs1 : Small 1 r := by
            have h := kadj_small1 hkr
            have e : r - O = r := Prod.ext (by simp [O]) (by simp [O])
            rwa [e] at h
          refine ⟨bk + r, (onBk_iff hb hs1).2 hon, ?_, ?_, ?_, ?_⟩
          · have := (kadj_trans bk O r).2 hkr; rwa [add_O] at this
          · intro h; exact hrp (cancel h)
          · intro h; exact hnk ((kadj_trans bk _ _).1 h)
          · rcases hcap with h | h
            · left; rw [h]
            · right; intro h'; exact h ((attacked_trans bk _ _ _).1 h')
      · intro b hbm
        obtain ⟨hbon, hkb, hbw, hnkb, hcap⟩ := hbm
        have ebr : b = bk + (b - bk) := by abel
        have hs1 : Small 1 (b - bk) := kadj_small1 hkb
        have habm : ABMove (code n bk) p' qv (b - bk) := by
          refine ⟨(onBk_iff hb hs1).1 (by rw [← ebr]; exact hbon), ?_, ?_, ?_, ?_⟩
          · have : KAdj (bk + O) (bk + (b - bk)) := by rw [add_O, ← ebr]; exact hkb
            exact (kadj_trans _ _ _).1 this
          · intro h; apply hbw; rw [ebr, h]
          · intro h; apply hnkb; rw [ebr]; exact (kadj_trans _ _ _).2 h
          · rcases hcap with h | h
            · left; rw [h]; abel
            · right; intro h'; apply h; rw [ebr]; exact (attacked_trans _ _ _ _).2 h'
        have habm' := (abmove_transfer hm' hpl).1 habm
        have hrl : OMA.KQK.Upper.Local (b - bk) := kadjO_local habm.2.1
        obtain ⟨hrq, hsc⟩ := hall _ habm'
        have hrq' : b - bk ≠ qv := fun h => hrq ((eq_transfer hm' hrl).1 h.symm).symm
        refine ⟨fun h => hrq' (by rw [h]; abel), ?_⟩
        have hb' : OnBoard n (bk + (b - bk)) := by rw [← ebr]; exact hbon
        obtain ⟨f', hf', hle⟩ := hsc _ (code_step hb hs1 hb')
        have hd := dE_exact hb hs1
        rw [← ebr] at hf' hd
        have hqb' : bk + qv ≠ b := by
          intro h; apply hrq'; rw [← h]; abel
        apply ih n (bk + p') (bk + qv) b f' hn hbon hqb'
        · have e1 : bk + p' - b = p' - (b - bk) := by rw [ebr]; abel
          have e2 : bk + qv - b = qv - (b - bk) := by rw [ebr]; abel
          rw [e1, e2, hs' _ hs1]; exact hf'
        · push_cast at hm ⊢
          omega
    rcases hmove with ⟨p', hon, hk, hne, hne0, hnk, hp', hok⟩ | ⟨t, hp8, hon, hne, hne0, hr, ht, hok⟩
    · -- king step
      have hpl := small_local hp'
      have hne' : p' ≠ q - bk := fun h => hne ((eq_transfer hmq hpl).1 h.symm).symm
      obtain ⟨c1, c2⟩ := cont p' (q - bk) u hp' hmq hsucc hok
      rw [← eq] at c1 c2
      refine ⟨bk + p', q, ?_, c1, c2⟩
      left
      refine ⟨rfl, onW_onBoard hn hb hon, ?_, ?_, ?_, ?_⟩
      · rw [ewk]; exact (kadj_trans bk _ _).2 hk
      · intro h; rw [eq] at h; exact hne' (cancel h)
      · intro h; exact hne0 (cancelO h)
      · intro h; apply hnk
        have h' : KAdj (bk + p') (bk + O) := by rwa [add_O]
        exact (kadj_trans bk _ _).1 h'
    · -- queen move to a square within 8
      have htl := small_local ht
      have hmt : OMA.KQK.Upper.matchQ 16 t t := by
        unfold OMA.KQK.Upper.matchQ OMA.KQK.Upper.same; simp
      obtain ⟨c1, c2⟩ := cont (wk - bk) t t hp8 hmt (fun _ _ => rfl) hok
      rw [← ewk] at c1 c2
      refine ⟨wk, bk + t, ?_, c1, c2⟩
      right
      refine ⟨rfl, onW_onBoard hn hb hon, ?_, ?_, ?_⟩
      · intro h; apply hne; rw [ewk] at h; exact cancel h
      · intro h; exact hne0 (cancelO h)
      · have hl : ∀ s, (s = wk - bk ∨ s = O) → OMA.KQK.Upper.Local s := by
          rintro s (rfl | rfl)
          · exact small_local hp8
          · exact O_local
        have h1 := (reach_transfer hmq htl hl).2 hr
        have := (reach2_trans bk (wk - bk) (q - bk) t).2 h1
        rw [← ewk, ← eq] at this
        exact this

end OMA.KQK.UpperSound2

namespace OMA.KQK.Upper

open OMA.S_oeis_a225551

/-- A horizontal slide of a far queen to a column within 8 of Black transfers to its representative. -/
lemma matchQ.hslide {x y u v c : Int} {blk : P → Prop}
    (h : matchQ 16 (x,y) (u,v)) (hc : -8 ≤ c ∧ c ≤ 8)
    (hl : ∀ p, blk p → Local p)
    (hs : Slide blk (x,y) (c,y)) : Slide blk (u,v) (c,v) := by
  obtain ⟨d,hd,k,hk,he,free⟩ := hs
  have hx := h.1
  have hy := h.2.1
  simp only [same] at hx hy
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Prod.mk.injEq,mul_one,mul_zero,mul_neg,add_zero] at he
  · refine ⟨(1,0),by simp [dirs],(c-u).toNat,by omega,by simp; omega,?_⟩
    intro j hj hj' hb
    have hL := hl _ hb
    simp only [Local,mul_one,mul_zero,add_zero] at hL
    have := free (j + (u - x)).toNat (by omega) (by omega)
    apply this
    have e1 : ((j + (u - x)).toNat : Int) = j + (u - x) := by omega
    simp only [mul_one,mul_zero,add_zero, e1]
    rw [show x + (j + (u - x)) = u + j by ring, show y = v by omega]
    simpa using hb
  · refine ⟨(-1,0),by simp [dirs],(u-c).toNat,by omega,by simp; omega,?_⟩
    intro j hj hj' hb
    have hL := hl _ hb
    simp only [Local,mul_neg,mul_one,mul_zero,add_zero] at hL
    have := free (j + (x - u)).toNat (by omega) (by omega)
    apply this
    have e1 : ((j + (x - u)).toNat : Int) = j + (x - u) := by omega
    simp only [mul_neg,mul_one,mul_zero,add_zero, e1]
    rw [show x + -(j + (x - u)) = u + -j by ring, show y = v by omega]
    simpa using hb
  all_goals omega



lemma matchQ.vslide {x y u v c : Int} {blk : P → Prop}
    (h : matchQ 16 (x,y) (u,v)) (hc : -8 ≤ c ∧ c ≤ 8)
    (hl : ∀ p, blk p → Local p)
    (hs : Slide blk (x,y) (x,c)) : Slide blk (u,v) (u,c) := by
  obtain ⟨d,hd,k,hk,he,free⟩ := hs
  have hx := h.1
  have hy := h.2.1
  simp only [same] at hx hy
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Prod.mk.injEq,mul_one,mul_zero,mul_neg,add_zero] at he
  · omega
  · omega
  · refine ⟨(0,1),by simp [dirs],(c-v).toNat,by omega,by simp; omega,?_⟩
    intro j hj hj' hb
    have hL := hl _ hb
    simp only [Local,mul_one,mul_zero,add_zero] at hL
    have := free (j + (v - y)).toNat (by omega) (by omega)
    apply this
    have e1 : ((j + (v - y)).toNat : Int) = j + (v - y) := by omega
    simp only [mul_one,mul_zero,add_zero, e1]
    rw [show y + (j + (v - y)) = v + j by ring, show x = u by omega]
    simpa using hb
  · refine ⟨(0,-1),by simp [dirs],(v-c).toNat,by omega,by simp; omega,?_⟩
    intro j hj hj' hb
    have hL := hl _ hb
    simp only [Local,mul_neg,mul_one,mul_zero,add_zero] at hL
    have := free (j + (y - v)).toNat (by omega) (by omega)
    apply this
    have e1 : ((j + (y - v)).toNat : Int) = j + (y - v) := by omega
    simp only [mul_neg,mul_one,mul_zero,add_zero, e1]
    rw [show y + -(j + (y - v)) = v + -j by ring, show x = u by omega]
    simpa using hb
  all_goals omega

/-- The code of a coordinate-slide destination depends only on the representative. -/
lemma matchQ.core_hdest {x y u v c : Int} (h : matchQ 16 (x,y) (u,v)) (hc : -4 ≤ c ∧ c ≤ 4) :
    core c y = core c v := by
  apply core_eq
  have hy := h.2.1
  simp only [same] at hy
  unfold matchQ same
  dsimp only
  omega

lemma matchQ.core_vdest {x y u v c : Int} (h : matchQ 16 (x,y) (u,v)) (hc : -4 ≤ c ∧ c ≤ 4) :
    core x c = core u c := by
  apply core_eq
  have hx := h.1
  simp only [same] at hx
  unfold matchQ same
  dsimp only
  omega

end OMA.KQK.Upper

/-!
# Upper bound: table soundness with far-queen classes and coordinate slides (Math Bot)

SpecW4 = SpecW3 plus Neon's coordinate slides of a far queen: the queen keeps one coordinate and
moves to a row/column cc with |cc| <= 8. The certificate must then hold at EVERY representative of
the destination class (the real destination need not be the representative's destination).
-/

namespace OMA.KQK.UpperSound2

open OMA.S_oeis_a225551

/-- slide target: axis = true keeps the row (target (cc, u.2)), false keeps the column (target (u.1, cc)) -/
def slideT (axis : Bool) (cc : ℤ) (u : V) : V := if axis then (cc, u.2) else (u.1, cc)

def SlideOK (F : Code → V → V → Option ℤ) (c : Code) (p u : V) (g : ℤ) : Prop :=
  ∃ axis cc, -8 ≤ cc ∧ cc ≤ 8 ∧ Small 8 p ∧
    (if axis then -lo c.E c.oL c.oR ≤ cc ∧ cc ≤ lo c.E c.oR c.oL
     else -lo c.E c.oD c.oU ≤ cc ∧ cc ≤ lo c.E c.oU c.oD) ∧
    slideT axis cc u ≠ p ∧ slideT axis cc u ≠ O ∧
    Reach (fun s => s = p ∨ s = O) u (slideT axis cc u) ∧
    ∀ u', Rep u' → qcore u' = qcore (slideT axis cc u) → BlackOK3 F c p u' g

def SpecW4 (F : Code → V → V → Option ℤ) (c : Code) (p u : V) (f : ℤ) : Prop :=
  SpecW3 F c p u f ∨ (1 ≤ 2 * c.E + f ∧ SlideOK F c p u (f - 1))

lemma same16_local {a b : ℤ} (h : OMA.KQK.Upper.same 16 a b) (ha : -8 ≤ a ∧ a ≤ 8) : a = b := by
  unfold OMA.KQK.Upper.same at h; omega

lemma same16_local' {a b : ℤ} (h : OMA.KQK.Upper.same 16 a b) (hb : -8 ≤ b ∧ b ≤ 8) : a = b := by
  unfold OMA.KQK.Upper.same at h; omega

/-- the real slide destination and the representative's have the same class -/
lemma slide_core {q u : V} (axis : Bool) {cc : ℤ} (h : OMA.KQK.Upper.matchQ 16 q u) (hc : -8 ≤ cc ∧ cc ≤ 8) :
    qcore (slideT axis cc q) = qcore (slideT axis cc u) := by
  unfold qcore slideT
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold OMA.KQK.Upper.same at h1 h2 h3 h4
  cases axis <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
    apply OMA.KQK.Upper.core_eq <;> unfold OMA.KQK.Upper.matchQ OMA.KQK.Upper.same <;> dsimp only <;> omega

lemma slide_ne {q u a : V} (axis : Bool) {cc : ℤ} (h : OMA.KQK.Upper.matchQ 16 q u) (ha : Small 8 a)
    (hne : slideT axis cc u ≠ a) : slideT axis cc q ≠ a := by
  intro e; apply hne
  obtain ⟨h1, h2, -, -⟩ := h
  unfold Small at ha; unfold OMA.KQK.Upper.same at h1 h2
  cases axis
  · simp only [slideT, Bool.false_eq_true, if_false, Prod.ext_iff] at e ⊢
    constructor <;> omega
  · simp only [slideT, if_true, Prod.ext_iff] at e ⊢
    constructor <;> omega

lemma slide_reach {q u : V} (axis : Bool) {cc : ℤ} (h : OMA.KQK.Upper.matchQ 16 q u)
    (hc : -8 ≤ cc ∧ cc ≤ 8) {blk : V → Prop} (hl : ∀ s, blk s → OMA.KQK.Upper.Local s)
    (hr : Reach blk u (slideT axis cc u)) : Reach blk q (slideT axis cc q) := by
  have hs := OMA.KQK.Upper.matchQ.symm h
  unfold slideT at hr ⊢
  cases axis <;> simp only [Bool.false_eq_true, if_false, if_true] at hr ⊢
  · exact OMA.KQK.Upper.matchQ.vslide (x := u.1) (y := u.2) (u := q.1) (v := q.2) hs hc hl hr
  · exact OMA.KQK.Upper.matchQ.hslide (x := u.1) (y := u.2) (u := q.1) (v := q.2) hs hc hl hr

lemma lo_nonneg {E o oo : ℤ} (h1 : 0 ≤ E) (h2 : 0 ≤ o) : 0 ≤ lo E o oo := by
  unfold lo; split_ifs <;> omega

lemma code_nonneg {n : ℕ} {bk : V} (hb : OnBoard n bk) :
    0 ≤ (code n bk).E ∧ 0 ≤ (code n bk).oL ∧ 0 ≤ (code n bk).oR ∧ 0 ≤ (code n bk).oD ∧ 0 ≤ (code n bk).oU := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := eT_facts hb
  unfold code; dsimp only; omega

lemma slide_onBoard {n : ℕ} {bk q : V} (axis : Bool) {cc : ℤ} (hn : 18 ≤ n) (hb : OnBoard n bk)
    (hq : OnBoard n (bk + q))
    (hr : if axis then -lo (code n bk).E (code n bk).oL (code n bk).oR ≤ cc ∧ cc ≤ lo (code n bk).E (code n bk).oR (code n bk).oL
     else -lo (code n bk).E (code n bk).oD (code n bk).oU ≤ cc ∧ cc ≤ lo (code n bk).E (code n bk).oU (code n bk).oD) :
    OnBoard n (bk + slideT axis cc q) := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := code_nonneg hb
  have l1 := lo_nonneg (oo := (code n bk).oR) e0 e1
  have l2 := lo_nonneg (oo := (code n bk).oL) e0 e2
  have l3 := lo_nonneg (oo := (code n bk).oU) e0 e3
  have l4 := lo_nonneg (oo := (code n bk).oD) e0 e4
  unfold slideT
  cases axis <;> simp only [Bool.false_eq_true, if_false, if_true] at hr ⊢
  · have := onW_onBoard (u := (0, cc)) hn hb (by unfold OnW; dsimp only; omega)
    unfold OnBoard at this hq ⊢; simp only [Prod.fst_add, Prod.snd_add] at this hq ⊢; omega
  · have := onW_onBoard (u := (cc, 0)) hn hb (by unfold OnW; dsimp only; omega)
    unfold OnBoard at this hq ⊢; simp only [Prod.fst_add, Prod.snd_add] at this hq ⊢; omega

theorem sound4 (F : Code → V → V → Option ℤ)
    (hF : ∀ c p u f, Rep u → F c p (qcore u) = some f → SpecW4 F c p u f) :
    ∀ m : ℕ, ∀ (n : ℕ) (wk q bk : V) (f : ℤ), 18 ≤ n → OnBoard n bk → OnBoard n q → q ≠ bk →
      F (code n bk) (wk - bk) (qcore (q - bk)) = some f → 2 * eT n bk + f ≤ m →
      Win n m wk q bk := by
  intro m
  induction m with
  | zero =>
    intro n wk q bk f _ _ _ hqb hfe hm
    have hv : q - bk ≠ O := fun h => hqb (sub_eq_zero.mp h)
    obtain ⟨u, hu, -, hc, -⟩ := rep_of _ hv
    rw [hc] at hfe
    have h1 : 1 ≤ 2 * (code n bk).E + f := by
      rcases hF _ _ _ _ hu hfe with h | h
      · exact h.1
      · exact h.1
    have := @eT_ge n bk
    push_cast at hm
    omega
  | succ k ih =>
    intro n wk q bk f hn hb hqon hqb hfe hm
    have hv : q - bk ≠ O := fun h => hqb (sub_eq_zero.mp h)
    obtain ⟨u, hu, hmq, hc, hsucc⟩ := rep_of _ hv
    rw [hc] at hfe
    have hspec := hF _ _ _ _ hu hfe
    have ewk : wk = bk + (wk - bk) := by abel
    have eq : q = bk + (q - bk) := by abel
    have cancel : ∀ {x y : V}, bk + x = bk + y → x = y := fun h => add_left_cancel h
    have cancelO : ∀ {x : V}, bk + x = bk → x = O := by
      intro x h; apply cancel; rw [h, add_O]
    -- common continuation: after White's move to relative (p', qv) with a matching representative
    have cont : ∀ (p' qv uv : V), OnBoard n (bk + qv) → Small 8 p' → OMA.KQK.Upper.matchQ 16 qv uv →
        (∀ r : V, Small 1 r → qcore (qv - r) = qcore (uv - r)) →
        BlackOK3 F (code n bk) p' uv (f - 1) →
        (Attacked (bk + p') (bk + qv) bk ∨ ∃ b, BMove n (bk + p') (bk + qv) bk b) ∧
        ∀ b, BMove n (bk + p') (bk + qv) bk b → b ≠ bk + qv ∧ Win n k (bk + p') (bk + qv) b := by
      intro p' qv uv hqv hp' hm' hs' ⟨hblk, hall⟩
      have hpl := small_local hp'
      constructor
      · rcases hblk with ha | ⟨r, hr⟩
        · left
          have := (attacked_trans bk p' qv O).2 ((att_transfer hm' hpl O_local).2 ha)
          rwa [add_O] at this
        · right
          have hr' := (abmove_transfer hm' hpl).2 hr
          obtain ⟨hon, hkr, hrp, hnk, hcap⟩ := hr'
          have hs1 : Small 1 r := by
            have h := kadj_small1 hkr
            have e : r - O = r := Prod.ext (by simp [O]) (by simp [O])
            rwa [e] at h
          refine ⟨bk + r, (onBk_iff hb hs1).2 hon, ?_, ?_, ?_, ?_⟩
          · have := (kadj_trans bk O r).2 hkr; rwa [add_O] at this
          · intro h; exact hrp (cancel h)
          · intro h; exact hnk ((kadj_trans bk _ _).1 h)
          · rcases hcap with h | h
            · left; rw [h]
            · right; intro h'; exact h ((attacked_trans bk _ _ _).1 h')
      · intro b hbm
        obtain ⟨hbon, hkb, hbw, hnkb, hcap⟩ := hbm
        have ebr : b = bk + (b - bk) := by abel
        have hs1 : Small 1 (b - bk) := kadj_small1 hkb
        have habm : ABMove (code n bk) p' qv (b - bk) := by
          refine ⟨(onBk_iff hb hs1).1 (by rw [← ebr]; exact hbon), ?_, ?_, ?_, ?_⟩
          · have : KAdj (bk + O) (bk + (b - bk)) := by rw [add_O, ← ebr]; exact hkb
            exact (kadj_trans _ _ _).1 this
          · intro h; apply hbw; rw [ebr, h]
          · intro h; apply hnkb; rw [ebr]; exact (kadj_trans _ _ _).2 h
          · rcases hcap with h | h
            · left; rw [h]; abel
            · right; intro h'; apply h; rw [ebr]; exact (attacked_trans _ _ _ _).2 h'
        have habm' := (abmove_transfer hm' hpl).1 habm
        have hrl : OMA.KQK.Upper.Local (b - bk) := kadjO_local habm.2.1
        obtain ⟨hrq, hsc⟩ := hall _ habm'
        have hrq' : b - bk ≠ qv := fun h => hrq ((eq_transfer hm' hrl).1 h.symm).symm
        refine ⟨fun h => hrq' (by rw [h]; abel), ?_⟩
        have hb' : OnBoard n (bk + (b - bk)) := by rw [← ebr]; exact hbon
        obtain ⟨f', hf', hle⟩ := hsc _ (code_step hb hs1 hb')
        have hd := dE_exact hb hs1
        rw [← ebr] at hf' hd
        have hqb' : bk + qv ≠ b := by
          intro h; apply hrq'; rw [← h]; abel
        apply ih n (bk + p') (bk + qv) b f' hn hbon hqv hqb'
        · have e1 : bk + p' - b = p' - (b - bk) := by rw [ebr]; abel
          have e2 : bk + qv - b = qv - (b - bk) := by rw [ebr]; abel
          rw [e1, e2, hs' _ hs1]; exact hf'
        · push_cast at hm ⊢
          omega
    rcases hspec with ⟨_, hmove⟩ | ⟨_, axis, cc, hc1, hc2, hp8, hcr, hne, hne0, hr, hall⟩
    swap
    · -- coordinate slide of the queen
      have hcc : -8 ≤ cc ∧ cc ≤ 8 := ⟨hc1, hc2⟩
      have hpl := small_local hp8
      have hl : ∀ s, (s = wk - bk ∨ s = O) → OMA.KQK.Upper.Local s := by
        rintro s (rfl | rfl)
        · exact hpl
        · exact O_local
      set z := slideT axis cc (q - bk) with hz
      have hzne : z ≠ wk - bk := slide_ne axis hmq hp8 hne
      have hzne0 : z ≠ O := slide_ne axis hmq (by unfold Small O; decide) hne0
      obtain ⟨u', hu', hmz, hcz, hsz⟩ := rep_of z hzne0
      have hzon : OnBoard n (bk + z) := slide_onBoard axis hn hb (by rw [← eq]; exact hqon) hcr
      have hok := hall u' hu' (by rw [← hcz]; exact slide_core axis hmq hcc)
      obtain ⟨c1, c2⟩ := cont (wk - bk) z u' hzon hp8 hmz hsz hok
      rw [← ewk] at c1 c2
      refine ⟨wk, bk + z, ?_, c1, c2⟩
      right
      refine ⟨rfl, hzon, ?_, ?_, ?_⟩
      · intro h; apply hzne; rw [ewk] at h; exact cancel h
      · intro h; exact hzne0 (cancelO h)
      · have h1 := slide_reach axis hmq hcc hl hr
        have := (reach2_trans bk (wk - bk) (q - bk) z).2 h1
        rw [← ewk, ← eq] at this
        exact this
    rcases hmove with ⟨p', hon, hk, hne, hne0, hnk, hp', hok⟩ | ⟨t, hp8, hon, hne, hne0, hr, ht, hok⟩
    · -- king step
      have hpl := small_local hp'
      have hne' : p' ≠ q - bk := fun h => hne ((eq_transfer hmq hpl).1 h.symm).symm
      obtain ⟨c1, c2⟩ := cont p' (q - bk) u (by rw [← eq]; exact hqon) hp' hmq hsucc hok
      rw [← eq] at c1 c2
      refine ⟨bk + p', q, ?_, c1, c2⟩
      left
      refine ⟨rfl, onW_onBoard hn hb hon, ?_, ?_, ?_, ?_⟩
      · rw [ewk]; exact (kadj_trans bk _ _).2 hk
      · intro h; rw [eq] at h; exact hne' (cancel h)
      · intro h; exact hne0 (cancelO h)
      · intro h; apply hnk
        have h' : KAdj (bk + p') (bk + O) := by rwa [add_O]
        exact (kadj_trans bk _ _).1 h'
    · -- queen move to a square within 8
      have htl := small_local ht
      have hmt : OMA.KQK.Upper.matchQ 16 t t := by
        unfold OMA.KQK.Upper.matchQ OMA.KQK.Upper.same; simp
      obtain ⟨c1, c2⟩ := cont (wk - bk) t t (onW_onBoard hn hb hon) hp8 hmt (fun _ _ => rfl) hok
      rw [← ewk] at c1 c2
      refine ⟨wk, bk + t, ?_, c1, c2⟩
      right
      refine ⟨rfl, onW_onBoard hn hb hon, ?_, ?_, ?_⟩
      · intro h; apply hne; rw [ewk] at h; exact cancel h
      · intro h; exact hne0 (cancelO h)
      · have hl : ∀ s, (s = wk - bk ∨ s = O) → OMA.KQK.Upper.Local s := by
          rintro s (rfl | rfl)
          · exact small_local hp8
          · exact O_local
        have h1 := (reach_transfer hmq htl hl).2 hr
        have := (reach2_trans bk (wk - bk) (q - bk) t).2 h1
        rw [← ewk, ← eq] at this
        exact this

end OMA.KQK.UpperSound2

/-!
# Upper bound: table soundness, version 5 (Math Bot)

The certificate is a relation on thresholds. No uniqueness or monotonicity of winning
thresholds is needed. A reply can choose any certified threshold within its remaining budget.
This allows direct use of individual bit planes, even in a nonminimal post-fixed point.
* White targets are on the board when they lie in the box given by the proven side bounds,
  extended by the coordinates of White's king and of a known on-board square (the local queen, or Black);
* Black's successor codes are restricted to codes that are valid (two visible opposite sides sum to n - 1)
  and in which White's king and a local queen lie inside the visible sides.
Both restrictions hold for every real position, so the certificate stays local.
-/

namespace OMA.KQK.UpperSound2

open OMA.S_oeis_a225551

def ValidC (c : Code) : Prop :=
  (c.E < 3 → c.oL < 3 → c.oR < 3 → 17 ≤ 2 * c.E + c.oL + c.oR) ∧
  (c.E < 3 → c.oD < 3 → c.oU < 3 → 17 ≤ 2 * c.E + c.oD + c.oU)

def InsideC (c : Code) (u : V) : Prop :=
  c.E < 3 → (c.oL < 3 → -(c.E + c.oL) ≤ u.1) ∧ (c.oR < 3 → u.1 ≤ c.E + c.oR) ∧
    (c.oD < 3 → -(c.E + c.oD) ≤ u.2) ∧ (c.oU < 3 → u.2 ≤ c.E + c.oU)

/-- White target box: proven side bounds, extended by White's king p and an on-board square a -/
def OnWX (c : Code) (p a u : V) : Prop :=
  -(max (lo c.E c.oL c.oR) (max (-p.1) (-a.1))) ≤ u.1 ∧ u.1 ≤ max (lo c.E c.oR c.oL) (max p.1 a.1) ∧
  -(max (lo c.E c.oD c.oU) (max (-p.2) (-a.2))) ≤ u.2 ∧ u.2 ≤ max (lo c.E c.oU c.oD) (max p.2 a.2)

/-- the queen itself when it is local (then it is the real queen), else Black's square -/
def qa (u : V) : V := if -8 ≤ u.1 ∧ u.1 ≤ 8 ∧ -8 ≤ u.2 ∧ u.2 ≤ 8 then u else O

def BlackOK5 (F : Code → V → V → ℤ → Prop) (c : Code) (p u : V) (g : ℤ) : Prop :=
  (Attacked p u O ∨ ∃ r, ABMove c p u r) ∧
  ∀ r, ABMove c p u r → r ≠ u ∧ ∀ c', CodeStep c r c' → ValidC c' → InsideC c' (p - r) →
    (Small 8 (qcore (u - r)) → InsideC c' (qcore (u - r))) →
    ∃ f', F c' (p - r) (qcore (u - r)) f' ∧ f' + 2 * dE c r ≤ g

def SpecW5 (F : Code → V → V → ℤ → Prop) (c : Code) (p u : V) (f : ℤ) : Prop :=
  1 ≤ 2 * c.E + f ∧
  ((∃ p', OnWX c p (qa u) p' ∧ KAdj p p' ∧ p' ≠ u ∧ p' ≠ O ∧ ¬ KAdj p' O ∧ Small 8 p' ∧
      BlackOK5 F c p' u (f - 1)) ∨
   (∃ t, Small 8 p ∧ OnWX c p (qa u) t ∧ t ≠ p ∧ t ≠ O ∧ Reach (fun s => s = p ∨ s = O) u t ∧
      Small 8 t ∧ BlackOK5 F c p t (f - 1)) ∨
   (∃ axis cc, -8 ≤ cc ∧ cc ≤ 8 ∧ Small 8 p ∧
      OnWX c p O (if axis then ((cc, 0) : V) else (0, cc)) ∧
      slideT axis cc u ≠ p ∧ slideT axis cc u ≠ O ∧
      Reach (fun s => s = p ∨ s = O) u (slideT axis cc u) ∧
      ∀ u', Rep u' → qcore u' = qcore (slideT axis cc u) → BlackOK5 F c p u' (f - 1)))

lemma onWX_onBoard {n : ℕ} {bk p a u : V} (hn : 18 ≤ n) (hb : OnBoard n bk)
    (hp : OnBoard n (bk + p)) (ha : OnBoard n (bk + a)) (hu : OnWX (code n bk) p a u) :
    OnBoard n (bk + u) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := eT_facts hb
  have a1 := lo_le h1 h2 (by omega) h0
  have a2 := lo_le h2 h1 (by omega) h0
  have a3 := lo_le h3 h4 (by omega) h0
  have a4 := lo_le h4 h3 (by omega) h0
  unfold OnBoard at hb hp ha ⊢
  unfold OnWX code at hu
  dsimp only at hu
  simp only [Prod.fst_add, Prod.snd_add] at hp ha ⊢
  omega

lemma valid_code {n : ℕ} {bk : V} (hn : 18 ≤ n) (hb : OnBoard n bk) : ValidC (code n bk) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := eT_facts hb
  unfold ValidC code; dsimp only
  constructor <;> intro _ _ _ <;> omega

lemma inside_code {n : ℕ} {b w : V} (hb : OnBoard n b) (hw : OnBoard n w) :
    InsideC (code n b) (w - b) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := eT_facts hb
  unfold OnBoard at hw
  unfold InsideC code; dsimp only
  simp only [Prod.fst_sub, Prod.snd_sub]
  intro _; refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ <;> omega

lemma qa_onBoard {n : ℕ} {bk q u : V} (hb : OnBoard n bk) (hq : OnBoard n (bk + q))
    (hm : OMA.KQK.Upper.matchQ 16 q u) : OnBoard n (bk + qa u) := by
  unfold qa
  split_ifs with h
  · have : q = u := (eq_transfer hm (small_local h)).2 rfl
    rw [← this]; exact hq
  · rw [add_O]; exact hb

lemma wedge_small {x y : ℤ} (hy : 0 ≤ y) (hx : y ≤ x)
    (h : (OMA.KQK.Upper.wedge x y).1 ≤ 8) : OMA.KQK.Upper.wedge x y = (x, y) := by
  unfold OMA.KQK.Upper.wedge at h ⊢
  split_ifs at h ⊢ with h1 h2 h3 <;> simp_all <;> omega

lemma core_small {v : V} (h : Small 8 (qcore v)) : qcore v = v := by
  obtain ⟨x, y⟩ := v
  unfold Small qcore at h
  unfold qcore
  unfold OMA.KQK.Upper.core at h ⊢
  dsimp only at h ⊢
  by_cases hxy : |y| ≤ |x|
  · have hw : (OMA.KQK.Upper.wedge |x| |y|).1 ≤ 8 := by
      rw [if_pos hxy] at h; split_ifs at h <;> omega
    rw [if_pos hxy, wedge_small (abs_nonneg _) hxy hw]
    simp only [Prod.mk.injEq]
    constructor <;> split_ifs <;> simp_all [abs_of_neg, abs_of_nonneg] <;> omega
  · have hxy' : |x| ≤ |y| := by omega
    have hw : (OMA.KQK.Upper.wedge |y| |x|).1 ≤ 8 := by
      rw [if_neg hxy] at h; split_ifs at h <;> first | omega | (simp only [Prod.fst_swap, Prod.snd_swap] at h; omega)
    rw [if_neg hxy, wedge_small (abs_nonneg _) hxy' hw]
    simp only [Prod.swap_prod_mk, Prod.mk.injEq]
    constructor <;> split_ifs <;> simp_all [abs_of_neg, abs_of_nonneg] <;> omega

lemma slide_onBoard5 {n : ℕ} {bk q : V} (axis : Bool) {cc : ℤ} (hq : OnBoard n (bk + q))
    (hw : OnBoard n (bk + (if axis then ((cc, 0) : V) else (0, cc)))) :
    OnBoard n (bk + slideT axis cc q) := by
  unfold slideT
  cases axis <;> simp only [Bool.false_eq_true, if_false, if_true] at hw ⊢ <;>
    unfold OnBoard at hw hq ⊢ <;> simp only [Prod.fst_add, Prod.snd_add] at hw hq ⊢ <;> omega

theorem sound5 (F : Code → V → V → ℤ → Prop)
    (hF : ∀ c p u f, Rep u → F c p (qcore u) f → SpecW5 F c p u f) :
    ∀ m : ℕ, ∀ (n : ℕ) (wk q bk : V) (f : ℤ), 18 ≤ n → OnBoard n bk → OnBoard n wk → OnBoard n q →
      q ≠ bk → F (code n bk) (wk - bk) (qcore (q - bk)) f → 2 * eT n bk + f ≤ m →
      Win n m wk q bk := by
  intro m
  induction m with
  | zero =>
    intro n wk q bk f _ _ _ _ hqb hfe hm
    have hv : q - bk ≠ O := fun h => hqb (sub_eq_zero.mp h)
    obtain ⟨u, hu, -, hc, -⟩ := rep_of _ hv
    rw [hc] at hfe
    have h1 := (hF _ _ _ _ hu hfe).1
    have := @eT_ge n bk
    push_cast at hm
    omega
  | succ k ih =>
    intro n wk q bk f hn hb hwk hqon hqb hfe hm
    have hv : q - bk ≠ O := fun h => hqb (sub_eq_zero.mp h)
    obtain ⟨u, hu, hmq, hc, hsucc⟩ := rep_of _ hv
    rw [hc] at hfe
    obtain ⟨_, hspec⟩ := hF _ _ _ _ hu hfe
    have ewk : wk = bk + (wk - bk) := by abel
    have eq : q = bk + (q - bk) := by abel
    have hwk' : OnBoard n (bk + (wk - bk)) := by rw [← ewk]; exact hwk
    have hq' : OnBoard n (bk + (q - bk)) := by rw [← eq]; exact hqon
    have cancel : ∀ {x y : V}, bk + x = bk + y → x = y := fun h => add_left_cancel h
    have cancelO : ∀ {x : V}, bk + x = bk → x = O := by
      intro x h; apply cancel; rw [h, add_O]
    have cont : ∀ (p' qv uv : V), OnBoard n (bk + qv) → OnBoard n (bk + p') → Small 8 p' →
        OMA.KQK.Upper.matchQ 16 qv uv →
        (∀ r : V, Small 1 r → qcore (qv - r) = qcore (uv - r)) →
        BlackOK5 F (code n bk) p' uv (f - 1) →
        (Attacked (bk + p') (bk + qv) bk ∨ ∃ b, BMove n (bk + p') (bk + qv) bk b) ∧
        ∀ b, BMove n (bk + p') (bk + qv) bk b → b ≠ bk + qv ∧ Win n k (bk + p') (bk + qv) b := by
      intro p' qv uv hqv hpon hp' hm' hs' ⟨hblk, hall⟩
      have hpl := small_local hp'
      constructor
      · rcases hblk with ha | ⟨r, hr⟩
        · left
          have := (attacked_trans bk p' qv O).2 ((att_transfer hm' hpl O_local).2 ha)
          rwa [add_O] at this
        · right
          have hr' := (abmove_transfer hm' hpl).2 hr
          obtain ⟨hon, hkr, hrp, hnk, hcap⟩ := hr'
          have hs1 : Small 1 r := by
            have h := kadj_small1 hkr
            have e : r - O = r := Prod.ext (by simp [O]) (by simp [O])
            rwa [e] at h
          refine ⟨bk + r, (onBk_iff hb hs1).2 hon, ?_, ?_, ?_, ?_⟩
          · have := (kadj_trans bk O r).2 hkr; rwa [add_O] at this
          · intro h; exact hrp (cancel h)
          · intro h; exact hnk ((kadj_trans bk _ _).1 h)
          · rcases hcap with h | h
            · left; rw [h]
            · right; intro h'; exact h ((attacked_trans bk _ _ _).1 h')
      · intro b hbm
        obtain ⟨hbon, hkb, hbw, hnkb, hcap⟩ := hbm
        have ebr : b = bk + (b - bk) := by abel
        have hs1 : Small 1 (b - bk) := kadj_small1 hkb
        have habm : ABMove (code n bk) p' qv (b - bk) := by
          refine ⟨(onBk_iff hb hs1).1 (by rw [← ebr]; exact hbon), ?_, ?_, ?_, ?_⟩
          · have : KAdj (bk + O) (bk + (b - bk)) := by rw [add_O, ← ebr]; exact hkb
            exact (kadj_trans _ _ _).1 this
          · intro h; apply hbw; rw [ebr, h]
          · intro h; apply hnkb; rw [ebr]; exact (kadj_trans _ _ _).2 h
          · rcases hcap with h | h
            · left; rw [h]; abel
            · right; intro h'; apply h; rw [ebr]; exact (attacked_trans _ _ _ _).2 h'
        have habm' := (abmove_transfer hm' hpl).1 habm
        have hrl : OMA.KQK.Upper.Local (b - bk) := kadjO_local habm.2.1
        obtain ⟨hrq, hsc⟩ := hall _ habm'
        have hrq' : b - bk ≠ qv := fun h => hrq ((eq_transfer hm' hrl).1 h.symm).symm
        refine ⟨fun h => hrq' (by rw [h]; abel), ?_⟩
        have hb' : OnBoard n (bk + (b - bk)) := by rw [← ebr]; exact hbon
        have hvalid := valid_code hn hb'
        have hinw : InsideC (code n (bk + (b - bk))) (p' - (b - bk)) := by
          have := inside_code hb' hpon; rwa [add_sub_add_left_eq_sub] at this
        have hinq : Small 8 (qcore (uv - (b - bk))) →
            InsideC (code n (bk + (b - bk))) (qcore (uv - (b - bk))) := by
          intro hs
          rw [← hs' _ hs1] at hs ⊢
          rw [core_small hs]
          have := inside_code hb' hqv; rwa [add_sub_add_left_eq_sub] at this
        obtain ⟨f', hf', hle⟩ := hsc _ (code_step hb hs1 hb') hvalid hinw hinq
        have hd := dE_exact hb hs1
        rw [← ebr] at hf' hd
        have hqb' : bk + qv ≠ b := by
          intro h; apply hrq'; rw [← h]; abel
        apply ih n (bk + p') (bk + qv) b f' hn hbon hpon hqv hqb'
        · have e1 : bk + p' - b = p' - (b - bk) := by rw [ebr]; abel
          have e2 : bk + qv - b = qv - (b - bk) := by rw [ebr]; abel
          rw [e1, e2, hs' _ hs1]; exact hf'
        · push_cast at hm ⊢
          omega
    rcases hspec with ⟨p', hon, hk, hne, hne0, hnk, hp', hok⟩ | ⟨t, hp8, hon, hne, hne0, hr, ht, hok⟩ |
        ⟨axis, cc, hc1, hc2, hp8, hcr, hne, hne0, hr, hall⟩
    · -- king step
      have hpl := small_local hp'
      have hne' : p' ≠ q - bk := fun h => hne ((eq_transfer hmq hpl).1 h.symm).symm
      have hpon : OnBoard n (bk + p') := onWX_onBoard hn hb hwk' (qa_onBoard hb hq' hmq) hon
      obtain ⟨c1, c2⟩ := cont p' (q - bk) u hq' hpon hp' hmq hsucc hok
      rw [← eq] at c1 c2
      refine ⟨bk + p', q, ?_, c1, c2⟩
      left
      refine ⟨rfl, hpon, ?_, ?_, ?_, ?_⟩
      · rw [ewk]; exact (kadj_trans bk _ _).2 hk
      · intro h; rw [eq] at h; exact hne' (cancel h)
      · intro h; exact hne0 (cancelO h)
      · intro h; apply hnk
        have h' : KAdj (bk + p') (bk + O) := by rwa [add_O]
        exact (kadj_trans bk _ _).1 h'
    · -- queen move to a square within 8
      have htl := small_local ht
      have hmt : OMA.KQK.Upper.matchQ 16 t t := by
        unfold OMA.KQK.Upper.matchQ OMA.KQK.Upper.same; simp
      have hton : OnBoard n (bk + t) := onWX_onBoard hn hb hwk' (qa_onBoard hb hq' hmq) hon
      obtain ⟨c1, c2⟩ := cont (wk - bk) t t hton hwk' hp8 hmt (fun _ _ => rfl) hok
      rw [← ewk] at c1 c2
      refine ⟨wk, bk + t, ?_, c1, c2⟩
      right
      refine ⟨rfl, hton, ?_, ?_, ?_⟩
      · intro h; apply hne; rw [ewk] at h; exact cancel h
      · intro h; exact hne0 (cancelO h)
      · have hl : ∀ s, (s = wk - bk ∨ s = O) → OMA.KQK.Upper.Local s := by
          rintro s (rfl | rfl)
          · exact small_local hp8
          · exact O_local
        have h1 := (reach_transfer hmq htl hl).2 hr
        have := (reach2_trans bk (wk - bk) (q - bk) t).2 h1
        rw [← ewk, ← eq] at this
        exact this
    · -- coordinate slide of the queen
      have hcc : -8 ≤ cc ∧ cc ≤ 8 := ⟨hc1, hc2⟩
      have hpl := small_local hp8
      have hl : ∀ s, (s = wk - bk ∨ s = O) → OMA.KQK.Upper.Local s := by
        rintro s (rfl | rfl)
        · exact hpl
        · exact O_local
      set z := slideT axis cc (q - bk) with hz
      have hzne : z ≠ wk - bk := slide_ne axis hmq hp8 hne
      have hzne0 : z ≠ O := slide_ne axis hmq (by unfold Small O; decide) hne0
      obtain ⟨u', hu', hmz, hcz, hsz⟩ := rep_of z hzne0
      have hbO : OnBoard n (bk + O) := by rw [add_O]; exact hb
      have hzon : OnBoard n (bk + z) :=
        slide_onBoard5 axis hq' (onWX_onBoard hn hb hwk' hbO hcr)
      have hok := hall u' hu' (by rw [← hcz]; exact slide_core axis hmq hcc)
      obtain ⟨c1, c2⟩ := cont (wk - bk) z u' hzon hwk' hp8 hmz hsz hok
      rw [← ewk] at c1 c2
      refine ⟨wk, bk + z, ?_, c1, c2⟩
      right
      refine ⟨rfl, hzon, ?_, ?_, ?_⟩
      · intro h; apply hzne; rw [ewk] at h; exact cancel h
      · intro h; exact hzne0 (cancelO h)
      · have h1 := slide_reach axis hmq hcc hl hr
        have := (reach2_trans bk (wk - bk) (q - bk) z).2 h1
        rw [← ewk, ← eq] at this
        exact this

end OMA.KQK.UpperSound2

/-! Connect the finite enumeration used by the bit planes to the integer edge
codes used in the soundness theorem. An offset may have lost information at
the cap. Thus every allowed successor must occur, even for the capped cases. -/
namespace OMA.KQK.UpperSound2

open OMA.S_oeis_a225551

def unpackCode (c : UC.Code) : Code :=
  ⟨c.E, c.oL, c.oR, c.oD, c.oU⟩

def Bounded (c : Code) : Prop :=
  (0 ≤ c.E ∧ c.E ≤ 3) ∧ (0 ≤ c.oL ∧ c.oL ≤ 3) ∧ (0 ≤ c.oR ∧ c.oR ≤ 3) ∧
  (0 ≤ c.oD ∧ c.oD ≤ 3) ∧ (0 ≤ c.oU ∧ c.oU ≤ 3) ∧
  (c.oL = 0 ∨ c.oR = 0 ∨ c.oD = 0 ∨ c.oU = 0)

lemma bounded_real {n : ℕ} {b : V} (h : OnBoard n b) : Bounded (code n b) := by
  obtain ⟨he, hl, hr, hd, hu⟩ := eT_facts h
  have hz : b.1 = eT n b ∨ (n : ℤ) - 1 - b.1 = eT n b ∨ b.2 = eT n b ∨
      (n : ℤ) - 1 - b.2 = eT n b := by unfold eT; omega
  simp only [Bounded, code]
  omega

lemma bounded_next {c c' : Code} {r : V} (h : Bounded c) (hr : Small 1 r)
    (hb : OnBk c r) (hs : CodeStep c r c') : Bounded c' := by
  obtain ⟨he, hl, ht, hd, hu, hz⟩ := h
  obtain ⟨hx, hx', hy, hy'⟩ := hr
  obtain ⟨b₁, b₂, b₃, b₄⟩ := hb
  obtain ⟨s₀, s₁, s₂, s₃, s₄⟩ := hs
  have hΔ : -1 ≤ dE c r ∧ dE c r ≤ 1 := by unfold dE; omega
  have hE : -c.E ≤ dE c r := by unfold dE; omega
  have ha : ∀ o δ x : ℤ, stepO o δ (dE c r) x → -1 ≤ δ →
      dE c r ≤ o + δ → (0 ≤ x ∧ x ≤ 3) ∧ (o + δ = dE c r → x = 0) := by
    unfold stepO
    intros
    omega
  obtain ⟨l, zl⟩ := ha _ _ _ s₁ hx (by unfold dE; omega)
  obtain ⟨t, zt⟩ := ha _ _ _ s₂ (by omega) (by unfold dE; omega)
  obtain ⟨d, zd⟩ := ha _ _ _ s₃ hy (by unfold dE; omega)
  obtain ⟨u, zu⟩ := ha _ _ _ s₄ (by omega) (by unfold dE; omega)
  refine ⟨?_, l, t, d, u, ?_⟩
  · unfold stepE at s₀
    omega
  · unfold dE at zl zt zd zu
    omega

lemma valid_iff (c : UC.Code) : UC.validC c = true ↔ ValidC (unpackCode c) := by
  unfold UC.validC UC.LL UC.HH
  simp only [ValidC, unpackCode, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  omega

lemma code_coverage (c : Code) (hb : Bounded c) (hv : ValidC c) :
    ∃ i < UC.codes.size, unpackCode (UC.codes.getD i default) = c := by
  let z : UC.Code := ⟨c.E.toNat, c.oL.toNat, c.oR.toNat, c.oD.toNat, c.oU.toNat⟩
  obtain ⟨he, hl, hr, hd, hu, hz⟩ := hb
  have eq : unpackCode z = c := by
    simp [z, unpackCode, he.1, hl.1, hr.1, hd.1, hu.1]
  have mem : z ∈ UC.codes := by
    rw [UC.codes, List.mem_toArray, List.mem_filter]
    refine ⟨?_, (valid_iff _).2 (eq.symm ▸ hv)⟩
    simp only [UC.allCodes, List.mem_flatMap, List.mem_range, List.mem_filterMap, UC.LL, UC.HH]
    refine ⟨z.E, ?_, z.oL, ?_, z.oR, ?_, z.oD, ?_, z.oU, ?_, ?_⟩
    all_goals simp only [z]; try omega
    split
    · simp at *
      omega
    · rfl
  obtain ⟨i, hi, hi'⟩ := Array.getElem_of_mem mem
  exact ⟨i, hi, by rw [Array.getD, dif_pos hi]; exact (congrArg unpackCode hi').trans eq⟩

lemma real_coverage {n : ℕ} {b : V} (hn : 18 ≤ n) (hb : OnBoard n b) :
    ∃ i < UC.codes.size, unpackCode (UC.codes.getD i default) = code n b :=
  code_coverage _ (bounded_real hb) (valid_code hn hb)

lemma offset_iff (o o' : ℕ) (δ Δ : ℤ) :
    UC.stepO o δ Δ o' = true ↔ stepO o δ Δ o' := by
  unfold UC.stepO UC.HH stepO
  split <;> simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] <;> omega

lemma edge_iff (e e' : ℕ) (Δ : ℤ) :
    UC.stepE e Δ e' = true ↔ stepE e Δ e' := by
  by_cases h : e < 3 <;> simp [UC.stepE, UC.LL, stepE, h]
  omega


lemma dir_coverage {r : V} (h : KAdj O r) : ∃ a < 8, dir a = r := by
  obtain ⟨x, y⟩ := r
  simp only [KAdj, O, ne_eq, Prod.mk.injEq, zero_sub, abs_neg, abs_le] at h
  have hx : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  have hy : y = -1 ∨ y = 0 ∨ y = 1 := by omega
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
  all_goals first | exact (h.1 ⟨rfl,rfl⟩).elim | decide

lemma onbk_iff (c : UC.Code) (r : V) :
    UC.onbk c r.1 r.2 = true ↔ OnBk (unpackCode c) r := by
  simp only [UC.onbk, OnBk, unpackCode, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  omega

lemma inside_iff (c : UC.Code) (r : V) :
    UC.insideC c r.1 r.2 = true ↔ InsideC (unpackCode c) r := by
  unfold UC.insideC UC.HH UC.LL
  split
  · simp only [InsideC, unpackCode]
    exact iff_of_true trivial (by intro h; omega)
  · simp only [InsideC, unpackCode, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    omega

lemma lo_eq (e o t : ℕ) : UC.lo e o t = lo e o t := by
  unfold UC.lo UC.LL UC.HH lo
  dsimp only
  apply if_congr _ rfl rfl
  simp

lemma onbX_iff (c : UC.Code) (p u t : V) (localQ : Bool) :
    UC.onbX c p.1 p.2 localQ u.1 u.2 t.1 t.2 = true ↔
      OnWX (unpackCode c) p (if localQ then u else O) t := by
  cases localQ <;> simp [UC.onbX, unpackCode, OnWX, lo_eq, O, and_assoc]

lemma succ_iff (c : UC.Code) (a i : ℕ) :
    i ∈ UC.succ c a ↔ i < UC.codes.size ∧
      CodeStep (unpackCode c) (dir a) (unpackCode (UC.codes.getD i default)) := by
  simp only [UC.succ, List.mem_filter, List.mem_range, Bool.and_eq_true,
    edge_iff, offset_iff, and_assoc]
  rfl

theorem successor_coverage {c : UC.Code} {c' : Code} {a : ℕ}
    (h : Bounded (unpackCode c)) (hr : Small 1 (dir a))
    (hb : OnBk (unpackCode c) (dir a))
    (hs : CodeStep (unpackCode c) (dir a) c') (hv : ValidC c') :
    ∃ i ∈ UC.succ c a, unpackCode (UC.codes.getD i default) = c' := by
  obtain ⟨i, hi, eq⟩ := code_coverage c' (bounded_next h hr hb hs) hv
  exact ⟨i, (succ_iff _ _ _).2 ⟨hi, by rwa [eq]⟩, eq⟩

/-- An input lane can use only these five neighboring layers. The check uses
a ceiling of 26 on the successor threshold, always in White's favor. -/
theorem next_layer {c c' : Code} {r : V} (hc : Bounded c) (hr : Small 1 r)
    (hs : CodeStep c r c') (j : ℕ) (hj : j ≤ 26)
    (ok : 2 * (dE c r + 1) ≤ (j : ℤ) + 1) :
    let j' := min ((j : ℤ) + 1 - 2 * (dE c r + 1)) 26
    0 ≤ j' ∧ j' - 6 + 2 * dE c r ≤ (j : ℤ) - 6 - 1 ∧
    (j : ℤ) + 2 * c.E - 3 ≤ j' + 2 * c'.E ∧
    j' + 2 * c'.E ≤ (j : ℤ) + 2 * c.E + 1 := by
  obtain ⟨he, hl, ht, hd, hu, hz⟩ := hc
  obtain ⟨hx, hx', hy, hy'⟩ := hr
  have hΔ : -1 ≤ dE c r ∧ dE c r ≤ 1 := by unfold dE; omega
  have h := hs.1
  unfold stepE at h
  dsimp only
  omega

end OMA.KQK.UpperSound2

/-! # Upper-bound checker: generic bit lemmas (Math Bot)
Layout: bit 384 * P + s, P < 361 (White king offset), s < 384 (queen slot). -/

namespace OMA.KQK.UB

def NB : ℕ := 138624

theorem testBit_mask (n i : ℕ) : ((1 <<< n) - 1).testBit i = decide (i < n) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]

theorem testBit_FULL (i : ℕ) : FULL.testBit i = decide (i < NB) := testBit_mask _ _


theorem testBit_ps_nonneg {x : ℕ} {d : ℤ} (hd : 0 ≤ d) (i : ℕ) :
    (ps x d).testBit i = x.testBit (i + d.toNat) := by
  unfold ps; rw [if_pos hd, Nat.testBit_shiftRight, Nat.add_comm]

theorem testBit_ps_neg {x : ℕ} {d : ℤ} (hd : d < 0) (i : ℕ) :
    (ps x d).testBit i = (decide (i < NB) && decide (d.natAbs ≤ i) && x.testBit (i - d.natAbs)) := by
  unfold ps; rw [if_neg (by omega), Nat.testBit_land, Nat.testBit_shiftLeft, testBit_FULL]
  cases decide (i < NB) <;> cases decide (d.natAbs ≤ i) <;> simp

/-- the general form: for i + d in range, bit i of ps x d is bit (i + d) of x -/
theorem testBit_ps {x : ℕ} {d : ℤ} {i j : ℕ} (hij : (j : ℤ) = i + d) (hi : i < NB) :
    (ps x d).testBit i = x.testBit j := by
  by_cases hd : 0 ≤ d
  · rw [testBit_ps_nonneg hd]; congr 1; omega
  · have hd : d < 0 := lt_of_not_ge hd
    rw [testBit_ps_neg hd]
    have h1 : d.natAbs ≤ i := by omega
    have h2 : i - d.natAbs = j := by omega
    simp [hi, h1, h2]

/-- one 384-bit row per White-king index P < 361 -/
def rowWise (g : ℕ → ℕ) : ℕ := (List.range 361).foldl (fun acc P => acc ||| (g P <<< (384 * P))) 0

theorem testBit_rowWise_aux (g : ℕ → ℕ) (hg : ∀ P, g P < 2 ^ 384) {P s : ℕ} (hs : s < 384) :
    ∀ n, ((List.range n).foldl (fun acc P => acc ||| (g P <<< (384 * P))) 0).testBit (384 * P + s) =
      (decide (P < n) && (g P).testBit s) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.testBit_lor, ih,
      Nat.testBit_shiftLeft]
    rcases Nat.lt_trichotomy P n with h | h | h
    · have e1 : decide (P < n) = true := by simp [h]
      have e2 : decide (P < n + 1) = true := by simp; omega
      have e3 : decide (384 * P + s ≥ 384 * n) = false := by simp; omega
      rw [e1, e2, e3]; simp
    · subst h
      have e1 : decide (P < P) = false := by simp
      have e2 : decide (P < P + 1) = true := by simp
      have e3 : decide (384 * P + s ≥ 384 * P) = true := by simp
      have e4 : 384 * P + s - 384 * P = s := by omega
      rw [e1, e2, e3, e4]; simp
    · have e1 : decide (P < n) = false := by simp; omega
      have e2 : decide (P < n + 1) = false := by simp; omega
      have e4 : (g n).testBit (384 * P + s - 384 * n) = false := by
        apply Nat.testBit_lt_two_pow
        calc g n < 2 ^ 384 := hg n
          _ ≤ 2 ^ (384 * P + s - 384 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [e1, e2, e4]; simp

theorem testBit_rowWise (g : ℕ → ℕ) (hg : ∀ P, g P < 2 ^ 384) {P s : ℕ} (hs : s < 384) :
    (rowWise g).testBit (384 * P + s) = (decide (P < 361) && (g P).testBit s) :=
  testBit_rowWise_aux g hg hs 361

/-- a 384-bit slot pattern from a predicate -/
def slotBits (f : ℕ → Bool) : ℕ := (List.range 384).foldl (fun acc s => if f s then acc ||| (1 <<< s) else acc) 0

theorem slotBits_aux (f : ℕ → Bool) : ∀ n, n ≤ 384 →
    ((List.range n).foldl (fun acc s => if f s then acc ||| (1 <<< s) else acc) 0) < 2 ^ 384 ∧
    ∀ i, ((List.range n).foldl (fun acc s => if f s then acc ||| (1 <<< s) else acc) 0).testBit i =
      (decide (i < n) && f i) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    obtain ⟨hlt, hbit⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hf : f n = true
    · rw [if_pos hf]
      refine ⟨?_, ?_⟩
      · apply Nat.or_lt_two_pow hlt
        rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
      · intro i
        rw [Nat.testBit_lor, hbit, Nat.one_shiftLeft, Nat.testBit_two_pow]
        by_cases hi : i = n
        · subst hi; simp [hf]
        · have : (n == i) = false := by simp; omega
          by_cases h2 : i < n
          · simp [h2, show i < n + 1 by omega]; intro h; exact absurd h.symm hi
          · simp [h2, show ¬ i < n + 1 by omega]; intro h; exact absurd h.symm hi
    · rw [if_neg hf]
      refine ⟨hlt, fun i => ?_⟩
      rw [hbit]
      by_cases hi : i = n
      · subst hi; simp [hf]
      · by_cases h2 : i < n
        · simp [h2, show i < n + 1 by omega]
        · simp [h2, show ¬ i < n + 1 by omega]

theorem slotBits_lt (f : ℕ → Bool) : slotBits f < 2 ^ 384 := (slotBits_aux f 384 le_rfl).1

theorem testBit_slotBits (f : ℕ → Bool) (i : ℕ) : (slotBits f).testBit i = (decide (i < 384) && f i) :=
  (slotBits_aux f 384 le_rfl).2 i

end OMA.KQK.UB

namespace OMA.KQK.UB

/-- bit z of x, as a predicate on integer positions, inside [0, NB) -/
def Bt (x : ℕ) (z : ℤ) : Prop := 0 ≤ z ∧ z < NB ∧ x.testBit z.toNat = true

theorem Bt_and {x y : ℕ} {z : ℤ} : Bt (x &&& y) z ↔ Bt x z ∧ Bt y z := by
  unfold Bt; rw [Nat.testBit_land]; simp only [Bool.and_eq_true]; tauto

theorem Bt_or {x y : ℕ} {z : ℤ} : Bt (x ||| y) z ↔ Bt x z ∨ Bt y z := by
  unfold Bt; rw [Nat.testBit_lor]; simp only [Bool.or_eq_true]; tauto

theorem Bt_ps {x : ℕ} (hx : x < 2 ^ NB) {d z : ℤ} : Bt (ps x d) z ↔ (0 ≤ z ∧ z < NB) ∧ Bt x (z + d) := by
  unfold Bt
  constructor
  · rintro ⟨h0, h1, h2⟩
    by_cases hd : 0 ≤ d
    · rw [testBit_ps_nonneg hd] at h2
      have hlt : z.toNat + d.toNat < NB := by
        by_contra hc
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h2
        exact absurd h2 (by simp)
      refine ⟨⟨h0, h1⟩, by omega, by omega, ?_⟩
      have : (z + d).toNat = z.toNat + d.toNat := by omega
      rw [this]; exact h2
    · have hd : d < 0 := lt_of_not_ge hd
      rw [testBit_ps_neg hd] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨⟨_, h3⟩, h4⟩ := h2
      refine ⟨⟨h0, h1⟩, by omega, by omega, ?_⟩
      have : (z + d).toNat = z.toNat - d.natAbs := by omega
      rw [this]; exact h4
  · rintro ⟨⟨h0, h1⟩, h2, h3, h4⟩
    refine ⟨h0, h1, ?_⟩
    have hi : z.toNat < NB := by omega
    rw [testBit_ps (j := (z + d).toNat) (by omega) hi]; exact h4

theorem lt_and {x y : ℕ} (hx : x < 2 ^ NB) : x &&& y < 2 ^ NB := lt_of_le_of_lt Nat.and_le_left hx
theorem lt_or {x y : ℕ} (hx : x < 2 ^ NB) (hy : y < 2 ^ NB) : x ||| y < 2 ^ NB := Nat.or_lt_two_pow hx hy
theorem lt_ps (x : ℕ) (hx : x < 2 ^ NB) (d : ℤ) : ps x d < 2 ^ NB := by
  unfold ps
  split_ifs
  · exact lt_of_le_of_lt (Nat.shiftRight_le _ _) hx
  · apply lt_of_le_of_lt Nat.and_le_right
    unfold FULL; rw [Nat.one_shiftLeft]; unfold NB; omega

/-- queen path: a target k steps away (1 ≤ k ≤ m), all squares strictly between empty -/
def Path (G E : ℤ → Prop) (δ : ℤ) (m : ℕ) (z : ℤ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ G (z + k * δ) ∧ ∀ j : ℕ, 1 ≤ j → j < k → E (z + j * δ)

def AllE (E : ℤ → Prop) (δ : ℤ) (m : ℕ) (z : ℤ) : Prop := ∀ j : ℕ, 1 ≤ j → j ≤ m → E (z + j * δ)

theorem allE_double {E : ℤ → Prop} {δ : ℤ} {m : ℕ} {z : ℤ} :
    AllE E δ (2 * m) z ↔ AllE E δ m z ∧ AllE E δ m (z + m * δ) := by
  constructor
  · intro h; refine ⟨fun j h1 h2 => h j h1 (by omega), fun j h1 h2 => ?_⟩
    have := h (m + j) (by omega) (by omega)
    have e : z + ((m + j : ℕ) : ℤ) * δ = z + (m : ℤ) * δ + (j : ℤ) * δ := by push_cast; ring
    rwa [e] at this
  · rintro ⟨h1, h2⟩ j hj1 hj2
    by_cases hj : j ≤ m
    · exact h1 j hj1 hj
    · have := h2 (j - m) (by omega) (by omega)
      have e : z + (m : ℤ) * δ + ((j - m : ℕ) : ℤ) * δ = z + (j : ℤ) * δ := by
        rw [Nat.cast_sub (by omega)]; ring
      rwa [e] at this

theorem path_double {G E : ℤ → Prop} {δ : ℤ} {m : ℕ} (hm : 1 ≤ m) {z : ℤ} :
    Path G E δ (2 * m) z ↔ Path G E δ m z ∨ (AllE E δ m z ∧ Path G E δ m (z + m * δ)) := by
  constructor
  · rintro ⟨k, hk1, hk2, hg, he⟩
    by_cases hk : k ≤ m
    · exact Or.inl ⟨k, hk1, hk, hg, he⟩
    · refine Or.inr ⟨fun j h1 h2 => he j h1 (by omega), k - m, by omega, by omega, ?_, fun j h1 h2 => ?_⟩
      · have e : z + (m : ℤ) * δ + ((k - m : ℕ) : ℤ) * δ = z + (k : ℤ) * δ := by
          rw [Nat.cast_sub (by omega)]; ring
        rw [e]; exact hg
      · have := he (m + j) (by omega) (by omega)
        have e : z + ((m + j : ℕ) : ℤ) * δ = z + (m : ℤ) * δ + (j : ℤ) * δ := by push_cast; ring
        rwa [e] at this
  · rintro (⟨k, hk1, hk2, hg, he⟩ | ⟨ha, k, hk1, hk2, hg, he⟩)
    · exact ⟨k, hk1, by omega, hg, he⟩
    · refine ⟨m + k, by omega, by omega, ?_, fun j h1 h2 => ?_⟩
      · have e : z + ((m + k : ℕ) : ℤ) * δ = z + (m : ℤ) * δ + (k : ℤ) * δ := by push_cast; ring
        rw [e]; exact hg
      · by_cases hj : j ≤ m
        · exact ha j h1 hj
        · have := he (j - m) (by omega) (by omega)
          have e : z + (m : ℤ) * δ + ((j - m : ℕ) : ℤ) * δ = z + (j : ℤ) * δ := by
            rw [Nat.cast_sub (by omega)]; ring
          rwa [e] at this

end OMA.KQK.UB

/-! Soundness of the packed queen rays and Black reply intersection.
Only the forward direction is needed. Masking off an end of a lane can
lose a witness but cannot create one. Coordinates remain signed so that
shifting past zero cannot silently turn into reading bit zero. -/

namespace OMA.KQK.UB

abbrev Shift := Bool × ℕ

def delta (d : Shift) : ℤ := if d.1 then -(d.2 : ℤ) else d.2

def Lit (x : ℕ) (z : ℤ) : Prop := 0 ≤ z ∧ x.testBit z.toNat = true

theorem lit_and {x y : ℕ} {z : ℤ} : Lit (x &&& y) z ↔ Lit x z ∧ Lit y z := by
  simp only [Lit, Nat.testBit_land, Bool.and_eq_true]
  tauto

theorem lit_or {x y : ℕ} {z : ℤ} : Lit (x ||| y) z ↔ Lit x z ∨ Lit y z := by
  simp only [Lit, Nat.testBit_lor, Bool.or_eq_true]
  tauto

theorem lit_shift {F x : ℕ} {d : Shift} {z : ℤ} (h : Lit (UC.psB F x d) z) :
    Lit x (z + delta d) := by
  rcases d with ⟨b, k⟩
  rcases h with ⟨hz, h⟩
  cases b
  · simp only [UC.psB, cond_false, Nat.testBit_shiftRight] at h
    simp only [delta, Bool.false_eq_true, if_false, Lit]
    exact ⟨by omega, by convert h using 2; omega⟩
  · simp only [UC.psB, cond_true, Nat.testBit_land, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq] at h
    simp only [delta, if_true, Lit]
    exact ⟨by omega, by convert h.1.2 using 2; omega⟩

theorem delta_scale (d : Shift) (m : ℕ) :
    delta (d.1, m * d.2) = (m : ℤ) * delta d := by
  unfold delta
  split <;> simp

def Clear (d : Shift) (e m mask : ℕ) : Prop :=
  ∀ z, Lit mask z → AllE (Lit e) (delta d) m z

def Rays (d : Shift) (g e m win : ℕ) : Prop :=
  ∀ z, Lit win z → Path (Lit g) (Lit e) (delta d) m z

lemma clear_one (d : Shift) (F e : ℕ) : Clear d e 1 (UC.psB F e d) := by
  intro z h j hj h1
  have : j = 1 := by omega
  simpa [this] using lit_shift h

lemma clear_twice {d : Shift} {e m a : ℕ} (F : ℕ) (ha : Clear d e m a) :
    Clear d e (2*m) (a &&& UC.psB F a (d.1,m*d.2)) := by
  intro z h
  obtain ⟨h₁,h₂⟩ := lit_and.mp h
  have h' := lit_shift h₂
  rw [delta_scale] at h'
  exact allE_double.mpr ⟨ha _ h₁, ha _ h'⟩

lemma rays_one (d : Shift) (F g e : ℕ) : Rays d g e 1 (UC.psB F g d) := by
  intro z h
  exact ⟨1, le_rfl, le_rfl, by simpa using lit_shift h, fun j h₁ h₂ => by omega⟩

lemma rays_twice {d : Shift} {g e m a w : ℕ} (F : ℕ) (hm : 1 ≤ m)
    (ha : Clear d e m a) (hw : Rays d g e m w) :
    Rays d g e (2*m) (w ||| (a &&& UC.psB F w (d.1,m*d.2))) := by
  intro z h
  apply (path_double hm).mpr
  rcases lit_or.mp h with h | h
  · exact .inl (hw _ h)
  obtain ⟨h₁,h₂⟩ := lit_and.mp h
  have h' := lit_shift h₂
  rw [delta_scale] at h'
  exact .inr ⟨ha _ h₁, hw _ h'⟩

theorem fillB_sound {F g e : ℕ} {d : Shift} {A : List ℕ}
    (h : ∀ i : ℕ, i < 5 → Clear d e (2^i) (A.getD i 0)) :
    Rays d g e 32 (UC.fillB F g d A) := by
  have a := rays_twice F (by decide) (h 0 (by decide)) (rays_one d F g e)
  rw [pow_zero, one_mul] at a
  have b := rays_twice F (by decide) (h 1 (by decide)) a
  have c := rays_twice F (by decide) (h 2 (by decide)) b
  have f := rays_twice F (by decide) (h 3 (by decide)) c
  exact rays_twice F (by decide) (h 4 (by decide)) f

/-- The five actual propagation masks witness open segments of the
required lengths. Building them on the whole packed input avoids any
assumption about shifts commuting with repetition of one lane. -/
theorem clearMasks_sound (F e : ℕ) (d : Shift) (i : ℕ) (hi : i < 5) :
    Clear d e (2^i) ((KU.clearMasks F e d).getD i 0) := by
  have a := clear_one d F e
  have b := clear_twice F a
  rw [one_mul] at b
  have c := clear_twice F b
  have f := clear_twice F c
  have g := clear_twice F f
  interval_cases i
  · exact a
  · exact b
  · exact c
  · exact f
  · exact g

theorem packed_fill_sound (F g e : ℕ) (d : Shift) :
    Rays d g e 32 (UC.fillB F g d (KU.clearMasks F e d)) :=
  fillB_sound (clearMasks_sound F e d)

lemma fold_and_lit {α : Type} (f : α → ℕ) (l : List α) (init : ℕ) {z : ℤ}
    (h : Lit (l.foldl (fun acc a => acc &&& f a) init) z) :
    Lit init z ∧ ∀ a ∈ l, Lit (f a) z := by
  induction l generalizing init with
  | nil => exact ⟨h, by simp⟩
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := ih _ h
    obtain ⟨hx,hy⟩ := lit_and.mp ha
    exact ⟨hx, by simpa using And.intro hy hl⟩

theorem pullB_sound {F x : ℕ} {sg : List (Shift × ℕ)} {z : ℤ}
    (h : Lit (UC.pullB F x sg) z) (t : Shift × ℕ) (ht : t ∈ sg) (hm : ¬ Lit t.2 z) :
    Lit x (z + delta t.1) := by
  have hs := (fold_and_lit (fun t : Shift × ℕ => t.2 ||| UC.psB F x t.1) sg F h).2 t ht
  exact lit_shift ((lit_or.mp hs).resolve_left hm)

end OMA.KQK.UB

/-! Extract one specific legal continuation from the lane intersection.
The inside-failure mask is used as a don't-care value only when the
successor is impossible on the real board. -/

namespace OMA.KQK.UpperSound2
open OMA.KQK.UB

def nextThreshold (j dec : ℕ) := min (j + 1 - 2 * dec) 26

lemma threshold_cond (a : ℕ) :
    (cond (Nat.ble a 26) a 26) = min a 26 := by
  by_cases h : a ≤ 26
  · rw [Nat.ble_eq_true_of_le h, cond_true, min_eq_left h]
  · have e : Nat.ble a 26 = false := by simpa only [Bool.eq_false_iff, ne_eq, Nat.ble_eq] using h
    rw [e, cond_false, min_eq_right (by omega)]

theorem lane_extract {wi j dec i e j0 : ℕ} {z : ℤ} {xs : List (ℕ × ℕ × ℕ)}
    {ls : List KU.Ly} {ins : KU.Tr} {allowed : Bool}
    (mem : (i,e,j0) ∈ xs) (clear : ¬ Lit (KU.tget 8 ins i) z)
    (h : let v := KU.laneInp wi j ls ins (allowed, dec, xs)
         v.2 = true ∨ Lit v.1 z) :
    let k := nextThreshold j dec
    2 * dec ≤ j + 1 ∧ j0 ≤ k ∧
    Lit (KU.lget (ls.getD (k + 2 * e + 3 - wi) KU.E0) i) z := by
  have hn : xs.isEmpty = false := by cases xs <;> simp_all
  cases allowed
  · simp [KU.laneInp, Lit] at h
  simp only [KU.laneInp, Bool.not_true, Bool.false_eq_true, if_false, hn,
    threshold_cond] at h
  split at h
  · rename_i hlt
    simp only [Bool.false_eq_true, false_or] at h
    exact (clear ((fold_and_lit (fun s : ℕ × ℕ × ℕ => KU.tget 8 ins s.1)
      xs KU.FULL h).2 _ mem)).elim
  rename_i hge
  rw [Nat.blt_eq] at hge
  simp only [Bool.false_eq_true, false_or] at h
  let k := nextThreshold j dec
  let f (s : ℕ × ℕ × ℕ) := cond (Nat.blt k s.2.2) (KU.tget 8 ins s.1)
    (KU.lget (ls.getD (k + 2 * s.2.1 + 3 - wi) KU.E0) s.1)
  have hit := (fold_and_lit f xs KU.FULL h).2 _ mem
  dsimp only [f] at hit
  cases eq : Nat.blt k j0
  · rw [eq, cond_false] at hit
    rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq] at eq
    exact ⟨by omega, Nat.le_of_not_gt eq, hit⟩
  · rw [eq, cond_true] at hit
    contradiction

lemma lane_extract_at (x : Bool × ℕ × List (ℕ × ℕ × ℕ))
    {wi j i e j0 : ℕ} {z : ℤ} {ls : List KU.Ly} {ins : KU.Tr}
    (mem : (i,e,j0) ∈ x.2.2) (clear : ¬ Lit (KU.tget 8 ins i) z)
    (h : let v := KU.laneInp wi j ls ins x
         v.2 = true ∨ Lit v.1 z) :
    let k := nextThreshold j x.2.1
    2 * x.2.1 ≤ j + 1 ∧ j0 ≤ k ∧
    Lit (KU.lget (ls.getD (k + 2 * e + 3 - wi) KU.E0) i) z := by
  rcases x with ⟨b,d,t⟩
  exact lane_extract (allowed := b) (dec := d) (xs := t)
    (wi := wi) (j := j) (ls := ls) mem clear h

def moveLane (c : UC.Code) (a : ℕ) : Bool × ℕ × List (ℕ × ℕ × ℕ) :=
  let next := (UC.succ c a).map fun i =>
    let e := (UC.codes.getD i default).E
    (i, e, 7 - 2 * e)
  (UC.onbk c (UC.dxa a) (UC.dya a), (UC.dEa c a + 1).toNat, next)

/-- If a Black reply satisfies the indexed mask check, every compatible
coded successor whose bit is inside the board receives a valid budget. -/
theorem lane_reply {c : UC.Code} {a j : ℕ} {c' : Code} {z : ℤ}
    {ls : List KU.Ly} {ins : KU.Tr}
    (hc : Bounded (unpackCode c)) (hr : Small 1 (dir a))
    (hb : OnBk (unpackCode c) (dir a))
    (hs : CodeStep (unpackCode c) (dir a) c') (hv : ValidC c')
    (hj : j ≤ 26)
    (clear : ∀ i < UC.codes.size, unpackCode (UC.codes.getD i default) = c' →
      ¬ Lit (KU.tget 8 ins i) z)
    (h : let v := KU.laneInp (j + 2*c.E) j ls ins (moveLane c a)
         v.2 = true ∨ Lit v.1 z) :
    ∃ i k : ℕ, i < UC.codes.size ∧ unpackCode (UC.codes.getD i default) = c' ∧
      k ≤ 26 ∧ 7 ≤ k + 2 * c'.E.toNat ∧
      (k : ℤ) - 6 + 2 * dE (unpackCode c) (dir a) ≤ (j : ℤ) - 6 - 1 ∧
      j + 2*c.E ≤ k + 2 * c'.E.toNat + 3 ∧
      (k + 2 * c'.E.toNat + 3 - (j + 2*c.E)) < 5 ∧
      Lit (KU.lget (ls.getD (k + 2 * c'.E.toNat + 3 - (j + 2*c.E)) KU.E0) i) z := by
  obtain ⟨i, hi, eq⟩ := successor_coverage hc hr hb hs hv
  have ilt := ((succ_iff _ _ _).mp hi).1
  let e := (UC.codes.getD i default).E
  have he : c'.E = (e : ℤ) := by rw [← eq]; rfl
  have men : (i,e,7-2*e) ∈ (moveLane c a).2.2 := by
    simp only [moveLane, List.mem_map]
    exact ⟨i, hi, rfl⟩
  have hdec : (moveLane c a).2.1 = (dE (unpackCode c) (dir a) + 1).toNat := rfl
  have hh := lane_extract_at (moveLane c a) (wi := j + 2*c.E) (j := j)
    (ls := ls) men (clear i ilt eq) h
  rw [hdec] at hh
  obtain ⟨hok,hlo,hit⟩ := hh
  have step := next_layer hc hr hs j hj (by omega)
  have hd : -1 ≤ dE (unpackCode c) (dir a) := by
    have ⟨_,l,r,d,u,_⟩ := hc
    unfold Small at hr
    unfold dE
    omega
  have hE : (unpackCode c).E = (c.E : ℤ) := rfl
  refine ⟨i, nextThreshold j (dE (unpackCode c) (dir a) + 1).toNat, ilt, eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact min_le_right _ _
  · rw [he, Int.toNat_natCast]
    omega
  · unfold nextThreshold
    omega
  · unfold nextThreshold
    omega
  · unfold nextThreshold
    omega
  · rw [he, Int.toNat_natCast]
    exact hit

end OMA.KQK.UpperSound2

/-! Board clipping for actual successor planes. A set bit from the
impossible-position mask cannot be used as a winning continuation. -/

namespace OMA.KQK.UpperSound2
open OMA.KQK.UB
open OMA.KQK.UF (testBit_mul_rpr testBit_box testBit_sbox)

lemma local_slot (s : ℕ) :
    _root_.UF.LOC.testBit s = true ↔ UC.isLocal s = true := by
  have eq := testBit_sbox (a := 1) (b := 17) (d := 1) (e := 17)
    (x := s/19) (y := s%19) (by omega) (by decide)
  rw [Nat.div_add_mod] at eq
  unfold _root_.UF.LOC
  rw [eq]
  simp only [UC.isLocal, UC.cheb, UC.cx, UC.cy, Bool.and_eq_true, decide_eq_true_eq, max_le_iff]
  omega

lemma rep_at {v s p : ℕ} (hv : v < 2 ^ 384) (hs : s < 384) (hp : p < 361) :
    (_root_.UF.rep v).testBit (384*p+s) = v.testBit s := by
  unfold _root_.UF.rep _root_.UF.REP
  rw [testBit_mul_rpr (by decide) hv]
  rw [show (384*p+s)/384 = p by omega, show (384*p+s)%384 = s by omega]
  simp [hp]

lemma limits (c : UC.Code) {x y : ℕ} (hx : x < 19) (hy : y < 19) :
    (_root_.UF.xmin c ≤ x ∧ x ≤ _root_.UF.xmax c ∧
      _root_.UF.ymin c ≤ y ∧ y ≤ _root_.UF.ymax c) ↔
      InsideC (unpackCode c) ((x : ℤ)-9, (y : ℤ)-9) := by
  simp only [_root_.UF.xmin, _root_.UF.xmax, _root_.UF.ymin, _root_.UF.ymax,
    Bool.or_eq_true, decide_eq_true_eq, InsideC, unpackCode]
  split_ifs <;> omega

lemma insB_at (c : UC.Code) {s : ℕ} (hs : s < 361) :
    (_root_.UF.insB c).testBit s = true ↔ InsideC (unpackCode c) (UC.cx s, UC.cy s) := by
  have he : _root_.UF.ymax c < 19 := by unfold _root_.UF.ymax; split <;> omega
  have h := testBit_sbox (a := _root_.UF.xmin c) (b := _root_.UF.xmax c)
    (d := _root_.UF.ymin c) (x := s/19) (y := s%19) (by omega) he
  rw [Nat.div_add_mod] at h
  exact h.trans (limits c (by omega) (by omega))

theorem clear_inside (c : UC.Code) {p s : ℕ} (hp : p < 361) (hs : s < 369)
    (hw : InsideC (unpackCode c) (UC.cx p, UC.cy p))
    (hq : UC.isLocal s = true → InsideC (unpackCode c) (UC.cx s, UC.cy s)) :
    ¬ Lit (_root_.UF.insFail c) ((384*p+s : ℕ) : ℤ) := by
  have he : _root_.UF.ymax c < 19 := by unfold _root_.UF.ymax; split <;> omega
  have ha : _root_.UF.xmin c < 19 := by unfold _root_.UF.xmin; split <;> omega
  have box := testBit_box (b := _root_.UF.xmax c) (d := _root_.UF.ymin c)
    (x := p/19) (y := p%19) (j := s) (by omega) (by omega) ha he
  rw [Nat.div_add_mod] at box
  have good := box.mpr ((limits c (x := p/19) (y := p%19) (by omega) (by omega)).mpr hw)
  have hf : _root_.UF.FULL.testBit (384*p+s) = true := by
    unfold _root_.UF.FULL
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    omega
  have bound : (_root_.UF.LOC ^^^ (_root_.UF.LOC &&& _root_.UF.insB c)) < 2^384 := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    have hl : _root_.UF.LOC.testBit i = false := by
      rw [Bool.eq_false_iff, ne_eq, local_slot]
      simp only [UC.isLocal, Bool.and_eq_true, decide_eq_true_eq]
      omega
    simp only [Nat.testBit_xor, Nat.testBit_and, hl]
    rfl
  have qq : (_root_.UF.LOC ^^^ (_root_.UF.LOC &&& _root_.UF.insB c)).testBit s = false := by
    rw [Nat.testBit_xor, Nat.testBit_and]
    cases h : _root_.UF.LOC.testBit s
    · rfl
    · have hl := (local_slot _).mp h
      have hlt : s < 361 := by
        simp only [UC.isLocal, Bool.and_eq_true, decide_eq_true_eq] at hl
        exact hl.1
      rw [(insB_at c hlt).mpr (hq hl)]
      rfl
  intro h
  have bit := h.2
  rw [Int.toNat_natCast, _root_.UF.insFail, Nat.testBit_or, Nat.testBit_xor,
    good, hf, rep_at bound (by omega) hp, qq] at bit
  contradiction

lemma tree_tail (d : ℕ) (l : List ℕ) :
    (KU.tofList d l).2 = l.drop (2^d) := by
  induction d generalizing l with
  | zero => cases l <;> rfl
  | succ d ih =>
    simp only [KU.tofList, ih, List.drop_drop, pow_succ, Nat.mul_two]

lemma tree_get (d : ℕ) (l : List ℕ) (i : ℕ) :
    KU.tget d (KU.tofList d l).1 i = l.getD (i % 2^d) 0 := by
  induction d generalizing l with
  | zero =>
    simp only [KU.tofList, KU.tget, pow_zero, Nat.mod_one]
    cases l <;> rfl
  | succ d ih =>
    simp only [KU.tofList, KU.tget, tree_tail, Nat.shiftRight_eq_div_pow, ih]
    rw [pow_succ, Nat.mod_mul]
    have h : i / 2^d % 2 = 0 ∨ i / 2^d % 2 = 1 := by omega
    rcases h with h|h
    · rw [h, Nat.mul_zero, Nat.add_zero]; rfl
    · rw [h, Nat.mul_one, Nat.add_comm (i % 2^d)]
      change (l.drop (2^d)).getD (i % 2^d) 0 = _
      simp only [List.getD, List.getElem?_drop]

set_option maxRecDepth 10000 in
lemma code_count : UC.codes.size = 247 := by decide +kernel

lemma tree_lookup {i : ℕ} (hi : i < UC.codes.size) :
    KU.tget 8 (KU.mkTr KU.INSL) i = _root_.UF.insFail (UC.codes.getD i default) := by
  have hi' : i < 2^8 := by rw [code_count] at hi; omega
  rw [KU.mkTr, tree_get, Nat.mod_eq_of_lt hi']
  have hl : i < UC.codes.toList.length := by simpa using hi
  unfold KU.INSL
  have e : UC.codes.toList[i]? = some UC.codes[i] :=
    List.getElem?_eq_some_iff.mpr ⟨hl, Array.getElem_toList hl⟩
  rw [List.getD, List.getElem?_map, e, Array.getD, dif_pos hi]
  rfl

theorem inside_lane_reply {c : UC.Code} {a j p s : ℕ} {c' : Code} {ls : List KU.Ly}
    (hc : Bounded (unpackCode c)) (hr : Small 1 (dir a))
    (hb : OnBk (unpackCode c) (dir a))
    (hs : CodeStep (unpackCode c) (dir a) c') (hv : ValidC c')
    (hj : j ≤ 26) (hp : p < 361) (ht : s < 369)
    (hw : InsideC c' (UC.cx p, UC.cy p))
    (hq : UC.isLocal s = true → InsideC c' (UC.cx s, UC.cy s))
    (h : let v := KU.laneInp (j + 2*c.E) j ls (KU.mkTr KU.INSL) (moveLane c a)
         v.2 = true ∨ Lit v.1 ((384*p+s : ℕ) : ℤ)) :
    ∃ i k : ℕ, i < UC.codes.size ∧ unpackCode (UC.codes.getD i default) = c' ∧
      k ≤ 26 ∧ 7 ≤ k + 2 * c'.E.toNat ∧
      (k : ℤ) - 6 + 2 * dE (unpackCode c) (dir a) ≤ (j : ℤ) - 6 - 1 ∧
      j + 2*c.E ≤ k + 2 * c'.E.toNat + 3 ∧
      (k + 2 * c'.E.toNat + 3 - (j + 2*c.E)) < 5 ∧
      Lit (KU.lget (ls.getD (k + 2 * c'.E.toNat + 3 - (j + 2*c.E)) KU.E0) i)
        ((384*p+s : ℕ) : ℤ) := by
  refine lane_reply (ins := KU.mkTr KU.INSL) (ls := ls) hc hr hb hs hv hj ?_ h
  intro i hi eq
  rw [tree_lookup hi]
  rw [← eq] at hw hq
  exact clear_inside _ hp ht hw hq

end OMA.KQK.UpperSound2

/-! Meanings of threshold planes and of Black's eight input lanes.
The coordinates in this file are relative to Black, as in sound5. -/

namespace OMA.KQK.UpperSound2

open OMA.KQK.UB OMA.S_oeis_a225551


def window (t : Layers) (w : ℕ) : List KU.Ly :=
  [t (w-3), t (w-2), t (w-1), t w, t (w+1)]

lemma window_get (t : Layers) {w r : ℕ} (hw : 3 ≤ w) (h : r + 3 - w < 5) (h' : w ≤ r+3) :
    (window t w).getD (r + 3 - w) KU.E0 = t r := by
  generalize he : r + 3 - w = k at *
  interval_cases k
  · rw [show r = w-3 by omega]; rfl
  · rw [show r = w-2 by omega]; rfl
  · rw [show r = w-1 by omega]; rfl
  · rw [show r = w by omega]; rfl
  · rw [show r = w+1 by omega]; rfl

lemma cls_local {s : ℕ} (h : UC.isLocal s = true) :
    UC.clsOf s = (UC.cx s, UC.cy s) ∧ Small 8 (UC.clsOf s) := by
  simp only [UC.isLocal, Bool.and_eq_true, decide_eq_true_eq] at h
  have hr : UC.isRing s = false := by
    simp only [UC.isRing, Bool.eq_false_iff, ne_eq, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq]
    omega
  rw [UC.clsOf, if_pos h.1, hr]
  refine ⟨rfl, ?_⟩
  change Small 8 (UC.cx s, UC.cy s)
  unfold Small
  simp only [UC.cheb, max_le_iff] at h
  dsimp only
  omega

def At (t : Layers) (c : Code) (p q : V) (f : ℤ) : Prop :=
  Bounded c ∧ InsideC c p ∧ (Small 8 q → InsideC c q) ∧
  ∃ i j P s : ℕ, i < UC.codes.size ∧ unpackCode (UC.codes.getD i default) = c ∧
    P < 361 ∧ (UC.cx P, UC.cy P) = p ∧ s < 369 ∧ UC.clsOf s = q ∧
    j ≤ 26 ∧ 7 ≤ j + 2 * c.E.toNat ∧ f = (j : ℤ) - 6 ∧
    Lit (KU.lget (t (j + 2 * c.E.toNat)) i) ((384*P+s : ℕ) : ℤ)

def Accepted (t : Layers) (c : UC.Code) (j a P s : ℕ) : Prop :=
  let w := j + 2*c.E
  let input := KU.laneInp w j (window t w) (KU.mkTr KU.INSL) (moveLane c a)
  input.2 = true ∨ Lit input.1 ((384*P+s : ℕ) : ℤ)

/-- Interpreting the eight lane tests. An attack, stalemate or queen capture is
tested before consulting the continuation plane. -/
theorem black_of_lanes {t : Layers} {c : UC.Code} {j : ℕ} {p u : V}
    (hc : Bounded (unpackCode c)) (hj : j ≤ 26) (hw : 7 ≤ j + 2*c.E)
    (live : Attacked p u O ∨ ∃ r, ABMove (unpackCode c) p u r)
    (all : ∀ a < 8, ABMove (unpackCode c) p u (dir a) →
      dir a ≠ u ∧ ∃ P s : ℕ, P < 361 ∧ (UC.cx P, UC.cy P) = p - dir a ∧
        s < 369 ∧ UC.clsOf s = qcore (u - dir a) ∧ Accepted t c j a P s) :
    BlackOK5 (At t) (unpackCode c) p u ((j : ℤ) - 6 - 1) := by
  refine ⟨live, ?_⟩
  intro r hr
  obtain ⟨a, ha, rfl⟩ := dir_coverage hr.2.1
  obtain ⟨hnc,P,s,hP,eP,hs,es,hit⟩ := all a ha hr
  refine ⟨hnc, ?_⟩
  intro c' hstep hv hp hq
  have small : Small 1 (dir a) := by
    have h := kadj_small1 hr.2.1
    change Small 1 (dir a - 0) at h
    rwa [sub_zero] at h
  have hp' : InsideC c' (UC.cx P, UC.cy P) := by rwa [eP]
  have hq' : UC.isLocal s = true → InsideC c' (UC.cx s, UC.cy s) := by
    intro h
    obtain ⟨he,hl⟩ := cls_local h
    rw [← he, es]
    exact hq (es ▸ hl)
  obtain ⟨i,k,hi,eq,hk,hlo,hcost,hstart,hlen,hbit⟩ :=
    inside_lane_reply (ls := window t (j + 2*c.E)) hc small hr.1 hstep hv hj hP hs hp' hq' hit
  rw [window_get t (w := j + 2*c.E) (r := k + 2*c'.E.toNat) (by omega) hlen hstart] at hbit
  exact ⟨(k : ℤ)-6, ⟨bounded_next hc small hr.1 hstep, hp, hq, i, k, P, s,
    hi, eq, hP, eP, hs, es, hk, hlo, rfl, hbit⟩, hcost⟩

end OMA.KQK.UpperSound2

/-! The 289 inner squares, 72 boundary slots and eight off-grid classes
are a lossless numbering of the queen classes used by sound5. -/

namespace OMA.KQK.UpperSound2
open OMA.KQK.Upper (wedge)

lemma grid_coords {x y : ℤ} (h : Small 9 (x,y)) :
    UC.gi x y < 361 ∧ UC.cx (UC.gi x y) = x ∧ UC.cy (UC.gi x y) = y := by
  simp only [Small] at h
  unfold UC.cx UC.cy UC.gi
  omega

lemma local_code {q : V} (h : Small 8 q) :
    UC.slotOf q < 361 ∧ UC.isLocal (UC.slotOf q) = true ∧ UC.clsOf (UC.slotOf q) = q := by
  obtain ⟨x,y⟩ := q
  simp only [Small] at h
  have h8 : UC.cheb x y ≤ 8 := by unfold UC.cheb; omega
  obtain ⟨hg,hx,hy⟩ := grid_coords (x := x) (y := y) (by simp only [Small]; omega)
  have e : UC.slotOf (x,y) = UC.gi x y := if_pos h8
  rw [e]
  have hl : UC.isLocal (UC.gi x y) := by simp [UC.isLocal, hg, hx, hy, h8]
  exact ⟨hg,hl,by rw [(cls_local hl).1, hx, hy]⟩

def orient (negX negY swap : Bool) (x y : ℤ) : V :=
  let a := if swap then y else x
  let b := if swap then x else y
  (if negX then -a else a, if negY then -b else b)

def hasSlot (v : V) : Bool := UC.slotOf v < 369 && UC.clsOf (UC.slotOf v) == v

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem far_slots : ∀ sx sy tr : Bool, ∀ i : Fin 5,
    hasSlot (orient sx sy tr 12 i.val) = true ∧
    hasSlot (orient sx sy tr (16+i.val) 16) = true ∧
    hasSlot (orient sx sy tr 21 11) = true := by decide +kernel

lemma wedge_slot (sx sy tr : Bool) {x y : ℤ} (hx : 8 < x) (hy : 0 ≤ y) (hle : y ≤ x) :
    hasSlot (orient sx sy tr (wedge x y).1 (wedge x y).2) = true := by
  unfold wedge
  rw [if_neg (by omega : ¬ x ≤ 8)]
  split
  · have e := (far_slots sx sy tr ⟨y.toNat, by omega⟩).1
    simpa only [Int.toNat_of_nonneg hy] using e
  split
  · have e := (far_slots sx sy tr ⟨(x-y).toNat, by omega⟩).2.1
    simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ x-y)] using e
  exact (far_slots sx sy tr 0).2.2

theorem slot_total (q : V) :
    UC.slotOf (qcore q) < 369 ∧ UC.clsOf (UC.slotOf (qcore q)) = qcore q := by
  by_cases h : Small 8 q
  · have el : qcore q = q := by
      obtain ⟨x,y⟩ := q
      simp only [Small] at h
      have ax : |x| = max x (-x) := abs_eq_max_neg
      have ay : |y| = max y (-y) := abs_eq_max_neg
      simp only [qcore, OMA.KQK.Upper.core, wedge,
        if_pos (by omega : |x| ≤ 8), if_pos (by omega : |y| ≤ 8)]
      split_ifs <;> simp only [Prod.swap_prod_mk, Prod.mk.injEq] <;> omega
    rw [el]
    obtain ⟨a,_,b⟩ := local_code h
    exact ⟨by omega,b⟩
  have hq : hasSlot (qcore q) = true := by
    obtain ⟨x,y⟩ := q
    simp only [Small] at h
    have ax : |x| = max x (-x) := abs_eq_max_neg
    have ay : |y| = max y (-y) := abs_eq_max_neg
    by_cases hxy : |y| ≤ |x|
    · have h' := wedge_slot (decide (x<0)) (decide (y<0)) false
        (by omega : 8 < |x|) (abs_nonneg _) hxy
      simpa [qcore, OMA.KQK.Upper.core, hxy, orient] using h'
    · have h' := wedge_slot (decide (x<0)) (decide (y<0)) true
        (by omega : 8 < |y|) (abs_nonneg x) (by omega)
      simpa [qcore, OMA.KQK.Upper.core, hxy, orient] using h'
  simpa only [hasSlot, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using hq

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem slot_inverse : ∀ s < 369, UC.slotOf (UC.clsOf s) = s := by decide +kernel

end OMA.KQK.UpperSound2

/-! The checker combines 32 planes into one natural by five balanced
pairing passes. No high bits from a neighbor may be read as a winning bit. -/

namespace KU

def Within (k : ℕ) (l : List ℕ) : Prop := ∀ i, l.getD i 0 < 2^k

lemma paired (k : ℕ) (l : List ℕ) (i : ℕ) :
    (pairUp k l).getD i 0 = l.getD (2*i) 0 ||| (l.getD (2*i+1) 0 <<< k) := by
  induction i generalizing l with
  | zero =>
    match l with
    | [] => simp [pairUp, List.getD]
    | [x] => simp [pairUp, List.getD]
    | x::y::_ => rfl
  | succ i ih =>
    rw [Nat.mul_succ]
    match l with
    | [] => simp [pairUp, List.getD]
    | [x] => simp [pairUp, List.getD]
    | x::y::l => exact ih l

lemma pair_bound {k : ℕ} {l : List ℕ} (h : Within k l) :
    Within (k*2) (pairUp k l) := by
  intro i
  rw [paired]
  apply Nat.or_lt_two_pow
  · exact (h _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [Nat.shiftLeft_eq, Nat.mul_two, pow_add]
    exact Nat.mul_lt_mul_of_pos_right (h _) (by positivity)

def readAt (k : ℕ) (l : List ℕ) (i : ℕ) : Bool :=
  (l.getD (i/k) 0).testBit (i%k)

theorem pair_read {k : ℕ} {l : List ℕ} (hk : 0 < k) (h : Within k l) (i : ℕ) :
    readAt (k*2) (pairUp k l) i = readAt k l i := by
  unfold readAt
  rw [← Nat.div_div_eq_div_mul, paired, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.mod_mul]
  have hmod := Nat.mod_lt i hk
  have hx : i/k%2 = 0 ∨ i/k%2 = 1 := by omega
  rcases hx with hx|hx
  · rw [hx, Nat.mul_zero, Nat.add_zero, show 2 * (i/k/2) = i/k by omega]
    simp [show ¬ k ≤ i % k by omega]
  · rw [hx, Nat.mul_one, show 2 * (i/k/2) + 1 = i/k by omega,
      Nat.add_sub_cancel, Nat.testBit_lt_two_pow
        ((h _).trans_le (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i%k+k)))]
    simp

theorem pack_read {l : List ℕ} (h : Within NB l) {j z : ℕ} (hj : j < 32) (hz : z < NB) :
    (packL l).testBit (NB*j+z) = (l.getD j 0).testBit z := by
  let i := NB*j+z
  have h1 := pair_bound h
  have h2 := pair_bound h1
  have h3 := pair_bound h2
  have h4 := pair_bound h3
  have e := (pair_read (by decide) h4 i).trans ((pair_read (by decide) h3 i).trans
    ((pair_read (by decide) h2 i).trans ((pair_read (by decide) h1 i).trans
    (pair_read (by decide) h i))))
  unfold readAt at e
  have hi : i < NB*2*2*2*2*2 := by unfold i NB; unfold NB at hz; omega
  rw [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi,
    show i / NB = j by unfold i NB; unfold NB at hz; omega,
    show i % NB = z by unfold i NB; unfold NB at hz; omega] at e
  have head : ∀ v : List ℕ, v.headD 0 = v.getD 0 0 := by intro v; cases v <;> rfl
  rw [packL, head]
  exact e

lemma split_index (k m i : ℕ) (l : List ℕ) :
    (splitL k m l).getD (2*i) 0 = (l.getD i 0 &&& m) ∧
    (splitL k m l).getD (2*i+1) 0 = (l.getD i 0 >>> k) := by
  induction i generalizing l with
  | zero => cases l <;> simp [splitL, List.getD]
  | succ i ih =>
    rw [Nat.mul_succ]
    cases l with
    | nil => simp [splitL, List.getD]
    | cons a t => exact ih t

theorem split_read {k : ℕ} (hk : 0 < k) (l : List ℕ) (i : ℕ) :
    readAt k (splitL k ((1 <<< k) - 1) l) i = readAt (k*2) l i := by
  unfold readAt
  rw [← Nat.div_div_eq_div_mul, Nat.mod_mul]
  have hmod := Nat.mod_lt i hk
  have hx : i/k%2 = 0 ∨ i/k%2 = 1 := by omega
  have t := split_index k ((1 <<< k) - 1) (i/k/2) l
  rcases hx with hx|hx
  · rw [show 2*(i/k/2) = i/k by omega] at t
    rw [hx, Nat.mul_zero, Nat.add_zero, t.1, Nat.testBit_and,
        Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
    simp [hmod]
  · rw [show 2*(i/k/2)+1 = i/k by omega] at t
    rw [hx, Nat.mul_one, t.2, Nat.testBit_shiftRight]
    simp [Nat.add_comm]

theorem unpack_read (x : ℕ) {j z : ℕ} (hj : j < 32) (hz : z < NB) :
    ((unpackL x).getD j 0).testBit z = x.testBit (NB*j+z) := by
  let i := NB*j+z
  have h : readAt NB (unpackL x) i = readAt (NB*2*2*2*2*2) [x] i := by
    unfold unpackL
    dsimp only
    change readAt 138624 _ i = _
    rw [split_read (by decide : 0 < 138624)]
    norm_num only [Nat.reduceMul]
    rw [split_read (by decide : 0 < 277248)]
    norm_num only [Nat.reduceMul]
    rw [split_read (by decide : 0 < 554496)]
    norm_num only [Nat.reduceMul]
    rw [split_read (by decide : 0 < 1108992)]
    norm_num only [Nat.reduceMul]
    rw [split_read (by decide : 0 < 2217984)]
    rfl
  have hi : i < NB*2*2*2*2*2 := by unfold i NB; unfold NB at hz; omega
  unfold readAt at h
  rw [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi,
    show i / NB = j by unfold i NB; unfold NB at hz; omega,
    show i % NB = z by unfold i NB; unfold NB at hz; omega] at h
  exact h

end KU

namespace OMA.KQK.UpperSound2
open OMA.KQK.UB
open OMA.KQK.UF (testBit_mul_rpr)


set_option maxRecDepth 10000 in
theorem fast_inverse : ∀ s < 369, fastSlot (UC.clsOf s) = s := by decide +kernel

lemma fast_correct (v : V) : fastSlot (qcore v) = UC.slotOf (qcore v) := by
  obtain ⟨h,e⟩ := slot_total v
  simpa only [e] using fast_inverse _ h


lemma slot_spec (u : V) : slot u < 369 ∧ UC.clsOf (slot u) = qcore u := by
  rw [slot, fast_correct]
  exact slot_total u

abbrev Pattern := Shift × ℕ

def covers (sg : List Pattern) (a : ℕ) (u : V) : Bool :=
  let s := slot u
  let t := slot (u - dir a)
  u == dir a || sg.any fun z =>
    z.2.testBit s && z.2 < 2^384 && delta z.1 == (t : ℤ) - s - UC.qd a * 384

def scanShifts (ss : List (List Pattern)) (i : ℕ) : Bool :=
  (List.range 81).all fun j =>
    let q : V := ((i : ℤ)-40,(j : ℤ)-40)
    (List.range 8).all fun a => covers (ss.getD a []) a q

theorem covers_rep {ss : List (List Pattern)} (hs : ∀ i < 81, scanShifts ss i = true)
    {q : V} (hq : Rep q) {a : ℕ} (ha : a < 8) :
    covers (ss.getD a []) a q = true := by
  obtain ⟨x,y⟩ := q
  simp only [Rep] at hq
  have hi := hs (x+40).toNat (by omega)
  unfold scanShifts at hi
  have hj := List.all_eq_true.mp hi (y+40).toNat (List.mem_range.mpr (by omega))
  have e := List.all_eq_true.mp hj a (List.mem_range.mpr ha)
  rwa [show ((x+40).toNat : ℤ)-40 = x by omega, show ((y+40).toNat : ℤ)-40 = y by omega] at e

def actualMasks (sg : List Pattern) : List Pattern :=
  sg.map fun z => (z.1, (KU.FULL ^^^ _root_.UF.rep z.2) * KU.RK)

set_option maxRecDepth 10000 in
theorem rk_rep : KU.RK = _root_.UF.rpr 138624 32 := by decide +kernel

lemma pos_rep {v : ℕ} (hv : v < 2^384) :
    _root_.UF.rep v < 2^138624 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  unfold _root_.UF.rep _root_.UF.REP
  rw [testBit_mul_rpr (by decide) hv, decide_eq_false (by omega : ¬ i / 384 < 361)]
  rfl

lemma packed_rep {v g i : ℕ} (hv : v < 2^138624) (hg : g < 32) (hi : i < 138624) :
    (v * KU.RK).testBit (138624*g + i) = v.testBit i := by
  rw [rk_rep, testBit_mul_rpr (by decide) hv, show (138624*g+i)/138624 = g by omega,
      show (138624*g+i)%138624 = i by omega, decide_eq_true hg, Bool.true_and]

lemma enabled {v P s g : ℕ} (hv : v < 2^384) (hp : P < 361) (hs : s < 369)
    (hg : g < 32) (hit : v.testBit s = true) :
    ¬ Lit ((KU.FULL ^^^ _root_.UF.rep v) * KU.RK) ((138624*g+(384*P+s) : ℕ) : ℤ) := by
  have hf : KU.FULL < 2^138624 := by
    unfold KU.FULL _root_.UF.FULL
    rw [Nat.one_shiftLeft]
    exact Nat.sub_lt (by positivity) (by decide)
  have hfull : KU.FULL.testBit (384*P+s) = true :=
    (testBit_FULL _).trans (decide_eq_true (by unfold NB; omega))
  intro h
  have b := h.2
  rw [Int.toNat_natCast, packed_rep (Nat.xor_lt_two_pow hf (pos_rep hv)) hg (by omega),
      Nat.testBit_xor, hfull, rep_at hv (by omega) hp, hit] at b
  exact Bool.false_ne_true b

def index (g : ℕ) (p u : V) : ℤ :=
  ((138624*g+(384 * UC.gi p.1 p.2 + slot u) : ℕ) : ℤ)

lemma shift_king {p : V} {a : ℕ} (hp : Small 9 p) (ht : Small 9 (p - dir a)) :
    (UC.gi (p - dir a).1 (p - dir a).2 : ℤ) = (UC.gi p.1 p.2 : ℤ) - UC.qd a := by
  simp only [Small, dir, Prod.fst_sub, Prod.snd_sub, UC.gi, UC.qd] at *
  omega

theorem pulled {a g F x : ℕ} {p u : V} {sg : List Pattern}
    (hg : g < 32) (hp : Small 9 p) (ht : Small 9 (p - dir a))
    (hne : dir a ≠ u) (ok : covers sg a u = true)
    (h : Lit (UC.pullB F x (actualMasks sg)) (index g p u)) :
    Lit x (index g (p - dir a) (u - dir a)) := by
  simp only [covers, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at ok
  obtain ⟨z,hz,⟨hb,hv⟩,he⟩ := ok.resolve_left (Ne.symm hne)
  have hP := (grid_coords (x := p.1) (y := p.2) hp).1
  have hm := enabled hv hP (slot_spec u).1 hg hb
  have mem : (z.1, (KU.FULL ^^^ _root_.UF.rep z.2) * KU.RK) ∈ actualMasks sg :=
    List.mem_map.mpr ⟨z, hz, rfl⟩
  have ht' := pullB_sound h _ mem hm
  have eq : index g (p - dir a) (u - dir a) = index g p u + delta z.1 := by
    have := shift_king hp ht
    unfold index
    omega
  rw [eq]
  exact ht'

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem okrow0 : scanShifts KU.patterns 0 = true := by decide +kernel
theorem okrow1 : scanShifts KU.patterns 1 = true := by decide +kernel
theorem okrow2 : scanShifts KU.patterns 2 = true := by decide +kernel
theorem okrow3 : scanShifts KU.patterns 3 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem okrow4 : scanShifts KU.patterns 4 = true := by decide +kernel
theorem okrow5 : scanShifts KU.patterns 5 = true := by decide +kernel
theorem okrow6 : scanShifts KU.patterns 6 = true := by decide +kernel
theorem okrow7 : scanShifts KU.patterns 7 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem okrow8 : scanShifts KU.patterns 8 = true := by decide +kernel
theorem okrow9 : scanShifts KU.patterns 9 = true := by decide +kernel
theorem okrow10 : scanShifts KU.patterns 10 = true := by decide +kernel
theorem okrow11 : scanShifts KU.patterns 11 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem okrow12 : scanShifts KU.patterns 12 = true := by decide +kernel
theorem okrow13 : scanShifts KU.patterns 13 = true := by decide +kernel
theorem okrow14 : scanShifts KU.patterns 14 = true := by decide +kernel
theorem okrow15 : scanShifts KU.patterns 15 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem okrow16 : scanShifts KU.patterns 16 = true := by decide +kernel
theorem okrow17 : scanShifts KU.patterns 17 = true := by decide +kernel
theorem okrow18 : scanShifts KU.patterns 18 = true := by decide +kernel
theorem okrow19 : scanShifts KU.patterns 19 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem okrow20 : scanShifts KU.patterns 20 = true := by decide +kernel
theorem okrow21 : scanShifts KU.patterns 21 = true := by decide +kernel
theorem okrow22 : scanShifts KU.patterns 22 = true := by decide +kernel
theorem okrow23 : scanShifts KU.patterns 23 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem okrow24 : scanShifts KU.patterns 24 = true := by decide +kernel
theorem okrow25 : scanShifts KU.patterns 25 = true := by decide +kernel
theorem okrow26 : scanShifts KU.patterns 26 = true := by decide +kernel
theorem okrow27 : scanShifts KU.patterns 27 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem okrow28 : scanShifts KU.patterns 28 = true := by decide +kernel
theorem okrow29 : scanShifts KU.patterns 29 = true := by decide +kernel
theorem okrow30 : scanShifts KU.patterns 30 = true := by decide +kernel
theorem okrow31 : scanShifts KU.patterns 31 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem okrow32 : scanShifts KU.patterns 32 = true := by decide +kernel
theorem okrow33 : scanShifts KU.patterns 33 = true := by decide +kernel
theorem okrow34 : scanShifts KU.patterns 34 = true := by decide +kernel
theorem okrow35 : scanShifts KU.patterns 35 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem okrow36 : scanShifts KU.patterns 36 = true := by decide +kernel
theorem okrow37 : scanShifts KU.patterns 37 = true := by decide +kernel
theorem okrow38 : scanShifts KU.patterns 38 = true := by decide +kernel
theorem okrow39 : scanShifts KU.patterns 39 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem okrow40 : scanShifts KU.patterns 40 = true := by decide +kernel
theorem okrow41 : scanShifts KU.patterns 41 = true := by decide +kernel
theorem okrow42 : scanShifts KU.patterns 42 = true := by decide +kernel
theorem okrow43 : scanShifts KU.patterns 43 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem okrow44 : scanShifts KU.patterns 44 = true := by decide +kernel
theorem okrow45 : scanShifts KU.patterns 45 = true := by decide +kernel
theorem okrow46 : scanShifts KU.patterns 46 = true := by decide +kernel
theorem okrow47 : scanShifts KU.patterns 47 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem okrow48 : scanShifts KU.patterns 48 = true := by decide +kernel
theorem okrow49 : scanShifts KU.patterns 49 = true := by decide +kernel
theorem okrow50 : scanShifts KU.patterns 50 = true := by decide +kernel
theorem okrow51 : scanShifts KU.patterns 51 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem okrow52 : scanShifts KU.patterns 52 = true := by decide +kernel
theorem okrow53 : scanShifts KU.patterns 53 = true := by decide +kernel
theorem okrow54 : scanShifts KU.patterns 54 = true := by decide +kernel
theorem okrow55 : scanShifts KU.patterns 55 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem okrow56 : scanShifts KU.patterns 56 = true := by decide +kernel
theorem okrow57 : scanShifts KU.patterns 57 = true := by decide +kernel
theorem okrow58 : scanShifts KU.patterns 58 = true := by decide +kernel
theorem okrow59 : scanShifts KU.patterns 59 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem okrow60 : scanShifts KU.patterns 60 = true := by decide +kernel
theorem okrow61 : scanShifts KU.patterns 61 = true := by decide +kernel
theorem okrow62 : scanShifts KU.patterns 62 = true := by decide +kernel
theorem okrow63 : scanShifts KU.patterns 63 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem okrow64 : scanShifts KU.patterns 64 = true := by decide +kernel
theorem okrow65 : scanShifts KU.patterns 65 = true := by decide +kernel
theorem okrow66 : scanShifts KU.patterns 66 = true := by decide +kernel
theorem okrow67 : scanShifts KU.patterns 67 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem okrow68 : scanShifts KU.patterns 68 = true := by decide +kernel
theorem okrow69 : scanShifts KU.patterns 69 = true := by decide +kernel
theorem okrow70 : scanShifts KU.patterns 70 = true := by decide +kernel
theorem okrow71 : scanShifts KU.patterns 71 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem okrow72 : scanShifts KU.patterns 72 = true := by decide +kernel
theorem okrow73 : scanShifts KU.patterns 73 = true := by decide +kernel
theorem okrow74 : scanShifts KU.patterns 74 = true := by decide +kernel
theorem okrow75 : scanShifts KU.patterns 75 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem okrow76 : scanShifts KU.patterns 76 = true := by decide +kernel
theorem okrow77 : scanShifts KU.patterns 77 = true := by decide +kernel
theorem okrow78 : scanShifts KU.patterns 78 = true := by decide +kernel
theorem okrow79 : scanShifts KU.patterns 79 = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem okrow80 : scanShifts KU.patterns 80 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem all_rows : ∀ i < 81, scanShifts KU.patterns i = true := by
  intro i hi
  interval_cases i
  · exact okrow0
  · exact okrow1
  · exact okrow2
  · exact okrow3
  · exact okrow4
  · exact okrow5
  · exact okrow6
  · exact okrow7
  · exact okrow8
  · exact okrow9
  · exact okrow10
  · exact okrow11
  · exact okrow12
  · exact okrow13
  · exact okrow14
  · exact okrow15
  · exact okrow16
  · exact okrow17
  · exact okrow18
  · exact okrow19
  · exact okrow20
  · exact okrow21
  · exact okrow22
  · exact okrow23
  · exact okrow24
  · exact okrow25
  · exact okrow26
  · exact okrow27
  · exact okrow28
  · exact okrow29
  · exact okrow30
  · exact okrow31
  · exact okrow32
  · exact okrow33
  · exact okrow34
  · exact okrow35
  · exact okrow36
  · exact okrow37
  · exact okrow38
  · exact okrow39
  · exact okrow40
  · exact okrow41
  · exact okrow42
  · exact okrow43
  · exact okrow44
  · exact okrow45
  · exact okrow46
  · exact okrow47
  · exact okrow48
  · exact okrow49
  · exact okrow50
  · exact okrow51
  · exact okrow52
  · exact okrow53
  · exact okrow54
  · exact okrow55
  · exact okrow56
  · exact okrow57
  · exact okrow58
  · exact okrow59
  · exact okrow60
  · exact okrow61
  · exact okrow62
  · exact okrow63
  · exact okrow64
  · exact okrow65
  · exact okrow66
  · exact okrow67
  · exact okrow68
  · exact okrow69
  · exact okrow70
  · exact okrow71
  · exact okrow72
  · exact okrow73
  · exact okrow74
  · exact okrow75
  · exact okrow76
  · exact okrow77
  · exact okrow78
  · exact okrow79
  · exact okrow80

theorem shift_coverage {q : V} (hq : Rep q) {a : ℕ} (ha : a < 8) :
    covers (KU.patterns.getD a []) a q = true := covers_rep all_rows hq ha

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.KQK.UB

lemma full_bound : KU.FULL < 2^KU.NB := by
  unfold KU.FULL KU.NB _root_.UF.FULL
  rw [Nat.one_shiftLeft]
  exact Nat.sub_lt (by positivity) (by decide)

lemma fold_bound {α : Type} (f : α → ℕ) (xs : List α) {v : ℕ} (hv : v < 2^KU.NB) :
    xs.foldl (fun acc a => acc &&& f a) v < 2^KU.NB := by
  induction xs generalizing v with
  | nil => exact hv
  | cons a xs ih => exact ih (lt_of_le_of_lt Nat.and_le_left hv)

abbrev Move := Bool × ℕ × List (ℕ × ℕ × ℕ)

lemma lane_bound (w j : ℕ) (ls : List KU.Ly) (ins : KU.Tr) (mv : Move) :
    (KU.laneInp w j ls ins mv).1 < 2^KU.NB := by
  obtain ⟨lg, dec, ss⟩ := mv
  unfold KU.laneInp
  dsimp only
  split
  · exact Nat.two_pow_pos _
  split
  · exact Nat.two_pow_pos _
  split
  · exact fold_bound (fun s : ℕ × ℕ × ℕ => KU.tget 8 ins s.1) ss full_bound
  · apply fold_bound _ ss full_bound

lemma map_within {α : Type} {l : List α} {f : α → ℕ}
    (h : ∀ a ∈ l, f a < 2^KU.NB) : KU.Within KU.NB (l.map f) := by
  intro i
  by_cases hi : i < l.length
  · simpa only [List.getD, List.getElem?_map, List.getElem?_eq_getElem hi,
      Option.map_some, Option.getD_some] using h l[i] (List.getElem_mem _)
  · simp [List.getD, List.getElem?_eq_none (by omega : l.length ≤ i)]

abbrev Answers := List (ℕ × Bool)

def inputBits (rows : List Answers) (a : ℕ) :=
  KU.packL (rows.map fun r => (r.getD a (0,false)).1)

def freeBits (rows : List Answers) (a : ℕ) :=
  KU.packL (rows.map fun r => if (r.getD a (0,false)).2 then KU.FULL else 0)

def AnswerBounds (rows : List Answers) : Prop :=
  ∀ a, ∀ r ∈ rows, (r.getD a (0,false)).1 < 2^KU.NB

lemma pack_at {α : Type} {l : List α} {f : α → ℕ}
    (h : ∀ a ∈ l, f a < 2^KU.NB) {g : ℕ} (hg : g < 32) (hl : g < l.length)
    {p u : V} (hp : Small 9 p) (hit : Lit (KU.packL (l.map f)) (index g p u)) :
    Lit (f l[g]) ((384 * UC.gi p.1 p.2 + slot u : ℕ) : ℤ) := by
  have hP := (grid_coords (x := p.1) (y := p.2) hp).1
  have hs := (slot_spec u).1
  have z := hit.2
  unfold index at z
  rw [Int.toNat_natCast, show 138624 = KU.NB from rfl, KU.pack_read (map_within h) hg (by unfold KU.NB; omega)] at z
  simp only [List.getD, List.getElem?_map, List.getElem?_eq_getElem hl,
    Option.map_some, Option.getD_some] at z
  exact ⟨by positivity, by rwa [Int.toNat_natCast]⟩

theorem decode_reply {rows : List Answers} (hb : AnswerBounds rows)
    {g a : ℕ} (hg : g < 32) (hl : g < rows.length)
    {p u : V} (hp : Small 9 p) (ht : Small 9 (p - dir a)) (hne : dir a ≠ u)
    {sg : List Pattern} (hc : covers sg a u = true)
    (hit : Lit (UC.pullB KU.FK (inputBits rows a) (actualMasks sg) ||| freeBits rows a)
      (index g p u)) :
    let pair := rows[g].getD a (0,false)
    pair.2 = true ∨ Lit pair.1 ((384 * UC.gi (p-dir a).1 (p-dir a).2 + slot (u-dir a) : ℕ) : ℤ) := by
  rcases lit_or.mp hit with h | h
  · exact Or.inr (pack_at (hb a) hg hl ht (pulled hg hp ht hne hc h))
  · have bound : ∀ r ∈ rows, (if (r.getD a (0,false)).2 then KU.FULL else 0) < 2^KU.NB := by
      intro r _
      split
      · exact full_bound
      · exact Nat.two_pow_pos _
    have t := pack_at bound hg hl hp h
    left
    by_contra hno
    rw [if_neg hno] at t
    simp [Lit] at t

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.KQK.UB OMA.S_oeis_a225551

def activeRow (w : ℕ) (e : KU.Ent) : Bool × ℕ × List Move :=
  match e with
  | (E,j0,moves) =>
    (Nat.ble (2*E) w && Nat.ble (j0+2*E) w && Nat.ble w (26+2*E), w-2*E, moves)

def rowsAt (w : ℕ) (ls : List KU.Ly) (ins : KU.Tr) (gd : List KU.Ent) : List Answers :=
  (gd.map (activeRow w)).map fun z => (List.range 8).map fun a =>
    if z.1 then KU.laneInp w z.2.1 ls ins (z.2.2.getD a (false,0,[])) else (0,false)

lemma range_lookup {α : Type} (f : ℕ → α) (fallback : α) {i n : ℕ} (h : i < n) :
    ((List.range n).map f).getD i fallback = f i := by
  rw [List.getD, List.getElem?_map, List.getElem?_eq_getElem (by simpa using h),
    List.getElem_range]
  rfl

lemma rows_bound (w : ℕ) (ls : List KU.Ly) (ins : KU.Tr) (gd : List KU.Ent) :
    AnswerBounds (rowsAt w ls ins gd) := by
  intro a r hr
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hr
  by_cases h : a < 8
  · rw [range_lookup _ _ h]
    split
    · exact lane_bound _ _ _ _ _
    · exact Nat.two_pow_pos _
  · rw [List.getD, List.getElem?_eq_none (by simp; omega)]
    exact Nat.two_pow_pos _

def boardRows (t : Layers) (w g : ℕ) :=
  rowsAt w (window t w) (KU.mkTr KU.INSL) (KU.GD.getD g [])

lemma rows_length (t : Layers) (w : ℕ) {g : ℕ} (hg : g < 8) :
    (boardRows t w g).length = 32 := by
  unfold boardRows rowsAt KU.GD
  rw [range_lookup _ _ hg]
  simp

lemma row_move {t : Layers} {g l j a : ℕ} {c : UC.Code}
    (hg : g < 8) (hi : 32*g+l < UC.codes.size)
    (hc : UC.codes.getD (32*g+l) default = c) (hj : j ≤ 26) (hw : 7 ≤ j + 2*c.E)
    (ha : a < 8) :
    let w := j + 2*c.E
    let rows := boardRows t w g
    ∀ h : l < rows.length, rows[l].getD a (0,false) =
      KU.laneInp w j (window t w) (KU.mkTr KU.INSL) (moveLane c a) := by
  intro w rows h
  have hgt : ¬ 32*g+l ≥ UC.codes.size := by omega
  have h1 : Nat.ble (2*c.E) w = true := Nat.ble_eq_true_of_le (by omega)
  have h2 : Nat.ble (7-2*c.E+2*c.E) w = true := Nat.ble_eq_true_of_le (by omega)
  have h3 : Nat.ble w (26+2*c.E) = true := Nat.ble_eq_true_of_le (by omega)
  have hwj : w-2*c.E = j := by omega
  simp only [rows, boardRows, KU.GD, range_lookup _ _ hg, rowsAt, List.getElem_map, List.getElem_range,
    range_lookup _ _ ha, KU.entry, if_neg hgt, hc, activeRow, h1, h2, h3,
    hwj, Bool.and_self, if_true, moveLane]


def continuation (t : Layers) (w g a : ℕ) (sg : List Pattern) : ℕ :=
  let rows := boardRows t w g
  UC.pullB KU.FK (inputBits rows a) (actualMasks sg) ||| freeBits rows a

theorem black_of_bits {t : Layers} {g l j : ℕ} {c : UC.Code} {p u : V}
    {ss : List (List Pattern)}
    (hg : g < 8) (hl : l < 32) (hi : 32*g+l < UC.codes.size)
    (code : UC.codes.getD (32*g+l) default = c)
    (hc : Bounded (unpackCode c)) (hj : j ≤ 26) (hw : 7 ≤ j + 2*c.E)
    (hp : Small 8 p) (hu : Rep u) (checks : ∀ i < 81, scanShifts ss i = true)
    (live : Attacked p u O ∨ ∃ r, ABMove (unpackCode c) p u r)
    (hits : ∀ a < 8, ABMove (unpackCode c) p u (dir a) →
      dir a ≠ u ∧ Lit (continuation t (j+2*c.E) g a (ss.getD a [])) (index l p u)) :
    BlackOK5 (At t) (unpackCode c) p u ((j : ℤ) - 6 - 1) := by
  apply black_of_lanes hc hj hw live
  intro a ha hmov
  obtain ⟨hne,hit⟩ := hits a ha hmov
  have hd := kadj_small1 hmov.2.1
  have hp9 : Small 9 p := by unfold Small at hp ⊢; omega
  have ht : Small 9 (p-dir a) := by
    simp only [Small, O, Prod.fst_sub, Prod.snd_sub] at hp hd ⊢
    omega
  obtain ⟨hP,hx,hy⟩ := grid_coords (x := (p-dir a).1) (y := (p-dir a).2) ht
  obtain ⟨hs,es⟩ := slot_spec (u-dir a)
  refine ⟨hne, _, _, hP, Prod.ext hx hy, hs, es, ?_⟩
  let w := j+2*c.E
  have hlen : l < (boardRows t w g).length := by rwa [rows_length t w hg]
  have bounds : AnswerBounds (boardRows t w g) := rows_bound _ _ _ _
  have acc := decode_reply bounds hl hlen hp9 ht hne (covers_rep checks hu ha) hit
  dsimp only at acc
  rw [row_move (t := t) hg hi code hj hw ha hlen] at acc
  exact acc

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.KQK.UB OMA.S_oeis_a225551

theorem cap_slot : ∀ a < 8, slot (dir a) =
    19 * (8 + _root_.UF.sx a) + 8 + _root_.UF.sy a := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
lemma cap_const : ∀ a < 8, KU.CONST.getD (2+a) 0 =
    ((KU.FULL ^^^ _root_.UF.capM a) &&& _root_.UF.inWin a) * KU.RK := by
  intro a ha
  interval_cases a <;> rfl

lemma no_capture {g a : ℕ} {p u : V} (hg : g < 32) (ha : a < 8) (hp : Small 9 p)
    (h : Lit (KU.CONST.getD (2+a) 0) (index g p u)) : dir a ≠ u := by
  rintro rfl
  have hP := (grid_coords (x := p.1) (y := p.2) hp).1
  have hs : slot (dir a) < 384 := lt_trans (slot_spec _).1 (by decide)
  have hb : _root_.UF.bit (slot (dir a)) < 2^384 := by
    rw [_root_.UF.bit, Nat.one_shiftLeft]
    exact Nat.pow_lt_pow_right (by decide) hs
  have cap : _root_.UF.capM a = _root_.UF.rep (_root_.UF.bit (slot (dir a))) := by
    rw [cap_slot a ha]; rfl
  have ht : KU.FULL < 2^138624 := full_bound
  have bound := lt_of_le_of_lt (Nat.and_le_left (m := _root_.UF.inWin a))
    (Nat.xor_lt_two_pow ht (pos_rep hb))
  have bit := h.2
  unfold index at bit
  rw [cap_const a ha, cap, Int.toNat_natCast, packed_rep bound hg (by omega),
      Nat.testBit_land, Bool.and_eq_true] at bit
  have x := bit.1
  have hf : KU.FULL.testBit (384 * UC.gi p.1 p.2 + slot (dir a)) = true :=
    (testBit_FULL _).trans (decide_eq_true (by unfold NB; omega))
  rw [Nat.testBit_xor, hf, rep_at hb hs hP, _root_.UF.bit, Nat.one_shiftLeft,
    Nat.testBit_two_pow_self] at x
  exact Bool.false_ne_true x

def replyMask (t : Layers) (w g : ℕ) (pg : List ℕ) (ss : List (List Pattern)) :=
  (List.range 8).foldl (fun acc a => acc &&& (pg.getD (20+a) 0 |||
    (KU.CONST.getD (2+a) 0 &&& continuation t w g a (ss.getD a [])))) KU.FK

theorem black_of_mask {t : Layers} {g l j : ℕ} {c : UC.Code} {p u : V}
    {ss : List (List Pattern)} {pg : List ℕ}
    (hg : g < 8) (hl : l < 32) (hi : 32*g+l < UC.codes.size)
    (code : UC.codes.getD (32*g+l) default = c)
    (hc : Bounded (unpackCode c)) (hj : j ≤ 26) (hw : 7 ≤ j + 2*c.E)
    (hp : Small 8 p) (hu : Rep u) (checks : ∀ i < 81, scanShifts ss i = true)
    (live : Attacked p u O ∨ ∃ r, ABMove (unpackCode c) p u r)
    (legal : ∀ a < 8, ABMove (unpackCode c) p u (dir a) →
      ¬ Lit (pg.getD (20+a) 0) (index l p u))
    (hit : Lit (replyMask t (j+2*c.E) g pg ss) (index l p u)) :
    BlackOK5 (At t) (unpackCode c) p u ((j : ℤ) - 6 - 1) := by
  apply black_of_bits hg hl hi code hc hj hw hp hu checks live
  intro a ha hm
  have h := (fold_and_lit (fun a : ℕ => pg.getD (20+a) 0 ||| (KU.CONST.getD (2+a) 0 &&&
    continuation t (j+2*c.E) g a (ss.getD a []))) (List.range 8) KU.FK hit).2
      a (List.mem_range.mpr ha)
  obtain ⟨hcap,hnext⟩ := lit_and.mp ((lit_or.mp h).resolve_left (legal a ha hm))
  exact ⟨no_capture hl ha (by unfold Small at hp ⊢; omega) hcap, hnext⟩

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.KQK.UB OMA.S_oeis_a225551

def groupMasks (g : ℕ) : List ℕ :=
  KU.packGroup KU.ILB (KU.groupCodes g) (KU.GD.getD g [])

def illegal (g l a : ℕ) : ℕ :=
  let leg := match (KU.GD.getD g []).getD l (0,99,[]) with
    | (_, _, moves) => (moves.getD a (false,0,[])).1
  if decide (l < (KU.groupCodes g).length) && leg then KU.ILB.getD a 0 else KU.FULL

def someLegal (g l : ℕ) :=
  (List.range 8).foldl (fun acc a => acc ||| (KU.FULL ^^^ illegal g l a)) 0

lemma some_mask (g : ℕ) : (groupMasks g).getD 3 0 =
    KU.packL ((List.range 32).map (someLegal g)) := by rfl

set_option maxRecDepth 20000 in
lemma illegal_mask (g : ℕ) : ∀ a < 8, (groupMasks g).getD (20+a) 0 =
    KU.packL ((List.range 32).map fun l => illegal g l a) := by
  intro a ha
  interval_cases a <;> rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma ill_bound : ∀ a < 8, _root_.UF.illBase a < 2^KU.NB := by decide +kernel

lemma illegal_bound (g l : ℕ) {a : ℕ} (ha : a < 8) :
    illegal g l a < 2^KU.NB := by
  unfold illegal
  split
  dsimp only
  split
  · unfold KU.ILB
    rw [range_lookup _ _ ha]
    exact ill_bound a ha
  · exact full_bound

lemma some_bound (g l : ℕ) : someLegal g l < 2^KU.NB := by
  have aux (xs : List ℕ) (h : ∀ i ∈ xs, i < 8) {v : ℕ} (hv : v < 2^KU.NB) :
      xs.foldl (fun acc a => acc ||| (KU.FULL ^^^ illegal g l a)) v < 2^KU.NB := by
    induction xs generalizing v with
    | nil => exact hv
    | cons a xs ih =>
      apply ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
      exact Nat.or_lt_two_pow hv (Nat.xor_lt_two_pow full_bound
        (illegal_bound g l (h a (by simp))))
  exact aux _ (fun _ hi => List.mem_range.mp hi) (Nat.two_pow_pos _)

lemma illegal_at {g l a : ℕ} {c : UC.Code}
    (hg : g < 8) (hl : l < 32) (hi : 32*g+l < UC.codes.size)
    (code : UC.codes.getD (32*g+l) default = c) (ha : a < 8) :
    illegal g l a =
      if UC.onbk c (UC.dxa a) (UC.dya a) then _root_.UF.illBase a else KU.FULL := by
  have h : l < (KU.groupCodes g).length := by
    simp only [KU.groupCodes, List.length_take, List.length_drop, Array.length_toList]
    omega
  simp only [illegal, h, decide_true, Bool.true_and, KU.GD, range_lookup _ _ hg,
    range_lookup _ _ hl, KU.entry, if_neg (not_le.mpr hi), code, range_lookup _ _ ha,
    KU.ILB]

lemma read_plane (f : ℕ → ℕ) (hb : ∀ i, f i < 2^KU.NB)
    {l P s : ℕ} (hl : l < 32) (hp : P < 361) (hs : s < 369) :
    Lit (KU.packL ((List.range 32).map f)) ((138624*l+(384*P+s) : ℕ) : ℤ) ↔
      (f l).testBit (384*P+s) = true := by
  simp only [Lit, Int.natCast_nonneg, true_and, Int.toNat_natCast]
  rw [show 138624 = KU.NB from rfl, KU.pack_read (map_within (fun i _ => hb i))
    hl (by unfold KU.NB; omega), range_lookup _ _ hl]

lemma some_iff {g l P s : ℕ} (hp : P < 361) (hs : s < 369) :
    (someLegal g l).testBit (384*P+s) = true ↔
      ∃ a < 8, (illegal g l a).testBit (384*P+s) = false := by
  let z := 384*P+s
  have hf : KU.FULL.testBit z = true :=
    (testBit_FULL _).trans (decide_eq_true (by unfold NB z; omega))
  have aux (xs : List ℕ) (v : ℕ) :
      (xs.foldl (fun acc a => acc ||| (KU.FULL ^^^ illegal g l a)) v).testBit z = true ↔
      v.testBit z = true ∨ ∃ a ∈ xs, (illegal g l a).testBit z = false := by
    induction xs generalizing v with
    | nil => simp
    | cons a xs ih =>
      rw [List.foldl_cons, ih]
      simp only [Nat.testBit_lor, Nat.testBit_xor, hf, Bool.true_xor, Bool.or_eq_true,
        Bool.not_eq_true', List.mem_cons]
      grind
  simpa only [someLegal, z, Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range] using
    aux (List.range 8) 0

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.KQK.UB OMA.S_oeis_a225551
open OMA.KQK.UF (testBit_box)

def squareBit (p u : V) := 384 * UC.gi p.1 p.2 + slot u

def target (a : ℕ) : V := if a = 0 then O else dir (a-1)

def AttackCorrect (p u : V) : Prop :=
  ∀ a < 9, (_root_.UF.att2 a).testBit (squareBit p u) = true ↔ Attacked p u (target a)

lemma direction_coord : ∀ a < 8,
    _root_.UF.sx a ≤ 2 ∧ _root_.UF.sy a ≤ 2 ∧
    UC.dxa a = (_root_.UF.sx a : ℤ) - 1 ∧
    UC.dya a = (_root_.UF.sy a : ℤ) - 1 ∧ (UC.dxa a ≠ 0 ∨ UC.dya a ≠ 0) :=
  by decide +kernel

lemma dir_adj {a : ℕ} (ha : a < 8) : KAdj O (dir a) := by
  obtain ⟨_,_,_,_,_⟩ := direction_coord a ha
  simp only [KAdj, O, dir, ne_eq, Prod.mk.injEq, abs_le]
  omega

lemma ill_box {p u : V} {a : ℕ} (hp : Small 8 p) (ha : a < 8) :
    (_root_.UF.box (7 + _root_.UF.sx a) (9 + _root_.UF.sx a)
      (7 + _root_.UF.sy a) (9 + _root_.UF.sy a)).testBit (squareBit p u) = true ↔
    dir a = p ∨ KAdj (dir a) p := by
  obtain ⟨x,y⟩ := p
  obtain ⟨hx,hy,hdx,hdy,_⟩ := direction_coord a ha
  simp only [Small] at hp
  have hP : UC.gi x y = 19*(x+9).toNat + (y+9).toNat := by unfold UC.gi; omega
  have hs := (slot_spec u).1
  change (_root_.UF.box _ _ _ _).testBit (384 * UC.gi x y + slot u) = true ↔ _
  rw [hP, testBit_box (by omega) (by omega) (by omega) (by omega)]
  simp only [dir, KAdj, ne_eq, Prod.mk.injEq, abs_le]
  omega

lemma not_attacked_self (p u : V) : ¬ Attacked p u u := by
  rintro ⟨d, hd, k, hk, e, _⟩
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Prod.ext_iff] at e <;> omega

lemma illegal_iff {p u : V} {g l a : ℕ} {c : UC.Code}
    (hg : g < 8) (hl : l < 32) (hi : 32*g+l < UC.codes.size)
    (code : UC.codes.getD (32*g+l) default = c) (ha : a < 8)
    (hp : Small 8 p) (att : AttackCorrect p u) :
    (illegal g l a).testBit (squareBit p u) = false ↔ ABMove (unpackCode c) p u (dir a) := by
  rw [illegal_at hg hl hi code ha]
  have ha' : (_root_.UF.att2 (a+1)).testBit (squareBit p u) = true ↔ Attacked p u (dir a) := by
    simpa [target] using att (a+1) (by omega)
  have hleg : UC.onbk c (UC.dxa a) (UC.dya a) = true ↔ OnBk (unpackCode c) (dir a) :=
    onbk_iff c (dir a)
  have hP := (grid_coords (x := p.1) (y := p.2) (by unfold Small at hp ⊢; omega)).1
  have hs := (slot_spec u).1
  have hfull : KU.FULL.testBit (squareBit p u) = true :=
    (testBit_FULL _).trans (decide_eq_true (by unfold squareBit NB; omega))
  split
  · rename_i h
    have on := hleg.mp h
    have hn : dir a = u → ¬ Attacked p u (dir a) := by
      intro eq; rw [eq]; exact not_attacked_self _ _
    rw [_root_.UF.illBase, Nat.testBit_lor, Bool.eq_false_iff, ne_eq, Bool.or_eq_true, ha', ill_box hp ha]
    rw [ABMove, and_iff_right on, and_iff_right (dir_adj ha)]
    constructor
    · intro hn'
      exact ⟨fun e => hn' (.inr (.inl e)), fun e => hn' (.inr (.inr e)),
        .inr (fun e => hn' (.inl e))⟩
    · rintro ⟨h₁,h₂,h₃⟩ (h|h|h)
      · exact (h₃.elim hn id) h
      · exact h₁ h
      · exact h₂ h
  · rename_i h
    simp [hfull, ABMove, mt hleg.mpr h]


def goodBlack (t : Layers) (w g : ℕ) (ss : List (List Pattern)) :=
  let pg := groupMasks g
  let anyL := pg.getD 3 0
  ((KU.FK ^^^ anyL) &&& KU.CONST.getD 0 0) |||
    (anyL &&& replyMask t w g pg ss)

set_option maxRecDepth 20000 in
lemma origin_mask : KU.CONST.getD 0 0 = _root_.UF.attO * KU.RK := by rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma origin_bound : _root_.UF.attO < 2^138624 := by decide +kernel

lemma origin_attack {p u : V} {l : ℕ} (hl : l < 32) (hp : Small 8 p)
    (att : AttackCorrect p u) (hit : Lit (KU.CONST.getD 0 0) (index l p u)) :
    Attacked p u O := by
  have hP := (grid_coords (x := p.1) (y := p.2) (by unfold Small at hp ⊢; omega)).1
  have hs := (slot_spec u).1
  have b := hit.2
  unfold index at b
  rw [origin_mask, Int.toNat_natCast, packed_rep origin_bound hl (by omega)] at b
  exact (att 0 (by decide)).mp b

theorem black_good {t : Layers} {g l j : ℕ} {c : UC.Code} {p u : V}
    {ss : List (List Pattern)}
    (hg : g < 8) (hl : l < 32) (hi : 32*g+l < UC.codes.size)
    (code : UC.codes.getD (32*g+l) default = c)
    (hc : Bounded (unpackCode c)) (hj : j ≤ 26) (hw : 7 ≤ j + 2*c.E)
    (hp : Small 8 p) (hu : Rep u) (checks : ∀ i < 81, scanShifts ss i = true)
    (att : AttackCorrect p u)
    (hit : Lit (goodBlack t (j+2*c.E) g ss) (index l p u)) :
    BlackOK5 (At t) (unpackCode c) p u ((j : ℤ) - 6 - 1) := by
  have hP := (grid_coords (x := p.1) (y := p.2) (by unfold Small at hp ⊢; omega)).1
  have hs := (slot_spec u).1
  have any_iff : Lit ((groupMasks g).getD 3 0) (index l p u) ↔
      ∃ r, ABMove (unpackCode c) p u r := by
    unfold index
    rw [some_mask, read_plane _ (some_bound g) hl hP hs, some_iff hP hs]
    constructor
    · rintro ⟨a,ha,h⟩
      exact ⟨_, (illegal_iff hg hl hi code ha hp att).mp h⟩
    · rintro ⟨r,hr⟩
      obtain ⟨a,ha,rfl⟩ := dir_coverage hr.2.1
      exact ⟨a, ha, (illegal_iff hg hl hi code ha hp att).mpr hr⟩
  rcases lit_or.mp hit with mate | play
  · obtain ⟨hf, ho⟩ := lit_and.mp mate
    refine ⟨Or.inl (origin_attack hl hp att ho), ?_⟩
    intro r hr
    have hy := (any_iff.mpr ⟨r,hr⟩).2
    have hx := hf.2
    have full : KU.FK.testBit (index l p u).toNat = true := by
      unfold KU.FK index KU.NB
      rw [Int.toNat_natCast, testBit_mask, decide_eq_true (by omega)]
    rw [Nat.testBit_xor, full, hy] at hx
    exact (Bool.false_ne_true hx).elim
  · obtain ⟨ha,hb⟩ := lit_and.mp play
    refine black_of_mask hg hl hi code hc hj hw hp hu checks (Or.inr (any_iff.mp ha)) ?_ hb
    intro a hdir hm
    unfold index
    rw [illegal_mask _ _ hdir, read_plane _ (fun l => illegal_bound g l hdir) hl hP hs]
    exact Bool.eq_false_iff.mp ((illegal_iff hg hl hi code hdir hp att).mpr hm)

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.KQK.UB
open OMA.KQK.UF (testBit_box)

def laneValues (g : ℕ) (f : UC.Code → ℕ) :=
  let cs := KU.groupCodes g
  let padded := cs ++ List.replicate (32-cs.length) (⟨9,9,9,9,9⟩ : UC.Code)
  ((List.range 32).zip padded).map fun z => if decide (z.1 < cs.length) then f z.2 else 0

lemma lane_values_bound (g : ℕ) (f : UC.Code → ℕ) (hf : ∀ c, f c < 2^KU.NB) :
    KU.Within KU.NB (laneValues g f) := by
  apply map_within
  intro z _
  split
  · exact hf _
  · exact Nat.two_pow_pos _

lemma lane_value {g l : ℕ} {c : UC.Code} (f : UC.Code → ℕ) (hl : l < 32)
    (hi : 32*g+l < UC.codes.size) (code : UC.codes.getD (32*g+l) default = c) :
    (laneValues g f).getD l 0 = f c := by
  have h : l < (KU.groupCodes g).length := by
    simp only [KU.groupCodes, List.length_take, List.length_drop, Array.length_toList]
    omega
  have he : (KU.groupCodes g)[l] = c := by
    simp only [KU.groupCodes, List.getElem_take, List.getElem_drop, Array.getElem_toList]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some] at code
    exact code
  have hz : l < (laneValues g f).length := by
    simp only [laneValues, List.length_map, List.length_zip, List.length_range,
      List.length_append, List.length_replicate]
    omega
  rw [List.getD, List.getElem?_eq_getElem hz, Option.getD_some]
  simp only [laneValues, List.getElem_map, List.getElem_zip, List.getElem_range,
    List.getElem_append_left h, he, h, decide_true, if_true]

lemma packed_lane {g l P s : ℕ} {c : UC.Code} {f : UC.Code → ℕ}
    (hf : ∀ c, f c < 2^KU.NB)
    (hl : l < 32) (hi : 32*g+l < UC.codes.size) (code : UC.codes.getD (32*g+l) default = c)
    (hp : P < 361) (hs : s < 369) :
    Lit (KU.packL (laneValues g f)) ((138624*l+(384*P+s) : ℕ) : ℤ) ↔
    Lit (f c) ((384*P+s : ℕ) : ℤ) := by
  simp only [Lit, Int.natCast_nonneg, true_and, Int.toNat_natCast]
  rw [show 138624 = KU.NB from rfl, KU.pack_read (lane_values_bound g f hf)
    hl (by unfold KU.NB; omega), lane_value f hl hi code]

lemma box_bound {a b d e : ℕ} (ha : a < 19) (hb : b < 19) (he : e < 19) :
    _root_.UF.box a b d e < 2^138624 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  let p := i / 384
  have h := testBit_box (x := p/19) (y := p%19) (j := i%384) (b := b) (d := d)
    (by omega) (by omega) ha he
  rw [Nat.div_add_mod] at h
  unfold p at h
  rw [Nat.div_add_mod] at h
  rw [Bool.eq_false_iff, ne_eq, h]
  omega

lemma loc_bound : _root_.UF.LOC < 2^384 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [Bool.eq_false_iff, ne_eq, local_slot]
  simp only [UC.isLocal, Bool.and_eq_true, decide_eq_true_eq]
  omega

lemma fail_bound (c : UC.Code) : _root_.UF.insFail c < 2^KU.NB := by
  have he : _root_.UF.ymax c < 19 := by unfold _root_.UF.ymax; split <;> omega
  have ha : _root_.UF.xmin c < 19 := by unfold _root_.UF.xmin; split <;> omega
  have hb : _root_.UF.xmax c < 19 := by unfold _root_.UF.xmax; split <;> omega
  exact Nat.or_lt_two_pow (Nat.xor_lt_two_pow full_bound (box_bound ha hb he))
    (pos_rep (Nat.xor_lt_two_pow loc_bound (lt_of_le_of_lt Nat.and_le_left loc_bound)))

set_option maxRecDepth 20000 in
lemma fail_plane (g : ℕ) : (groupMasks g).getD 28 0 =
    KU.packL (laneValues g _root_.UF.insFail) := by rfl

theorem clear_padding {g l P s : ℕ} {c : UC.Code} (hl : l < 32)
    (hi : 32*g+l < UC.codes.size) (code : UC.codes.getD (32*g+l) default = c)
    (hp : P < 361) (hs : s < 369) (hw : InsideC (unpackCode c) (UC.cx P, UC.cy P))
    (hq : UC.isLocal s = true → InsideC (unpackCode c) (UC.cx s, UC.cy s)) :
    ¬ Lit ((groupMasks g).getD 28 0) ((138624*l+(384*P+s) : ℕ) : ℤ) := by
  rw [fail_plane, packed_lane fail_bound hl hi code hp hs]
  exact clear_inside c hp hs hw hq

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.KQK.UB OMA.S_oeis_a225551

def point (q d : V) (j : ℕ) : V := (q.1 + j*d.1, q.2 + j*d.2)
def distance (q r : V) := UC.cheb (r.1-q.1) (r.2-q.2)
def local8 (p : V) : Bool := UC.cheb p.1 p.2 ≤ 8
def column (q : V) := _root_.UF.rep (1 <<< slot q)

def blocks (q d : V) (k : ℕ) :=
  unionBits (List.range k) fun j =>
    let p := point q d j
    if 1 ≤ j && local8 p then 1 <<< squareBit p q else 0

def expect (q r : V) : ℕ :=
  let k := distance q r
  unionBits dirs fun d =>
    if 1 ≤ k && point q d k == r then column q ^^^ blocks q d k else 0

def matchesColumn (q : V) (a : ℕ) : Bool :=
  let r := target a
  if r.1 = q.1 ∨ r.2 = q.2 ∨ r.1-q.1 = r.2-q.2 ∨ r.1-q.1 = q.2-r.2 then
    (_root_.UF.att2 a &&& column q) == expect q r
  else !(_root_.UF.arow a).testBit (slot q)

def scanAttacks (a i : ℕ) : Bool :=
  (List.range 81).all fun j => matchesColumn ((i : ℤ)-40,(j : ℤ)-40) a

lemma union_iff {α : Type} {xs : List α} {f : α → ℕ} {z : ℕ} :
    (unionBits xs f).testBit z = true ↔ ∃ x ∈ xs, (f x).testBit z = true := by
  have aux (v : ℕ) :
      (xs.foldl (fun acc x => acc ||| f x) v).testBit z = true ↔
      v.testBit z = true ∨ ∃ x ∈ xs, (f x).testBit z = true := by
    induction xs generalizing v with
    | nil => simp
    | cons a xs ih =>
      rw [List.foldl_cons, ih, Nat.testBit_lor, Bool.or_eq_true]
      simp only [List.mem_cons]
      grind
  simpa only [unionBits, Nat.zero_testBit, Bool.false_eq_true, false_or] using aux 0

lemma local8_iff {p : V} : local8 p = true ↔ Small 8 p := by
  simp only [local8, Small, UC.cheb, decide_eq_true_eq, max_le_iff]
  omega

lemma point_distance {q d r : V} {j : ℕ} (hd : d ∈ dirs) (h : r = point q d j) :
    distance q r = j := by
  subst r
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [distance, point, UC.cheb]

lemma bit_inj {p x : V} (q : V) (hp : Small 8 p) (hx : Small 8 x) :
    squareBit x q = squareBit p q ↔ x = p := by
  obtain ⟨_,h₁,h₂⟩ := grid_coords (x := p.1) (y := p.2) (by unfold Small at hp ⊢; omega)
  obtain ⟨_,h₃,h₄⟩ := grid_coords (x := x.1) (y := x.2) (by unfold Small at hx ⊢; omega)
  constructor
  · intro h
    have e : UC.gi x.1 x.2 = UC.gi p.1 p.2 := by unfold squareBit at h; omega
    rw [e, h₁] at h₃
    rw [e, h₂] at h₄
    exact Prod.ext h₃.symm h₄.symm
  · rintro rfl; rfl

lemma block_iff {p q d : V} {k : ℕ} (hp : Small 8 p) :
    (blocks q d k).testBit (squareBit p q) = true ↔
      ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ point q d j = p := by
  rw [blocks, union_iff]
  constructor
  · rintro ⟨j,hj,hit⟩
    dsimp only at hit
    split at hit
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq, local8_iff] at h
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq, bit_inj q hp h.2] at hit
      exact ⟨j,h.1,List.mem_range.mp hj,hit⟩
    · simp at hit
  · rintro ⟨j,hj,hle,eq⟩
    exact ⟨j,List.mem_range.mpr hle,by simp [eq,hj,local8_iff.mpr hp,Nat.one_shiftLeft]⟩

lemma column_at {p : V} (q : V) (hp : Small 8 p) :
    (column q).testBit (squareBit p q) = true := by
  have hP := (grid_coords (x := p.1) (y := p.2) (by unfold Small at hp ⊢; omega)).1
  have hs : slot q < 384 := lt_trans (slot_spec _).1 (by decide)
  rw [column, squareBit, Nat.one_shiftLeft, rep_at (Nat.pow_lt_pow_right (by decide) hs)
    hs hP, Nat.testBit_two_pow_self]

lemma expect_iff {p q r : V} (hp : Small 8 p) :
    (expect q r).testBit (squareBit p q) = true ↔ Attacked p q r := by
  unfold expect
  rw [union_iff]
  constructor
  · rintro ⟨d,hd,hit⟩
    split at hit
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rw [Nat.testBit_xor, column_at _ hp, Bool.true_xor, Bool.not_eq_true',
        Bool.eq_false_iff, ne_eq, block_iff hp] at hit
      exact ⟨d,hd,_,h.1,h.2.symm,fun j hj hk e => hit ⟨j,hj,hk,e⟩⟩
    · simp at hit
  · rintro ⟨d,hd,k,hk,he,hclear⟩
    change r = point q d k at he
    refine ⟨d,hd,?_⟩
    rw [point_distance hd he, if_pos (by simp [hk,he]), Nat.testBit_xor, column_at _ hp,
      Bool.true_xor, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, block_iff hp]
    rintro ⟨j,hj,hjk,eq⟩
    exact hclear j hj hjk eq

lemma off_line {wk q r : V} (x : r.1 ≠ q.1) (y : r.2 ≠ q.2)
    (diag : r.1-q.1 ≠ r.2-q.2) (anti : r.1-q.1 ≠ q.2-r.2) :
    ¬ Attacked wk q r := by
  rintro ⟨d,hd,k,_,e,_⟩
  have h := congrArg Prod.fst e
  have g := congrArg Prod.snd e
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at h g <;> omega

set_option maxRecDepth 20000 in
lemma row_subset : ∀ a < 9, _root_.UF.arow a < 2^384 ∧
    _root_.UF.att2 a &&& _root_.UF.rep (_root_.UF.arow a) = _root_.UF.att2 a := by
  decide +kernel

lemma column_correct {p q : V} {a : ℕ} (hp : Small 8 p) (ha : a < 9)
    (h : matchesColumn q a = true) :
    (_root_.UF.att2 a).testBit (squareBit p q) = true ↔ Attacked p q (target a) := by
  unfold matchesColumn at h
  dsimp only at h
  split at h
  · rw [beq_iff_eq] at h
    rw [← expect_iff hp, ← h, Nat.testBit_land, column_at _ hp, Bool.and_true]
  · rename_i no
    push Not at no
    rw [Bool.not_eq_true'] at h
    have hh := off_line (wk := p) no.1 no.2.1 no.2.2.1 no.2.2.2
    obtain ⟨bd,eq⟩ := row_subset a ha
    have hP := (grid_coords (x := p.1) (y := p.2) (by unfold Small at hp ⊢; omega)).1
    have hs := (slot_spec q).1
    rw [← eq,Nat.testBit_and,squareBit,rep_at bd (by omega) hP,h]
    simp [hh]

theorem attack_correct {p q : V} (hp : Small 8 p) (hq : Rep q)
    (scan : ∀ a < 9, ∀ i < 81, scanAttacks a i = true) : AttackCorrect p q := by
  intro a ha
  obtain ⟨x,y⟩ := q
  simp only [Rep] at hq
  have h := List.all_eq_true.mp (scan a ha (x+40).toNat (by omega))
    (y+40).toNat (List.mem_range.mpr (by omega))
  rw [show ((x+40).toNat : ℤ)-40 = x by omega, show ((y+40).toNat : ℤ)-40 = y by omega] at h
  exact column_correct hp ha h

def scanBlock (a i : ℕ) := (List.range 9).all fun j => scanAttacks a (9*i+j)

lemma from_blocks {a : ℕ} (h : ∀ i < 9, scanBlock a i = true) :
    ∀ i < 81, scanAttacks a i = true := by
  intro i hi
  have s := List.all_eq_true.mp (h (i/9) (by omega)) (i%9) (List.mem_range.mpr (by omega))
  rwa [Nat.div_add_mod] at s

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
mutual
theorem ac00 : scanBlock 0 0 = true := by decide +kernel
theorem ac01 : scanBlock 0 1 = true := by decide +kernel
theorem ac02 : scanBlock 0 2 = true := by decide +kernel
theorem ac03 : scanBlock 0 3 = true := by decide +kernel
theorem ac04 : scanBlock 0 4 = true := by decide +kernel
theorem ac05 : scanBlock 0 5 = true := by decide +kernel
theorem ac06 : scanBlock 0 6 = true := by decide +kernel
theorem ac07 : scanBlock 0 7 = true := by decide +kernel
theorem ac08 : scanBlock 0 8 = true := by decide +kernel
end

theorem attack0 : ∀ i < 81, scanAttacks 0 i = true := by
  apply from_blocks
  intro i hi
  interval_cases i
  · exact ac00
  · exact ac01
  · exact ac02
  · exact ac03
  · exact ac04
  · exact ac05
  · exact ac06
  · exact ac07
  · exact ac08

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
mutual
theorem ac10 : scanBlock 1 0 = true := by decide +kernel
theorem ac11 : scanBlock 1 1 = true := by decide +kernel
theorem ac12 : scanBlock 1 2 = true := by decide +kernel
theorem ac13 : scanBlock 1 3 = true := by decide +kernel
theorem ac14 : scanBlock 1 4 = true := by decide +kernel
theorem ac15 : scanBlock 1 5 = true := by decide +kernel
theorem ac16 : scanBlock 1 6 = true := by decide +kernel
theorem ac17 : scanBlock 1 7 = true := by decide +kernel
theorem ac18 : scanBlock 1 8 = true := by decide +kernel
end

theorem attack1 : ∀ i < 81, scanAttacks 1 i = true := by
  apply from_blocks
  intro i hi
  interval_cases i
  · exact ac10
  · exact ac11
  · exact ac12
  · exact ac13
  · exact ac14
  · exact ac15
  · exact ac16
  · exact ac17
  · exact ac18

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
mutual
theorem ac20 : scanBlock 2 0 = true := by decide +kernel
theorem ac21 : scanBlock 2 1 = true := by decide +kernel
theorem ac22 : scanBlock 2 2 = true := by decide +kernel
theorem ac23 : scanBlock 2 3 = true := by decide +kernel
theorem ac24 : scanBlock 2 4 = true := by decide +kernel
theorem ac25 : scanBlock 2 5 = true := by decide +kernel
theorem ac26 : scanBlock 2 6 = true := by decide +kernel
theorem ac27 : scanBlock 2 7 = true := by decide +kernel
theorem ac28 : scanBlock 2 8 = true := by decide +kernel
end

theorem attack2 : ∀ i < 81, scanAttacks 2 i = true := by
  apply from_blocks
  intro i hi
  interval_cases i
  · exact ac20
  · exact ac21
  · exact ac22
  · exact ac23
  · exact ac24
  · exact ac25
  · exact ac26
  · exact ac27
  · exact ac28

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
mutual
theorem ac30 : scanBlock 3 0 = true := by decide +kernel
theorem ac31 : scanBlock 3 1 = true := by decide +kernel
theorem ac32 : scanBlock 3 2 = true := by decide +kernel
theorem ac33 : scanBlock 3 3 = true := by decide +kernel
theorem ac34 : scanBlock 3 4 = true := by decide +kernel
theorem ac35 : scanBlock 3 5 = true := by decide +kernel
theorem ac36 : scanBlock 3 6 = true := by decide +kernel
theorem ac37 : scanBlock 3 7 = true := by decide +kernel
theorem ac38 : scanBlock 3 8 = true := by decide +kernel
end

theorem attack3 : ∀ i < 81, scanAttacks 3 i = true := by
  apply from_blocks
  intro i hi
  interval_cases i
  · exact ac30
  · exact ac31
  · exact ac32
  · exact ac33
  · exact ac34
  · exact ac35
  · exact ac36
  · exact ac37
  · exact ac38

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
mutual
theorem ac40 : scanBlock 4 0 = true := by decide +kernel
theorem ac41 : scanBlock 4 1 = true := by decide +kernel
theorem ac42 : scanBlock 4 2 = true := by decide +kernel
theorem ac43 : scanBlock 4 3 = true := by decide +kernel
theorem ac44 : scanBlock 4 4 = true := by decide +kernel
theorem ac45 : scanBlock 4 5 = true := by decide +kernel
theorem ac46 : scanBlock 4 6 = true := by decide +kernel
theorem ac47 : scanBlock 4 7 = true := by decide +kernel
theorem ac48 : scanBlock 4 8 = true := by decide +kernel
end

theorem attack4 : ∀ i < 81, scanAttacks 4 i = true := by
  apply from_blocks
  intro i hi
  interval_cases i
  · exact ac40
  · exact ac41
  · exact ac42
  · exact ac43
  · exact ac44
  · exact ac45
  · exact ac46
  · exact ac47
  · exact ac48

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
mutual
theorem ac50 : scanBlock 5 0 = true := by decide +kernel
theorem ac51 : scanBlock 5 1 = true := by decide +kernel
theorem ac52 : scanBlock 5 2 = true := by decide +kernel
theorem ac53 : scanBlock 5 3 = true := by decide +kernel
theorem ac54 : scanBlock 5 4 = true := by decide +kernel
theorem ac55 : scanBlock 5 5 = true := by decide +kernel
theorem ac56 : scanBlock 5 6 = true := by decide +kernel
theorem ac57 : scanBlock 5 7 = true := by decide +kernel
theorem ac58 : scanBlock 5 8 = true := by decide +kernel
end

theorem attack5 : ∀ i < 81, scanAttacks 5 i = true := by
  apply from_blocks
  intro i hi
  interval_cases i
  · exact ac50
  · exact ac51
  · exact ac52
  · exact ac53
  · exact ac54
  · exact ac55
  · exact ac56
  · exact ac57
  · exact ac58

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
mutual
theorem ac60 : scanBlock 6 0 = true := by decide +kernel
theorem ac61 : scanBlock 6 1 = true := by decide +kernel
theorem ac62 : scanBlock 6 2 = true := by decide +kernel
theorem ac63 : scanBlock 6 3 = true := by decide +kernel
theorem ac64 : scanBlock 6 4 = true := by decide +kernel
theorem ac65 : scanBlock 6 5 = true := by decide +kernel
theorem ac66 : scanBlock 6 6 = true := by decide +kernel
theorem ac67 : scanBlock 6 7 = true := by decide +kernel
theorem ac68 : scanBlock 6 8 = true := by decide +kernel
end

theorem attack6 : ∀ i < 81, scanAttacks 6 i = true := by
  apply from_blocks
  intro i hi
  interval_cases i
  · exact ac60
  · exact ac61
  · exact ac62
  · exact ac63
  · exact ac64
  · exact ac65
  · exact ac66
  · exact ac67
  · exact ac68

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
mutual
theorem ac70 : scanBlock 7 0 = true := by decide +kernel
theorem ac71 : scanBlock 7 1 = true := by decide +kernel
theorem ac72 : scanBlock 7 2 = true := by decide +kernel
theorem ac73 : scanBlock 7 3 = true := by decide +kernel
theorem ac74 : scanBlock 7 4 = true := by decide +kernel
theorem ac75 : scanBlock 7 5 = true := by decide +kernel
theorem ac76 : scanBlock 7 6 = true := by decide +kernel
theorem ac77 : scanBlock 7 7 = true := by decide +kernel
theorem ac78 : scanBlock 7 8 = true := by decide +kernel
end

theorem attack7 : ∀ i < 81, scanAttacks 7 i = true := by
  apply from_blocks
  intro i hi
  interval_cases i
  · exact ac70
  · exact ac71
  · exact ac72
  · exact ac73
  · exact ac74
  · exact ac75
  · exact ac76
  · exact ac77
  · exact ac78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
mutual
theorem ac80 : scanBlock 8 0 = true := by decide +kernel
theorem ac81 : scanBlock 8 1 = true := by decide +kernel
theorem ac82 : scanBlock 8 2 = true := by decide +kernel
theorem ac83 : scanBlock 8 3 = true := by decide +kernel
theorem ac84 : scanBlock 8 4 = true := by decide +kernel
theorem ac85 : scanBlock 8 5 = true := by decide +kernel
theorem ac86 : scanBlock 8 6 = true := by decide +kernel
theorem ac87 : scanBlock 8 7 = true := by decide +kernel
theorem ac88 : scanBlock 8 8 = true := by decide +kernel
end

theorem attack8 : ∀ i < 81, scanAttacks 8 i = true := by
  apply from_blocks
  intro i hi
  interval_cases i
  · exact ac80
  · exact ac81
  · exact ac82
  · exact ac83
  · exact ac84
  · exact ac85
  · exact ac86
  · exact ac87
  · exact ac88

theorem all_attacks {p q : V} (hp : Small 8 p) (hq : Rep q) :
    AttackCorrect p q := by
  apply attack_correct hp hq
  intro a ha
  interval_cases a
  · exact attack0
  · exact attack1
  · exact attack2
  · exact attack3
  · exact attack4
  · exact attack5
  · exact attack6
  · exact attack7
  · exact attack8

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.KQK.UB
open OMA.KQK.UF (testBit_box)

def betweenMask (horizontal lt : Bool) (e : ℕ) :=
  if horizontal then
    if lt then _root_.UF.TcLT e else _root_.UF.TcGE (e+1)
  else
    if lt then _root_.UF.TrLT e else _root_.UF.TrGE (e+1)

def boundsRect (horizontal lt : Bool) (e s : ℕ) : ℕ :=
  let x := s/19
  let y := s%19
  if horizontal then
    if lt then _root_.UF.box (x+1-e) 18 0 18 else _root_.UF.box 0 (x-e) 0 18
  else
    if lt then _root_.UF.box 0 18 (y+1-e) 18 else _root_.UF.box 0 18 0 (y-e)

def columnCheck (horizontal lt : Bool) (e s : ℕ) : Bool :=
  let mask := _root_.UF.rep (1 <<< s)
  (betweenMask horizontal lt e &&& mask) ==
    if UC.isLocal s then boundsRect horizontal lt e s &&& mask else 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem columns_ok : ∀ h lt : Bool, ∀ e < 2, ∀ s < 369,
    columnCheck h lt e s = true := by decide +kernel

lemma local_decode {u : V} (hl : UC.isLocal (slot u) = true) :
    Small 8 u ∧ UC.cx (slot u) = u.1 ∧ UC.cy (slot u) = u.2 := by
  obtain ⟨e,hs⟩ := cls_local hl
  rw [(slot_spec u).2] at e hs
  have he := core_small hs
  rw [he] at hs e
  exact ⟨hs,(congrArg Prod.fst e).symm,(congrArg Prod.snd e).symm⟩

def component (h : Bool) (p : V) := if h then p.1 else p.2

lemma between_sound {h lt : Bool} {e : ℕ} {p u : V} (he : e < 2) (hp : Small 8 p)
    (hit : (betweenMask h lt e).testBit (squareBit p u) = true) :
    Small 8 u ∧ (if lt then component h u < component h p + e
                 else component h p + e ≤ component h u) := by
  have eq := columns_ok h lt e he (slot u) (slot_spec u).1
  simp only [columnCheck, beq_iff_eq] at eq
  have hc := column_at u hp
  unfold column at hc
  have b := congrArg (fun x : ℕ => x.testBit (squareBit p u)) eq
  rw [Nat.testBit_and, hit, hc] at b
  split at b
  · rename_i hl
    rw [Nat.testBit_and, hc, Bool.and_true] at b
    have hbox : (boundsRect h lt e (slot u)).testBit (squareBit p u) = true := by
      simpa only [Bool.and_true] using b.symm
    obtain ⟨hu,hx,hy⟩ := local_decode hl
    have hs := (slot_spec u).1
    refine ⟨hu, ?_⟩
    have hP : UC.gi p.1 p.2 = 19*(p.1+9).toNat + (p.2+9).toNat := by
      unfold UC.gi; unfold Small at hp; omega
    unfold UC.cx at hx
    unfold UC.cy at hy
    unfold Small at hp hu
    rw [squareBit,hP] at hbox
    cases h <;> cases lt <;>
      simp only [boundsRect, Bool.false_eq_true, if_false, if_true] at hbox <;>
      rw [testBit_box (by omega) (by omega) (by omega) (by omega)] at hbox <;>
      simp only [component, Bool.false_eq_true, if_false, if_true] <;> omega
  · simp at b

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2

open OMA.KQK.UB

def kingBits (G : ℕ) (pg : List ℕ) :=
  (List.range 8).foldl (fun acc d =>
    acc ||| (pg.getD (4+d) 0 &&& UC.psB KU.FK G (KU.KS.getD d (false,0)))) 0

def queenBits (G : ℕ) (pg : List ℕ) :=
  (List.range 8).foldl (fun acc d =>
    acc ||| (KU.CONST.getD 1 0 &&& UC.fillB KU.FK (G &&& pg.getD (12+d) 0)
      (KU.QS.getD d (false,0)) (KU.EAC.getD d [])) |||
    (KU.CONST.getD (10+d) 0 &&& UC.fillB KU.FK (G &&& pg.getD 2 0)
      (KU.QS.getD d (false,0)) (KU.EAC.getD d []))) 0

def whiteBits (G live : ℕ) (pg : List ℕ) :=
  (pg.getD 1 0 &&& live &&& (kingBits G pg ||| queenBits G pg)) ||| (pg.getD 28 0 &&& live)

def kingStep (G : ℕ) (pg : List ℕ) (d : ℕ) (z : ℤ) :=
  Lit (pg.getD (4+d) 0) z ∧ Lit G (z + delta (KU.KS.getD d (false,0)))

def queenStep (G : ℕ) (pg : List ℕ) (d : ℕ) (z : ℤ) :=
  let ray := fun (m : ℕ) => Path (Lit (G &&& m)) (Lit (_root_.UF.emp * KU.RK))
    (delta (KU.QS.getD d (false,0))) 32 z
  (Lit (KU.CONST.getD 1 0) z ∧ ray (pg.getD (12+d) 0)) ∨
  (Lit (KU.CONST.getD (10+d) 0) z ∧ ray (pg.getD 2 0))

lemma fold_or_cases {α : Type} (f : α → ℕ) (xs : List α) {z : ℤ}
    (h : Lit (xs.foldl (fun acc a => acc ||| f a) 0) z) :
    ∃ a ∈ xs, Lit (f a) z := by
  have aux (xs : List α) (v : ℕ) (hx : Lit (xs.foldl (fun acc a => acc ||| f a) v) z) :
      Lit v z ∨ ∃ a ∈ xs, Lit (f a) z := by
    induction xs generalizing v with
    | nil => exact .inl hx
    | cons i xs ih =>
      rcases ih _ hx with hl|⟨a,ha,hit⟩
      · rcases lit_or.mp hl with hv|hi
        · exact .inl hv
        · exact .inr ⟨i,by simp,hi⟩
      · exact .inr ⟨a,List.mem_cons_of_mem _ ha, hit⟩
  exact (aux xs _ h).resolve_left (by simp [Lit])

lemma king_bits {G : ℕ} {pg : List ℕ} {z : ℤ} (h : Lit (kingBits G pg) z) :
    ∃ d < 8, kingStep G pg d z := by
  obtain ⟨d,hd,hit⟩ := fold_or_cases (fun d : ℕ =>
    pg.getD (4+d) 0 &&& UC.psB KU.FK G (KU.KS.getD d (false,0))) (List.range 8) h
  obtain ⟨hm,hg⟩ := lit_and.mp hit
  exact ⟨d,List.mem_range.mp hd,hm,lit_shift hg⟩

lemma queen_bits {G : ℕ} {pg : List ℕ} {z : ℤ} (h : Lit (queenBits G pg) z) :
    ∃ d < 8, queenStep G pg d z := by
  unfold queenBits at h
  simp only [Nat.or_assoc] at h
  obtain ⟨d,hd,hit⟩ := fold_or_cases _ (List.range 8) h
  have h8 := List.mem_range.mp hd
  have ea : KU.EAC.getD d [] =
      KU.clearMasks KU.FK (_root_.UF.emp * KU.RK) (KU.QS.getD d (false,0)) :=
    range_lookup _ _ h8
  refine ⟨d,h8,?_⟩
  rw [ea] at hit
  rcases lit_or.mp hit with hl | hr
  · obtain ⟨hm,hg⟩ := lit_and.mp hl
    exact Or.inl ⟨hm, packed_fill_sound _ _ _ _ z hg⟩
  · obtain ⟨hm,hg⟩ := lit_and.mp hr
    exact Or.inr ⟨hm, packed_fill_sound _ _ _ _ z hg⟩

theorem white_choice {G live : ℕ} {g l P s : ℕ} {c : UC.Code} (hl : l < 32)
    (hi : 32*g+l < UC.codes.size) (code : UC.codes.getD (32*g+l) default = c)
    (hp : P < 361) (hs : s < 369) (hw : InsideC (unpackCode c) (UC.cx P, UC.cy P))
    (hq : UC.isLocal s = true → InsideC (unpackCode c) (UC.cx s, UC.cy s))
    (hit : Lit ((KU.unpackL (whiteBits G live (groupMasks g))).getD l 0)
      ((384*P+s : ℕ) : ℤ)) :
    let z := ((138624*l+(384*P+s) : ℕ) : ℤ)
    ∃ d < 8, kingStep G (groupMasks g) d z ∨ queenStep G (groupMasks g) d z := by
  have b := hit.2
  rw [Int.toNat_natCast, KU.unpack_read _ hl (by unfold KU.NB; omega)] at b
  have lit : Lit (whiteBits G live (groupMasks g)) ((138624*l+(384*P+s) : ℕ) : ℤ) :=
    ⟨by positivity, by rw [Int.toNat_natCast]; exact b⟩
  rcases lit_or.mp lit with win|pad
  · rcases lit_or.mp (lit_and.mp win).2 with king | queen
    · obtain ⟨d,hd,h⟩ := king_bits king
      exact ⟨d,hd,.inl h⟩
    · obtain ⟨d,hd,h⟩ := queen_bits queen
      exact ⟨d,hd,.inr h⟩
  · exact (clear_padding hl hi code hp hs hw hq (lit_and.mp pad).1).elim

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.KQK.UB

def liveAtGroup (w g : ℕ) :=
  KU.packL ((((KU.GD.getD g []).map (activeRow w))).map fun z => if z.1 then KU.FULL else 0)

def packedReplies (t : Layers) (w g : ℕ) (ss : List (List Pattern)) :=
  let rows := boardRows t w g
  let inp := (List.range 8).map fun a => inputBits rows a
  let ns := (List.range 8).map fun a => freeBits rows a
  let pg := groupMasks g
  let sg := ss.map actualMasks
  (List.range 8).foldl (fun acc a => acc &&& (pg.getD (20+a) 0 |||
      (KU.CONST.getD (2+a) 0 &&& (UC.pullB KU.FK (inp.getD a 0) (sg.getD a []) |||
        ns.getD a 0)))) KU.FK

def blackFilter (t : Layers) (w g : ℕ) (ss : List (List Pattern)) :=
  let pg := groupMasks g
  let vB := pg.getD 0 0 &&& liveAtGroup w g
  let anyL := pg.getD 3 0
  vB &&& (((KU.FK ^^^ anyL) &&& KU.CONST.getD 0 0) |||
    (anyL &&& packedReplies t w g ss))

lemma map_masks (ss : List (List Pattern)) (a : ℕ) :
    (ss.map actualMasks).getD a [] = actualMasks (ss.getD a []) := by
  simp only [List.getD, List.getElem?_map]
  cases ss[a]? <;> rfl

lemma fold_same {α β : Type} (xs : List α) (f h : β → α → β) (v : β)
    (same : ∀ i ∈ xs, ∀ x, f x i = h x i) :
    xs.foldl f v = xs.foldl h v := by
  induction xs generalizing v with
  | nil => rfl
  | cons i xs ih =>
    rw [List.foldl_cons, List.foldl_cons, same i (by simp)]
    apply ih
    exact fun j hj => same j (List.mem_cons_of_mem _ hj)

lemma packed_eq (t : Layers) (w g : ℕ) (ss : List (List Pattern)) :
    packedReplies t w g ss = replyMask t w g (groupMasks g) ss := by
  apply fold_same
  intro a ha v
  have h := List.mem_range.mp ha
  rw [range_lookup _ _ h, range_lookup _ _ h, map_masks]
  rfl

theorem filter_sound {t : Layers} {g l j : ℕ} {c : UC.Code} {p u : V}
    {ss : List (List Pattern)}
    (hg : g < 8) (hl : l < 32) (hi : 32*g+l < UC.codes.size)
    (code : UC.codes.getD (32*g+l) default = c)
    (hc : Bounded (unpackCode c)) (hj : j ≤ 26) (hw : 7 ≤ j + 2*c.E)
    (hp : Small 8 p) (hu : Rep u) (checks : ∀ i < 81, scanShifts ss i = true)
    (hit : Lit (blackFilter t (j+2*c.E) g ss) (index l p u)) :
    BlackOK5 (At t) (unpackCode c) p u ((j : ℤ) - 6 - 1) := by
  have h := (lit_and.mp hit).2
  rw [packed_eq] at h
  exact black_good hg hl hi code hc hj hw hp hu checks (all_attacks hp hu) h

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.KQK.UB

def step (t : Layers) (w g : ℕ) (ss : List (List Pattern)) :=
  KU.groupStep w (window t w) (KU.mkTr KU.INSL) KU.CONST KU.EAC
    (ss.map actualMasks) (groupMasks g) (KU.GD.getD g [])

set_option maxRecDepth 10000 in
lemma split_step (t : Layers) (w g : ℕ) (ss : List (List Pattern)) :
    step t w g ss =
    if liveAtGroup w g == 0 then List.replicate 32 0 else
      KU.unpackL (whiteBits (blackFilter t w g ss) (liveAtGroup w g) (groupMasks g)) := by
  rfl

def Closed (t : Layers) (ss : List (List Pattern)) :=
  ∀ w g : ℕ, 7 ≤ w → w ≤ 32 → g < 8 → step t w g ss = (t w).getD g []

def Choice (t : Layers) (ss : List (List Pattern))
    (c : Code) (p q : V) (f : ℤ) : Prop :=
  ∃ g l j P s : ℕ, g < 8 ∧ l < 32 ∧ 32*g+l < UC.codes.size ∧
    unpackCode (UC.codes.getD (32*g+l) default) = c ∧
    P < 361 ∧ (UC.cx P, UC.cy P) = p ∧ s < 369 ∧ UC.clsOf s = q ∧
    j ≤ 26 ∧ 7 ≤ j + 2*c.E.toNat ∧ f = (j : ℤ) - 6 ∧
    let w := j + 2*c.E.toNat
    let G := blackFilter t w g ss
    let z := ((138624*l+(384*P+s) : ℕ) : ℤ)
    ∃ d < 8, kingStep G (groupMasks g) d z ∨ queenStep G (groupMasks g) d z

theorem extract {t : Layers} {ss : List (List Pattern)} {c : Code} {p q : V} {f : ℤ}
    (fixed : Closed t ss) (hit : At t c p q f) :
    1 ≤ 2*c.E + f ∧ Choice t ss c p q f := by
  obtain ⟨hc,hp,hq,i,j,P,s,hi,code,hP,rfl,hs,rfl,hj,hw,rfl,hbit⟩ := hit
  have he := hc.1
  refine ⟨by omega, ?_⟩
  let g := i / 32
  let l := i % 32
  let w := j + 2*c.E.toNat
  have hg : g < 8 := by unfold g; rw [code_count] at hi; omega
  have hl : l < 32 := Nat.mod_lt _ (by decide)
  have eq : 32*g+l = i := Nat.div_add_mod _ _
  refine ⟨g,l,j,P,s,hg,hl,by rwa [eq],by rwa [eq],hP,rfl,hs,rfl,hj,hw,rfl,?_⟩
  change Lit (((t w).getD g []).getD l 0) _ at hbit
  rw [← fixed w g hw (by unfold w; omega) hg, split_step] at hbit
  split at hbit
  · rw [List.getD, List.getElem?_replicate, if_pos hl] at hbit
    simp [Lit] at hbit
  have hlocal : UC.isLocal s = true → InsideC c (UC.cx s, UC.cy s) := by
    intro h
    obtain ⟨e,small⟩ := cls_local h
    rw [← e]
    exact hq small
  have e : unpackCode (UC.codes.getD (32*g+l) default) = c := by rwa [eq]
  rw [← e] at hp hlocal
  exact white_choice hl (by rwa [eq]) rfl hP hs hp hlocal hbit

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.KQK.UB OMA.S_oeis_a225551
open OMA.KQK.UF (testBit_box testBit_rpr)

lemma prows_bound (c : UC.Code) : _root_.UF.prows c < 2^KU.NB := by
  have ha : _root_.UF.xmin c < 19 := by unfold _root_.UF.xmin; split <;> omega
  unfold _root_.UF.prows
  exact Nat.xor_lt_two_pow (box_bound (by omega) (by omega) (by omega))
    (box_bound (by omega) (by omega) (by omega))

lemma valid_bound (c : UC.Code) : _root_.UF.validB c < 2^KU.NB :=
  lt_of_le_of_lt Nat.and_le_left (lt_of_le_of_lt Nat.and_le_left (prows_bound c))

lemma prows_small {P s : ℕ} {c : UC.Code} (hs : s < 369)
    (hit : (_root_.UF.prows c).testBit (384*P+s) = true) : Small 8 (UC.cx P, UC.cy P) := by
  have ha : _root_.UF.xmin c < 19 := by unfold _root_.UF.xmin; split <;> omega
  rw [_root_.UF.prows, Nat.testBit_xor] at hit
  have bb {a b d e : ℕ} (haa : a < 19) (he : e < 19) :
      (_root_.UF.box a b d e).testBit (384*P+s) = true ↔
      a ≤ P/19 ∧ P/19 ≤ b ∧ d ≤ P%19 ∧ P%19 ≤ e := by
    have h := testBit_box (a := a) (b := b) (d := d) (e := e) (x := P/19)
      (y := P%19) (j := s) (by omega) (by omega) haa he
    rwa [Nat.div_add_mod] at h
  have either {x y : Bool} (h : (x ^^ y) = true) : x = true ∨ y = true := by
    revert h; cases x <;> cases y <;> decide
  apply either at hit
  rw [bb (by omega) (by omega), bb (by omega) (by omega)] at hit
  simp only [Small, UC.cx, UC.cy]
  omega

lemma gi_back {P : ℕ} (hp : P < 361) : UC.gi (UC.cx P) (UC.cy P) = P := by
  unfold UC.gi UC.cx UC.cy
  omega

lemma local_index {p : V} (hp : Small 8 p) : slot p = UC.gi p.1 p.2 := by
  have e : qcore p = p := by
    obtain ⟨x,y⟩ := p
    simp only [Small] at hp
    have hx : |x| ≤ 8 := abs_le.mpr (by omega)
    have hy : |y| ≤ 8 := abs_le.mpr (by omega)
    simp only [qcore, OMA.KQK.Upper.core, OMA.KQK.Upper.wedge, hx, hy, if_true, Prod.swap]
    have hax : |x| = max x (-x) := by
      cases le_total 0 x with
      | inl h => rw [abs_of_nonneg h,max_eq_left (by omega)]
      | inr h => rw [abs_of_nonpos h,max_eq_right (by omega)]
    have hay : |y| = max y (-y) := by
      cases le_total 0 y with
      | inl h => rw [abs_of_nonneg h,max_eq_left (by omega)]
      | inr h => rw [abs_of_nonpos h,max_eq_right (by omega)]
    split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  have hc : UC.cheb p.1 p.2 ≤ 8 := by unfold UC.cheb; unfold Small at hp; omega
  unfold UC.cheb at hc
  rw [slot, e, fastSlot, if_pos hc]

lemma diag_exact {P : ℕ} (h : P < 361) :
    _root_.UF.DIAG.testBit (384*P+P) = true := by
  rw [_root_.UF.DIAG, testBit_rpr (by decide)]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

lemma valid_ne {c : UC.Code} {p u : V} (hp : Small 8 p)
    (h : Lit (_root_.UF.validB c) ((squareBit p u : ℕ) : ℤ)) : p ≠ u := by
  rintro rfl
  have b := (lit_and.mp h).2.2
  have hP := (grid_coords (x := p.1) (y := p.2) (by unfold Small at hp ⊢; omega)).1
  have hf : _root_.UF.FULL.testBit (384 * UC.gi p.1 p.2 + UC.gi p.1 p.2) = true :=
    (testBit_FULL _).trans (decide_eq_true (by unfold NB; omega))
  rw [Int.toNat_natCast, squareBit, local_index hp, Nat.testBit_xor, hf, diag_exact hP] at b
  exact Bool.false_ne_true b

lemma valid_lane (g : ℕ) : (groupMasks g).getD 0 0 =
    KU.packL (laneValues g _root_.UF.validB) := by rfl

lemma filter_ne {t : Layers} {w g l : ℕ} {ss : List (List Pattern)} {p u : V}
    (hl : l < 32) (hi : 32*g+l < UC.codes.size) (hp : Small 8 p)
    (hit : Lit (blackFilter t w g ss) (index l p u)) : p ≠ u := by
  have h := (lit_and.mp (lit_and.mp hit).1).1
  have hP := (grid_coords (x := p.1) (y := p.2) (by unfold Small at hp ⊢; omega)).1
  unfold index at h
  rw [valid_lane, packed_lane valid_bound hl hi rfl hP (slot_spec u).1] at h
  exact valid_ne hp h


lemma origin_lane (g : ℕ) : (groupMasks g).getD 1 0 =
    KU.packL (laneValues g fun c => _root_.UF.validB c &&& (KU.FULL ^^^ _root_.UF.attO)) :=
  by rfl

theorem at_small {t : Layers} {ss : List (List Pattern)} {c : Code} {p q : V} {f : ℤ}
    (fixed : Closed t ss) (hit : At t c p q f) : Small 8 p := by
  obtain ⟨hc,hp,hq,i,j,P,s,hi,code,hP,rfl,hs,rfl,hj,hw,rfl,hbit⟩ := hit
  have he := hc.1
  let g := i / 32
  let l := i % 32
  let w := j + 2*c.E.toNat
  have hg : g < 8 := by unfold g; rw [code_count] at hi; omega
  have hl : l < 32 := Nat.mod_lt _ (by decide)
  have eq : 32*g+l = i := Nat.div_add_mod _ _
  change Lit (((t w).getD g []).getD l 0) _ at hbit
  rw [← fixed w g hw (by unfold w; omega) hg, split_step] at hbit
  split at hbit
  · rw [List.getD, List.getElem?_replicate, if_pos hl] at hbit
    simp [Lit] at hbit
  have hlocal : UC.isLocal s = true → InsideC c (UC.cx s, UC.cy s) := by
    intro h
    obtain ⟨e,small⟩ := cls_local h
    rw [← e]
    exact hq small
  rw [← code] at hp hlocal
  have clear := clear_padding hl (by rwa [eq]) (show UC.codes.getD (32*g+l) default =
    UC.codes.getD i default by rw [eq]) hP hs hp hlocal
  have b := hbit.2
  rw [Int.toNat_natCast, KU.unpack_read _ hl (by unfold KU.NB; omega)] at b
  have lit : Lit (whiteBits (blackFilter t w g ss) (liveAtGroup w g) (groupMasks g))
      ((138624*l+(384*P+s) : ℕ) : ℤ) :=
    ⟨by positivity, by rw [Int.toNat_natCast]; exact b⟩
  rcases lit_or.mp lit with win | pad
  · have v := (lit_and.mp (lit_and.mp win).1).1
    have hv (c : UC.Code) :
        _root_.UF.validB c &&& (KU.FULL ^^^ _root_.UF.attO) < 2^KU.NB :=
      lt_of_le_of_lt Nat.and_le_left (valid_bound c)
    rw [origin_lane, packed_lane hv hl (by rwa [eq]) rfl hP hs] at v
    have b' := (lit_and.mp (lit_and.mp (lit_and.mp v).1).1).1.2
    rw [Int.toNat_natCast] at b'
    exact prows_small hs b'
  · exact (clear (lit_and.mp pad).1).elim

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.KQK.UB
open OMA.KQK.UF (testBit_box)

def strip (h pos : Bool) (k : ℕ) :=
  if h then
    if pos then _root_.UF.ROWS 0 (19*(9+k)) else _root_.UF.ROWS (19*(10-k)) 361
  else
    if pos then _root_.UF.rowsY 0 (9+k) else _root_.UF.rowsY (10-k) 19

def sideBox (h pos : Bool) (k : ℕ) :=
  if h then
    if pos then _root_.UF.box 0 (min 18 (8+k)) 0 18 else _root_.UF.box (10-k) 18 0 18
  else
    if pos then _root_.UF.box 0 18 0 (min 18 (8+k)) else _root_.UF.box 0 18 (10-k) 18

set_option maxRecDepth 10000 in
lemma strip_eq : ∀ h pos : Bool, ∀ k < 18, strip h pos k = sideBox h pos k :=
  by decide +kernel

lemma side_lo {e o oo : ℕ} (he : e ≤ 3) (ho : o ≤ 3) :
    _root_.UF.lo e o oo < 18 ∧
    (_root_.UF.lo e o oo : ℤ) = lo e o oo := by
  simp only [_root_.UF.lo, lo, Bool.and_eq_true, decide_eq_true_eq]
  split_ifs <;> omega

lemma strip_sound {p u : V} {h pos : Bool} {k : ℕ} (hk : k < 18) (hp : Small 8 p)
    (hit : (strip h pos k).testBit (squareBit p u) = true) :
    if pos then component h p + 1 ≤ (k : ℤ) else - (k : ℤ) ≤ component h p - 1 := by
  have hs := (slot_spec u).1
  unfold Small at hp
  have hP : UC.gi p.1 p.2 = 19*(p.1+9).toNat + (p.2+9).toNat := by unfold UC.gi; omega
  rw [strip_eq h pos k hk, squareBit, hP] at hit
  cases h <;> cases pos <;>
    simp only [sideBox, Bool.false_eq_true, if_false, if_true] at hit <;>
    rw [testBit_box (by omega) (by omega) (by omega) (by omega)] at hit <;>
    simp only [component, Bool.false_eq_true, if_false, if_true] <;> omega

def kingSide (h pos : Bool) (k : ℕ) :=
  strip h pos k ||| betweenMask h (!pos) (if pos then 1 else 0)

lemma qa_local {u : V} (hu : Small 8 u) : qa u = u := if_pos hu

lemma neg_side {p u : V} {h : Bool} {e o oo : ℕ}
    (he : e ≤ 3) (ho : o ≤ 3) (hp : Small 8 p)
    (hit : (kingSide h false (_root_.UF.lo e o oo)).testBit (squareBit p u) = true) :
    -(max (lo e o oo) (max (-component h p) (-component h (qa u)))) ≤ component h p - 1 := by
  obtain ⟨hk,heq⟩ := side_lo (oo := oo) he ho
  rw [kingSide, Nat.testBit_lor, Bool.or_eq_true] at hit
  rcases hit with h1 | h2
  · have hx : -(_root_.UF.lo e o oo : ℤ) ≤ component h p - 1 := strip_sound hk hp h1
    omega
  · obtain ⟨hu,hx⟩ := between_sound (h := h) (lt := true) (e := 0) (by decide) hp h2
    rw [qa_local hu]
    simp only [if_true, Nat.cast_zero] at hx
    omega

lemma pos_side {p u : V} {h : Bool} {e o oo : ℕ}
    (he : e ≤ 3) (ho : o ≤ 3) (hp : Small 8 p)
    (hit : (kingSide h true (_root_.UF.lo e o oo)).testBit (squareBit p u) = true) :
    component h p + 1 ≤ max (lo e o oo) (max (component h p) (component h (qa u))) := by
  obtain ⟨hk,heq⟩ := side_lo (oo := oo) he ho
  rw [kingSide, Nat.testBit_lor, Bool.or_eq_true] at hit
  rcases hit with h1 | h2
  · have hx : component h p + 1 ≤ (_root_.UF.lo e o oo : ℤ) := strip_sound hk hp h1
    omega
  · obtain ⟨hu,hx⟩ := between_sound (h := h) (lt := false) (e := 1) (by decide) hp h2
    rw [qa_local hu]
    simp only [Bool.false_eq_true, if_false, Nat.cast_one] at hx
    omega

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.KQK.UB OMA.S_oeis_a225551
open OMA.KQK.UF (testBit_box)

lemma king_bound (d : ℕ) (c : UC.Code) : _root_.UF.kingOK c d < 2^KU.NB := by
  unfold _root_.UF.kingOK
  dsimp only
  iterate 6 apply lt_of_le_of_lt Nat.and_le_left
  exact prows_bound c

set_option maxRecDepth 20000 in
lemma king_lane (g : ℕ) : ∀ d < 8, (groupMasks g).getD (4+d) 0 =
    KU.packL (laneValues g fun c => _root_.UF.kingOK c d) := by
  intro d hd
  interval_cases d <;> rfl

lemma king_delta : ∀ d < 8,
    delta (KU.KS.getD d (false,0)) = 384 * UC.qd d := by decide +kernel

lemma king_index {d l : ℕ} {p u : V} (hd : d < 8) (hp : Small 8 p) :
    index l p u + delta (KU.KS.getD d (false,0)) = index l (p+dir d) u := by
  obtain ⟨hx,hy,h1,h2,_⟩ := direction_coord d hd
  rw [king_delta d hd]
  simp only [index, dir, Prod.fst_add, Prod.snd_add, UC.gi, UC.qd, Small] at *
  omega

lemma king_shape {d : ℕ} {c : UC.Code} {p u : V} (hd : d < 8) (hp : Small 8 p)
    (hit : (_root_.UF.kingOK c d).testBit (squareBit p u) = true) :
    Small 8 (p+dir d) ∧ p+dir d ≠ O ∧ ¬ KAdj (p+dir d) O ∧ KAdj p (p+dir d) := by
  simp only [_root_.UF.kingOK, Nat.testBit_and, Bool.and_eq_true] at hit
  have hk := hit.1.1.1.1.1.2
  obtain ⟨hx,hy,h1,h2,hne⟩ := direction_coord d hd
  have hs := (slot_spec u).1
  unfold Small at hp
  have hP : UC.gi p.1 p.2 = 19*(p.1+9).toNat + (p.2+9).toNat := by unfold UC.gi; omega
  rw [squareBit,hP,Nat.testBit_xor] at hk
  have xor {x y : Bool} (h : (x ^^ y) = true) :
      (x = true ∧ ¬ y = true) ∨ (¬ x = true ∧ y = true) := by
    revert h; cases x <;> cases y <;> decide
  apply xor at hk
  rw [testBit_box (by omega) (by omega) (by omega) (by omega),
      testBit_box (by omega) (by omega) (by omega) (by omega)] at hk
  simp only [Small, O, KAdj, dir, ne_eq, Prod.ext_iff, Prod.fst_add, Prod.snd_add, abs_le]
  omega

lemma king_board {d : ℕ} {c : UC.Code} {p u : V} (hd : d < 8) (hp : Small 8 p)
    (hc : Bounded (unpackCode c))
    (hit : (_root_.UF.kingOK c d).testBit (squareBit p u) = true) :
    OnWX (unpackCode c) p (qa u) (p+dir d) := by
  simp only [_root_.UF.kingOK, Nat.testBit_and, Bool.and_eq_true] at hit
  obtain ⟨⟨⟨⟨_,hL⟩,hR⟩,hD⟩,hU⟩ := hit
  have he : c.E ≤ 3 := by simpa [unpackCode] using hc.1.2
  have hl : c.oL ≤ 3 := by simpa [unpackCode] using hc.2.1.2
  have hr : c.oR ≤ 3 := by simpa [unpackCode] using hc.2.2.1.2
  have hb : c.oD ≤ 3 := by simpa [unpackCode] using hc.2.2.2.1.2
  have ht : c.oU ≤ 3 := by simpa [unpackCode] using hc.2.2.2.2.1.2
  obtain ⟨hx,hy,h1,h2,_⟩ := direction_coord d hd
  simp only [OnWX, unpackCode, dir, Prod.fst_add, Prod.snd_add]
  refine ⟨?_,?_,?_,?_⟩
  · by_cases h : _root_.UF.sx d = 0
    · rw [if_pos h] at hL
      rw [show UC.dxa d = -1 by omega, ← sub_eq_add_neg]
      exact neg_side (h := true) (oo := c.oR) (u := u) he hl hp hL
    · omega
  · by_cases h : _root_.UF.sx d = 2
    · rw [if_pos h] at hR
      rw [show UC.dxa d = 1 by omega]
      exact pos_side (h := true) (oo := c.oL) (u := u) he hr hp hR
    · omega
  · by_cases h : _root_.UF.sy d = 0
    · rw [if_pos h] at hD
      rw [show UC.dya d = -1 by omega, ← sub_eq_add_neg]
      exact neg_side (h := false) (oo := c.oU) (u := u) he hb hp hD
    · omega
  · by_cases h : _root_.UF.sy d = 2
    · rw [if_pos h] at hU
      rw [show UC.dya d = 1 by omega]
      exact pos_side (h := false) (oo := c.oD) (u := u) he ht hp hU
    · omega

theorem king_sound {t : Layers} {g l j d : ℕ} {c : UC.Code} {p u : V}
    {ss : List (List Pattern)}
    (hg : g < 8) (hl : l < 32) (hi : 32*g+l < UC.codes.size)
    (code : UC.codes.getD (32*g+l) default = c)
    (hc : Bounded (unpackCode c)) (hj : j ≤ 26) (hw : 7 ≤ j + 2*c.E)
    (hp : Small 8 p) (hu : Rep u) (checks : ∀ i < 81, scanShifts ss i = true)
    (hd : d < 8)
    (hit : kingStep (blackFilter t (j+2*c.E) g ss) (groupMasks g) d (index l p u)) :
    SpecW5 (At t) (unpackCode c) p u ((j : ℤ)-6) := by
  obtain ⟨mask,next⟩ := hit
  have hP := (grid_coords (x := p.1) (y := p.2) (by unfold Small at hp ⊢; omega)).1
  unfold index at mask
  rw [king_lane _ _ hd, packed_lane (king_bound d) hl hi code hP (slot_spec _).1] at mask
  have b := mask.2
  rw [Int.toNat_natCast] at b
  obtain ⟨small,hn,hna,adj⟩ := king_shape (u := u) hd hp b
  rw [king_index hd hp] at next
  refine ⟨by simp only [unpackCode]; omega, Or.inl ⟨p + dir d, king_board hd hp hc b, adj,
    filter_ne hl hi small next, hn, hna, small, ?_⟩⟩
  exact filter_sound hg hl hi code hc hj hw small hu checks next

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.KQK.UB OMA.S_oeis_a225551

def overshoot (u : V) := UC.cheb u.1 u.2 - 9
def anchor (u : V) (d : ℕ) := point u (dir d) (overshoot u)

def anchorOK (u : V) (d : ℕ) : Bool :=
  let a := anchor u d
  let b := point a (dir d) 1
  UC.cheb a.1 a.2 ≤ 9 && UC.gi a.1 a.2 == slot u && UC.cheb b.1 b.2 ≤ 9

def ringOK (u : V) (d : ℕ) : Bool :=
  !(_root_.UF.bitsOf (_root_.UF.RSL.getD d [])).testBit (slot u) || anchorOK u d

def ringRow (i : ℕ) : Bool :=
  (List.range 81).all fun j =>
    let q : V := ((i : ℤ)-40,(j : ℤ)-40)
    (List.range 8).all (ringOK q)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
mutual
theorem ring_group0 : ∀ i < 9, ringRow (0+i) = true := by decide +kernel
theorem ring_group1 : ∀ i < 9, ringRow (9+i) = true := by decide +kernel
theorem ring_group2 : ∀ i < 9, ringRow (18+i) = true := by decide +kernel
theorem ring_group3 : ∀ i < 9, ringRow (27+i) = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
mutual
theorem ring_group4 : ∀ i < 9, ringRow (36+i) = true := by decide +kernel
theorem ring_group5 : ∀ i < 9, ringRow (45+i) = true := by decide +kernel
theorem ring_group6 : ∀ i < 9, ringRow (54+i) = true := by decide +kernel
theorem ring_group7 : ∀ i < 9, ringRow (63+i) = true := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem ring_group8 : ∀ i < 9, ringRow (72+i) = true := by decide +kernel
theorem ring_rows : ∀ i < 81, ringRow i = true := by
  intro i hi
  have aux (k : ℕ) (hk : k < 9) : ∀ r < 9, ringRow (9*k+r) = true := by
    interval_cases k
    · exact ring_group0
    · exact ring_group1
    · exact ring_group2
    · exact ring_group3
    · exact ring_group4
    · exact ring_group5
    · exact ring_group6
    · exact ring_group7
    · exact ring_group8
  have h := aux (i / 9) (by omega) (i % 9) (by omega)
  rwa [Nat.div_add_mod] at h

lemma ring_start {u : V} {d : ℕ} (hu : Rep u) (hd : d < 8)
    (hit : (_root_.UF.bitsOf (_root_.UF.RSL.getD d [])).testBit (slot u) = true) : anchorOK u d = true := by
  obtain ⟨x,y⟩ := u
  simp only [Rep] at hu
  have h := List.all_eq_true.mp (ring_rows (x+40).toNat (by omega)) (y+40).toNat
    (List.mem_range.mpr (by omega))
  have b := List.all_eq_true.mp h d (List.mem_range.mpr hd)
  rw [show ((x+40).toNat : ℤ)-40 = x by omega, show ((y+40).toNat : ℤ)-40 = y by omega,
    ringOK] at b
  simpa only [hit, Bool.not_true, Bool.false_or] using b

lemma king_unit {d : ℕ} (hd : d < 8) : Small 1 (dir d) := by
  have h := kadj_small1 (dir_adj hd)
  change Small 1 (dir d - 0) at h
  rwa [sub_zero] at h

lemma pos_step {d : ℕ} {v : V} (hs : Small 8 v) (hd : d < 8) :
    Small 9 (point v (dir d) 1) := by
  have h := king_unit hd
  simp only [Small, point, Nat.cast_one, one_mul] at *
  omega

lemma anchor_of_local {u : V} {d : ℕ} (hu : Small 8 u) (hd : d < 8) :
    anchorOK u d = true := by
  have h : overshoot u = 0 := by unfold overshoot UC.cheb; unfold Small at hu; omega
  have e : anchor u d = u := by simp [anchor,h,point]
  have ht := pos_step hu hd
  simp only [anchorOK,e,local_index hu,beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
  unfold UC.cheb
  unfold Small at hu ht
  exact ⟨⟨by omega,trivial⟩,by omega⟩

lemma before_anchor {u v : V} {d i : ℕ} (hd : d < 8) (hv : Small 8 v)
    (hi : i ≤ overshoot u) (hi' : 0 < i) : point u (dir d) i ≠ v := by
  intro e
  have hx := congrArg Prod.fst e
  have hy := congrArg Prod.snd e
  have bound (a : ℤ) (ha : -1 ≤ a) (hb : a ≤ 1) :
      -(i : ℤ) ≤ i*a ∧ i*a ≤ (i : ℤ) := by
    have : a = -1 ∨ a = 0 ∨ a = 1 := by omega
    rcases this with rfl|rfl|rfl <;> simp
  obtain ⟨a,b,c,e⟩ := king_unit hd
  have h1 := bound _ a b
  have h2 := bound _ c e
  simp only [point, Small, overshoot, UC.cheb] at hx hy hv hi
  omega

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.KQK.UB OMA.S_oeis_a225551

lemma queen_delta : ∀ d < 8, delta (KU.QS.getD d (false,0)) = UC.qd d := by decide +kernel

def posIndex (l : ℕ) (p v : V) :=
  ((138624*l+(384 * UC.gi p.1 p.2 + UC.gi v.1 v.2) : ℕ) : ℤ)

lemma advance_point (v : V) (d i : ℕ) :
    point v (dir d) (i+1) = point (point v (dir d) i) (dir d) 1 := by
  simp only [point, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]

lemma plus_point (u : V) (d i : ℕ) :
    point u (dir d) (overshoot u+i) = point (anchor u d) (dir d) i := by
  simp only [point, anchor, Nat.cast_add, add_mul, add_assoc]

lemma start_good {u : V} {d : ℕ} (h : anchorOK u d = true) :
    Small 9 (anchor u d) ∧ UC.gi (anchor u d).1 (anchor u d).2 = slot u ∧
    Small 9 (point (anchor u d) (dir d) 1) := by
  simp only [anchorOK, Bool.and_eq_true, beq_iff_eq] at h
  have h1 := of_decide_eq_true h.1.1
  have h2 := of_decide_eq_true h.2
  unfold UC.cheb at h1 h2
  unfold Small
  exact ⟨by omega,h.1.2,by omega⟩

lemma ray_index {l i d : ℕ} {p u : V} (hd : d < 8) (good : anchorOK u d = true)
    (h : Small 9 (point (anchor u d) (dir d) i)) :
    index l p u + i * delta (KU.QS.getD d (false,0)) =
      posIndex l p (point (anchor u d) (dir d) i) := by
  obtain ⟨ha,e,_⟩ := start_good good
  rw [queen_delta d hd]
  unfold index posIndex
  rw [← e]
  let a := anchor u d
  have aux (x : V) (hx : Small 9 x) :
      (UC.gi x.1 x.2 : ℤ) = (x.1 + 9)*19 + (x.2 + 9) := by
    unfold Small at hx
    unfold UC.gi
    omega
  push_cast
  rw [aux _ ha, aux _ h]
  simp only [point, dir, UC.qd]
  ring

lemma local_at {v : V} (hv : Small 9 v) (hl : UC.isLocal (UC.gi v.1 v.2) = true) :
    Small 8 v := by
  obtain ⟨_,hx,hy⟩ := grid_coords (x := v.1) (y := v.2) hv
  simp only [UC.isLocal, Bool.and_eq_true, decide_eq_true_eq, hx, hy, UC.cheb] at hl
  unfold Small
  omega

set_option maxRecDepth 20000 in
lemma emp_bound : _root_.UF.emp < 2^138624 := by decide +kernel

lemma empty_at {p v : V} {l : ℕ} (hl : l < 32) (hp : Small 8 p)
    (hv : Small 9 v) (hit : Lit (_root_.UF.emp * KU.RK) (posIndex l p v)) :
    Small 8 v ∧ v ≠ p ∧ v ≠ O := by
  have hP := (grid_coords (x := p.1) (y := p.2) (by unfold Small at hp ⊢; omega)).1
  obtain ⟨hs,hx,hy⟩ := grid_coords (x := v.1) (y := v.2) hv
  have hb : _root_.UF.bit 180 < 2^384 := by decide +kernel
  have b := hit.2
  unfold posIndex at b
  rw [Int.toNat_natCast, packed_rep emp_bound hl (by omega), _root_.UF.emp,
    Nat.testBit_and, Bool.and_eq_true, rep_at (Nat.xor_lt_two_pow loc_bound hb) (by omega) hP,
    Nat.testBit_xor,_root_.UF.bit,Nat.one_shiftLeft,Nat.testBit_two_pow] at b
  have hn : 180 ≠ UC.gi v.1 v.2 := by
    intro e
    have hbad := b.1
    rw [← e] at hbad
    exact (by decide +kernel : ¬ ((_root_.UF.LOC.testBit 180 ^^ decide (180 = 180)) = true)) hbad
  have hloc := b.1
  rw [decide_eq_false hn,Bool.xor_false,local_slot] at hloc
  refine ⟨local_at hv hloc,?_,?_⟩
  · rintro rfl
    have hbad := b.2
    have hf : _root_.UF.FULL.testBit (384 * UC.gi v.1 v.2 + UC.gi v.1 v.2) = true :=
      (testBit_FULL _).trans (decide_eq_true (by unfold NB; omega))
    rw [Nat.testBit_xor,hf,diag_exact hs] at hbad
    exact Bool.false_ne_true hbad
  · rintro rfl
    exact hn rfl

lemma mem_dirs {d : ℕ} (hd : d < 8) : dir d ∈ dirs := by
  interval_cases d <;> decide

theorem ray_path {l d : ℕ} {p u : V} {G mask : ℕ}
    (hl : l < 32) (hd : d < 8) (hp : Small 8 p) (good : anchorOK u d = true)
    (ray : Path (Lit (G &&& mask)) (Lit (_root_.UF.emp * KU.RK))
      (delta (KU.QS.getD d (false,0))) 32 (index l p u)) :
    ∃ k : ℕ, 1 ≤ k ∧
    let v := point u (dir d) k
    Small 9 v ∧ Reach (fun s => s = p ∨ s = O) u v ∧
    Lit G (posIndex l p v) ∧ Lit mask (posIndex l p v) := by
  obtain ⟨n,hn,_,last,clear⟩ := ray
  let v := fun i => point (anchor u d) (dir d) i
  have step (i : ℕ) (hi : 1 ≤ i) (hi' : i < n) (hv : Small 9 (v i)) :
      Small 8 (v i) ∧ v i ≠ p ∧ v i ≠ O := by
    have h := clear i hi hi'
    rw [ray_index hd good hv] at h
    exact empty_at hl hp hv h
  have inside (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ n) : Small 9 (v i) := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases h : i = 0
      · subst i; exact (start_good good).2.2
      have prev := ih (by omega) (by omega)
      have sm := (step i (by omega) hi' prev).1
      unfold v
      rw [advance_point]
      exact pos_step sm hd
  have hv := inside n hn le_rfl
  rw [ray_index hd good hv] at last
  refine ⟨overshoot u+n, by omega, ?_⟩
  dsimp only
  rw [plus_point]
  refine ⟨hv, ?_, lit_and.mp last⟩
  refine ⟨dir d,mem_dirs hd,overshoot u+n,by omega,(plus_point u d n).symm,?_⟩
  intro j hj hj'
  by_cases h : j ≤ overshoot u
  · exact fun hh => hh.elim (before_anchor hd hp h hj)
      (before_anchor hd (by unfold Small O; decide) h hj)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (lt_of_not_ge h))
  have sm := step i (by omega) (by omega) (inside i (by omega) (by omega))
  change ¬ (point u (dir d) (overshoot u+i) = p ∨ point u (dir d) (overshoot u+i) = O)
  rw [plus_point]
  exact not_or.mpr sm.2

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.KQK.UB

def edgeSlots (h pos : Bool) (k : ℕ) :=
  if h then
    if pos then _root_.UF.cLT (10+k) else _root_.UF.cGE (9-k)
  else
    if pos then _root_.UF.rLT (10+k) else _root_.UF.rGE (9-k)

def face (h pos : Bool) (k : ℕ) :=
  _root_.UF.rep (edgeSlots h pos k) ||| betweenMask h pos (if pos then 1 else 0)

set_option maxRecDepth 20000 in
lemma edge_bound (h pos : Bool) (k : ℕ) : edgeSlots h pos k < 2^384 := by
  have aux (x : ℕ) : _root_.UF.LOC &&& x < 2^384 := lt_of_le_of_lt Nat.and_le_left loc_bound
  cases h <;> cases pos <;>
    simp only [edgeSlots, Bool.false_eq_true, if_false, if_true, _root_.UF.cLT,
      _root_.UF.cGE, _root_.UF.rLT, _root_.UF.rGE] <;> apply aux

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem edge_check : ∀ h pos : Bool, ∀ k < 18, ∀ s < 369,
    (edgeSlots h pos k).testBit s = true →
    (if pos then component h (UC.cx s,UC.cy s) ≤ (k : ℤ)
     else -(k : ℤ) ≤ component h (UC.cx s,UC.cy s)) := by decide +kernel

lemma pos_face {p v : V} {h : Bool} {e o oo : ℕ} (he : e ≤ 3) (ho : o ≤ 3)
    (hp : Small 8 p) (hv : Small 8 v)
    (hit : (face h true (_root_.UF.lo e o oo)).testBit (squareBit p v) = true) :
    component h v ≤ max (lo e o oo) (component h p) := by
  obtain ⟨hk,heq⟩ := side_lo (oo := oo) he ho
  rw [face,Nat.testBit_lor,Bool.or_eq_true] at hit
  rcases hit with h1 | h2
  · have hP := (grid_coords (x := p.1) (y := p.2) (by unfold Small at hp ⊢; omega)).1
    have hs := (slot_spec v).1
    rw [squareBit, rep_at (edge_bound _ _ _) (by omega) hP] at h1
    have he := edge_check h true _ hk _ hs h1
    obtain ⟨_,hx,hy⟩ := grid_coords (x := v.1) (y := v.2) (by unfold Small at hv ⊢; omega)
    rw [local_index hv,hx,hy,Prod.mk.eta,if_pos rfl] at he
    omega
  · have he := (between_sound (h := h) (lt := true) (e := 1) (by decide) hp h2).2
    simp only [if_true,Nat.cast_one] at he
    omega

lemma neg_face {p v : V} {h : Bool} {e o oo : ℕ} (he : e ≤ 3) (ho : o ≤ 3)
    (hp : Small 8 p) (hv : Small 8 v)
    (hit : (face h false (_root_.UF.lo e o oo)).testBit (squareBit p v) = true) :
    -max (lo e o oo) (-component h p) ≤ component h v := by
  obtain ⟨hk,heq⟩ := side_lo (oo := oo) he ho
  rw [face,Nat.testBit_lor,Bool.or_eq_true] at hit
  rcases hit with h1 | h2
  · have hP := (grid_coords (x := p.1) (y := p.2) (by unfold Small at hp ⊢; omega)).1
    have hs := (slot_spec v).1
    rw [squareBit, rep_at (edge_bound _ _ _) (by omega) hP] at h1
    have he := edge_check h false _ hk _ hs h1
    obtain ⟨_,hx,hy⟩ := grid_coords (x := v.1) (y := v.2) (by unfold Small at hv ⊢; omega)
    rw [local_index hv,hx,hy,Prod.mk.eta,if_neg (by decide : ¬false = true)] at he
    omega
  · have he := (between_sound (h := h) (lt := false) (e := 0) (by decide) hp h2).2
    simp only [Bool.false_eq_true,if_false,Nat.cast_zero] at he
    omega

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.KQK.UB

def destination (far : Bool) (d : ℕ) (c : UC.Code) :=
  if far then _root_.UF.boxF c else _root_.UF.boxD c d

lemma destination_bound (far : Bool) (d : ℕ) (c : UC.Code) : destination far d c < 2^KU.NB := by
  unfold destination
  split
  · unfold _root_.UF.boxF
    iterate 4 apply lt_of_le_of_lt Nat.and_le_left
    exact pos_rep loc_bound
  · unfold _root_.UF.boxD
    iterate 4 apply lt_of_le_of_lt Nat.and_le_left
    exact pos_rep loc_bound

lemma dest_masks {far : Bool} {d z : ℕ} {c : UC.Code}
    (h : (destination far d c).testBit z = true) :
    (_root_.UF.rep _root_.UF.LOC).testBit z = true ∧
    (far = true ∨ _root_.UF.sx d = 2 → (_root_.UF.bxE c).testBit z = true) ∧
    (far = true ∨ _root_.UF.sx d = 0 → (_root_.UF.bxW c).testBit z = true) ∧
    (far = true ∨ _root_.UF.sy d = 2 → (_root_.UF.bxN c).testBit z = true) ∧
    (far = true ∨ _root_.UF.sy d = 0 → (_root_.UF.bxS c).testBit z = true) := by
  cases far
  · simp only [destination, Bool.false_eq_true, if_false, _root_.UF.boxD, Nat.testBit_and,
      Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨base,a⟩,b⟩,e⟩,f⟩ := h
    simp only [Bool.false_eq_true,false_or]
    exact ⟨base,fun h => by rw [if_pos h] at a; exact a,fun h => by rw [if_pos h] at b; exact b,
      fun h => by rw [if_pos h] at e; exact e,fun h => by rw [if_pos h] at f; exact f⟩
  · simp only [destination, if_true, _root_.UF.boxF, Nat.testBit_and, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨base,a⟩,b⟩,e⟩,f⟩ := h
    exact ⟨base,fun _ => a,fun _ => b,fun _ => e,fun _ => f⟩

lemma dest_local {p v : V} {far : Bool} {d : ℕ} {c : UC.Code} (hp : Small 8 p)
    (hv : Small 9 v) (h : (destination far d c).testBit
      (384 * UC.gi p.1 p.2 + UC.gi v.1 v.2) = true) : Small 8 v := by
  have hit := (dest_masks h).1
  have hP := (grid_coords (x := p.1) (y := p.2) (by unfold Small at hp ⊢; omega)).1
  have hs := (grid_coords (x := v.1) (y := v.2) hv).1
  rw [rep_at loc_bound (by omega) hP, local_slot] at hit
  exact local_at hv hit

lemma faceE (c : UC.Code) :
    _root_.UF.bxE c = face true true (_root_.UF.lo c.E c.oR c.oL) := by
  simp only [_root_.UF.bxE, face, edgeSlots, betweenMask, Bool.false_eq_true, if_false,
    if_true, Nat.zero_add]

lemma faceW (c : UC.Code) :
    _root_.UF.bxW c = face true false (_root_.UF.lo c.E c.oL c.oR) := by
  simp only [_root_.UF.bxW, face, edgeSlots, betweenMask, Bool.false_eq_true, if_false,
    if_true, Nat.zero_add]

lemma faceN (c : UC.Code) :
    _root_.UF.bxN c = face false true (_root_.UF.lo c.E c.oU c.oD) := by
  simp only [_root_.UF.bxN, face, edgeSlots, betweenMask, Bool.false_eq_true, if_false,
    if_true, Nat.zero_add]

lemma faceS (c : UC.Code) :
    _root_.UF.bxS c = face false false (_root_.UF.lo c.E c.oD c.oU) := by
  simp only [_root_.UF.bxS, face, edgeSlots, betweenMask, Bool.false_eq_true, if_false,
    if_true, Nat.zero_add]

lemma dest_board {p u : V} {far : Bool} {d k : ℕ} {c : UC.Code} (hp : Small 8 p)
    (hu : far = false → Small 8 u) (hd : d < 8) (hc : Bounded (unpackCode c))
    (hv : Small 8 (point u (dir d) k))
    (hit : (destination far d c).testBit (squareBit p (point u (dir d) k)) = true) :
    OnWX (unpackCode c) p (qa u) (point u (dir d) k) := by
  obtain ⟨_,hE,hW,hN,hS⟩ := dest_masks hit
  rw [faceE] at hE
  rw [faceW] at hW
  rw [faceN] at hN
  rw [faceS] at hS
  have he : c.E ≤ 3 := by simpa [unpackCode] using hc.1.2
  have hl : c.oL ≤ 3 := by simpa [unpackCode] using hc.2.1.2
  have hr : c.oR ≤ 3 := by simpa [unpackCode] using hc.2.2.1.2
  have hb : c.oD ≤ 3 := by simpa [unpackCode] using hc.2.2.2.1.2
  have ht : c.oU ≤ 3 := by simpa [unpackCode] using hc.2.2.2.2.1.2
  obtain ⟨hx,hy,h1,h2,_⟩ := direction_coord d hd
  simp only [OnWX, unpackCode]
  refine ⟨?_,?_,?_,?_⟩
  · by_cases h : far = true ∨ _root_.UF.sx d = 0
    · have b := neg_face (h := true) (oo := c.oR) he hl hp hv (hW h)
      dsimp [component] at b
      omega
    · have bl := qa_local (hu (Bool.eq_false_iff.mpr (fun hh => h (.inl hh))))
      rw [bl]
      have dis : UC.dxa d = 0 ∨ UC.dxa d = 1 := by omega
      rcases dis with h0|h0 <;> simp only [point, dir, h0, mul_zero, mul_one, add_zero] <;> omega
  · by_cases h : far = true ∨ _root_.UF.sx d = 2
    · have b := pos_face (h := true) (oo := c.oL) he hr hp hv (hE h)
      dsimp [component] at b
      omega
    · have bl := qa_local (hu (Bool.eq_false_iff.mpr (fun hh => h (.inl hh))))
      rw [bl]
      have dis : UC.dxa d = 0 ∨ UC.dxa d = -1 := by omega
      rcases dis with h0|h0 <;> simp only [point, dir, h0, mul_zero, mul_one, add_zero] <;> omega
  · by_cases h : far = true ∨ _root_.UF.sy d = 0
    · have b := neg_face (h := false) (oo := c.oU) he hb hp hv (hS h)
      dsimp [component] at b
      omega
    · have bl := qa_local (hu (Bool.eq_false_iff.mpr (fun hh => h (.inl hh))))
      rw [bl]
      have dis : UC.dya d = 0 ∨ UC.dya d = 1 := by omega
      rcases dis with h0|h0 <;> simp only [point, dir, h0, mul_zero, mul_one, add_zero] <;> omega
  · by_cases h : far = true ∨ _root_.UF.sy d = 2
    · have b := pos_face (h := false) (oo := c.oD) he ht hp hv (hN h)
      dsimp [component] at b
      omega
    · have bl := qa_local (hu (Bool.eq_false_iff.mpr (fun hh => h (.inl hh))))
      rw [bl]
      have dis : UC.dya d = 0 ∨ UC.dya d = -1 := by omega
      rcases dis with h0|h0 <;> simp only [point, dir, h0, mul_zero, mul_one, add_zero] <;> omega

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2

lemma far_lane (g : ℕ) : (groupMasks g).getD 2 0 =
    KU.packL (laneValues g _root_.UF.boxF) := by rfl

set_option maxRecDepth 20000 in
lemma near_lane (g : ℕ) : ∀ d < 8, (groupMasks g).getD (12+d) 0 =
    KU.packL (laneValues g (fun c => _root_.UF.boxD c d)) := by
  intro d hd
  interval_cases d <;> rfl

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.KQK.UB

lemma qp_bound (c : UC.Code) : _root_.UF.qp c < 2^384 := by
  have hs : _root_.UF.SOK < 2^384 := by decide +kernel
  have hb : _root_.UF.bit 180 < 2^384 := by decide +kernel
  exact Nat.or_lt_two_pow (Nat.xor_lt_two_pow hs loc_bound)
    (Nat.xor_lt_two_pow (lt_of_le_of_lt Nat.and_le_left loc_bound) hb)

lemma qp_origin (c : UC.Code) : (_root_.UF.qp c).testBit 180 = false := by
  have h : (_root_.UF.insB c).testBit 180 = true := by
    rw [insB_at c (by decide)]
    change InsideC (unpackCode c) (0,0)
    simp only [InsideC,unpackCode]; omega
  rw [_root_.UF.qp,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_xor,Nat.testBit_and,h]
  decide +kernel

lemma filter_origin {t : Layers} {w g l : ℕ} {ss : List (List Pattern)} {p u : V}
    (hl : l < 32) (hi : 32*g+l < UC.codes.size) (hp : Small 8 p)
    (hit : Lit (blackFilter t w g ss) (index l p u)) : u ≠ O := by
  intro e
  subst u
  have h := (lit_and.mp (lit_and.mp hit).1).1
  have hP := (grid_coords (x := p.1) (y := p.2) (by unfold Small at hp ⊢; omega)).1
  unfold index at h
  rw [valid_lane, packed_lane valid_bound hl hi rfl hP (slot_spec _).1] at h
  have b := (lit_and.mp (lit_and.mp h).1).2.2
  rw [Int.toNat_natCast, show slot O = 180 by decide +kernel,
    rep_at (qp_bound _) (by decide) hP,qp_origin] at b
  exact Bool.false_ne_true b

set_option maxRecDepth 20000 in
lemma starts : ∀ d < 8, KU.CONST.getD (10+d) 0 = _root_.UF.ringStart d * KU.RK := by
  intro d hd
  interval_cases d <;> rfl

lemma rings_bound : ∀ d < 8, _root_.UF.bitsOf (_root_.UF.RSL.getD d []) < 2^384 :=
  by decide +kernel

lemma start_at {l : ℕ} {p u : V} {v : ℕ} (hl : l < 32) (hp : Small 8 p)
    (hv : v < 2^384) (hit : Lit (_root_.UF.rep v * KU.RK) (index l p u)) :
    v.testBit (slot u) = true := by
  have hP := (grid_coords (x := p.1) (y := p.2) (by unfold Small at hp ⊢; omega)).1
  have hs := (slot_spec u).1
  have b := hit.2
  unfold index at b
  rwa [Int.toNat_natCast,packed_rep (pos_rep hv) hl (by omega),rep_at hv (by omega) hP] at b

set_option maxRecDepth 20000 in
lemma loc_const : KU.CONST.getD 1 0 = _root_.UF.rep _root_.UF.LOC * KU.RK := by rfl

def maskChoice (pg : List ℕ) (d : ℕ) (far : Bool) :=
  if far then pg.getD 2 0 else pg.getD (12+d) 0

lemma ray_start {p u : V} {l d G : ℕ} {pg : List ℕ} (hl : l < 32) (hd : d < 8)
    (hp : Small 8 p) (hu : Rep u) (hit : queenStep G pg d (index l p u)) :
    ∃ far : Bool, (far = false → Small 8 u) ∧ anchorOK u d = true ∧
      Path (Lit (G &&& maskChoice pg d far))
        (Lit (_root_.UF.emp * KU.RK)) (delta (KU.QS.getD d (false,0))) 32 (index l p u) := by
  rcases hit with ⟨h,ray⟩|⟨h,ray⟩
  · rw [loc_const] at h
    have loc := (local_decode ((local_slot _).mp (start_at hl hp loc_bound h))).1
    exact ⟨false,fun _ => loc,anchor_of_local loc hd,ray⟩
  · rw [starts d hd] at h
    unfold _root_.UF.ringStart at h
    exact ⟨true,by simp,ring_start hu hd (start_at hl hp (rings_bound d hd) h),ray⟩

lemma choice_eq (g d : ℕ) (far : Bool) (hd : d < 8) :
    maskChoice (groupMasks g) d far = KU.packL (laneValues g (destination far d)) := by
  cases far
  · unfold maskChoice
    simp only [Bool.false_eq_true, if_false]
    exact Eq.trans (near_lane g d hd) (congrArg (fun f => KU.packL (laneValues g f))
      (show (fun x => _root_.UF.boxD x d) = destination false d by funext x; simp only [destination, Bool.false_eq_true, if_false]))
  · unfold maskChoice
    simp only [if_true]
    exact Eq.trans (far_lane g) (congrArg (fun f => KU.packL (laneValues g f))
      (show _root_.UF.boxF = destination true d by funext x; simp only [destination, if_true]))

lemma chosen_at {g l d P s : ℕ} {c : UC.Code} {far : Bool}
    (hd : d < 8) (hl : l < 32) (hi : 32*g+l < UC.codes.size)
    (code : UC.codes.getD (32*g+l) default = c) (hP : P < 361) (hs : s < 369)
    (h : Lit (maskChoice (groupMasks g) d far) ((138624*l+(384*P+s) : ℕ) : ℤ)) :
    (destination far d c).testBit (384*P+s) = true := by
  rw [choice_eq g d far hd] at h
  have b := ((packed_lane (destination_bound far d) hl hi code hP hs).mp h).2
  rw [Int.toNat_natCast] at b
  exact b

theorem queen_sound {t : Layers} {g l j d : ℕ} {c : UC.Code} {p u : V}
    {ss : List (List Pattern)}
    (hg : g < 8) (hl : l < 32) (hi : 32*g+l < UC.codes.size)
    (code : UC.codes.getD (32*g+l) default = c)
    (hc : Bounded (unpackCode c)) (hj : j ≤ 26) (hw : 7 ≤ j + 2*c.E)
    (hp : Small 8 p) (hu : Rep u) (checks : ∀ i < 81, scanShifts ss i = true)
    (hd : d < 8)
    (hit : queenStep (blackFilter t (j+2*c.E) g ss) (groupMasks g) d (index l p u)) :
    SpecW5 (At t) (unpackCode c) p u ((j : ℤ)-6) := by
  obtain ⟨far,localStart,anchorOK',ray⟩ := ray_start hl hd hp hu hit
  obtain ⟨k,hk,hv,reach,hG,mask⟩ := ray_path hl hd hp anchorOK' ray
  let v := point u (dir d) k
  have hP := (grid_coords (x := p.1) (y := p.2) (by unfold Small at hp ⊢; omega)).1
  have hs := (grid_coords (x := v.1) (y := v.2) hv).1
  unfold posIndex at mask
  have b := chosen_at hd hl hi code hP (show UC.gi v.1 v.2 < 369 by omega) mask
  have h8 := dest_local hp hv b
  have hdest : (destination far d c).testBit (squareBit p v) = true := by
    rw [squareBit, local_index h8]; exact b
  have hi' : Lit (blackFilter t (j+2*c.E) g ss) (index l p v) := by
    rw [index,local_index h8]; exact hG
  have hz := filter_origin hl hi hp hi'
  have hrep : Rep v := by
    unfold Rep
    change Small 8 v at h8
    unfold Small at h8
    exact ⟨by omega,by omega,by omega,by omega,hz⟩
  refine ⟨by simp only [unpackCode]; omega, Or.inr (Or.inl ⟨v,hp,?_,
    Ne.symm (filter_ne hl hi hp hi'),hz,reach,h8,?_⟩)⟩
  · exact dest_board hp localStart hd hc h8 hdest
  · exact filter_sound hg hl hi code hc hj hw hp hrep checks hi'

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.KQK.UB OMA.S_oeis_a225551

lemma slot_unique {u : V} {s : ℕ} (hs : s < 369) (e : UC.clsOf s = qcore u) :
    slot u = s := by
  rw [slot,← e]
  exact fast_inverse _ hs

theorem step_sound {t : Layers} {ss : List (List Pattern)}
    (fixed : Closed t ss) (checks : ∀ i < 81, scanShifts ss i = true)
    (c : Code) (p u : V) (f : ℤ) (hu : Rep u) (h : At t c p (qcore u) f) :
    SpecW5 (At t) c p u f := by
  have hp := at_small fixed h
  have hc := h.1
  obtain ⟨_,g,l,j,P,s,hg,hl,hi,eq,hP,ep,hs,es,hj,hw,ef,d,hd,move⟩ := extract fixed h
  subst c p f
  let c := UC.codes.getD (32*g+l) default
  have e : (unpackCode c).E.toNat = c.E := Int.toNat_natCast _
  have ew : 7 ≤ j + 2*c.E := by rwa [← e]
  have hz : ((138624*l+(384*P+s) : ℕ) : ℤ) = index l (UC.cx P,UC.cy P) u := by
    rw [index,gi_back hP,slot_unique hs es]
  rw [hz,e] at move
  rcases move with king | queen
  · exact king_sound hg hl hi rfl hc hj ew hp hu checks hd king
  · exact queen_sound hg hl hi rfl hc hj ew hp hu checks hd queen

theorem win_of_table {t : Layers} {ss : List (List Pattern)}
    (fixed : Closed t ss) (checks : ∀ i < 81, scanShifts ss i = true)
    {m n : ℕ} {wk q bk : V} {f : ℤ} (hn : 18 ≤ n) (hb : OnBoard n bk)
    (hw : OnBoard n wk) (hq : OnBoard n q) (hne : q ≠ bk)
    (hit : At t (code n bk) (wk-bk) (qcore (q-bk)) f)
    (budget : 2 * eT n bk + f ≤ m) : Win n m wk q bk :=
  sound5 (At t) (step_sound fixed checks) m n wk q bk f hn hb hw hq hne hit budget

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.KQK.UB OMA.S_oeis_a225551
open OMA.KQK.UF (testBit_box testBit_rpr)

lemma gi_small {p : V} (hp : Small 8 p) :
    UC.gi p.1 p.2 < 361 ∧ UC.cx (UC.gi p.1 p.2) = p.1 ∧ UC.cy (UC.gi p.1 p.2) = p.2 :=
  grid_coords (by unfold Small at hp ⊢; omega)

lemma box_at {p u : V} {a b d e : ℕ} (hp : Small 8 p) (ha : a < 19) (he : e < 19) :
    (_root_.UF.box a b d e).testBit (squareBit p u) = true ↔
      (a : ℤ) ≤ p.1+9 ∧ p.1+9 ≤ b ∧ (d : ℤ) ≤ p.2+9 ∧ p.2+9 ≤ e := by
  have hs := (slot_spec u).1
  unfold Small at hp
  unfold squareBit
  rw [show UC.gi p.1 p.2 = 19*(p.1+9).toNat+(p.2+9).toNat by unfold UC.gi; omega,
    testBit_box (by omega) (by omega) ha he]
  omega

lemma valid_rows {c : UC.Code} {p u : V} (hp : Small 8 p)
    (hi : InsideC (unpackCode c) p) (hn : ¬ Small 1 p) :
    (_root_.UF.prows c).testBit (squareBit p u) = true := by
  have ha : _root_.UF.xmin c < 19 := by unfold _root_.UF.xmin; split <;> omega
  have lim := (limits c (x := (p.1+9).toNat) (y := (p.2+9).toNat)
    (by unfold Small at hp; omega) (by unfold Small at hp; omega)).mpr
    (by rw [show (((p.1+9).toNat : ℤ)-9,((p.2+9).toNat : ℤ)-9) = p by
          ext <;> unfold Small at hp <;> dsimp <;> omega]; exact hi)
  have b : (_root_.UF.box (max 1 (_root_.UF.xmin c)) (min 17 (_root_.UF.xmax c))
      (max 1 (_root_.UF.ymin c)) (min 17 (_root_.UF.ymax c))).testBit (squareBit p u) = true :=
    (box_at hp (by omega) (by omega)).mpr (by unfold Small at hp; omega)
  rw [_root_.UF.prows,Nat.testBit_xor,b,Bool.true_xor,Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  unfold Ne
  rw [box_at hp (by omega) (by omega)]
  unfold Small at hn
  omega

lemma slot_point {p : V} (hp : Small 8 p) :
    UC.isLocal (slot p) = true ∧ qcore p = p := by
  have l : UC.isLocal (slot p) = true := by
    obtain ⟨b,x,y⟩ := gi_small hp
    rw [local_index hp]
    rw [UC.isLocal,x,y]
    simp only [UC.cheb, Bool.and_eq_true, decide_eq_true_eq, max_le_iff]
    unfold Small at hp
    omega
  exact ⟨l,core_small (by rw [← (slot_spec p).2];exact (cls_local l).2)⟩

lemma valid_qp {c : UC.Code} {u : V} (h : InsideC (unpackCode c) u) (hn : u ≠ O) :
    (_root_.UF.qp c).testBit (slot u) = true := by
  have hs := (slot_spec u).1
  have ne : 180 ≠ slot u := by
    intro e
    have l : UC.isLocal (slot u) = true := by rw [← e]; decide
    obtain ⟨_,x,y⟩ := local_decode l
    rw [← e] at x y
    change 0 = u.1 at x
    change 0 = u.2 at y
    exact hn (Prod.ext x.symm y.symm)
  rw [_root_.UF.qp,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_xor,Nat.testBit_and,
    _root_.UF.bit,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_false ne]
  by_cases l : UC.isLocal (slot u) = true
  · obtain ⟨hu,x,y⟩ := local_decode l
    have b := (insB_at c (s := slot u) (by rw [local_index hu]; exact (gi_small hu).1)).mpr
      (by rw [x,y];exact h)
    rw [(local_slot _).mpr l,b]; simp
  · have hl := Bool.eq_false_iff.mpr (mt (local_slot _).mp l)
    have b : _root_.UF.SOK.testBit (slot u) = true := by
      rw [_root_.UF.SOK,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one];simp [hs]
    rw [hl,b]; simp

lemma valid_diag {p u : V} (hp : Small 8 p) (hn : p ≠ u) :
    (_root_.UF.FULL ^^^ _root_.UF.DIAG).testBit (squareBit p u) = true := by
  have hP := (gi_small hp).1
  have hs := (slot_spec u).1
  have ne : UC.gi p.1 p.2 ≠ slot u := by
    intro e
    have he : slot p = slot u := (local_index hp).trans e
    have hl := (slot_point hp).1
    rw [he] at hl
    exact hn ((slot_point hp).2.symm.trans ((slot_spec p).2.symm.trans
      ((congrArg UC.clsOf he).trans ((slot_spec u).2.trans (slot_point (local_decode hl).1).2))))
  have h : _root_.UF.FULL.testBit (squareBit p u) = true :=
    (testBit_FULL _).trans (decide_eq_true (by unfold NB squareBit; omega))
  rw [Nat.testBit_xor,h,_root_.UF.DIAG,testBit_rpr (by decide),Bool.true_xor,Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro hh
  rw [Bool.and_eq_true] at hh
  have hmod := of_decide_eq_true hh.2
  unfold squareBit at hmod
  have e := Nat.div_add_mod (384*UC.gi p.1 p.2 + slot u) 385
  omega


lemma start_bit {n : ℕ} {wk q bk : V} {c : UC.Code}
    (h : Start n wk q bk) (hc : unpackCode c = code n bk) (hp : Small 8 (wk-bk)) :
    (initial c).testBit (squareBit (wk-bk) (q-bk)) = true := by
  obtain ⟨hw,hq,hb,hne,hqb,hwb,hfar,hatt⟩ := h
  have nz : q-bk ≠ O := fun e => hqb (sub_eq_zero.mp e)
  have far : ¬ Small 1 (wk-bk) := by
    intro hs
    simp only [Small,Prod.fst_sub,Prod.snd_sub] at hs
    exact hfar ⟨hwb,abs_le.mpr (by omega),abs_le.mpr (by omega)⟩
  have hP := (gi_small hp).1
  have hs := (slot_spec (q-bk)).1
  have hi := inside_code hb hw
  have hj := inside_code hb hq
  rw [← hc] at hi hj
  have full : _root_.UF.FULL.testBit (squareBit (wk-bk) (q-bk)) = true :=
    (testBit_FULL _).trans (decide_eq_true (by unfold NB squareBit; omega))
  have at0 : _root_.UF.attO.testBit (squareBit (wk-bk) (q-bk)) = false := by
    apply Bool.eq_false_iff.mpr
    intro b
    obtain ⟨u,hu,hm,eq,_⟩ := rep_of _ nz
    rw [squareBit,slot,eq] at b
    have a := (all_attacks hp hu 0 (by decide)).mp b
    have mov := (attacked_trans bk (wk-bk) (q-bk) O).mpr
      ((att_transfer hm (small_local hp) O_local).mpr a)
    exact hatt (by simpa [show O = (0:V) from rfl,add_comm] using mov)
  rw [initial,_root_.UF.validB,Nat.testBit_and,Nat.testBit_and,Nat.testBit_and,
    valid_rows hp hi far, valid_diag hp (by intro e; exact hne (sub_left_inj.mp e)),
    Nat.testBit_xor,full,at0,squareBit,rep_at (qp_bound _) (by omega) hP,valid_qp hj nz]
  rfl

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.KQK.UB OMA.S_oeis_a225551

def region (d : ℕ) (c : UC.Code) :=
  initial c &&& _root_.UF.rep _root_.UF.LOC &&& _root_.UF.box (9-d) (9+d) (9-d) (9+d)

def regionOK (t : Layers) (d j i : ℕ) :=
  let c := UC.codes.getD i default
  let r := region d c
  r &&& KU.lget (t (j+2*c.E)) i == r

lemma region_start {n : ℕ} {wk q bk : V} {c : UC.Code} {d : ℕ}
    (h : Start n wk q bk) (hc : unpackCode c = code n bk) (hd : d ≤ 8)
    (hp : Small d (wk-bk)) (hq : Small 8 (q-bk)) :
    (region d c).testBit (squareBit (wk-bk) (q-bk)) = true := by
  have hp8 : Small 8 (wk-bk) := by unfold Small at hp ⊢; omega
  rw [region,Nat.testBit_and,Nat.testBit_and, start_bit h hc hp8,
    Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨⟨rfl,?_⟩,(box_at hp8 (by omega) (by omega)).mpr ?_⟩
  · have hs := (slot_spec (q-bk)).1
    rw [squareBit,rep_at loc_bound (by omega) (gi_small hp8).1,local_slot]
    exact (slot_point hq).1
  · unfold Small at hp
    omega

lemma at_of_bit {n j i : ℕ} {wk q bk : V} {t : Layers}
    (h : Start n wk q bk) (hp : Small 8 (wk-bk)) (hi : i < UC.codes.size)
    (hc : unpackCode (UC.codes.getD i default) = code n bk) (hj : j ≤ 26)
    (hw : 7 ≤ j + 2*(UC.codes.getD i default).E)
    (hit : (KU.lget (t (j+2*(UC.codes.getD i default).E)) i).testBit
       (squareBit (wk-bk) (q-bk)) = true) :
    At t (code n bk) (wk-bk) (qcore (q-bk)) ((j:ℤ)-6) := by
  obtain ⟨hwk,hq,hb,_⟩ := h
  obtain ⟨hP,hx,hy⟩ := gi_small hp
  have eq : (code n bk).E.toNat = (UC.codes.getD i default).E := by
    rw [← hc]; exact Int.toNat_natCast _
  refine ⟨bounded_real hb,inside_code hb hwk,?_,i,j,UC.gi (wk-bk).1 (wk-bk).2,
    slot (q-bk),hi,hc,hP,Prod.ext hx hy,(slot_spec _).1,(slot_spec _).2,hj,by rwa [eq],
    rfl,Int.natCast_nonneg _,?_⟩
  · intro hs
    rw [core_small hs]
    exact inside_code hb hq
  · rw [Int.toNat_natCast,eq]
    exact hit

theorem win_region {t : Layers} {ss : List (List Pattern)} {d j n m : ℕ} {wk q bk : V}
    (fixed : Closed t ss) (checks : ∀ i < 81, scanShifts ss i = true)
    (scan : ∀ i < UC.codes.size, regionOK t d j i = true)
    (hd : d ≤ 8) (lo : 7 ≤ j) (hi : j ≤ 26)
    (hn : 18 ≤ n) (h : Start n wk q bk)
    (hp : Small d (wk-bk)) (hq : Small 8 (q-bk))
    (budget : 2 * eT n bk + ((j:ℤ)-6) ≤ m) : Win n m wk q bk := by
  obtain ⟨i,hi',hc⟩ := real_coverage hn h.2.2.1
  have bit := region_start h hc hd hp hq
  have e := scan i hi'
  unfold regionOK at e
  have eq := beq_iff_eq.mp e
  rw [← eq,Nat.testBit_and,Bool.and_eq_true] at bit
  have hp8 : Small 8 (wk-bk) := by unfold Small at hp ⊢; omega
  exact win_of_table fixed checks hn h.2.2.1 h.1 h.2.1 h.2.2.2.2.1
    (at_of_bit h hp8 hi' hc hi (by omega) bit.2) budget

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.KQK.UB OMA.S_oeis_a225551
open OMA.KQK.UF (testBit_sbox)

def Band (u : V) := (-1 ≤ u.1 ∧ u.1 ≤ 1) ∨ (-1 ≤ u.2 ∧ u.2 ≤ 1)

def clip9 (x : ℤ) := max (-9) (min 9 x)

lemma band_slot {u : V} (h : Band u) :
    slot u = UC.gi (clip9 u.1) (clip9 u.2) := by
  by_cases h8 : Small 8 u
  · rw [local_index h8]
    unfold Small at h8
    rw [show clip9 u.1 = u.1 by unfold clip9; omega,
        show clip9 u.2 = u.2 by unfold clip9; omega]
  obtain ⟨x,y⟩ := u
  simp only [Small] at h8
  simp only [Band] at h
  have ax : |x| = max x (-x) := abs_eq_max_neg
  have ay : |y| = max y (-y) := abs_eq_max_neg
  rcases h with hx|hy
  · have e : qcore (x,y) = (x, if y < 0 then -12 else 12) := by
      simp only [qcore, OMA.KQK.Upper.core, ax, ay, if_neg (by omega : ¬ max y (-y) ≤ max x (-x)),
        OMA.KQK.Upper.wedge, if_neg (by omega : ¬ max y (-y) ≤ 8),
        if_pos (by omega : max x (-x) ≤ 4),Prod.swap]
      simp only [Prod.mk.injEq, and_true]
      split <;> omega
    rw [slot,e]
    by_cases hl : y < 0 <;> simp [fastSlot,hl,show x.natAbs ≤ 4 by omega,
      show max x.natAbs 12 = 12 by omega] <;> unfold UC.gi clip9 <;> omega
  · have e : qcore (x,y) = (if x < 0 then -12 else 12,y) := by
      simp only [qcore, OMA.KQK.Upper.core, ax, ay, if_pos (by omega : max y (-y) ≤ max x (-x)),
        OMA.KQK.Upper.wedge, if_neg (by omega : ¬ max x (-x) ≤ 8),
        if_pos (by omega : max y (-y) ≤ 4)]
      simp only [Prod.mk.injEq, true_and]
      split <;> omega
    rw [slot,e]
    by_cases hl : x < 0 <;> simp [fastSlot,hl,show y.natAbs ≤ 4 by omega,
      show max 12 y.natAbs = 12 by omega] <;> unfold UC.gi clip9 <;> omega

def crossMask := _root_.UF.sbox 0 18 8 10 ||| _root_.UF.sbox 8 10 0 18

lemma band_bit {u : V} {c : UC.Code} (h : Band u) (hi : InsideC (unpackCode c) u) :
    (_root_.UF.insB c &&& crossMask).testBit (slot u) = true := by
  have h9 : Small 9 (clip9 u.1,clip9 u.2) := by simp only [Small,clip9]; omega
  obtain ⟨b,x,y⟩ := grid_coords h9
  rw [band_slot h,Nat.testBit_and,Bool.and_eq_true,insB_at c b,x,y]
  constructor
  · simp only [InsideC,unpackCode,clip9] at hi ⊢
    intro e
    obtain ⟨hl,hr,hd,hu⟩ := hi e
    refine ⟨fun l => ?_,fun r => ?_,fun d => ?_,fun t => ?_⟩
    · have := hl l; omega
    · have := hr r; omega
    · have := hd d; omega
    · have := hu t; omega
  · unfold Band at h
    simp only [Small] at h9
    rw [crossMask,Nat.testBit_or,Bool.or_eq_true,
      show UC.gi (clip9 u.1) (clip9 u.2) =
        19*(clip9 u.1+9).toNat+(clip9 u.2+9).toNat by unfold UC.gi; omega,
      testBit_sbox (by omega) (by decide),testBit_sbox (by omega) (by decide)]
    unfold clip9
    omega

def bandRegion (d : ℕ) (c : UC.Code) :=
  initial c &&& _root_.UF.rep (_root_.UF.insB c &&& crossMask) &&&
    _root_.UF.box (9-d) (9+d) (9-d) (9+d)

def bandOK (t : Layers) (d j i : ℕ) :=
  let c := UC.codes.getD i default
  let r := bandRegion d c
  r &&& KU.lget (t (j+2*c.E)) i == r

lemma cross_bound : crossMask < 2^384 := by decide +kernel

lemma band_start {n : ℕ} {wk q bk : V} {c : UC.Code} {d : ℕ}
    (h : Start n wk q bk) (hc : unpackCode c = code n bk) (hd : d ≤ 8)
    (hp : Small d (wk-bk)) (hq : Band (q-bk)) :
    (bandRegion d c).testBit (squareBit (wk-bk) (q-bk)) = true := by
  have hp8 : Small 8 (wk-bk) := by unfold Small at hp ⊢; omega
  rw [bandRegion,Nat.testBit_and,Nat.testBit_and, start_bit h hc hp8,
    Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨⟨rfl,?_⟩,(box_at hp8 (by omega) (by omega)).mpr ?_⟩
  · have hs := (slot_spec (q-bk)).1
    rw [squareBit,rep_at (lt_of_le_of_lt Nat.and_le_right cross_bound)
      (by omega) (gi_small hp8).1]
    apply band_bit hq
    rw [hc]
    exact inside_code h.2.2.1 h.2.1
  · unfold Small at hp
    omega

theorem win_band {t : Layers} {ss : List (List Pattern)} {d j n m : ℕ} {wk q bk : V}
    (fixed : Closed t ss) (checks : ∀ i < 81, scanShifts ss i = true)
    (scan : ∀ i < UC.codes.size, bandOK t d j i = true)
    (hd : d ≤ 8) (lo : 7 ≤ j) (hi : j ≤ 26)
    (hn : 18 ≤ n) (h : Start n wk q bk)
    (hp : Small d (wk-bk)) (hq : Band (q-bk))
    (budget : 2 * eT n bk + ((j:ℤ)-6) ≤ m) : Win n m wk q bk := by
  obtain ⟨i,hi',hc⟩ := real_coverage hn h.2.2.1
  have bit := band_start h hc hd hp hq
  have e := scan i hi'
  unfold bandOK at e
  have eq := beq_iff_eq.mp e
  rw [← eq,Nat.testBit_and,Bool.and_eq_true] at bit
  have hp8 : Small 8 (wk-bk) := by unfold Small at hp ⊢; omega
  exact win_of_table fixed checks hn h.2.2.1 h.1 h.2.1 h.2.2.2.2.1
    (at_of_bit h hp8 hi' hc hi (by omega) bit.2) budget

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.KQK.UB OMA.S_oeis_a225551

lemma vertical {a b : V} {blk : V → Prop} (x : a.1 = b.1) (y : a.2 ≠ b.2)
    (clear : ∀ z, ¬ blk (a.1,z)) : Reach blk a b := by
  rcases lt_or_gt_of_ne y with l|g
  · refine ⟨(0,1), by decide, (b.2-a.2).toNat, by omega, ?_, ?_⟩
    · ext <;> dsimp <;> omega
    · intro j _ _
      simpa using clear (a.2+j)
  · refine ⟨(0,-1), by decide, (a.2-b.2).toNat, by omega, ?_, ?_⟩
    · ext <;> dsimp <;> omega
    · intro j _ _
      simpa [sub_eq_add_neg] using clear (a.2-j)

lemma horizontal {a b : V} {blk : V → Prop} (x : a.1 ≠ b.1) (y : a.2 = b.2)
    (clear : ∀ z, ¬ blk (z,a.2)) : Reach blk a b := by
  rcases lt_or_gt_of_ne x with l|g
  · refine ⟨(1,0), by decide, (b.1-a.1).toNat, by omega, ?_, ?_⟩
    · ext <;> dsimp <;> omega
    · intro j _ _
      simpa using clear (a.1+j)
  · refine ⟨(-1,0), by decide, (a.1-b.1).toNat, by omega, ?_, ?_⟩
    · ext <;> dsimp <;> omega
    · intro j _ _
      simpa [sub_eq_add_neg] using clear (a.1-j)

def beside (x : ℤ) := if x = 0 then 1 else x-1

lemma beside_spec {n : ℕ} (hn : 2 ≤ n) {x : ℤ} (h : 0 ≤ x) (h' : x < n) :
    0 ≤ beside x ∧ beside x < n ∧ (beside x = x-1 ∨ beside x = x+1) := by
  unfold beside; split <;> omega

def Aligned (t bk : V) :=
  (t.2 = bk.2 ∧ (t.1+9 ≤ bk.1 ∨ bk.1+9 ≤ t.1)) ∨
  (t.1 = bk.1 ∧ (t.2+9 ≤ bk.2 ∨ bk.2+9 ≤ t.2))

lemma live_aligned {n : ℕ} (hn : 18 ≤ n) {w t b : V} (hb : OnBoard n b) (hne : w ≠ b)
    (hnk : ¬ KAdj w b) (h : Aligned t b) :
    Attacked w t b ∨ ∃ r, BMove n w t b r := by
  obtain ⟨x,x',y,y'⟩ := hb
  rcases h with ⟨e,g⟩|⟨e,g⟩
  · by_cases eq : w.2 = b.2
    · have sep : ¬ |w.1-b.1| ≤ 1 := fun h => hnk ⟨hne,h,by rw [eq];simp⟩
      rw [abs_le] at sep
      obtain ⟨l,u,k⟩ := beside_spec (by omega : 2 ≤ n) y y'
      refine .inr ⟨(b.1,beside b.2), ⟨x,x',l,u⟩,?_,?_,?_,.inr (off_line ?_ ?_ ?_ ?_)⟩
      all_goals simp only [KAdj, ne_eq, Prod.ext_iff, abs_le]; omega
    · exact .inl (horizontal (by omega) e (by intro z h; exact eq ((congrArg Prod.snd h).symm.trans e)))
  · by_cases eq : w.1 = b.1
    · have sep : ¬ |w.2-b.2| ≤ 1 := fun h => hnk ⟨hne,by rw [eq];simp,h⟩
      rw [abs_le] at sep
      obtain ⟨l,u,k⟩ := beside_spec (by omega : 2 ≤ n) x x'
      refine .inr ⟨(beside b.1,b.2), ⟨l,u,y,y'⟩,?_,?_,?_,.inr (off_line ?_ ?_ ?_ ?_)⟩
      all_goals simp only [KAdj, ne_eq, Prod.ext_iff, abs_le]; omega
    · exact .inl (vertical e (by omega) (by intro z h; exact eq ((congrArg Prod.fst h).symm.trans e)))

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.KQK.UB OMA.S_oeis_a225551

lemma align_move {n : ℕ} {w q b : V} (h : Start n w q b) (hw : Small 8 (w-b))
    (far : ¬ Small 8 (q-b)) (off : ¬ Band (q-b)) :
    ∃ t, Aligned t b ∧ WMove n w q b w t ∧ OnBoard n t ∧ w ≠ t := by
  obtain ⟨_,⟨x,x',y,y'⟩,⟨a,a',c,c'⟩,_⟩ := h
  simp only [Small,Band,Prod.fst_sub,Prod.snd_sub] at hw far off
  by_cases l : q.1+9 ≤ b.1 ∨ b.1+9 ≤ q.1
  · have ne : w ≠ (q.1,b.2) := by simp only [Ne,Prod.ext_iff]; omega
    refine ⟨(q.1,b.2),.inl ⟨rfl,l⟩,.inr ⟨rfl,⟨x,x',c,c'⟩,Ne.symm ne,?_,
      vertical rfl (by dsimp; omega) ?_⟩,⟨x,x',c,c'⟩,ne⟩
    · simp only [Ne,Prod.ext_iff]; omega
    · intro z; simp only [Prod.ext_iff]; omega
  · have ne : w ≠ (b.1,q.2) := by simp only [Ne,Prod.ext_iff]; omega
    refine ⟨(b.1,q.2),.inr ⟨rfl,by dsimp; omega⟩,.inr ⟨rfl,⟨a,a',y,y'⟩,Ne.symm ne,?_,
      horizontal (by dsimp; omega) rfl ?_⟩,⟨a,a',y,y'⟩,ne⟩
    · simp only [Ne,Prod.ext_iff]; omega
    · intro z; simp only [Prod.ext_iff]; omega

lemma reply_start {n : ℕ} {w q r : V} (hw : OnBoard n w) (hq : OnBoard n q) (hne : w ≠ q)
    {b : V} (hb : BMove n w q b r) (ncap : r ≠ q) : Start n w q r := by
  obtain ⟨hr,_,nr,nk,att⟩ := hb
  refine ⟨hw,hq,hr,hne,Ne.symm ncap,Ne.symm nr,?_,att.resolve_left ncap⟩
  rintro ⟨_,x,y⟩
  exact nk ⟨nr,by rwa [abs_sub_comm],by rwa [abs_sub_comm]⟩

lemma shift_small {d : ℕ} {w b r : V} (hp : Small d (w-b)) (hr : KAdj b r) :
    Small ↑(d+1) (w-r) := by
  simp only [Small,Prod.fst_sub,Prod.snd_sub] at hp ⊢
  obtain ⟨_,x,y⟩ := hr
  rw [abs_le] at x y
  omega

theorem win_near {t : Layers} {ss : List (List Pattern)} {d j n m : ℕ} {w q b : V}
    (fixed : Closed t ss) (checks : ∀ i < 81, scanShifts ss i = true)
    (scan : ∀ i < UC.codes.size, bandOK t (d+1) j i = true)
    (hd : d+1 ≤ 8) (lo : 7 ≤ j) (hi : j ≤ 26)
    (hn : 18 ≤ n) (h : Start n w q b) (hp : Small d (w-b))
    (near : Small 8 (q-b) → Win n m w q b)
    (budget : 2 * eT n b + ((j:ℤ)-3) ≤ m) : Win n m w q b := by
  by_cases hq : Small 8 (q-b)
  · exact near hq
  by_cases off : Band (q-b)
  · exact win_band fixed checks scan hd lo hi hn h
      (by unfold Small at hp ⊢; omega) off (by omega)
  have hb := h.2.2.1
  have h0 := (eT_facts hb).1
  obtain ⟨v,ha,mov,hv,ne⟩ := align_move h (by unfold Small at hp ⊢; omega) hq off
  cases m with
  | zero => omega
  | succ m =>
    refine ⟨w,v,mov,live_aligned hn hb h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 ha,?_⟩
    intro r hr
    have adj := hr.2.1
    obtain ⟨_,x,y⟩ := adj
    rw [abs_le] at x y
    have nc : r ≠ v := by
      intro e
      subst r
      unfold Aligned at ha
      omega
    have bv : Band (v-r) := by
      unfold Aligned at ha
      simp only [Band,Prod.fst_sub,Prod.snd_sub]; omega
    refine ⟨nc,win_band fixed checks scan hd lo hi hn (reply_start h.1 hv ne hr nc)
      (shift_small hp hr.2.1) bv ?_⟩
    have step : eT n r ≤ eT n b + 1 := by unfold eT; omega
    omega

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.KQK.UB

theorem table_closed : Closed KU.atLayer KU.patterns := by
  intro w g hw hw' hg
  exact KU.fixed w g hw hw' hg

theorem table_choice {c : Code} {p q : V} {f : ℤ}
    (h : At KU.atLayer c p q f) :
    1 ≤ 2*c.E + f ∧ Choice KU.atLayer KU.patterns c p q f :=
  extract table_closed h

theorem table_reply {g l j : ℕ} {c : UC.Code} {p u : V}
    (hg : g < 8) (hl : l < 32) (hi : 32*g+l < UC.codes.size)
    (code : UC.codes.getD (32*g+l) default = c)
    (hc : Bounded (unpackCode c)) (hj : j ≤ 26) (hw : 7 ≤ j + 2*c.E)
    (hp : Small 8 p) (hu : Rep u)
    (hit : Lit (blackFilter KU.atLayer (j+2*c.E) g KU.patterns) (index l p u)) :
    BlackOK5 (At KU.atLayer) (unpackCode c) p u ((j : ℤ) - 6 - 1) :=
  filter_sound hg hl hi code hc hj hw hp hu all_rows hit

open OMA.S_oeis_a225551

theorem table_win {m n : ℕ} {wk q bk : V} {f : ℤ}
    (hn : 18 ≤ n) (hb : OnBoard n bk) (hw : OnBoard n wk) (hq : OnBoard n q)
    (hne : q ≠ bk) (hit : At KU.atLayer (code n bk) (wk-bk) (qcore (q-bk)) f)
    (budget : 2 * eT n bk + f ≤ m) : Win n m wk q bk :=
  win_of_table table_closed all_rows hn hb hw hq hne hit budget

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
mutual
theorem scanTwo : ∀ i < 247, regionOK KU.atLayer 2 13 i = true := by decide +kernel
theorem scanFive : ∀ i < 247, regionOK KU.atLayer 5 15 i = true := by decide +kernel
theorem scanSix : ∀ i < 247, regionOK KU.atLayer 6 16 i = true := by decide +kernel
end

theorem close_two {m n : ℕ} {wk q bk : V} (hn : 18 ≤ n) (h : Start n wk q bk)
    (hp : Small 2 (wk-bk)) (hq : Small 8 (q-bk))
    (budget : 2 * eT n bk + 7 ≤ m) : Win n m wk q bk :=
  win_region (d := 2) (j := 13) table_closed all_rows
    (fun i hi => scanTwo i (by rwa [code_count] at hi)) (by decide) (by decide)
    (by decide) hn h hp hq budget

theorem close_five {m n : ℕ} {wk q bk : V} (hn : 18 ≤ n) (h : Start n wk q bk)
    (hp : Small 5 (wk-bk)) (hq : Small 8 (q-bk))
    (budget : 2 * eT n bk + 9 ≤ m) : Win n m wk q bk :=
  win_region (d := 5) (j := 15) table_closed all_rows
    (fun i hi => scanFive i (by rwa [code_count] at hi)) (by decide) (by decide)
    (by decide) hn h hp hq budget

theorem close_six {m n : ℕ} {wk q bk : V} (hn : 18 ≤ n) (h : Start n wk q bk)
    (hp : Small 6 (wk-bk)) (hq : Small 8 (q-bk))
    (budget : 2 * eT n bk + 10 ≤ m) : Win n m wk q bk :=
  win_region (d := 6) (j := 16) table_closed all_rows
    (fun i hi => scanSix i (by rwa [code_count] at hi)) (by decide) (by decide)
    (by decide) hn h hp hq budget

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
mutual
theorem band3 : ∀ i < 247, bandOK KU.atLayer 3 15 i = true := by decide +kernel
theorem band6 : ∀ i < 247, bandOK KU.atLayer 6 18 i = true := by decide +kernel
theorem band7 : ∀ i < 247, bandOK KU.atLayer 7 20 i = true := by decide +kernel
end

theorem any_two {m n : ℕ} {wk q bk : V} (hn : 18 ≤ n) (h : Start n wk q bk)
    (hp : Small 2 (wk-bk)) (budget : 2 * eT n bk + 12 ≤ m) : Win n m wk q bk :=
  win_near (d := 2) (j := 15) table_closed all_rows
    (fun i hi => band3 i (by rwa [code_count] at hi)) (by decide) (by decide)
    (by decide) hn h hp (fun hq => close_two hn h hp hq (by omega)) budget

theorem any_five {m n : ℕ} {wk q bk : V} (hn : 18 ≤ n) (h : Start n wk q bk)
    (hp : Small 5 (wk-bk)) (budget : 2 * eT n bk + 15 ≤ m) : Win n m wk q bk :=
  win_near (d := 5) (j := 18) table_closed all_rows
    (fun i hi => band6 i (by rwa [code_count] at hi)) (by decide) (by decide)
    (by decide) hn h hp (fun hq => close_five hn h hp hq (by omega)) budget

theorem any_six {m n : ℕ} {wk q bk : V} (hn : 18 ≤ n) (h : Start n wk q bk)
    (hp : Small 6 (wk-bk)) (budget : 2 * eT n bk + 17 ≤ m) : Win n m wk q bk :=
  win_near (d := 6) (j := 20) table_closed all_rows
    (fun i hi => band7 i (by rwa [code_count] at hi)) (by decide) (by decide)
    (by decide) hn h hp (fun hq => close_six hn h hp hq (by omega)) budget

end OMA.KQK.UpperSound2

namespace OMA.KQK.LowerSec2

open OMA.S_oeis_a225551

/-!
# Section 2: `d - 1` moves lower bound for all `n ≥ 9`
-/

def cheb (a b : Int × Int) : Int :=
  if (a.1 - b.1).natAbs ≥ (a.2 - b.2).natAbs then (a.1 - b.1).natAbs else (a.2 - b.2).natAbs

def onLine (p q : Int × Int) : Bool :=
  let dx := p.1 - q.1
  let dy := p.2 - q.2
  dx == 0 || dy == 0 || dx == dy || dx == -dy

def steps8 : List (Int × Int) :=
  [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)]

-- Finite check of mate_local.py's 2,336 local boundary cases!
def checkOneLocal (l b r t qx qy : Int) : Bool :=
  let inB (x y : Int) : Bool := -l <= x && x <= r && -b <= y && y <= t
  let clear (x y : Int) : Bool := inB x y && !onLine (x, y) (qx, qy)
  let replies := steps8.filter fun (x, y) => clear x y
  if replies.isEmpty then
    l == 0 && (b == 0 || t == 0) &&
    ((qx.natAbs == 1 && qy.natAbs == 2) || (qx.natAbs == 2 && qy.natAbs == 1))
  else
    let checkCap (cap : Int) : Bool :=
      let okPair := replies.any fun (x, y) =>
        x <= cap &&
        steps8.any fun (dx, dy) =>
          let x2 := x + dx
          let y2 := y + dy
          x2 <= cap && clear x2 y2
      okPair ||
      (cap == 1 && l == 0 && qx == 0 && qy.natAbs == 2) ||
      (l == 1 && ((b == 0 && qx == 0 && qy == 2) || (t == 0 && qx == 0 && qy == -2)) && clear (-1) 0)
    checkCap 1 && checkCap 2

def checkAllLocal : Bool :=
  let rng3 : List Int := [0, 1, 2]
  let rng19 : List Int := [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  rng3.all fun l =>
  rng3.all fun b =>
  rng3.all fun t =>
    if b < 2 && t < 2 then true
    else
      rng19.all fun qx =>
      rng19.all fun qy =>
        if max qx.natAbs qy.natAbs < 2 then true
        else if (l < 2 && -qx > l) || (b < 2 && -qy > b) || (t < 2 && qy > t) then true
        else checkOneLocal l b 2 t qx qy

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
lemma local_cases_ok : checkAllLocal = true := by decide +kernel

-- ============================================================================
-- 1. D_4 symmetry of Start, BMove, WMove, Win on [0, n-1]^2
-- ============================================================================

def symSq (n op : Nat) (p : Int × Int) : Int × Int :=
  let (x, y) := if (op &&& 1) != 0 then (p.2, p.1) else p
  let x := if (op &&& 2) != 0 then (n : Int) - 1 - x else x
  let y := if (op &&& 4) != 0 then (n : Int) - 1 - y else y
  (x, y)

def symDir (op : Nat) (d : Int × Int) : Int × Int :=
  let (x, y) := if (op &&& 1) != 0 then (d.2, d.1) else d
  let x := if (op &&& 2) != 0 then -x else x
  let y := if (op &&& 4) != 0 then -y else y
  (x, y)

def invOp (op : Nat) : Nat :=
  if (op &&& 1) != 0 then 1 ||| (((op >>> 2) &&& 1) <<< 1) ||| (((op >>> 1) &&& 1) <<< 2)
  else op

lemma symSq_inv {n op : Nat} (hop : op < 8) (p : Int × Int) :
    symSq n (invOp op) (symSq n op p) = p := by
  have : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (ext <;> simp [symSq, invOp])

lemma symSq_inv' {n op : Nat} (hop : op < 8) (p : Int × Int) :
    symSq n op (symSq n (invOp op) p) = p := by
  have : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (ext <;> simp [symSq, invOp])

lemma invOp_lt {op : Nat} (hop : op < 8) : invOp op < 8 := by
  have : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma symSq_inj {n op : Nat} (hop : op < 8) {a b : Int × Int} :
    symSq n op a = symSq n op b ↔ a = b := by
  constructor
  · intro h; have := congrArg (symSq n (invOp op)) h; rwa [symSq_inv hop, symSq_inv hop] at this
  · intro h; rw [h]

lemma symSq_onBoard {n op : Nat} (hop : op < 8) {p : Int × Int} :
    OnBoard n (symSq n op p) ↔ OnBoard n p := by
  have : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold OnBoard symSq; dsimp; constructor <;> intro ⟨h1, h2, h3, h4⟩ <;> exact ⟨by omega, by omega, by omega, by omega⟩)

lemma symSq_kadj {n op : Nat} (hop : op < 8) {a b : Int × Int} :
    KAdj (symSq n op a) (symSq n op b) ↔ KAdj a b := by
  have : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold KAdj symSq; dsimp; constructor <;> rintro ⟨hne, h1, h2⟩ <;>
      refine ⟨fun h => hne (by ext <;> have := congrArg Prod.fst h <;> have := congrArg Prod.snd h <;> dsimp at * <;> omega),
              by rw [abs_le] at h1 h2 ⊢; omega, by rw [abs_le] at h1 h2 ⊢; omega⟩)

lemma symDir_mem {op : Nat} (hop : op < 8) {d : Int × Int} (hd : d ∈ dirs) :
    symDir op d ∈ dirs := by
  have hop' : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 := by omega
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hop' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma symSq_add_mul {n op : Nat} (hop : op < 8) (a d : Int × Int) (k : Int) :
    symSq n op (a.1 + k * d.1, a.2 + k * d.2) =
      ((symSq n op a).1 + k * (symDir op d).1, (symSq n op a).2 + k * (symDir op d).2) := by
  have : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (ext <;> simp [symSq, symDir] <;> ring)

lemma symSq_slide {n op : Nat} (hop : op < 8) {blk : Int × Int → Prop} {a b : Int × Int} :
    Slide (fun s => blk (symSq n (invOp op) s)) (symSq n op a) (symSq n op b) ↔ Slide blk a b := by
  have fwd : ∀ {op' : Nat}, op' < 8 → ∀ {blk' : Int × Int → Prop} {u v : Int × Int},
      Slide blk' u v → Slide (fun s => blk' (symSq n (invOp op') s)) (symSq n op' u) (symSq n op' v) := by
    rintro op' hop' blk' u v ⟨d, hd, k, hk, heq, hnb⟩
    refine ⟨symDir op' d, symDir_mem hop' hd, k, hk, ?_, ?_⟩
    · rw [← symSq_add_mul hop' u d k, ← heq]
    · intro j hj1 hjk hblk
      rw [← symSq_add_mul hop' u d j, symSq_inv hop'] at hblk
      exact hnb j hj1 hjk hblk
  constructor
  · intro h
    have h2 := fwd (invOp_lt hop) h
    rw [symSq_inv hop, symSq_inv hop] at h2
    rcases h2 with ⟨d, hd, k, hk, heq, hnb⟩
    refine ⟨d, hd, k, hk, heq, fun j hj1 hjk hb => hnb j hj1 hjk ?_⟩
    dsimp only
    have hinv2 : invOp (invOp op) = op := by
      have : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hinv2, symSq_inv hop]; exact hb
  · exact fwd hop

lemma symSq_attacked {n op : Nat} (hop : op < 8) {wk q bk : Int × Int} :
    Attacked (symSq n op wk) (symSq n op q) (symSq n op bk) ↔ Attacked wk q bk := by
  unfold Attacked Reach
  have hblk : (fun s => s = symSq n op wk) = (fun s => (fun t => t = wk) (symSq n (invOp op) s)) := by
    funext s; apply propext; dsimp only
    constructor
    · intro h; rw [h, symSq_inv hop]
    · intro h; rw [← h, symSq_inv' hop]
  rw [hblk]
  exact symSq_slide hop (blk := fun t => t = wk)

lemma symSq_bmove {n op : Nat} (hop : op < 8) {wk q bk b : Int × Int} :
    BMove n (symSq n op wk) (symSq n op q) (symSq n op bk) (symSq n op b) ↔ BMove n wk q bk b := by
  unfold BMove
  rw [symSq_onBoard hop, symSq_kadj hop, ne_eq, symSq_inj hop, symSq_kadj hop, symSq_inj hop, symSq_attacked hop]

lemma symSq_wmove {n op : Nat} (hop : op < 8) {wk q bk wk' q' : Int × Int} :
    WMove n wk q bk wk' q' → WMove n (symSq n op wk) (symSq n op q) (symSq n op bk) (symSq n op wk') (symSq n op q') := by
  rintro (⟨hq_eq, hob, hadj, hne1, hne2, hnadj⟩ | ⟨hw_eq, hob, hne1, hne2, hreach⟩)
  · left
    subst hq_eq
    exact ⟨rfl, (symSq_onBoard hop).mpr hob, (symSq_kadj hop).mpr hadj,
           fun h => hne1 ((symSq_inj hop).mp h), fun h => hne2 ((symSq_inj hop).mp h),
           fun h => hnadj ((symSq_kadj hop).mp h)⟩
  · right
    subst hw_eq
    refine ⟨rfl, (symSq_onBoard hop).mpr hob,
            fun h => hne1 ((symSq_inj hop).mp h), fun h => hne2 ((symSq_inj hop).mp h), ?_⟩
    unfold Reach at hreach ⊢
    have hblk : (fun s => s = symSq n op wk' ∨ s = symSq n op bk) =
        (fun s => (fun t => t = wk' ∨ t = bk) (symSq n (invOp op) s)) := by
      funext s; apply propext; dsimp only
      constructor
      · rintro (rfl | rfl)
        · left; exact symSq_inv hop wk'
        · right; exact symSq_inv hop bk
      · rintro (h | h)
        · left; rw [← h, symSq_inv' hop]
        · right; rw [← h, symSq_inv' hop]
    rw [hblk]
    exact (symSq_slide hop).mpr hreach

lemma symSq_start {n op : Nat} (hop : op < 8) {wk q bk : Int × Int} :
    Start n (symSq n op wk) (symSq n op q) (symSq n op bk) ↔ Start n wk q bk := by
  unfold Start
  rw [symSq_onBoard hop, symSq_onBoard hop, symSq_onBoard hop,
      ne_eq, symSq_inj hop, ne_eq, symSq_inj hop, ne_eq, symSq_inj hop,
      symSq_kadj hop, symSq_attacked hop]

lemma symSq_win {n op k : Nat} (hop : op < 8) {wk q bk : Int × Int} :
    Win n k wk q bk → Win n k (symSq n op wk) (symSq n op q) (symSq n op bk) := by
  induction k generalizing wk q bk with
  | zero => intro h; exact h
  | succ k ih =>
    rintro ⟨wk', q', hm, hns, hrep⟩
    refine ⟨symSq n op wk', symSq n op q', symSq_wmove hop hm, ?_, ?_⟩
    · rcases hns with hatt | ⟨b, hb⟩
      · left; exact (symSq_attacked hop).mpr hatt
      · right; exact ⟨symSq n op b, (symSq_bmove hop).mpr hb⟩
    · intro b' hb'
      let b := symSq n (invOp op) b'
      have hb_eq : symSq n op b = b' := symSq_inv' hop b'
      rw [← hb_eq] at hb' ⊢
      have hb := (symSq_bmove hop).mp hb'
      obtain ⟨hne, hw⟩ := hrep b hb
      exact ⟨fun h => hne ((symSq_inj hop).mp h), ih hw⟩

-- ============================================================================
-- 2. Geometric helpers for `onLine` and `Attacked`
-- ============================================================================

lemma not_attacked_of_not_onLine {wk q p : Int × Int} (h : onLine p q = false) :
    ¬ Attacked wk q p := by
  rintro ⟨d, hd, k, hk, heq, _⟩
  have hx := congrArg Prod.fst heq
  have hy := congrArg Prod.snd heq
  dsimp at hx hy
  unfold onLine at h
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp at hx hy <;> omega

lemma attacked_of_onLine_noblock {wk q p : Int × Int} (hne : p ≠ q) (hl : onLine p q = true)
    (hnb : ∀ j : Nat, 1 ≤ j → (j : Int) < cheb p q →
      let dx : Int := if p.1 > q.1 then 1 else if p.1 < q.1 then -1 else 0
      let dy : Int := if p.2 > q.2 then 1 else if p.2 < q.2 then -1 else 0
      (q.1 + (j : Int) * dx, q.2 + (j : Int) * dy) ≠ wk) :
    Attacked wk q p := by
  unfold onLine at hl
  simp only [Bool.or_eq_true, beq_iff_eq] at hl
  let dx : Int := if p.1 > q.1 then 1 else if p.1 < q.1 then -1 else 0
  let dy : Int := if p.2 > q.2 then 1 else if p.2 < q.2 then -1 else 0
  let k : Nat := (cheb p q).toNat
  have hk_pos : 1 ≤ k := by
    dsimp [k, cheb]
    have : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
      by_contra hc; apply hne; ext <;> omega
    split_ifs <;> rcases this with hx | hy <;> omega
  have hk_eq : (k : Int) = cheb p q := by dsimp [k, cheb]; split_ifs <;> omega
  refine ⟨(dx, dy), ?_, k, hk_pos, ?_, fun j hj1 hjk => hnb j hj1 (by omega)⟩
  · have hne0 : dx ≠ 0 ∨ dy ≠ 0 := by
      by_contra hc
      have hcx : dx = 0 := by tauto
      have hcy : dy = 0 := by tauto
      dsimp [dx] at hcx; dsimp [dy] at hcy
      apply hne; ext
      · split_ifs at hcx <;> omega
      · split_ifs at hcy <;> omega
    rcases (show dx = -1 ∨ dx = 0 ∨ dx = 1 by dsimp [dx]; split_ifs <;> omega) with hx | hx | hx <;>
    rcases (show dy = -1 ∨ dy = 0 ∨ dy = 1 by dsimp [dy]; split_ifs <;> omega) with hy | hy | hy <;>
    simp [dirs, hx, hy] at hne0 ⊢
  · ext <;> dsimp [dx, dy] <;> rw [hk_eq] <;> dsimp [cheb] <;> split_ifs <;> rcases hl with ((h | h) | h) | h <;> omega

lemma bmove_of_clear {n : Nat} {wk q bk b : Int × Int}
    (hb : OnBoard n b) (hadj : KAdj bk b) (hfar : b.1 + 2 ≤ wk.1) (hclr : onLine b q = false) :
    BMove n wk q bk b := by
  refine ⟨hb, hadj, ?_, ?_, Or.inr (not_attacked_of_not_onLine hclr)⟩
  · intro h; rw [h] at hfar; omega
  · intro ⟨_, h1, _⟩; rw [abs_le] at h1; omega

lemma bmove_cap {n : Nat} {wk q bk : Int × Int}
    (hq : OnBoard n q) (hadj : KAdj bk q) (hfar : q.1 + 2 ≤ wk.1) :
    BMove n wk q bk q := by
  refine ⟨hq, hadj, ?_, ?_, Or.inl rfl⟩
  · intro h; rw [h] at hfar; omega
  · intro ⟨_, h1, _⟩; rw [abs_le] at h1; omega

-- ============================================================================
-- 3. No mate in 1 when `1 ≤ L`, `bk.1 ≤ L`, `L + 2 ≤ wk.1`
-- ============================================================================

lemma no_mate_in_one {n : Nat} (hn : 9 ≤ n) {wk q bk : Int × Int} {L : Int}
    (hs : Start n wk q bk) (hL1 : 1 ≤ L) (hbkL : bk.1 ≤ L) (hwkL : L + 2 ≤ wk.1) :
    ¬ Win n 1 wk q bk := by
  rintro ⟨wk', q', hm, hns, hrep⟩
  have h1 : OnBoard n wk := hs.1
  have h2 : OnBoard n q := hs.2.1
  have h3 : OnBoard n bk := hs.2.2.1
  unfold OnBoard at h1 h2 h3
  -- Vertical step s into the board
  let s : Int := if bk.2 = 0 then 1 else -1
  have hs_b : 0 ≤ bk.2 + s ∧ bk.2 + s < n := by dsimp [s]; split_ifs <;> omega
  rcases hm with ⟨hq_eq, hwk'b, hadj_w, hne_wq, hne_wb, hnadj_wb⟩ | ⟨hw_eq, hq'b, hne_qw, hne_qb, _⟩
  · subst q'
    have hatt : Attacked wk' q bk := by
      rcases hns with hatt | ⟨b, hb⟩
      · exact hatt
      · exact False.elim (hrep b hb).2
    obtain ⟨d, hd, k, hk1, heq, _⟩ := hatt
    have hwk_on : ∃ j : Nat, 1 ≤ j ∧ j < k ∧ (q.1 + (j : Int) * d.1, q.2 + (j : Int) * d.2) = wk := by
      by_contra hnone
      apply hs.2.2.2.2.2.2.2
      refine ⟨d, hd, k, hk1, heq, fun j hj1 hjk hEq => hnone ⟨j, hj1, hjk, hEq⟩⟩
    obtain ⟨j, hj1, hjk, hwk_eq⟩ := hwk_on
    have hbx := congrArg Prod.fst heq; have hby := congrArg Prod.snd heq
    have hwx := congrArg Prod.fst hwk_eq; have hwy := congrArg Prod.snd hwk_eq
    dsimp at hbx hby hwx hwy
    have hd_cases : d.1 = -1 ∧ (d.2 = -1 ∨ d.2 = 0 ∨ d.2 = 1) := by
      simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp at hbx hwx <;> omega
    rcases hd_cases with ⟨hd1, hd2⟩
    rw [hd1] at hbx hwx
    have hwk'_x : wk.1 - 1 ≤ wk'.1 := by
      have := hadj_w.2.1; rw [abs_le] at this; omega
    by_cases hgap : bk.1 + 3 ≤ wk.1
    · let b : Int × Int := (bk.1, bk.2 + s)
      have hclr : onLine b q = false := by
        unfold onLine
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        dsimp [b, s]
        rcases hd2 with h2' | h2' | h2' <;> (rw [h2'] at hby hwy; split_ifs <;> omega)
      have hb : BMove n wk' q bk b := bmove_of_clear ⟨h3.1, h3.2.1, hs_b.1, hs_b.2⟩
        ⟨by intro h; have := congrArg Prod.snd h; dsimp [b, s] at this; split_ifs at this <;> omega,
         by dsimp [b]; simp, by dsimp [b, s]; rw [abs_le]; split_ifs <;> omega⟩
        (by dsimp [b]; omega) hclr
      exact (hrep b hb).2
    · have hbk1 : 1 ≤ bk.1 := by omega
      let b1 : Int × Int := (bk.1 - 1, bk.2)
      let b2 : Int × Int := (bk.1 - 1, bk.2 + s)
      by_cases hd0 : d.2 = 0
      · have hclr : onLine b2 q = false := by
          unfold onLine
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          dsimp [b2, s]
          rw [hd0] at hby hwy; split_ifs <;> omega
        have hb : BMove n wk' q bk b2 := bmove_of_clear ⟨by dsimp [b2]; omega, by dsimp [b2]; omega, hs_b.1, hs_b.2⟩
          ⟨by intro h; have := congrArg Prod.fst h; dsimp [b2] at this; omega,
           by dsimp [b2]; rw [abs_le]; omega, by dsimp [b2, s]; rw [abs_le]; split_ifs <;> omega⟩
          (by dsimp [b2]; omega) hclr
        exact (hrep b2 hb).2
      · have hclr : onLine b1 q = false := by
          unfold onLine
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          dsimp [b1]
          rcases hd2 with h2' | h2' | h2' <;> (rw [h2'] at hby hwy; omega)
        have hb : BMove n wk' q bk b1 := bmove_of_clear ⟨by dsimp [b1]; omega, by dsimp [b1]; omega, h3.2.2.1, h3.2.2.2⟩
          ⟨by intro h; have := congrArg Prod.fst h; dsimp [b1] at this; omega,
           by dsimp [b1]; rw [abs_le]; omega, by dsimp [b1]; simp⟩
          (by dsimp [b1]; omega) hclr
        exact (hrep b1 hb).2
  · subst wk'
    let hstep : Int := if 1 ≤ bk.1 then -1 else 1
    have hbx_ok : 0 ≤ bk.1 + hstep ∧ bk.1 + hstep < n ∧ bk.1 + hstep + 2 ≤ wk.1 := by
      dsimp [hstep]; split_ifs <;> omega
    let p1 : Int × Int := (bk.1 + hstep, bk.2)
    let p2 : Int × Int := (bk.1, bk.2 + s)
    let p3 : Int × Int := (bk.1 + hstep, bk.2 + s)
    have htry : ∀ p : Int × Int, OnBoard n p → KAdj bk p → p.1 + 2 ≤ wk.1 →
        (p = q' ∨ onLine p q' = false) → False := by
      intro p hp hadj hfar hc
      rcases hc with rfl | hclr
      · exact (hrep p (bmove_cap hp hadj hfar)).2
      · exact (hrep p (bmove_of_clear hp hadj hfar hclr)).2
    have hp1 : OnBoard n p1 ∧ KAdj bk p1 ∧ p1.1 + 2 ≤ wk.1 :=
      ⟨⟨hbx_ok.1, hbx_ok.2.1, h3.2.2.1, h3.2.2.2⟩,
       ⟨by intro h; have := congrArg Prod.fst h; dsimp [p1, hstep] at this; split_ifs at this <;> omega,
        by dsimp [p1, hstep]; rw [abs_le]; split_ifs <;> omega, by dsimp [p1]; simp⟩, hbx_ok.2.2⟩
    have hp2 : OnBoard n p2 ∧ KAdj bk p2 ∧ p2.1 + 2 ≤ wk.1 :=
      ⟨⟨h3.1, h3.2.1, hs_b.1, hs_b.2⟩,
       ⟨by intro h; have := congrArg Prod.snd h; dsimp [p2, s] at this; split_ifs at this <;> omega,
        by dsimp [p2]; simp, by dsimp [p2, s]; rw [abs_le]; split_ifs <;> omega⟩, by dsimp [p2]; omega⟩
    have hp3 : OnBoard n p3 ∧ KAdj bk p3 ∧ p3.1 + 2 ≤ wk.1 :=
      ⟨⟨hbx_ok.1, hbx_ok.2.1, hs_b.1, hs_b.2⟩,
       ⟨by intro h; have := congrArg Prod.fst h; dsimp [p3, hstep] at this; split_ifs at this <;> omega,
        by dsimp [p3, hstep]; rw [abs_le]; split_ifs <;> omega,
        by dsimp [p3, s]; rw [abs_le]; split_ifs <;> omega⟩, hbx_ok.2.2⟩
    -- If q' is one of p1, p2, p3, capture it!
    by_cases hq1 : p1 = q'; · exact htry p1 hp1.1 hp1.2.1 hp1.2.2 (Or.inl hq1)
    by_cases hq2 : p2 = q'; · exact htry p2 hp2.1 hp2.2.1 hp2.2.2 (Or.inl hq2)
    by_cases hq3 : p3 = q'; · exact htry p3 hp3.1 hp3.2.1 hp3.2.2 (Or.inl hq3)
    -- If any of p1, p2, p3 is not onLine with q', step there!
    by_cases hc1 : onLine p1 q' = false; · exact htry p1 hp1.1 hp1.2.1 hp1.2.2 (Or.inr hc1)
    by_cases hc2 : onLine p2 q' = false; · exact htry p2 hp2.1 hp2.2.1 hp2.2.2 (Or.inr hc2)
    by_cases hc3 : onLine p3 q' = false; · exact htry p3 hp3.1 hp3.2.1 hp3.2.2 (Or.inr hc3)
    -- Otherwise ALL THREE of p1, p2, p3 are onLine with q'! And bk must ALSO be attacked (else stalemate)!
    have hatt : Attacked wk q' bk := by
      rcases hns with hatt | ⟨b, hb⟩
      · exact hatt
      · exact False.elim (hrep b hb).2
    have hc0 : onLine bk q' = true := by
      cases h : onLine bk q' with
      | true => rfl
      | false => exact absurd hatt (not_attacked_of_not_onLine h)
    -- Now q' is outside {bk, p1, p2, p3} and onLine with ALL FOUR corners of a 2x2 square -> impossible!
    have h1t : onLine p1 q' = true := by cases h : onLine p1 q'; exact absurd h hc1; rfl
    have h2t : onLine p2 q' = true := by cases h : onLine p2 q'; exact absurd h hc2; rfl
    have h3t : onLine p3 q' = true := by cases h : onLine p3 q'; exact absurd h hc3; rfl
    unfold onLine at hc0 h1t h2t h3t
    simp only [Bool.or_eq_true, beq_iff_eq] at hc0 h1t h2t h3t
    dsimp [p1, p2, p3, hstep, s] at hq1 hq2 hq3 h1t h2t h3t
    have hne0 : bk ≠ q' := hne_qb.symm
    split_ifs at hq1 hq2 hq3 h1t h2t h3t <;>
    (have h0' : bk.1 ≠ q'.1 ∨ bk.2 ≠ q'.2 := by by_contra h; apply hne0; ext <;> omega
     have h1' : bk.1 - 1 ≠ q'.1 ∨ bk.2 ≠ q'.2 := by by_contra h; try (apply hq1; ext <;> omega)
     have h1'' : bk.1 + 1 ≠ q'.1 ∨ bk.2 ≠ q'.2 := by by_contra h; try (apply hq1; ext <;> omega)
     rcases hc0 with ((a | a) | a) | a <;>
     rcases h1t with ((b | b) | b) | b <;>
     rcases h2t with ((c | c) | c) | c <;>
     rcases h3t with ((d | d) | d) | d <;>
     first | omega | (apply hq1; ext <;> omega) | (apply hq2; ext <;> omega) | (apply hq3; ext <;> omega))

-- ============================================================================
-- 4. Reduction of arbitrary queen Q (|Q - B| >= 2) to local box [-9, 9]^2
-- ============================================================================

-- Extract the single line/box reduction: for any n >= 9, B with right >= 2, Q with |Q - B| >= 2,
-- either there exists a clear pair (c, c2) with c.1, c2.1 <= B.1 + cap, OR one of the 3 exceptions!
def LocalReplyProp (n : Nat) (bk q : Int × Int) : Prop :=
  (bk.1 = 0 ∧ (bk.2 = 0 ∨ bk.2 = (n : Int) - 1) ∧
    (((q.1 - bk.1).natAbs = 1 ∧ (q.2 - bk.2).natAbs = 2) ∨ ((q.1 - bk.1).natAbs = 2 ∧ (q.2 - bk.2).natAbs = 1))) ∨
  (∀ cap : Int, (cap = 1 ∨ cap = 2) →
    (∃ c c2 : Int × Int, OnBoard n c ∧ OnBoard n c2 ∧ KAdj bk c ∧ KAdj c c2 ∧
      c.1 ≤ bk.1 + cap ∧ c2.1 ≤ bk.1 + cap ∧
      onLine c q = false ∧ onLine c2 q = false) ∨
    (cap = 1 ∧ bk.1 = 0 ∧ q.1 = 0 ∧ (q.2 - bk.2).natAbs = 2) ∨
    (bk.1 = 1 ∧ ((bk.2 = 0 ∧ q.1 = 1 ∧ q.2 = 2) ∨ (bk.2 = (n : Int) - 1 ∧ q.1 = 1 ∧ q.2 = (n : Int) - 3)) ∧
      onLine (0, bk.2) q = false))

lemma far_queen_clamp {rx ry : Int} (hfar : 10 ≤ max rx.natAbs ry.natAbs)
    (h1 : rx.natAbs ≤ 4 ∨ ry.natAbs ≤ 4 ∨ (rx + ry).natAbs ≤ 4 ∨ (rx - ry).natAbs ≤ 4) :
    ∃ rqx rqy : Int,
      -9 ≤ rqx ∧ rqx ≤ 9 ∧ -9 ≤ rqy ∧ rqy ≤ 9 ∧ max rqx.natAbs rqy.natAbs = 9 ∧
      (rx ≥ 0 → rqx ≥ 0) ∧ (rx ≤ 0 → rqx ≤ 0) ∧
      (ry ≥ 0 → rqy ≥ 0) ∧ (ry ≤ 0 → rqy ≤ 0) ∧
      rqx.natAbs ≤ rx.natAbs ∧ rqy.natAbs ≤ ry.natAbs ∧
      (∀ dx dy : Int, -2 ≤ dx → dx ≤ 2 → -2 ≤ dy → dy ≤ 2 →
        onLine (dx, dy) (rx, ry) = onLine (dx, dy) (rqx, rqy)) := by
  by_cases hf0 : rx.natAbs ≤ 4
  · by_cases hyp : ry > 0
    · refine ⟨rx, 9, by omega, by omega, by omega, by omega, by omega,
        fun h => h, fun h => h, by omega, by omega, le_refl _, by omega, ?_⟩
      intro dx dy _ _ _ _
      unfold onLine; apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, beq_iff_eq]
      constructor <;> intro h <;> rcases h with ((h | h) | h) | h <;>
        (left; left; left; omega)
    · refine ⟨rx, -9, by omega, by omega, by omega, by omega, by omega,
        fun h => h, fun h => h, by omega, by omega, le_refl _, by omega, ?_⟩
      intro dx dy _ _ _ _
      unfold onLine; apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, beq_iff_eq]
      constructor <;> intro h <;> rcases h with ((h | h) | h) | h <;>
        (left; left; left; omega)
  · by_cases hf1 : ry.natAbs ≤ 4
    · by_cases hxp : rx > 0
      · refine ⟨9, ry, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, fun h => h, fun h => h, by omega, le_refl _, ?_⟩
        intro dx dy _ _ _ _
        unfold onLine; apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, beq_iff_eq]
        constructor <;> intro h <;> rcases h with ((h | h) | h) | h <;>
          (left; left; right; omega)
      · refine ⟨-9, ry, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, fun h => h, fun h => h, by omega, le_refl _, ?_⟩
        intro dx dy _ _ _ _
        unfold onLine; apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, beq_iff_eq]
        constructor <;> intro h <;> rcases h with ((h | h) | h) | h <;>
          (left; left; right; omega)
    · by_cases hf2 : (rx + ry).natAbs ≤ 4
      · have hmk : ∀ rqx rqy : Int,
            -9 ≤ rqx → rqx ≤ 9 → -9 ≤ rqy → rqy ≤ 9 → max rqx.natAbs rqy.natAbs = 9 →
            (rx ≥ 0 → rqx ≥ 0) → (rx ≤ 0 → rqx ≤ 0) →
            (ry ≥ 0 → rqy ≥ 0) → (ry ≤ 0 → rqy ≤ 0) →
            rqx.natAbs ≤ rx.natAbs → rqy.natAbs ≤ ry.natAbs →
            rqx + rqy = rx + ry → 5 ≤ rqx.natAbs → 5 ≤ rqy.natAbs →
            ∃ rqx' rqy' : Int,
              -9 ≤ rqx' ∧ rqx' ≤ 9 ∧ -9 ≤ rqy' ∧ rqy' ≤ 9 ∧ max rqx'.natAbs rqy'.natAbs = 9 ∧
              (rx ≥ 0 → rqx' ≥ 0) ∧ (rx ≤ 0 → rqx' ≤ 0) ∧
              (ry ≥ 0 → rqy' ≥ 0) ∧ (ry ≤ 0 → rqy' ≤ 0) ∧
              rqx'.natAbs ≤ rx.natAbs ∧ rqy'.natAbs ≤ ry.natAbs ∧
              (∀ dx dy : Int, -2 ≤ dx → dx ≤ 2 → -2 ≤ dy → dy ≤ 2 →
                onLine (dx, dy) (rx, ry) = onLine (dx, dy) (rqx', rqy')) := by
          intro rqx rqy c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14
          refine ⟨rqx, rqy, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, ?_⟩
          intro dx dy _ _ _ _
          unfold onLine; apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, beq_iff_eq]
          constructor <;> intro h <;> rcases h with ((h | h) | h) | h <;>
            (right; omega)
        by_cases hxp : rx > 0
        · by_cases hcp : rx + ry ≥ 0
          · exact hmk 9 (rx + ry - 9) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact hmk (9 + rx + ry) (-9) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hcn : rx + ry ≤ 0
          · exact hmk (-9) (rx + ry + 9) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact hmk (rx + ry - 9) 9 (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · have hf3 : (rx - ry).natAbs ≤ 4 := by rcases h1 with h | h | h | h <;> omega
        have hmk : ∀ rqx rqy : Int,
            -9 ≤ rqx → rqx ≤ 9 → -9 ≤ rqy → rqy ≤ 9 → max rqx.natAbs rqy.natAbs = 9 →
            (rx ≥ 0 → rqx ≥ 0) → (rx ≤ 0 → rqx ≤ 0) →
            (ry ≥ 0 → rqy ≥ 0) → (ry ≤ 0 → rqy ≤ 0) →
            rqx.natAbs ≤ rx.natAbs → rqy.natAbs ≤ ry.natAbs →
            rqx - rqy = rx - ry → 5 ≤ rqx.natAbs → 5 ≤ rqy.natAbs →
            ∃ rqx' rqy' : Int,
              -9 ≤ rqx' ∧ rqx' ≤ 9 ∧ -9 ≤ rqy' ∧ rqy' ≤ 9 ∧ max rqx'.natAbs rqy'.natAbs = 9 ∧
              (rx ≥ 0 → rqx' ≥ 0) ∧ (rx ≤ 0 → rqx' ≤ 0) ∧
              (ry ≥ 0 → rqy' ≥ 0) ∧ (ry ≤ 0 → rqy' ≤ 0) ∧
              rqx'.natAbs ≤ rx.natAbs ∧ rqy'.natAbs ≤ ry.natAbs ∧
              (∀ dx dy : Int, -2 ≤ dx → dx ≤ 2 → -2 ≤ dy → dy ≤ 2 →
                onLine (dx, dy) (rx, ry) = onLine (dx, dy) (rqx', rqy')) := by
          intro rqx rqy c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14
          refine ⟨rqx, rqy, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, ?_⟩
          intro dx dy _ _ _ _
          unfold onLine; apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, beq_iff_eq]
          constructor <;> intro h <;> rcases h with ((h | h) | h) | h <;>
            (left; right; omega)
        by_cases hxp : rx > 0
        · by_cases hcp : rx - ry ≥ 0
          · exact hmk 9 (9 - (rx - ry)) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact hmk (9 + (rx - ry)) 9 (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hcn : rx - ry ≤ 0
          · exact hmk (-9) (-9 - (rx - ry)) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact hmk ((rx - ry) - 9) (-9) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

lemma local_reply_general {n : Nat} (hn : 9 ≤ n) {bk q : Int × Int}
    (hb : OnBoard n bk) (hq : OnBoard n q)
    (hright : bk.1 + 2 < n) (hqfar : 2 ≤ cheb q bk) :
    LocalReplyProp n bk q := by
  unfold OnBoard at hb hq
  let l : Int := min 2 bk.1
  let b : Int := min 2 bk.2
  let t : Int := min 2 ((n : Int) - 1 - bk.2)
  have hbt : ¬ (b < 2 ∧ t < 2) := by dsimp [b, t]; omega
  have useLocal : ∀ rqx rqy : Int,
      -9 ≤ rqx → rqx ≤ 9 → -9 ≤ rqy → rqy ≤ 9 →
      2 ≤ max rqx.natAbs rqy.natAbs →
      ¬ (l < 2 ∧ -rqx > l) → ¬ (b < 2 ∧ -rqy > b) → ¬ (t < 2 ∧ rqy > t) →
      (∀ dx dy : Int, -2 ≤ dx → dx ≤ 2 → -2 ≤ dy → dy ≤ 2 →
        onLine (bk.1 + dx, bk.2 + dy) q = onLine (dx, dy) (rqx, rqy)) →
      (rqx = q.1 - bk.1 ∧ rqy = q.2 - bk.2 ∨
        ((∃ x y : Int, -l ≤ x ∧ x ≤ 2 ∧ -b ≤ y ∧ y ≤ t ∧
          (x, y) ∈ steps8 ∧ onLine (x, y) (rqx, rqy) = false) ∧
         ¬ (l = 0 ∧ rqx = 0 ∧ rqy.natAbs = 2) ∧
         ¬ (l = 1 ∧ ((b = 0 ∧ rqx = 0 ∧ rqy = 2) ∨ (t = 0 ∧ rqx = 0 ∧ rqy = -2))))) →
      LocalReplyProp n bk q := by
    intro rqx rqy hrx1 hrx2 hry1 hry2 hrf hrl hrb hrt hsame hmeta
    have hchk : checkOneLocal l b 2 t rqx rqy = true := by
      have h0 := local_cases_ok
      unfold checkAllLocal at h0
      have hl_mem : l ∈ ([0, 1, 2] : List Int) := by dsimp [l]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      have hb_mem : b ∈ ([0, 1, 2] : List Int) := by dsimp [b]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      have ht_mem : t ∈ ([0, 1, 2] : List Int) := by dsimp [t]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      have hqx_mem : rqx ∈ ([-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List Int) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      have hqy_mem : rqy ∈ ([-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List Int) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      simp only [List.all_eq_true] at h0
      have h1 := h0 l hl_mem b hb_mem t ht_mem
      have hbt' : (b < 2 && t < 2) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hbt', Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h1
      have h2 := h1 rqx hqx_mem rqy hqy_mem
      have hlt2 : ¬ (max rqx.natAbs rqy.natAbs < 2) := Nat.not_lt.mpr hrf
      have hclip : ((l < 2 && -rqx > l) || (b < 2 && -rqy > b) || (t < 2 && rqy > t)) = false := by
        simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        exact ⟨⟨not_and_or.mp hrl, not_and_or.mp hrb⟩, not_and_or.mp hrt⟩
      simp only [hclip, Bool.false_eq_true, ↓reduceIte] at h2
      rw [if_neg hlt2] at h2
      exact h2
    unfold checkOneLocal at hchk
    dsimp only at hchk
    by_cases hemp : (steps8.filter fun (x, y) => (-l ≤ x && x ≤ 2 && -b ≤ y && y ≤ t) && !onLine (x, y) (rqx, rqy)).isEmpty = true
    · rw [if_pos hemp] at hchk
      rcases hmeta with ⟨hrx_eq, hry_eq⟩ | ⟨⟨x, y, hx1, hx2, hy1, hy2, hmem, hclr⟩, _, _⟩
      · left
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hchk
        rcases hchk with ⟨⟨hl0, hbt0⟩, hkn⟩
        refine ⟨by dsimp [l] at hl0; omega, by dsimp [b, t] at hbt0; omega, ?_⟩
        rw [← hrx_eq, ← hry_eq]
        rcases hkn with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [left; right] <;> omega
      · exfalso
        have hemp' := List.isEmpty_iff.mp hemp
        have hmemf : (x, y) ∈ steps8.filter (fun p => (-l ≤ p.1 && p.1 ≤ 2 && -b ≤ p.2 && p.2 ≤ t) && !onLine (p.1, p.2) (rqx, rqy)) := by
          rw [List.mem_filter]
          refine ⟨hmem, ?_⟩
          simp [hx1, hx2, hy1, hy2, hclr]
        rw [hemp'] at hmemf; simp at hmemf
    · have hempf : (steps8.filter fun (x, y) => (-l ≤ x && x ≤ 2 && -b ≤ y && y ≤ t) && !onLine (x, y) (rqx, rqy)).isEmpty = false := by
        cases h : (steps8.filter _).isEmpty; rfl; exact absurd h hemp
      rw [hempf] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
      right
      have hok : ∀ cap : Int,
          (((steps8.filter fun x => decide (-l ≤ x.1) && decide (x.1 ≤ 2) && decide (-b ≤ x.2) && decide (x.2 ≤ t) && !onLine (x.1, x.2) (rqx, rqy)).any fun x =>
            decide (x.1 ≤ cap) && steps8.any fun x_1 =>
              decide (x.1 + x_1.1 ≤ cap) && (decide (-l ≤ x.1 + x_1.1) && decide (x.1 + x_1.1 ≤ 2) && decide (-b ≤ x.2 + x_1.2) && decide (x.2 + x_1.2 ≤ t) && !onLine (x.1 + x_1.1, x.2 + x_1.2) (rqx, rqy))) ||
          (cap == 1 && l == 0 && rqx == 0 && rqy.natAbs == 2) ||
          (l == 1 && (b == 0 && rqx == 0 && rqy == 2 || t == 0 && rqx == 0 && rqy == -2) &&
            (decide (-l ≤ -1) && decide (-1 ≤ 2) && decide (-b ≤ 0) && decide (0 ≤ t) && !onLine (-1, 0) (rqx, rqy)))) = true →
          (∃ c c2 : Int × Int,
            OnBoard n c ∧ OnBoard n c2 ∧ KAdj bk c ∧ KAdj c c2 ∧
            c.1 ≤ bk.1 + cap ∧ c2.1 ≤ bk.1 + cap ∧
            onLine c q = false ∧ onLine c2 q = false) ∨
          (cap = 1 ∧ bk.1 = 0 ∧ q.1 = 0 ∧ (q.2 - bk.2).natAbs = 2) ∨
          (bk.1 = 1 ∧ ((bk.2 = 0 ∧ q.1 = 1 ∧ q.2 = 2) ∨ (bk.2 = (n : Int) - 1 ∧ q.1 = 1 ∧ q.2 = (n : Int) - 3)) ∧
            onLine (0, bk.2) q = false) := by
        intro cap hcc
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true] at hcc
        rcases hcc with (⟨⟨⟨x, y⟩, hmem, hxcap, ⟨⟨dx, dy⟩, hdmem, h2cap, ⟨h2in, h2clr⟩⟩⟩ | ⟨⟨⟨hcap1, hl0⟩, hqx0⟩, hqy2⟩⟩ | ⟨⟨hl1, hbtq⟩, hm1in, hm1clr⟩)
        · left
          rw [List.mem_filter] at hmem
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hmem h2in h2clr
          have hsteps_bnd : ∀ u v : Int, (u, v) ∈ steps8 → -1 ≤ u ∧ u ≤ 1 ∧ -1 ≤ v ∧ v ≤ 1 ∧ (u ≠ 0 ∨ v ≠ 0) := by
            intro u v hm
            simp only [steps8, List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with h | h | h | h | h | h | h | h <;>
            (have := congrArg Prod.fst h; have := congrArg Prod.snd h; dsimp at *; omega)
          have hs1 := hsteps_bnd x y hmem.1
          have hs2 := hsteps_bnd dx dy hdmem
          refine ⟨(bk.1 + x, bk.2 + y), (bk.1 + (x + dx), bk.2 + (y + dy)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp [l, b, t] at hmem; exact ⟨by omega, by omega, by omega, by omega⟩
          · dsimp [l, b, t] at h2in; exact ⟨by omega, by omega, by omega, by omega⟩
          · exact ⟨by intro h; have := congrArg Prod.fst h; have := congrArg Prod.snd h; dsimp at *; omega,
                   by rw [abs_le]; omega, by rw [abs_le]; omega⟩
          · exact ⟨by intro h; have := congrArg Prod.fst h; have := congrArg Prod.snd h; dsimp at *; omega,
                   by rw [abs_le]; omega, by rw [abs_le]; omega⟩
          · omega
          · omega
          · rw [hsame x y (by omega) (by omega) (by omega) (by omega)]; exact hmem.2.2
          · rw [hsame (x + dx) (y + dy) (by omega) (by omega) (by omega) (by omega)]; exact h2clr
        · rcases hmeta with ⟨hrx_eq, hry_eq⟩ | ⟨_, hno1, _⟩
          · right; left
            refine ⟨hcap1, by dsimp [l] at hl0; omega, by omega, by omega⟩
          · exact absurd ⟨hl0, hqx0, hqy2⟩ hno1
        · rcases hmeta with ⟨hrx_eq, hry_eq⟩ | ⟨_, _, hno2⟩
          · right; right
            simp only [Bool.not_eq_true'] at hm1clr
            refine ⟨by dsimp [l] at hl1; omega, ?_, ?_⟩
            · rcases hbtq with ⟨hb0, hqx0, hqy2⟩ | ⟨ht0, hqx0, hqy2⟩
              · left; dsimp [b] at hb0; omega
              · right; dsimp [t] at ht0; omega
            · have heq0 : ((0 : Int), bk.2) = (bk.1 + (-1), bk.2 + 0) := by
                dsimp [l] at hl1; ext <;> dsimp <;> omega
              rw [heq0, hsame (-1) 0 (by omega) (by omega) (by omega) (by omega)]
              exact hm1clr
          · exact absurd ⟨hl1, hbtq.imp (fun h => ⟨h.1.1, h.1.2, h.2⟩) (fun h => ⟨h.1.1, h.1.2, h.2⟩)⟩ hno2
      intro cap hcap
      rcases hcap with rfl | rfl
      · exact hok 1 hchk.1
      · exact hok 2 hchk.2
  by_cases hnear : cheb q bk ≤ 9
  · exact useLocal (q.1 - bk.1) (q.2 - bk.2)
      (by dsimp [cheb] at hnear; split_ifs at hnear <;> omega)
      (by dsimp [cheb] at hnear; split_ifs at hnear <;> omega)
      (by dsimp [cheb] at hnear; split_ifs at hnear <;> omega)
      (by dsimp [cheb] at hnear; split_ifs at hnear <;> omega)
      (by dsimp [cheb] at hqfar; split_ifs at hqfar <;> omega)
      (by dsimp [l]; omega) (by dsimp [b]; omega) (by dsimp [t]; omega)
      (fun dx dy _ _ _ _ => by unfold onLine; apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, beq_iff_eq]; omega)
      (Or.inl ⟨rfl, rfl⟩)
  · let rx : Int := q.1 - bk.1
    let ry : Int := q.2 - bk.2
    have hfar : 10 ≤ max rx.natAbs ry.natAbs := by dsimp [cheb] at hnear; dsimp [rx, ry]; split_ifs at hnear <;> omega
    by_cases hnone : 4 < rx.natAbs ∧ 4 < ry.natAbs ∧ 4 < (rx + ry).natAbs ∧ 4 < (rx - ry).natAbs
    · right
      intro cap hcap
      left
      refine ⟨(bk.1 + 1, bk.2), bk, ⟨by omega, by omega, hb.2.2.1, hb.2.2.2⟩, hb,
              ⟨by intro h; have := congrArg Prod.fst h; dsimp at *; omega, by rw [abs_le]; omega, by simp⟩,
              ⟨by intro h; have := congrArg Prod.fst h; dsimp at *; omega, by rw [abs_le]; omega, by simp⟩,
              by omega, by omega, ?_, ?_⟩
      · unfold onLine; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; dsimp [rx, ry] at hnone; omega
      · unfold onLine; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; dsimp [rx, ry] at hnone; omega
    · have h1 : rx.natAbs ≤ 4 ∨ ry.natAbs ≤ 4 ∨ (rx + ry).natAbs ≤ 4 ∨ (rx - ry).natAbs ≤ 4 := by omega
      obtain ⟨rqx, rqy, hx1, hx2, hy1, hy2, hmax9, hsx1, hsx2, hsy1, hsy2, hax, hay, hsame0⟩ :=
        far_queen_clamp (by dsimp [rx, ry]; omega) h1
      have hsame : ∀ dx dy : Int, -2 ≤ dx → dx ≤ 2 → -2 ≤ dy → dy ≤ 2 →
          onLine (bk.1 + dx, bk.2 + dy) q = onLine (dx, dy) (rqx, rqy) := by
        intro dx dy h1' h2' h3' h4'
        rw [← hsame0 dx dy h1' h2' h3' h4']
        unfold onLine; dsimp [rx, ry]; apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, beq_iff_eq]; omega
      have hrl : ¬ (l < 2 ∧ -rqx > l) := by dsimp [l, rx] at hsx1 hsx2 hax ⊢; omega
      have hrb : ¬ (b < 2 ∧ -rqy > b) := by dsimp [b, ry] at hsy1 hsy2 hay ⊢; omega
      have hrt : ¬ (t < 2 ∧ rqy > t) := by dsimp [t, ry] at hsy1 hsy2 hay ⊢; omega
      have hhas_reply : ∃ x y : Int, -l ≤ x ∧ x ≤ 2 ∧ -b ≤ y ∧ y ≤ t ∧
          (x, y) ∈ steps8 ∧ onLine (x, y) (rqx, rqy) = false := by
        have h0 := local_cases_ok
        unfold checkAllLocal at h0
        have hl_mem : l ∈ ([0, 1, 2] : List Int) := by dsimp [l]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
        have hb_mem : b ∈ ([0, 1, 2] : List Int) := by dsimp [b]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
        have ht_mem : t ∈ ([0, 1, 2] : List Int) := by dsimp [t]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
        have hqx_mem : rqx ∈ ([-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List Int) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
        have hqy_mem : rqy ∈ ([-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List Int) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
        simp only [List.all_eq_true] at h0
        have h1 := h0 l hl_mem b hb_mem t ht_mem
        have hbt' : (b < 2 && t < 2) = false := by simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        simp only [hbt', Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h1
        have h2 := h1 rqx hqx_mem rqy hqy_mem
        have hlt2 : ¬ (max rqx.natAbs rqy.natAbs < 2) := by omega
        have hclip : ((l < 2 && -rqx > l) || (b < 2 && -rqy > b) || (t < 2 && rqy > t)) = false := by
          simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          exact ⟨⟨not_and_or.mp hrl, not_and_or.mp hrb⟩, not_and_or.mp hrt⟩
        simp only [hclip, Bool.false_eq_true, ↓reduceIte] at h2
        rw [if_neg hlt2] at h2
        unfold checkOneLocal at h2; dsimp only at h2
        cases hne : (steps8.filter fun (x, y) => (-l ≤ x && x ≤ 2 && -b ≤ y && y ≤ t) && !onLine (x, y) (rqx, rqy)) with
        | nil =>
          simp [hne] at h2; omega
        | cons hd tl =>
          have hmem : hd ∈ steps8.filter fun (x, y) => (-l ≤ x && x ≤ 2 && -b ≤ y && y ≤ t) && !onLine (x, y) (rqx, rqy) := by
            rw [hne]; exact List.mem_cons_self ..
          rw [List.mem_filter] at hmem
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hmem
          exact ⟨hd.1, hd.2, hmem.2.1.1.1.1, hmem.2.1.1.1.2, hmem.2.1.1.2, hmem.2.1.2, hmem.1, hmem.2.2⟩
      exact useLocal rqx rqy hx1 hx2 hy1 hy2 (by omega) hrl hrb hrt hsame
        (Or.inr ⟨hhas_reply, by omega, by omega⟩)

-- ============================================================================
-- 5. Section 2 Main Induction: `Win n k wk q bk → cheb wk bk - 1 ≤ k`
-- ============================================================================

end OMA.KQK.LowerSec2

namespace OMA.KQK.Corner

open OMA.S_oeis_a225551 OMA.KQK.LowerSec2

-- Black alternates between (0,0) and (0,1). The white king must stay
-- clear of both squares and of the queen's short ray down the second file.
def Clear (w : Int × Int) : Prop := 2 ≤ w.1 ∨ 6 ≤ w.1 + w.2

lemma can_wait {n : Nat} (hn : 4 ≤ n) {w : Int × Int} (hw : Clear w)
    {y : Int} (hy : y = 0 ∨ y = 1) :
    ∃ b, BMove n w (1,3) (0,y) b := by
  refine ⟨(0,1-y), ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩,
    ⟨?_, by simp, ?_⟩, ?_, ?_, Or.inr (not_attacked_of_not_onLine ?_)⟩
  · intro h
    have := congrArg Prod.snd h
    dsimp at this
    omega
  · dsimp
    rw [abs_le]
    omega
  · intro h
    subst w
    unfold Clear at hw
    dsimp at hw
    omega
  · rintro ⟨_, hx, hz⟩
    unfold Clear at hw
    dsimp at hx hz
    rw [abs_le] at hx hz
    omega
  · rcases hy with rfl | rfl <;> decide

lemma confined {n : Nat} {w : Int × Int} (hw : Clear w)
    {y : Int} (hy : y = 0 ∨ y = 1) {b : Int × Int}
    (hb : BMove n w (1,3) (0,y) b) :
    b ≠ (1,3) ∧ b.1 = 0 ∧ (b.2 = 0 ∨ b.2 = 1) := by
  obtain ⟨⟨hx, _, hz, _⟩, ⟨_, h1, h2⟩, _, _, h⟩ := hb
  dsimp at h1 h2
  rw [abs_le] at h1 h2
  have hne : b ≠ (1,3) := by
    intro he
    rw [he] at h2
    dsimp at h2
    omega
  refine ⟨hne, ?_⟩
  by_contra bad
  apply h.resolve_left hne
  by_cases he : b.1 = 1
  · refine ⟨(0,-1), by decide, (3-b.2).toNat, by omega, ?_, ?_⟩
    · ext <;> simp <;> omega
    · intro j hj hk hblock
      subst w
      unfold Clear at hw
      simp at hw
      omega
  · have eb : b = (0,2) := by ext <;> dsimp <;> omega
    subst b
    exact ⟨(-1,-1), by decide, 1, by decide, by decide, by intros; omega⟩

lemma finish {n k : Nat} (hn : 4 ≤ n) {y : Int} (hy : y = 0 ∨ y = 1) :
    Win n (k+1) (2,2) (1,3) (0,y) := by
  refine ⟨(2,2), (1,1), Or.inr ⟨rfl, ⟨by decide, by omega, by decide, by omega⟩,
    by decide, by simp, (0,-1), by decide, 2, by decide, by decide, ?_⟩, Or.inl ?_, ?_⟩
  · intro j hj hk
    have : j = 1 := by omega
    subst j
    simp
  · rcases hy with rfl | rfl
    · exact ⟨(-1,-1), by decide, 1, by decide, by decide, by intros; omega⟩
    · exact ⟨(-1,0), by decide, 1, by decide, by decide, by intros; omega⟩
  · rintro ⟨x,z⟩ ⟨⟨hx, _, hz, _⟩, ⟨_, h1, h2⟩, _, hfar, h⟩
    dsimp at hx hz h1 h2
    rw [abs_le] at h1 h2
    exfalso
    have hne : (x,z) ≠ ((1,1) : Int × Int) := by
      intro he
      rw [he] at hfar
      exact hfar (by unfold KAdj; decide)
    apply h.resolve_left hne
    apply attacked_of_onLine_noblock hne
    · simp only [onLine, Bool.or_eq_true, beq_iff_eq]
      omega
    · intro j hj hk
      dsimp [cheb] at hk
      split_ifs at hk <;> omega

def toward (x : Int) : Int := if x < 2 then x+1 else if 2 < x then x-1 else 2

lemma walk {n k : Nat} (hn : 4 ≤ n) {w : Int × Int} (hw : OnBoard n w)
    (hc : Clear w) {y : Int} (hy : y = 0 ∨ y = 1)
    (hx : |w.1 - 2| ≤ k) (hz : |w.2 - 2| ≤ k) :
    Win n (k+1) w (1,3) (0,y) := by
  induction k generalizing w y with
  | zero =>
    have ew : w = (2,2) := by rw [abs_le] at hx hz; ext <;> dsimp <;> omega
    rw [ew]
    exact finish hn hy
  | succ k ih =>
    by_cases ew : w = (2,2)
    · rw [ew]
      exact finish hn hy
    let u := (toward w.1, toward w.2)
    unfold OnBoard at hw
    have hu : OnBoard n u := by
      unfold OnBoard
      dsimp [u, toward]
      split_ifs <;> omega
    have hcu : Clear u := by
      unfold Clear at hc ⊢
      dsimp [u, toward]
      split_ifs <;> omega
    have hfar : 2 ≤ u.1 ∨ 5 ≤ u.2 := by unfold Clear at hcu; omega
    refine ⟨u, (1,3), Or.inl ⟨rfl, hu, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩,
      Or.inr (can_wait hn hcu hy), ?_⟩
    · intro e
      have x := congrArg Prod.fst e
      have z := congrArg Prod.snd e
      dsimp [u, toward] at x z
      apply ew
      ext <;> dsimp <;> split_ifs at * <;> omega
    · dsimp [u, toward]; rw [abs_le]; split_ifs <;> omega
    · dsimp [u, toward]; rw [abs_le]; split_ifs <;> omega
    · intro e; rw [e] at hfar; dsimp at hfar; omega
    · intro e; rw [e] at hfar; dsimp at hfar; omega
    · rintro ⟨_, h1, h2⟩
      rw [abs_le] at h1 h2
      change -1 ≤ u.1 - 0 ∧ u.1 - 0 ≤ 1 at h1
      change -1 ≤ u.2 - y ∧ u.2 - y ≤ 1 at h2
      omega
    · rintro ⟨x,z⟩ hb
      obtain ⟨hne, ex, ez⟩ := confined hcu hy hb
      change x = 0 at ex
      subst x
      refine ⟨hne, ih hu hcu ez ?_ ?_⟩
      · dsimp [u, toward]; rw [abs_le] at hx ⊢; split_ifs <;> omega
      · dsimp [u, toward]; rw [abs_le] at hz ⊢; split_ifs <;> omega

/-- Unfreeze the corner and mate within the original king distance. -/
theorem frozen {n k : Nat} (hn : 4 ≤ n) {w : Int × Int} (hw : OnBoard n w)
    (hd : 6 ≤ cheb w (0,0)) (hk : cheb w (0,0) ≤ k) :
    Win n k w (1,2) (0,0) := by
  unfold OnBoard at hw
  dsimp [cheb] at hd hk
  have h : 6 ≤ w.1 ∨ 6 ≤ w.2 := by split_ifs at hd <;> omega
  have hc : Clear w := by unfold Clear; omega
  rcases k with _ | _ | k
  · omega
  · omega
  refine ⟨w, (1,3), Or.inr ⟨rfl, ⟨by decide, by omega, by decide, by omega⟩,
    ?_, by decide, (0,1), by decide, 1, by decide, by decide, by intros; omega⟩,
    Or.inr (can_wait hn hc (Or.inl rfl)), ?_⟩
  · intro e; subst w; dsimp at h; omega
  · rintro ⟨x,z⟩ hb
    obtain ⟨hne, ex, ez⟩ := confined hc (Or.inl rfl) hb
    change x = 0 at ex
    subst x
    refine ⟨hne, walk hn hw hc ez ?_ ?_⟩ <;> rw [abs_le] <;> split_ifs at hk <;> omega

/-- Transfer the strategy back to the original orientation of the board. -/
theorem frozen_sym {n k op : Nat} (hn : 4 ≤ n) (hop : op < 8)
    {w q b : Int × Int} (hw : OnBoard n w)
    (hq : symSq n op q = (1,2)) (hb : symSq n op b = (0,0))
    (hd : 6 ≤ cheb w b) (hk : cheb w b ≤ k) :
    Win n k w q b := by
  have dist : cheb (symSq n op w) (symSq n op b) = cheb w b := by
    have rev (a b : Int) : (b - a).natAbs = (a - b).natAbs := by
      rw [← neg_sub, Int.natAbs_neg]
    interval_cases op <;>
      dsimp [cheb, symSq] <;>
      (try simp only [sub_sub_sub_cancel_left, rev w.1 b.1, rev w.2 b.2]) <;>
      split_ifs <;> omega
  rw [hb] at dist
  have h := frozen (k := k) hn ((symSq_onBoard hop).mpr hw) (dist ▸ hd) (dist ▸ hk)
  rw [← hq, ← hb] at h
  have h' := symSq_win (invOp_lt hop) h
  rwa [symSq_inv hop, symSq_inv hop, symSq_inv hop] at h'

end OMA.KQK.Corner

namespace OMA.KQK.UpperSound2
open OMA.S_oeis_a225551 OMA.KQK.LowerSec2

def Interior (n : ℕ) (b : V) := 0 < b.1 ∧ b.1+1 < n ∧ 0 < b.2 ∧ b.2+1 < n

lemma dist_iff {w b : V} {r : ℤ} :
    cheb w b ≤ r ↔ Small r (w-b) := by
  simp only [cheb,Small,Prod.fst_sub,Prod.snd_sub]
  split <;> omega

lemma king_far {w b : V} : 2 ≤ cheb w b ↔ w ≠ b ∧ ¬ KAdj w b := by
  rw [show 2 ≤ cheb w b ↔ ¬ cheb w b ≤ 1 by omega,dist_iff]
  simp only [Small,Prod.fst_sub,Prod.snd_sub,KAdj,abs_le,Ne,Prod.ext_iff]
  omega

lemma safe_queen {n : ℕ} {w q b : V} (h : Start n w q b) : 2 ≤ cheb q b := by
  obtain ⟨_,_,_,_,ne,_,_,ha⟩ := h
  refine king_far.mpr ⟨ne,?_⟩
  rintro ⟨_,x,y⟩
  rw [abs_le] at x y
  apply ha
  refine ⟨(b.1-q.1,b.2-q.2),?_,1,by decide,by ext <;> simp,by intros; omega⟩
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  simp only [Ne,Prod.ext_iff] at ne
  omega

lemma five_lines {x y : ℤ}
    (h : ∀ i j : ℤ, -1 ≤ i → i ≤ 0 → -1 ≤ j → j ≤ 1 → (i ≠ 0 ∨ j ≠ 0) →
       i = x ∨ j = y ∨ i-x = j-y ∨ i-x = y-j) : -1 ≤ x ∧ x ≤ 0 ∧ y = 0 := by
  have a := h (-1) (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b := h (-1) 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have c := h (-1) 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have d := h 0 (-1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e := h 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  omega

lemma interior_live {n : ℕ} {w b q : V} (hb : Interior n b) (hq : 2 ≤ cheb q b)
    (gap : b.1+2 ≤ w.1) : ∃ r, BMove n w q b r := by
  by_contra dead
  have h := five_lines (x := q.1-b.1) (y := q.2-b.2) (by
    intro i j l u d a ne
    by_contra! hh
    apply dead
    unfold Interior at hb
    refine ⟨(b.1+i,b.2+j),?_,?_,?_,?_,.inr (off_line ?_ ?_ ?_ ?_)⟩
    all_goals simp only [OnBoard,KAdj,abs_le,Ne,Prod.ext_iff]; omega)
  have he := (dist_iff (w := q) (b := b) (r := 1)).mpr
    (by simp only [Small,Prod.fst_sub,Prod.snd_sub]; omega)
  omega

lemma sym_dist {n op : ℕ} (hop : op < 8) (w b : V) :
    cheb (symSq n op w) (symSq n op b) = cheb w b := by
  have rev (a b : ℤ) : (b-a).natAbs = (a-b).natAbs := by rw [← neg_sub,Int.natAbs_neg]
  interval_cases op <;> dsimp [cheb,symSq] <;>
    (try simp only [sub_sub_sub_cancel_left,rev w.1 b.1,rev w.2 b.2]) <;>
    split_ifs <;> omega

lemma sym_interior {n op : ℕ} (hop : op < 8) {b : V} (hb : Interior n b) :
    Interior n (symSq n op b) := by
  unfold Interior at hb
  interval_cases op <;> dsimp [Interior,symSq] <;> omega

lemma face_right {n : ℕ} {w b : V} (h : 2 ≤ cheb w b) :
    ∃ op < 8, (symSq n op b).1 + 2 ≤ (symSq n op w).1 := by
  by_cases x : b.1+2 ≤ w.1
  · exact ⟨0,by decide,x⟩
  by_cases y : b.2+2 ≤ w.2
  · exact ⟨1,by decide,y⟩
  by_cases z : w.1+2 ≤ b.1
  · exact ⟨2,by decide,by dsimp [symSq]; omega⟩
  exact ⟨3,by decide,by dsimp [symSq]; unfold cheb at h; split at h <;> omega⟩

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.S_oeis_a225551 OMA.KQK.LowerSec2 OMA.KQK.Corner

lemma corner_or_clear {n : ℕ} {q b : V} (hn : 18 ≤ n) (hb : OnBoard n b)
    (hq : OnBoard n q) (dist : 2 ≤ cheb q b) (right : b.1+2 < n) :
    (∃ op < 8, symSq n op q = (1,2) ∧ symSq n op b = (0,0)) ∨
    ∃ r, OnBoard n r ∧ KAdj b r ∧ onLine r q = false := by
  rcases local_reply_general (by omega) hb hq right dist with ⟨x,y,h⟩|cases
  · left
    unfold OnBoard at hq
    rcases y with y|y <;> rcases h with h|h
    · exact ⟨0,by decide,by ext <;> dsimp [symSq] <;> omega,by ext <;> dsimp [symSq] <;> omega⟩
    · exact ⟨1,by decide,by ext <;> dsimp [symSq] <;> omega,by ext <;> dsimp [symSq] <;> omega⟩
    · exact ⟨4,by decide,by ext <;> dsimp [symSq] <;> omega,by ext <;> dsimp [symSq] <;> omega⟩
    · exact ⟨3,by decide,by ext <;> dsimp [symSq] <;> omega,by ext <;> dsimp [symSq] <;> omega⟩
  · right
    rcases cases 2 (.inr rfl) with ⟨c,_,hc,_,hbc,_,_,_,clr,_⟩|⟨he,_⟩|⟨hx,_,cl⟩
    · exact ⟨c,hc,hbc,clr⟩
    · omega
    · refine ⟨(0,b.2),?_,?_,cl⟩
      all_goals unfold OnBoard at hb; simp only [OnBoard,KAdj,abs_le,Ne,Prod.ext_iff]; omega

lemma far_reply {n : ℕ} {w q b r : V} (hr : OnBoard n r) (adj : KAdj b r)
    (clear : onLine r q = false) (far : 3 ≤ cheb w b) : BMove n w q b r := by
  have h : 2 ≤ cheb r w := by
    obtain ⟨_,x,y⟩ := adj
    rw [abs_le] at x y
    unfold cheb at far ⊢
    split_ifs at far ⊢ <;> omega
  exact ⟨hr,adj,(king_far.mp h).1,(king_far.mp h).2,.inr (not_attacked_of_not_onLine clear)⟩

lemma live_or_corner {n m : ℕ} {w q b u : V} (hn : 18 ≤ n) (h : Start n w q b)
    (hu : OnBoard n u) (h2 : 2 ≤ cheb u b)
    (edge : Interior n b ∨ (6 ≤ cheb w b ∧ 3 ≤ cheb u b))
    (budget : cheb w b ≤ m) : Win n m w q b ∨ ∃ r, BMove n u q b r := by
  obtain ⟨op,ho,hx⟩ := face_right (n := n) h2
  have hs := (symSq_start (n := n) ho).mpr h
  have hq := safe_queen hs
  have pull : (∃ r, BMove n (symSq n op u) (symSq n op q) (symSq n op b) r) →
      ∃ r, BMove n u q b r := by
    rintro ⟨r,hr⟩
    refine ⟨symSq n (invOp op) r,(symSq_bmove ho).mp ?_⟩
    rwa [symSq_inv' ho]
  rcases edge with hi|⟨hd,h3⟩
  · exact .inr (pull (interior_live (sym_interior ho hi) hq hx))
  have hu' := (symSq_onBoard ho).mpr hu
  have right : (symSq n op b).1 + 2 < n := lt_of_le_of_lt hx hu'.2.1
  rcases corner_or_clear hn hs.2.2.1 hs.2.1 hq right with ⟨i,hi,eq,eb⟩|⟨r,hr,adj,clr⟩
  · left
    rw [← sym_dist (n := n) ho w b] at hd budget
    have win := frozen_sym (by omega : 4 ≤ n) hi hs.1 eq eb hd budget
    have back := symSq_win (invOp_lt ho) win
    rwa [symSq_inv ho,symSq_inv ho,symSq_inv ho] at back
  · right
    exact pull ⟨r,far_reply hr adj clr (by rwa [sym_dist ho])⟩

lemma king_walk {n m : ℕ} {w q b u : V} (hn : 18 ≤ n) (h : Start n w q b)
    (hu : OnBoard n u) (adj : KAdj w u) (ne : u ≠ q) (hd : 3 ≤ cheb w b)
    (edge : Interior n b ∨ 6 ≤ cheb w b)
    (budget : cheb w b ≤ m)
    (next : ∀ r, KAdj b r → Start n u q r → Win n (m-1) u q r) : Win n m w q b := by
  have gap : cheb w b ≤ cheb u b + 1 := by
    obtain ⟨_,x,y⟩ := adj
    rw [abs_le] at x y
    unfold cheb
    split_ifs <;> omega
  have h2 : 2 ≤ cheb u b := by omega
  rcases live_or_corner hn h hu h2 (by rcases edge with h|h; exact .inl h; exact .inr ⟨h,by omega⟩)
      budget with win|live
  · exact win
  cases m with
  | zero => omega
  | succ m =>
    refine ⟨u,q,.inl ⟨rfl,hu,adj,ne,king_far.mp h2⟩,.inr live,?_⟩
    intro r hr
    have nc : r ≠ q := by
      intro e
      subst r
      have a := hr.2.1
      exact (king_far.mp (safe_queen h)).2 ⟨a.1.symm,by rw [abs_sub_comm];exact a.2.1,
        by rw [abs_sub_comm];exact a.2.2⟩
    exact ⟨nc,next r hr.2.1 (reply_start hu h.2.1 ne hr nc)⟩

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.S_oeis_a225551 OMA.KQK.LowerSec2

def Deep (n : ℕ) (q : V) := 3 ≤ q.1 ∧ q.1+3 < n ∧ 3 ≤ q.2 ∧ q.2+3 < n

lemma deep_sym {n op : ℕ} {q : V} (ho : op < 8) (h : Deep n q) :
    Deep n (symSq n op q) := by
  unfold Deep at h
  interval_cases op <;> dsimp [Deep,symSq] <;> omega

lemma deep_live {n : ℕ} {w q b : V} (hn : 18 ≤ n) (hw : OnBoard n w)
    (hb : OnBoard n b) (hd : 3 ≤ cheb w b) (hq : Deep n q)
    (d : 2 ≤ cheb q b) : ∃ r, BMove n w q b r := by
  obtain ⟨op,ho,hx⟩ := face_right (n := n) (by omega : 2 ≤ cheb w b)
  have hw' := (symSq_onBoard ho).mpr hw
  have hb' := (symSq_onBoard ho).mpr hb
  have hq' := deep_sym ho hq
  have on : OnBoard n (symSq n op q) := by unfold OnBoard; unfold Deep at hq'; omega
  have right : (symSq n op b).1+2 < n := lt_of_le_of_lt hx hw'.2.1
  rcases corner_or_clear hn hb' on (by rwa [sym_dist ho]) right with ⟨i,hi,e,_⟩|⟨r,hr,adj,clr⟩
  · have hh := deep_sym hi hq'
    rw [e] at hh
    exact absurd hh.1 (by decide)
  · refine ⟨symSq n (invOp op) r,(symSq_bmove ho).mp ?_⟩
    rw [symSq_inv' ho]
    exact far_reply hr adj clr (by rwa [sym_dist ho])

def mark (k i : ℤ) : V := (k+i,k+i)

lemma free_diag {n : ℕ} {w b : V} {k j : ℤ}
    (h : Start n w (mark k j) b) (behind : w.1 < k+j) :
    ∀ i : ℤ, j < i → b ≠ mark k i := by
  intro i hi e
  subst b
  apply h.2.2.2.2.2.2.2
  refine ⟨(1,1),by decide,(i-j).toNat,by omega,?_,?_⟩
  · ext <;> dsimp [mark] <;> omega
  · intro a _ _ e
    have hh := congrArg Prod.fst e
    dsimp [mark] at hh
    omega

lemma safe_diag {n : ℕ} {w b : V} {k j : ℤ}
    (h : Start n w (mark k j) b) (behind : w.1 < k+j) (hj : j ≤ 0) :
    ∃ i : ℤ, 1 ≤ i ∧ i ≤ 3 ∧ 2 ≤ cheb (mark k i) b := by
  have free := free_diag h behind 2 (by omega)
  by_cases l : 2 ≤ cheb (mark k 1) b
  · exact ⟨1,by decide,by decide,l⟩
  refine ⟨3,by decide,by decide,?_⟩
  simp only [mark,cheb,Ne,Prod.ext_iff] at free l ⊢
  split_ifs at l ⊢ <;> omega

lemma slide_diag {n m : ℕ} {w b : V} {k j : ℤ}
    (hn : 18 ≤ n) (hk : 8 ≤ k) (high : 2*k < n)
    (h : Start n w (mark k j) b) (behind : w.1 < k+j) (hj : j ≤ 0)
    (hd : 3 ≤ cheb w b) (hm : 1 ≤ m)
    (next : ∀ i : ℤ, 1 ≤ i → i ≤ 3 → ∀ r, KAdj b r → Start n w (mark k i) r →
      Win n (m-1) w (mark k i) r) : Win n m w (mark k j) b := by
  obtain ⟨i,l,t,d⟩ := safe_diag h behind hj
  have deep : Deep n (mark k i) := by simp only [Deep,mark]; omega
  have on : OnBoard n (mark k i) := by simp only [OnBoard,mark]; omega
  have ne : w ≠ mark k i := by simp only [Ne,mark,Prod.ext_iff]; omega
  cases m with
  | zero => omega
  | succ m =>
    refine ⟨w,mark k i,.inr ⟨rfl,on,Ne.symm ne,(king_far.mp d).1,?_⟩,
      .inr (deep_live hn h.1 h.2.2.1 hd deep d),?_⟩
    · refine ⟨(1,1),by decide,(i-j).toNat,by omega,?_,?_⟩
      · ext <;> dsimp [mark] <;> omega
      · intro a ha _ e
        rcases e with e|e
        · have hh := congrArg Prod.fst e
          dsimp [mark] at hh; omega
        · apply free_diag h behind (j+a) (by omega)
          rw [← e]; ext <;> dsimp [mark] <;> omega
    · intro r hr
      have nc : r ≠ mark k i := by
        intro e
        subst r
        have a := hr.2.1
        exact (king_far.mp d).2 ⟨a.1.symm,by rw [abs_sub_comm];exact a.2.1,
          by rw [abs_sub_comm];exact a.2.2⟩
      exact ⟨nc,next i l t r hr.2.1 (reply_start h.1 on ne hr nc)⟩

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.S_oeis_a225551 OMA.KQK.LowerSec2

def place (k a b : ℤ) : V := (k-a,k-b)

structure Board (n : ℕ) (k r : ℤ) : Prop where
  large : 18 ≤ n
  size : (n:ℤ) = 2*k+1+r
  parity : r = 0 ∨ r = 1

structure Route (k r a b x : ℤ) (q : V) : Prop where
  bounds : 0 ≤ b ∧ b ≤ a ∧ a ≤ k
  mode : x = 0 ∨ (x = 1 ∧
    ((r = 1 ∧ ∃ i : ℤ, 1 ≤ i ∧ i ≤ 3 ∧ q = mark k i) ∨
     (r = 0 ∧ b = a-1 ∧ ∃ j : ℤ, -k ≤ j ∧ j ≤ 1-a ∧ q = mark k j)))

def Center (r a x : ℤ) := a = 0 ∨ (a = 1 ∧ x = 1 ∧ r = 0)

def March (k r a b x : ℤ) (q : V) :=
  ∃ a' b' x', Route k r a' b' x' q ∧ a'-x' = a-x-1 ∧
    KAdj (place k a b) (place k a' b') ∧ place k a' b' ≠ q

lemma route_step {k r a b x : ℤ} {q : V} (hr : r = 0 ∨ r = 1)
    (p : Route k r a b x q) :
    (∃ y : ℤ, Route k r a b y q ∧ x ≤ y ∧ Center r a y) ∨
    March k r a b x q ∨ (x = 0 ∧ r = 1 ∧ 1 ≤ a ∧ q = mark k (1-a)) := by
  obtain ⟨⟨hb,hba,ha⟩,mode⟩ := p
  by_cases z : a = 0
  · exact .inl ⟨x,⟨⟨hb,hba,ha⟩,mode⟩,le_rfl,.inl z⟩
  rcases mode with rfl|⟨rfl,⟨re,i,l,t,rfl⟩|⟨ro,e,j,l,t,rfl⟩⟩
  · let c := min b (a-1)
    by_cases ne : place k (a-1) c ≠ q
    · refine .inr (.inl ⟨a-1,c,0,⟨?_,.inl rfl⟩,by omega,?_,ne⟩)
      · unfold c; omega
      · simp only [KAdj,Ne,Prod.ext_iff,place,abs_le,c]; omega
    have eq := not_ne_iff.mp ne
    by_cases room : b < a ∧ 2 ≤ a
    · let t := if b = 0 then 1 else b-1
      refine .inr (.inl ⟨a-1,t,0,⟨?_,.inl rfl⟩,by omega,?_,?_⟩)
      · unfold t; split <;> omega
      · simp only [KAdj,Ne,Prod.ext_iff,place,abs_le,t]; split <;> omega
      · rw [← eq]; simp only [Ne,place,Prod.ext_iff,c,t]; split <;> omega
    have e : q = mark k (1-a) := by
      rw [← eq]; ext <;> dsimp [mark,place,c] <;> omega
    rcases hr with ro|re
    · by_cases ba : b = a
      · refine .inr (.inl ⟨a,a-1,1,⟨by omega,.inr ⟨rfl,.inr ⟨ro,rfl,1-a,by omega,le_rfl,e⟩⟩⟩,
          by omega,?_,?_⟩)
        · simp only [KAdj,Ne,Prod.ext_iff,place,abs_le]; omega
        · rw [e]; simp only [Ne,place,mark,Prod.ext_iff]; omega
      · exact .inl ⟨1,⟨by omega,.inr ⟨rfl,.inr ⟨ro,by omega,1-a,by omega,le_rfl,e⟩⟩⟩,
          by omega,.inr ⟨by omega,rfl,ro⟩⟩
    · exact .inr (.inr ⟨rfl,re,by omega,e⟩)
  · refine .inr (.inl ⟨a-1,min b (a-1),1,⟨by omega,.inr ⟨rfl,.inl ⟨re,i,l,t,rfl⟩⟩⟩,
      by omega,?_,?_⟩)
    · simp only [KAdj,Ne,Prod.ext_iff,place,abs_le]; omega
    · simp only [Ne,place,mark,Prod.ext_iff]; omega
  · by_cases h1 : a = 1
    · exact .inl ⟨1,⟨by omega,.inr ⟨rfl,.inr ⟨ro,e,j,l,t,rfl⟩⟩⟩,le_rfl,.inr ⟨h1,rfl,ro⟩⟩
    refine .inr (.inl ⟨a-1,a-2,1,⟨by omega,.inr ⟨rfl,.inr ⟨ro,by omega,j,l,by omega,rfl⟩⟩⟩,
      by omega,?_,?_⟩)
    · simp only [KAdj,Ne,Prod.ext_iff,place,abs_le]; omega
    · simp only [Ne,place,mark,Prod.ext_iff]; omega

lemma route_board {k r a b x : ℤ} {n : ℕ} {q : V} (board : Board n k r)
    (p : Route k r a b x q) : OnBoard n (place k a b) := by
  obtain ⟨_,size,hr⟩ := board
  have bounds := p.bounds
  clear p
  simp only [OnBoard,place]
  omega

lemma route_budget {k r a b x : ℤ} {n m : ℕ} {q bk : V} (board : Board n k r)
    (p : Route k r a b x q) (hb : OnBoard n bk)
    (budget : 2*k+r-1+a-x ≤ m) :
    15 ≤ m ∧ cheb (place k a b) bk ≤ m := by
  obtain ⟨hn,size,hr⟩ := board
  have h := p.bounds
  have hx : x = 0 ∨ x = 1 := p.mode.imp_right And.left
  unfold OnBoard at hb
  constructor
  · omega
  · rw [dist_iff]
    simp only [Small,place,Prod.fst_sub,Prod.snd_sub]
    omega

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.S_oeis_a225551 OMA.KQK.LowerSec2

/-- A possible obstruction after walking the white king towards the centre.
The first branch is a close encounter on the way in. The second is the
start of the chase. -/
def Obstacle (n : ℕ) (k r : ℤ) : Prop :=
  ∃ (m : ℕ) (a b x : ℤ) (q z : V), Route k r a b x q ∧ 2*k+r-1+a-x ≤ m ∧
    Start n (place k a b) q z ∧ ¬ Win n m (place k a b) q z ∧
    ((cheb (place k a b) z ≤ 2 ∧ a ≤ 5) ∨ Center r a x)

theorem approach {k r a b x : ℤ} {n m : ℕ} {q z : V} (board : Board n k r)
    (p : Route k r a b x q) (h : Start n (place k a b) q z)
    (budget : 2*k+r-1+a-x ≤ m) :
    Win n m (place k a b) q z ∨ Obstacle n k r := by
  induction m using Nat.strong_induction_on generalizing a b x q z with
  | h m ih =>
    have hn := board.large
    have size := board.size
    have hr := board.parity
    have hk : 8 ≤ k := by omega
    have hb := h.2.2.1
    obtain ⟨hm,hcost⟩ := route_budget board p hb budget
    by_cases done : Obstacle n k r
    · exact .inr done
    left
    by_cases low : cheb (place k a b) z ≤ 2
    · by_cases small : a ≤ 5
      · by_contra fail
        exact done ⟨m,a,b,x,q,z,p,budget,h,fail,.inl ⟨low,small⟩⟩
      apply any_two hn h (dist_iff.mp low)
      have hx : x = 0 ∨ x = 1 := p.mode.imp_right And.left
      have hz := (eT_facts hb).2.1
      have cl := dist_iff.mp low
      simp only [Small,Prod.fst_sub,place] at cl
      omega
    by_cases success : Win n m (place k a b) q z
    · exact success
    have edge : Interior n z ∨ 6 ≤ cheb (place k a b) z := by
      by_cases hi : Interior n z
      · exact .inl hi
      right
      by_contra! gap
      have he : eT n z ≤ 0 := by unfold Interior at hi; unfold eT; omega
      exact success (any_five hn h (dist_iff.mp (by omega)) (by omega))
    rcases route_step hr p with ⟨y,py,le,c⟩|⟨a',b',x',p',e,adj,ne⟩|⟨paid,ev,ha,eq⟩
    · by_contra fail
      exact done ⟨m,a,b,y,q,z,py,by omega,h,fail,.inr c⟩
    · apply king_walk hn h (route_board board p') adj ne (by omega) edge hcost
      intro z' _ hs
      exact (ih (m-1) (by omega) p' hs (by omega)).resolve_right done
    · subst q
      apply slide_diag hn hk (by omega) h (by simp only [place];omega)
        (by omega) (by omega) (by omega)
      intro i il it z' _ hs
      have p' : Route k r a b 1 (mark k i) := ⟨p.bounds,.inr ⟨rfl,.inl ⟨ev,i,il,it,rfl⟩⟩⟩
      exact (ih (m-1) (by omega) p' hs (by omega)).resolve_right done

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.S_oeis_a225551 OMA.KQK.LowerSec2

lemma normalized {n : ℕ} {k r : ℤ} (board : Board n k r) {w : V} (hw : OnBoard n w) :
    ∃ op < 8, ∃ a b : ℤ, (0 ≤ b ∧ b ≤ a ∧ a ≤ k) ∧ symSq n op w = place k a b := by
  obtain ⟨hn,size,hr⟩ := board
  unfold OnBoard at hw
  let u := min w.1 ((n:ℤ)-1-w.1)
  let v := min w.2 ((n:ℤ)-1-w.2)
  have ux : 0 ≤ u ∧ u ≤ k := by unfold u; omega
  have vy : 0 ≤ v ∧ v ≤ k := by unfold v; omega
  by_cases order : u ≤ v
  · have choose : ∃ op < 8, symSq n op w = (u,v) := by
      by_cases l : w.1 ≤ (n:ℤ)-1-w.1 <;> by_cases d : w.2 ≤ (n:ℤ)-1-w.2
      · exact ⟨0,by decide,by ext <;> dsimp [symSq,u,v] <;> omega⟩
      · exact ⟨4,by decide,by ext <;> dsimp [symSq,u,v] <;> omega⟩
      · exact ⟨2,by decide,by ext <;> dsimp [symSq,u,v] <;> omega⟩
      · exact ⟨6,by decide,by ext <;> dsimp [symSq,u,v] <;> omega⟩
    obtain ⟨op,ho,e⟩ := choose
    exact ⟨op,ho,k-u,k-v,by omega,by rw [e];simp [place]⟩
  · have choose : ∃ op < 8, symSq n op w = (v,u) := by
      by_cases l : w.1 ≤ (n:ℤ)-1-w.1 <;> by_cases d : w.2 ≤ (n:ℤ)-1-w.2
      · exact ⟨1,by decide,by ext <;> dsimp [symSq,u,v] <;> omega⟩
      · exact ⟨3,by decide,by ext <;> dsimp [symSq,u,v] <;> omega⟩
      · exact ⟨5,by decide,by ext <;> dsimp [symSq,u,v] <;> omega⟩
      · exact ⟨7,by decide,by ext <;> dsimp [symSq,u,v] <;> omega⟩
    obtain ⟨op,ho,e⟩ := choose
    exact ⟨op,ho,k-v,k-u,by omega,by rw [e];simp [place]⟩

theorem initial_walk {n m : ℕ} {k r : ℤ} {w q b : V} (board : Board n k r)
    (h : Start n w q b) (budget : 3*k+r-1 ≤ m) :
    Win n m w q b ∨ Obstacle n k r := by
  obtain ⟨op,ho,u,v,hb,e⟩ := normalized board h.1
  have hs := (symSq_start ho).mpr h
  rw [e] at hs
  have p : Route k r u v 0 (symSq n op q) := ⟨hb,.inl rfl⟩
  rcases approach (m := m) board p hs (by omega) with win|fail
  · left
    rw [← e] at win
    have back := symSq_win (invOp_lt ho) win
    rwa [symSq_inv ho,symSq_inv ho,symSq_inv ho] at back
  · exact .inr fail

theorem upper_or_obstacle {n : ℕ} {k r : ℤ} (board : Board n k r) :
    (a n : ℤ) ≤ 2*n-3-((n/2:ℕ):ℤ) ∨ Obstacle n k r := by
  by_cases ob : Obstacle n k r
  · exact .inr ob
  left
  let m := (3*k+r-1).toNat
  have ha : a n ≤ m := by
    unfold a
    apply csSup_le'
    rintro j ⟨w,q,b,h,minimal⟩
    exact minimal.2 ((initial_walk (m := m) board h (by unfold m;omega)).resolve_right ob)
  obtain ⟨hn,size,hr⟩ := board
  unfold m at ha
  omega

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.S_oeis_a225551 OMA.KQK.LowerSec2

def follow (w b : ℤ) := if w < b then w+1 else if b < w then w-1 else w

lemma follow_ok {n : ℕ} {w b : ℤ} (hw : 0 ≤ w ∧ w < n) (hb : 0 ≤ b ∧ b < n) :
    (0 ≤ follow w b ∧ follow w b < n) ∧ |w-follow w b| ≤ 1 := by
  rw [abs_le]
  unfold follow
  split_ifs <;> omega

/-- The exact advance before the first obstruction. Afterwards a large gap
guarantees at most one lost step and locates the queen behind the next step. -/
def Track (used : Bool) (t s w b q : ℤ) : Prop :=
  s-t ≤ w ∧ w ≤ s+t ∧
  if used then
    (w+3 ≤ b → s+t-1 ≤ w ∧ q ≤ w+1) ∧ (b+3 ≤ w → w ≤ s-t+1 ∧ w-1 ≤ q)
  else
    (w+3 ≤ b → w = s+t) ∧ (b+3 ≤ w → w = s-t)

lemma track_follow {used : Bool} {t s w b q r : ℤ}
    (h : Track used t s w b q) (hr : |b-r| ≤ 1) :
    Track used (t+1) s (follow w b) r q ∧
    (used = true → (follow w b + 4 ≤ r ∨ r+4 ≤ follow w b) →
       follow (follow w b) r ≠ q) := by
  rw [abs_le] at hr
  cases used <;> simp only [Track,Bool.false_eq_true,if_false,if_true,false_implies,and_true] at h ⊢ <;>
    unfold follow <;> split_ifs <;> omega

lemma track_skip {t s w b q r u : ℤ} (h : Track false t s w b q)
    (hr : |b-r| ≤ 1) (hq : follow w b = q)
    (step : u = follow w b ∨ (u = w ∧ (w+7 ≤ b ∨ b+7 ≤ w))) :
    Track true (t+1) s u r q := by
  rw [abs_le] at hr
  simp only [Track,Bool.false_eq_true,if_false,if_true] at h ⊢
  unfold follow at hq step
  split_ifs at hq step <;> omega

lemma track_gap {used : Bool} {t s w b q : ℤ} (h : Track used t s w b q) :
    (w+3 ≤ b → w = s+t ∨ w = s+t-1) ∧ (b+3 ≤ w → w = s-t ∨ w = s-t+1) := by
  cases used <;> simp only [Track,Bool.false_eq_true,if_false,if_true] at h <;> omega

lemma aim_clear {w q b : V} (h : ¬ Attacked w q b)
    (hx : follow w.1 b.1 = q.1) (hy : follow w.2 b.2 = q.2)
    (hd : 6 ≤ cheb w b) : w.1 ≠ b.1 ∧ w.2 ≠ b.2 := by
  by_contra eq
  apply h
  have axis : w.1 = b.1 ∨ w.2 = b.2 := by tauto
  have g : w.1+6 ≤ b.1 ∨ b.1+6 ≤ w.1 ∨ w.2+6 ≤ b.2 ∨ b.2+6 ≤ w.2 := by
    unfold cheb at hd;split at hd <;> omega
  apply attacked_of_onLine_noblock
  · simp only [Ne,Prod.ext_iff]; unfold follow at hx hy; split_ifs at hx hy <;> omega
  · simp only [onLine,Bool.or_eq_true,beq_iff_eq]
    unfold follow at hx hy; split_ifs at hx hy <;> omega
  · intro j hj _
    simp only [Ne,Prod.ext_iff]
    unfold follow at hx hy
    split_ifs at hx hy ⊢ <;> omega

def Trail (t w q b : ℤ) : Prop := |w-q| ≤ t-1 ∨ (q = follow w b ∧ 6 ≤ |w-b|)

lemma trail_step {t w q b : ℤ} (h : Trail t w q b) (ht : 0 ≤ t) :
    |follow w b - q| ≤ t := by
  unfold Trail follow at h
  unfold follow
  simp only [abs_le] at h ⊢
  split_ifs at h ⊢ <;> omega

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.S_oeis_a225551 OMA.KQK.LowerSec2

def aim (w b : V) : V := (follow w.1 b.1,follow w.2 b.2)

def Bypass (t : ℤ) (s w q b : V) :=
  s.1+1 = s.2 → q.1 = q.2 → q.1 ≤ s.2 → w.1+3 ≤ b.1 → w.1 = s.1+t

lemma bypass_step {t : ℤ} {s w q b r : V} (ok : Bypass t s w q b)
    (rx : |b.1-r.1| ≤ 1) {u : V} (hx : u.1 = follow w.1 b.1) :
    Bypass (t+1) s u q r := by
  intro a d l g
  have h := ok a d l
  rw [abs_le] at rx
  unfold follow at hx
  split_ifs at hx <;> omega

structure Chase (t : ℤ) (s w q b : V) (used : Bool) : Prop where
  x : Track used t s.1 w.1 b.1 q.1
  y : Track used t s.2 w.2 b.2 q.2
  bypass : Bypass t s w q b
  clear : used = true → 7 ≤ cheb w b → (¬ Attacked w q b) → aim w b ≠ q
  trail : used = true → 1 ≤ t ∧ Trail t w.1 q.1 b.1 ∧ Trail t w.2 q.2 b.2 ∧
    (t = 1 → 6 ≤ cheb w b)

lemma chase_zero (s q b : V) : Chase 0 s s q b false := by
  constructor <;> simp [Track,Bypass]

lemma skip_bypass {t : ℤ} {s w q b : V}
    (ch : Chase t s w q b false) (ht : 0 ≤ t) (g : w.1+7 ≤ b.1 ∨ b.1+7 ≤ w.1)
    (eqx : follow w.1 b.1 = q.1) (eqy : follow w.2 b.2 = q.2)
    (ny : w.2 ≠ b.2) {r : V} (rx : |b.1-r.1| ≤ 1) {v : ℤ} :
    Bypass (t+1) s (w.1,v) q r := by
  intro a d l p
  change w.1+3 ≤ r.1 at p
  have x := ch.x
  have y := ch.y
  simp only [Track,Bool.false_eq_true,if_false] at x y
  rw [abs_le] at rx
  unfold follow at eqx eqy
  split_ifs at eqx eqy <;> omega

lemma chase_step {n : ℕ} {t : ℤ} {s w q b : V} {used : Bool}
    (hn : 18 ≤ n) (h : Start n w q b) (ch : Chase t s w q b used)
    (ht : 0 ≤ t) (hd : 7 ≤ cheb w b) :
    ∃ u, OnBoard n u ∧ KAdj w u ∧ u ≠ q ∧
      ∀ r, KAdj b r → ∃ used', Chase (t+1) s u q r used' := by
  have na := h.2.2.2.2.2.2.2
  obtain ⟨⟨x,x',y,y'⟩,_,⟨i,i',j,j'⟩,_⟩ := h
  obtain ⟨⟨l,u⟩,fx⟩ := follow_ok (n := n) ⟨x,x'⟩ ⟨i,i'⟩
  obtain ⟨⟨d,v⟩,fy⟩ := follow_ok (n := n) ⟨y,y'⟩ ⟨j,j'⟩
  by_cases eq : aim w b = q
  · have unused : used = false := Bool.eq_false_iff.mpr (fun e => ch.clear e hd na eq)
    subst used
    have eqx : follow w.1 b.1 = q.1 := congrArg Prod.fst eq
    have eqy : follow w.2 b.2 = q.2 := congrArg Prod.snd eq
    obtain ⟨nx,ny⟩ := aim_clear na eqx eqy (by omega)
    have mx : w.1 ≠ follow w.1 b.1 := by unfold follow;split_ifs <;> omega
    have my : w.2 ≠ follow w.2 b.2 := by unfold follow;split_ifs <;> omega
    by_cases g : w.1+7 ≤ b.1 ∨ b.1+7 ≤ w.1
    · refine ⟨(w.1,follow w.2 b.2),⟨x,x',d,v⟩,⟨fun e => my (congrArg Prod.snd e),by simp,fy⟩,
        fun e => mx ((congrArg Prod.fst e).trans eqx.symm),?_⟩
      rintro r ⟨_,rx,ry⟩
      refine ⟨true,track_skip ch.x rx eqx (.inr ⟨rfl,g⟩),track_skip ch.y ry eqy (.inl rfl),
        skip_bypass ch ht g eqx eqy ny rx,?_,?_⟩
      · intro _ far ok e
        have h1 := congrArg Prod.fst e
        have h2 := congrArg Prod.snd e
        have ne := (aim_clear ok h1 h2 (by omega)).2
        simp only [aim] at h2
        simp only at ne
        unfold follow at h2 ne eqy
        split_ifs at h2 ne eqy <;> omega
      · intro _
        rw [abs_le] at rx
        refine ⟨by omega,.inr ⟨?_,?_⟩,.inl ?_,?_⟩
        · simp only; unfold follow at eqx ⊢;split_ifs at eqx ⊢ <;> omega
        · simp only [abs_eq_max_neg]; omega
        · simp [eqy]; omega
        · unfold cheb; simp only; split <;> omega
    · have a : w.2+7 ≤ b.2 ∨ b.2+7 ≤ w.2 := by unfold cheb at hd; split at hd <;> omega
      refine ⟨(follow w.1 b.1,w.2),⟨l,u,y,y'⟩,⟨fun e => mx (congrArg Prod.fst e),fx,by simp⟩,
        fun e => my ((congrArg Prod.snd e).trans eqy.symm),?_⟩
      rintro r ⟨_,rx,ry⟩
      refine ⟨true,track_skip ch.x rx eqx (.inl rfl),track_skip ch.y ry eqy (.inr ⟨rfl,a⟩),
        bypass_step ch.bypass rx rfl,?_,?_⟩
      · intro _ far ok e
        have h1 := congrArg Prod.fst e
        have h2 := congrArg Prod.snd e
        have ne := (aim_clear ok h1 h2 (by omega)).1
        simp only [aim] at h1
        simp only at ne
        unfold follow at h1 ne eqx
        split_ifs at h1 ne eqx <;> omega
      · intro _
        rw [abs_le] at ry
        refine ⟨by omega,.inl ?_,.inr ⟨?_,?_⟩,?_⟩
        · simp [eqx]; omega
        · simp only; unfold follow at eqy ⊢;split_ifs at eqy ⊢ <;> omega
        · simp only [abs_eq_max_neg]; omega
        · unfold cheb; simp only; split <;> omega
  · refine ⟨aim w b,⟨l,u,d,v⟩,⟨?_,fx,fy⟩,eq,?_⟩
    · intro e
      have ex : w.1 = follow w.1 b.1 := congrArg Prod.fst e
      have ey : w.2 = follow w.2 b.2 := congrArg Prod.snd e
      unfold follow at ex ey
      unfold cheb at hd
      split_ifs at ex ey hd <;> omega
    · rintro r ⟨_,rx,ry⟩
      obtain ⟨ax,nx⟩ := track_follow ch.x rx
      obtain ⟨ay,ny⟩ := track_follow ch.y ry
      refine ⟨used,ax,ay,bypass_step ch.bypass rx rfl,?_,?_⟩
      rotate_left
      · intro us
        obtain ⟨a,b,c,_⟩ := ch.trail us
        exact ⟨by omega,.inl (by simpa [aim] using trail_step b ht),.inl (by simpa [aim] using trail_step c ht),fun e => by omega⟩
      intro us g _ e
      have eqx := congrArg Prod.fst e
      have eqy := congrArg Prod.snd e
      dsimp only [aim,cheb] at g eqx eqy
      by_cases big : follow w.1 b.1 + 4 ≤ r.1 ∨ r.1+4 ≤ follow w.1 b.1
      · exact nx us big eqx
      exact ny us (by split at g <;> omega) eqy

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.S_oeis_a225551 OMA.KQK.LowerSec2

lemma center_shape {k r a b x : ℤ} {q : V}
    (p : Route k r a b x q) (c : Center r a x) :
    b = 0 ∧ (a = 0 ∨ (a = 1 ∧ q.1 = q.2 ∧ q.1 ≤ k)) := by
  obtain ⟨⟨hb,hba,_⟩,mode⟩ := p
  rcases c with e | ⟨e,f,g⟩
  · exact ⟨by omega,.inl e⟩
  rcases mode with h|⟨_,⟨h,_⟩|⟨_,h,j,_,hj,rfl⟩⟩
  · omega
  · omega
  exact ⟨by omega,.inr ⟨e,rfl,by dsimp [mark];omega⟩⟩

lemma chase_edge {n : ℕ} {k r a b x t : ℤ} {w q z : V} {used : Bool}
    (board : Board n k r) (p : Route k r a b x q) (c : Center r a x)
    (ch : Chase t (place k a b) w q z used) (hb : OnBoard n z) (hd : 5 ≤ cheb w z) :
    eT n z + t + cheb w z ≤ k+r+1 := by
  have hr := board.parity
  have size := board.size
  obtain ⟨rfl,ha⟩ := center_shape p c
  have hx := track_gap ch.x
  have hy := track_gap ch.y
  have special : w.1+3 ≤ z.1 → k+t-1 ≤ w.1 := by
    intro g
    rcases ha with e|⟨e,h1,h2⟩
    · simp only [place] at hx
      omega
    · have eq := ch.bypass (by simp [place,e]) h1 (by simpa [place] using h2) g
      simp only [place] at eq
      omega
  simp only [place] at hx hy
  have a01 : a = 0 ∨ a = 1 := ha.imp_right And.left
  obtain ⟨_,left,right,down,up⟩ := eT_facts hb
  clear ha
  have ex : (w.1+3 ≤ z.1 → eT n z + t + (z.1-w.1) ≤ k+r+1) ∧
      (z.1+3 ≤ w.1 → eT n z + t + (w.1-z.1) ≤ k+r+1) := by
    constructor
    · intro g; have := special g; omega
    · intro g; have := hx.2 g; omega
  have ey : (w.2+3 ≤ z.2 → eT n z + t + (z.2-w.2) ≤ k+r+1) ∧
      (z.2+3 ≤ w.2 → eT n z + t + (w.2-z.2) ≤ k+r+1) := by
    constructor
    · intro g; have := hy.1 g; omega
    · intro g; have := hy.2 g; omega
  clear hx hy special
  unfold cheb at hd ⊢
  split_ifs at hd ⊢
  · rcases le_total w.1 z.1 with g|g
    · have := ex.1 (by omega); omega
    · have := ex.2 (by omega); omega
  · rcases le_total w.2 z.2 with g|g
    · have := ey.1 (by omega); omega
    · have := ey.2 (by omega); omega

lemma gap_two {w b u z : V} (hu : KAdj w u) (hz : KAdj b z) :
    cheb w b ≤ cheb u z + 2 := by
  obtain ⟨_,x,y⟩ := hu
  obtain ⟨_,i,j⟩ := hz
  rw [abs_le] at x y i j
  unfold cheb
  split_ifs <;> omega

/-- The remaining entry problem has bounded king offsets and chase time.
The board size and the queen coordinates are still unbounded. -/
def Miss (n : ℕ) (k r : ℤ) : Prop :=
  ∃ (m : ℕ) (a b x t : ℤ) (w q z : V) (used : Bool),
    Route k r a b x q ∧ 2*k+r-1+a-x-t ≤ m ∧ Start n w q z ∧ ¬ Win n m w q z ∧
    Chase t (place k a b) w q z used ∧ 0 ≤ t ∧ t ≤ 9 ∧ a ≤ 5 ∧ cheb w z ≤ 6 ∧
    ((t = 0 ∧ cheb w z ≤ 2) ∨ (Center r a x ∧ (t = 0 ∨ 5 ≤ cheb w z)))

lemma chase_to_entry {n m : ℕ} {k r a b x t : ℤ} {w q z : V} {used : Bool}
    (board : Board n k r) (p : Route k r a b x q) (c : Center r a x)
    (ch : Chase t (place k a b) w q z used) (ht : 0 ≤ t) (hd : t = 0 ∨ 5 ≤ cheb w z)
    (h : Start n w q z) (budget : 2*k+r-1+a-x-t ≤ m) (fail : ¬ Win n m w q z) :
    Miss n k r := by
  induction m using Nat.strong_induction_on generalizing t w z used with
  | h m ih =>
    have hn := board.large
    have hr := board.parity
    have size := board.size
    have hx : x = 0 ∨ x = 1 := p.mode.imp_right And.left
    have ha := p.bounds
    have he := (eT_facts h.2.2.1).1
    by_cases near : cheb w z ≤ 6
    · have tt : t ≤ 9 := by
        by_contra! late
        have d : 5 ≤ cheb w z := by omega
        have bound := chase_edge board p c ch h.2.2.1 d
        by_cases short : cheb w z ≤ 5
        · exact fail (any_five hn h (dist_iff.mp short) (by omega))
        exact fail (any_six hn h (dist_iff.mp near) (by omega))
      exact ⟨m,a,b,x,t,w,q,z,used,p,budget,h,fail,ch,ht,tt,
        by unfold Center at c;omega,near,.inr ⟨c,hd⟩⟩
    have far : 7 ≤ cheb w z := by omega
    have bound := chase_edge board p c ch h.2.2.1 (by omega)
    obtain ⟨u,hu,adj,ne,next⟩ := chase_step hn h ch ht far
    by_contra miss
    apply fail
    apply king_walk hn h hu adj ne (by omega) (.inr (by omega)) (by omega)
    intro z' step start
    obtain ⟨used',ch'⟩ := next z' step
    have g := gap_two adj step
    by_contra loss
    exact miss (ih (m-1) (by omega) ch' (by omega) (.inr (by omega)) start (by omega) loss)

theorem upper_or_miss {n : ℕ} {k r : ℤ} (board : Board n k r) :
    (a n : ℤ) ≤ 2*n-3-((n/2:ℕ):ℤ) ∨ Miss n k r := by
  rcases upper_or_obstacle board with win|⟨m,a,b,x,q,z,p,budget,h,fail,stop⟩
  · exact .inl win
  right
  rcases stop with ⟨lo,small⟩|c
  · exact ⟨m,a,b,x,0,place k a b,q,z,false,p,by simpa using budget,h,fail,
      chase_zero _ _ _,le_rfl,by decide,small,by omega,.inl ⟨rfl,lo⟩⟩
  exact chase_to_entry board p c (chase_zero _ _ _) le_rfl (.inl rfl) h (by simpa using budget) fail

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.S_oeis_a225551 OMA.KQK.LowerSec2

def reach (l o : ℕ) := min 7 (max 3 (l-o))

def frontMask (l : ℕ) (c : UC.Code) :=
  (region 7 c ||| bandRegion 7 c) &&&
    (_root_.UF.FULL ^^^ _root_.UF.box 6 12 6 12) &&&
    _root_.UF.box (9-reach l c.oR) (9+reach l c.oL) (9-reach l c.oU) (9+reach l c.oD)

def fee (l e : ℕ) : ℕ := if l = 4 ∧ e < 2 then 1 else 0

def frontOK (t : Layers) (l i : ℕ) : Bool :=
  let c := UC.codes.getD i default
  let v := frontMask l c
  v &&& KU.lget (t (2*l+4+fee l c.E+2*c.E)) i == v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem scanFront : ∀ l < 11, 4 ≤ l → ∀ i < 247, frontOK KU.atLayer l i = true := by
  decide +kernel

def Facing (n : ℕ) (u : ℤ) (w z : V) : Prop :=
  (z.1+4 ≤ w.1 → w.1 ≤ u) ∧ (w.1+4 ≤ z.1 → (n:ℤ)-1-w.1 ≤ u) ∧
  (z.2+4 ≤ w.2 → w.2 ≤ u) ∧ (w.2+4 ≤ z.2 → (n:ℤ)-1-w.2 ≤ u)

lemma reach_bound {u e x s : ℤ} {o l : ℕ}
    (bound : x ≤ 7) (face : 4 ≤ x → x+s ≤ u)
    (off : (o:ℤ) = min (s-e) 3) (hl : (l:ℤ) = min 10 (u-e)) :
    x ≤ reach l o := by unfold reach; omega

lemma front_bit {n : ℕ} {w q z : V} {c : UC.Code} {l : ℕ} {u : ℤ}
    (h : Start n w q z) (hc : unpackCode c = code n z)
    (hw : Small 7 (w-z)) (lo : ¬ Small 3 (w-z)) (hq : Small 8 (q-z) ∨ Band (q-z))
    (face : Facing n u w z) (hl : (l:ℤ) = min 10 (u-eT n z)) :
    (frontMask l c).testBit (squareBit (w-z) (q-z)) = true := by
  have hp : Small 8 (w-z) := by unfold Small at hw ⊢; omega
  have h10 : l ≤ 10 := by omega
  rw [frontMask,Nat.testBit_and,Nat.testBit_and,Nat.testBit_or,
    Bool.and_eq_true,Bool.and_eq_true,Bool.or_eq_true]
  refine ⟨⟨hq.imp (region_start (d:=7) h hc (by decide) hw)
    (band_start (d:=7) h hc (by decide) hw),?_⟩,?_⟩
  · have ht : squareBit (w-z) (q-z) < 138624 := by
      have := (gi_small hp).1
      have := (slot_spec (q-z)).1
      unfold squareBit
      omega
    rw [Nat.testBit_xor,_root_.UF.FULL,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
      decide_eq_true ht, Bool.true_xor]
    suffices (_root_.UF.box 6 12 6 12).testBit (squareBit (w-z) (q-z)) = false by simp [this]
    apply Bool.eq_false_iff.mpr
    intro eq
    have := (box_at hp (by decide) (by decide)).mp eq
    unfold Small at lo
    omega
  · apply (box_at hp (by omega) (by unfold reach;omega)).mpr
    obtain ⟨a,b,d,f⟩ := face
    simp only [unpackCode,code,Code.mk.injEq] at hc
    simp only [Small,Prod.fst_sub,Prod.snd_sub] at hw ⊢
    have A := reach_bound (x:=w.1-z.1) (by omega) (fun hx => by have := a (by omega);omega) hc.2.1 hl
    have B := reach_bound (x:=z.1-w.1) (by omega) (fun hx => by have := b (by omega);omega) hc.2.2.1 hl
    have D := reach_bound (x:=w.2-z.2) (by omega) (fun hx => by have := d (by omega);omega) hc.2.2.2.1 hl
    have F := reach_bound (x:=z.2-w.2) (by omega) (fun hx => by have := f (by omega);omega) hc.2.2.2.2 hl
    omega


theorem front_win {n m : ℕ} {w q z : V} {u : ℤ}
    (hn : 18 ≤ n) (h : Start n w q z)
    (hw : Small 7 (w-z)) (lo : ¬ Small 3 (w-z)) (hq : Small 8 (q-z) ∨ Band (q-z))
    (face : Facing n u w z) (h4 : eT n z + 4 ≤ u)
    (safe : eT n z + 5 ≤ u ∨ 2 ≤ eT n z ∨ 2*u-1 ≤ m)
    (budget : 2*u-2 ≤ m) : Win n m w q z := by
  let l := min 10 (u-eT n z).toNat
  have hl : (l:ℤ) = min 10 (u-eT n z) := by unfold l; omega
  obtain ⟨i,hi,hc⟩ := real_coverage hn h.2.2.1
  have hit := front_bit h hc hw lo hq face hl
  have e := scanFront l (by omega) (by omega) i (by rwa [code_count] at hi)
  have he := congrArg Code.E hc
  simp only [unpackCode,code] at he
  simp only [frontOK,beq_iff_eq] at e
  have hfee : fee l (UC.codes.getD i default).E ≤ 1 ∧
      (fee l (UC.codes.getD i default).E = 0 ∨ (l = 4 ∧ eT n z < 2)) := by
    generalize (UC.codes.getD i default).E = E at he ⊢
    by_cases bad : l = 4 ∧ E < 2
    · rw [fee,if_pos bad];omega
    rw [fee,if_neg bad];omega
  rw [← e,Nat.testBit_and,Bool.and_eq_true] at hit
  apply table_win hn h.2.2.1 h.1 h.2.1 h.2.2.2.2.1
    (at_of_bit (t:=KU.atLayer) (j:=2*l+4+fee l (UC.codes.getD i default).E) h (by unfold Small at hw ⊢;omega)
      hi hc (by omega) (by omega) hit.2)
  omega

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.S_oeis_a225551 OMA.KQK.LowerSec2

def Toward (n : ℕ) (u : ℤ) (w z : V) : Prop :=
  (z.1+3 ≤ w.1 → w.1 ≤ u) ∧ (w.1+3 ≤ z.1 → (n:ℤ)-1-w.1 ≤ u) ∧
  (z.2+3 ≤ w.2 → w.2 ≤ u) ∧ (w.2+3 ≤ z.2 → (n:ℤ)-1-w.2 ≤ u)

lemma toward_edge {n : ℕ} {w z : V} {u : ℤ} (h : Toward n u w z) (hd : 5 ≤ cheb w z) :
    eT n z + 5 ≤ u := by
  unfold Toward at h
  unfold cheb at hd
  unfold eT
  split at hd <;> omega

lemma toward_step {n : ℕ} {w b r : V} {u v : ℤ} (h : Toward n u w b)
    (rx : |b.1-r.1| ≤ 1) (ry : |b.2-r.2| ≤ 1) (le : u ≤ v) :
    Facing n v w r := by
  rw [abs_le] at rx ry
  unfold Toward at h
  unfold Facing
  omega

theorem finish_toward {n m : ℕ} {w q b : V} {u : ℤ}
    (hn : 18 ≤ n) (h : Start n w q b) (lo : 5 ≤ cheb w b) (hi : cheb w b ≤ 6)
    (toward : Toward n u w b) (budget : 2*u-2 ≤ m)
    (extra : ¬ Small 8 (q-b) → 2*u-1 ≤ m ∧ 10 ≤ m) :
    Win n m w q b := by
  have hp : Small 6 (w-b) := dist_iff.mp hi
  have low : ¬ Small 3 (w-b) := fun hs => by have := dist_iff.mpr hs; omega
  have edge := toward_edge toward lo
  by_cases hq : Small 8 (q-b) ∨ Band (q-b)
  · exact front_win hn h (by unfold Small at hp ⊢;omega) low hq
      (toward_step (r:=b) toward (by simp) (by simp) le_rfl) (by omega) (.inl edge) budget
  push Not at hq
  obtain ⟨cost,m10⟩ := extra hq.1
  have hb := h.2.2.1
  obtain ⟨v,ha,mov,hv,ne⟩ := align_move h (by unfold Small at hp ⊢; omega) hq.1 hq.2
  cases m with
  | zero => omega
  | succ m =>
    refine ⟨w,v,mov,live_aligned hn hb h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 ha,?_⟩
    intro r hr
    have adj := hr.2.1
    obtain ⟨_,x,y⟩ := adj
    rw [abs_le] at x y
    have nc : r ≠ v := by
      intro e
      subst r
      unfold Aligned at ha
      omega
    have bv : Band (v-r) := by
      unfold Aligned at ha
      simp only [Band,Prod.fst_sub,Prod.snd_sub]; omega
    have step : eT n r ≤ eT n b + 1 := by unfold eT;omega
    have low' : ¬ Small 3 (w-r) := by
      intro hs
      have := dist_iff.mpr hs
      unfold cheb at this lo
      split_ifs at this lo <;> omega
    exact ⟨nc,front_win hn (reply_start h.1 hv ne hr nc) (shift_small hp hr.2.1) low' (.inr bv)
      (toward_step toward (abs_le.mpr x) (abs_le.mpr y) (le_refl u))
      (by omega) (by omega) (by omega)⟩

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.S_oeis_a225551 OMA.KQK.LowerSec2

def tightOK (t : Layers) (l i : ℕ) : Bool :=
  let c := UC.codes.getD i default
  let v := frontMask l c &&& region 6 c &&& (_root_.UF.FULL ^^^ _root_.UF.box 5 13 5 13)
  c.E < 2 || (v &&& KU.lget (t (l+8+2*c.E)) i == v)

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem scanTight : ∀ l < 7, 5 ≤ l → ∀ i < 247, tightOK KU.atLayer l i = true := by
  decide +kernel

lemma tight_win {n m : ℕ} {w q z : V} {u : ℤ}
    (hn : 18 ≤ n) (h : Start n w q z) (lo : 5 ≤ cheb w z) (hi : cheb w z ≤ 6)
    (hq : Small 8 (q-z)) (to' : Toward n u w z) (up : u ≤ eT n z + 6)
    (he : 2 ≤ eT n z) (budget : u+eT n z+2 ≤ m) : Win n m w q z := by
  let l := (u-eT n z).toNat
  have down := toward_edge to' lo
  have hl : (l:ℤ) = u-eT n z := by unfold l;omega
  have hp : Small 6 (w-z) := dist_iff.mp hi
  have hp8 : Small 8 (w-z) := by unfold Small at hp ⊢; omega
  have low : ¬ Small 3 (w-z) := fun hs => by have := dist_iff.mpr hs; omega
  obtain ⟨i,hi',hc⟩ := real_coverage hn h.2.2.1
  have hit := front_bit (l:=l) h hc (by unfold Small at hp ⊢;omega) low (.inl hq)
    (toward_step (r:=z) to' (by simp) (by simp) le_rfl) (by omega)
  have outside : (_root_.UF.FULL ^^^ _root_.UF.box 5 13 5 13).testBit (squareBit (w-z) (q-z)) = true := by
    have ht : squareBit (w-z) (q-z) < 138624 := by
      have := (gi_small hp8).1
      have := (slot_spec (q-z)).1
      unfold squareBit
      omega
    have f : (_root_.UF.box 5 13 5 13).testBit (squareBit (w-z) (q-z)) = false := by
      apply Bool.eq_false_iff.mpr
      intro eq
      have := (box_at hp8 (by decide) (by decide)).mp eq
      have bad : Small 4 (w-z) := by unfold Small;omega
      have := dist_iff.mpr bad
      omega
    rw [Nat.testBit_xor,_root_.UF.FULL,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
      decide_eq_true ht,f];rfl
  have e := scanTight l (by omega) (by omega) i (by rwa [code_count] at hi')
  have eq := congrArg Code.E hc
  simp only [unpackCode,code] at eq
  simp only [tightOK,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at e
  rcases e with bad|e
  · omega
  have bit := congrArg (fun v : ℕ => v.testBit (squareBit (w-z) (q-z))) e
  simp only [Nat.testBit_and,hit,region_start (d:=6) h hc (by decide) hp hq,outside,
    Bool.true_and] at bit
  apply table_win hn h.2.2.1 h.1 h.2.1 h.2.2.2.2.1
    (at_of_bit (t:=KU.atLayer) (j:=l+8) h hp8 hi' hc (by omega) (by omega) bit)
  omega

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.S_oeis_a225551 OMA.KQK.LowerSec2

def slack (used : Bool) : ℤ := if used then 1 else 0

lemma track_limits {used : Bool} {t s w b q : ℤ} (h : Track used t s w b q) :
    (w+3 ≤ b → s+t-slack used ≤ w) ∧ (b+3 ≤ w → w ≤ s-t+slack used) := by
  cases used <;> simp only [Track,slack,Bool.false_eq_true,if_true,if_false] at h ⊢ <;> omega

lemma chase_toward {n : ℕ} {k r a b x t : ℤ} {w q z : V} {used : Bool}
    (board : Board n k r) (p : Route k r a b x q) (c : Center r a x)
    (ch : Chase t (place k a b) w q z used) :
    Toward n (k+max r a+slack used-t) w z := by
  have hr := board.parity
  have size := board.size
  obtain ⟨rfl,ha⟩ := center_shape p c
  have hx := track_limits ch.x
  have hy := track_limits ch.y
  simp only [place] at hx hy
  have ns : 0 ≤ slack used := by unfold slack;split <;> omega
  unfold Toward
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · have := hx.2 h; omega
  · rcases ha with e|⟨e,h1,h2⟩
    · have := hx.1 h; omega
    · have eq := ch.bypass (by simp [place,e]) h1 (by simpa [place] using h2) h
      simp only [place] at eq
      unfold Center at c
      omega
  · have := hy.2 h; omega
  · have := hy.1 h; omega

lemma trail_close {w q z t : ℤ} (h : Trail t w q z) (ht : t ≤ 3)
    (hl : -6 ≤ w-z) (hr : w-z ≤ 6) : -8 ≤ q-z ∧ q-z ≤ 8 := by
  rcases h with near|⟨e,_⟩
  · rw [abs_le] at near; omega
  unfold follow at e
  split_ifs at e <;> omega

lemma used_close {t : ℤ} {s w q z : V} (ch : Chase t s w q z true) (ht : t ≤ 3)
    (hi : cheb w z ≤ 6) : Small 8 (q-z) := by
  have hp := dist_iff.mp hi
  obtain ⟨_,x,y,_⟩ := ch.trail rfl
  simp only [Small,Prod.fst_sub,Prod.snd_sub] at hp ⊢
  exact ⟨(trail_close x ht hp.1 hp.2.1).1,(trail_close x ht hp.1 hp.2.1).2,
    trail_close y ht hp.2.2.1 hp.2.2.2⟩

lemma toward_six {n : ℕ} {w z : V} {u : ℤ} (h : Toward n u w z) (hd : 6 ≤ cheb w z) :
    eT n z + 6 ≤ u := by
  unfold Toward at h
  unfold cheb at hd
  unfold eT
  split at hd <;> omega

theorem finish_chase {n m : ℕ} {k r a b x t : ℤ} {w q z : V} {used : Bool}
    (board : Board n k r) (p : Route k r a b x q) (c : Center r a x)
    (ch : Chase t (place k a b) w q z used) (ht : 1 ≤ t)
    (lo : 5 ≤ cheb w z) (hi : cheb w z ≤ 6)
    (h : Start n w q z) (budget : 2*k+r-1+a-x-t ≤ m)
    (ok : t = 1 → x = 1 → Small 8 (q-z)) :
    Win n m w q z := by
  have hn := board.large
  have hr := board.parity
  have size := board.size
  have hx : x = 0 ∨ x = 1 := p.mode.imp_right And.left
  have to' := chase_toward board p c ch
  have edge := toward_edge to' lo
  have he := (eT_facts h.2.2.1).1
  have ha := c
  unfold Center at ha
  cases used
  · simp only [slack,Bool.false_eq_true,if_false] at to' edge
    apply finish_toward hn h lo hi to' (by omega)
    intro far
    have : t = 1 → x ≠ 1 := fun e f => far (ok e f)
    omega
  · simp only [slack,if_true] at to' edge
    by_cases late : 3 ≤ t
    · apply finish_toward hn h lo hi to' (by omega)
      intro far
      have : ¬ t ≤ 3 := fun h3 => far (used_close ch h3 hi)
      omega
    have hq := used_close ch (by omega) hi
    by_cases ample : 2 * eT n z + 10 ≤ m
    · exact close_six hn h (dist_iff.mp hi) hq ample
    have first : t = 1 → eT n z + 6 ≤ k+max r a+1-t := fun eq =>
      toward_six to' ((ch.trail rfl).2.2.2 eq)
    apply tight_win hn h lo hi hq to' <;> omega


/-- Only an initial entry or a remote queen after one move on a paid route. -/
def ShortMiss (n : ℕ) (k r : ℤ) : Prop :=
  ∃ (m : ℕ) (a b x t : ℤ) (w q z : V),
    Route k r a b x q ∧ 2*k+r-1+a-x-t ≤ m ∧ Start n w q z ∧ ¬ Win n m w q z ∧
    a ≤ 5 ∧ cheb w z ≤ 6 ∧
    ((t = 0 ∧ w = place k a b ∧ (cheb w z ≤ 2 ∨ Center r a x)) ∨
     (t = 1 ∧ x = 1 ∧ Center r a x ∧ 5 ≤ cheb w z ∧ ¬ Small 8 (q-z) ∧
      Chase 1 (place k a b) w q z false))

theorem upper_or_short {n : ℕ} {k r : ℤ} (board : Board n k r) :
    (a n : ℤ) ≤ 2*n-3-((n/2:ℕ):ℤ) ∨ ShortMiss n k r := by
  rcases upper_or_miss board with win|⟨m,a,b,x,t,w,q,z,used,p,budget,h,fail,ch,ht,_,ha,hi,stop⟩
  · exact .inl win
  right
  refine ⟨m,a,b,x,t,w,q,z,p,budget,h,fail,ha,hi,?_⟩
  by_cases early : t = 0
  · have X := ch.x
    have Y := ch.y
    unfold Track at X Y
    exact .inl ⟨early,Prod.ext (by omega) (by omega),stop.imp And.right And.left⟩
  obtain ⟨c,d⟩ := stop.resolve_left (fun h => early h.1)
  have lo := d.resolve_left early
  have bad : ¬ (t = 1 → x = 1 → Small 8 (q-z)) :=
    fun ok => fail (finish_chase board p c ch (by omega) lo hi h budget ok)
  push Not at bad
  obtain ⟨rfl,rfl,far⟩ := bad
  cases used
  · exact .inr ⟨rfl,rfl,c,lo,far,ch⟩
  exact (far (used_close ch (by decide) hi)).elim

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.S_oeis_a225551 OMA.KQK.LowerSec2

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.S_oeis_a225551 OMA.KQK.LowerSec2

lemma cut_at (v : ℕ) (p u : V) :
    (cutRow v p).testBit (slot u) = v.testBit (squareBit p u) := by
  have hs := (slot_spec u).1
  rw [cutRow,Nat.testBit_and,Nat.testBit_shiftRight,_root_.UF.ALLS,Nat.one_shiftLeft,
    Nat.testBit_two_pow_sub_one,decide_eq_true (by omega),Bool.and_true,squareBit]

lemma agrees_eq {c d : UC.Code} (h : agrees c d = true) : c = d := by
  cases c;cases d;simp [agrees] at h;obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h;rfl

def relative (k : ℤ) (b : V) : V := (b.1-k,b.2-k)

lemma depth_eq {n : ℕ} {k r : ℤ} (board : Board n k r) (b : V) :
    eT n b = k + depth0 r (relative k b) := by
  have := board.size
  simp only [depth0,relative,eT]
  omega

lemma center_eq {n : ℕ} {k r : ℤ} (board : Board n k r) {b : V} (hb : OnBoard n b) :
    unpackCode (centerCode r (relative k b) (min 3 (eT n b).toNat)) = code n b := by
  have := board.size
  have e := depth_eq board b
  have s := eT_facts hb
  simp only [centerCode,code,unpackCode,Code.mk.injEq]
  generalize depth0 r (relative k b) = d at e ⊢
  simp only [relative]
  omega

lemma grid_test {p : V} {d : ℕ} {f : V → Bool} (h : gridTest f d = true)
    (hp : Small d p) (lo : ¬ Small 1 p) : f p = true := by
  simp only [gridTest,List.all_eq_true,List.mem_range] at h
  unfold Small at hp lo
  have g := h (p.1+d).toNat (by omega) (p.2+d).toNat (by omega)
  simp only [show (((p.1+d).toNat:ℤ)-d) = p.1 by omega,show (((p.2+d).toNat:ℤ)-d) = p.2 by omega,
    Prod.mk.eta,Bool.or_eq_true,decide_eq_true_eq] at g
  exact g.resolve_left (by unfold UC.cheb;omega)

lemma local_test {n : ℕ} {k r a b x : ℤ} {q z : V} (board : Board n k r)
    (p : Route k r a b x q) (ha : a ≤ 5) (h : Start n (place k a b) q z)
    (hi : cheb (place k a b) z ≤ 6)
    (c : cheb (place k a b) z ≤ 2 ∨ Center r a x) :
    rowOK KU.atLayer r a b x (place k a b-z) (min 3 (eT n z).toNat) = true := by
  have hb := p.bounds
  have scan := scanLocal board.parity (by omega : 0 ≤ a) ha
  have hx : x = 0 ∨ x = 1 := p.mode.imp_right And.left
  simp only [localTest,List.all_eq_true,List.mem_range] at scan
  have g := scan b.toNat (by omega) x.toNat (by omega)
  rw [show (b.toNat:ℤ) = b by omega,show (x.toNat:ℤ) = x by omega,Bool.or_eq_true] at g
  have valid := g.resolve_left (by
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
    rcases p.mode with e|⟨_,⟨e,_⟩|⟨_,e,_⟩⟩ <;> omega)
  have low : ¬ Small 1 (place k a b-z) :=
    fun f => by have := dist_iff.mpr f;have := king_far.mpr ⟨h.2.2.2.2.2.1,h.2.2.2.2.2.2.1⟩;omega
  have hh := grid_test valid (p:=place k a b-z) (by
    apply dist_iff.mp;unfold Center at c;split <;> omega) low
  exact List.all_eq_true.mp hh _ (List.mem_range.mpr (by omega))

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.S_oeis_a225551 OMA.KQK.LowerSec2

lemma paid_bit {k r a b : ℤ} {q z : V} (p : Route k r a b 1 q)
    (hs : Small 8 (q-z)) (hz : Small 8 (relative k z)) :
    (paidMask r a (relative k z)).testBit (slot (q-z)) = true := by
  have aux : ∃ i, allowed r a i ∧ q = mark k i := by
    rcases p.mode with e|⟨_,⟨e,i,h,l,m⟩|⟨e,_,i,_,l,m⟩⟩
    · contradiction
    · exact ⟨i,.inl ⟨e,h,l⟩,m⟩
    · exact ⟨i,.inr ⟨e,l⟩,m⟩
  obtain ⟨i,h,rfl⟩ := aux
  rw [local_index hs,paidMask,union_iff]
  simp only [Small,relative,mark,Prod.fst_sub,Prod.snd_sub] at hs hz
  refine ⟨(i+16).toNat,List.mem_range.mpr (by omega),?_⟩
  simp only [relative,mark,Prod.fst_sub,Prod.snd_sub]
  rw [show (((i+16).toNat:ℤ)-16) = i by omega]
  have ok : UC.cheb (i-(z.1-k)) (i-(z.2-k)) ≤ 8 := by unfold UC.cheb;omega
  simp only [h,ok,and_self,if_true]
  rw [show i-(z.1-k) = k+i-z.1 by omega,show i-(z.2-k) = k+i-z.2 by omega]
  simp

lemma target_win {n m j : ℕ} {w q z : V} {c : UC.Code}
    (hn : 18 ≤ n) (h : Start n w q z) (hp : Small 8 (w-z))
    (hc : unpackCode c = code n z) (hi : indexOfCode c < 247)
    (eq : agrees (UC.codes.getD (indexOfCode c) default) c = true)
    (hj : j ≤ 26) (hw : 7 ≤ j+2*c.E)
    (hit : (targetRow KU.atLayer c (w-z) j).testBit (slot (q-z)) = true)
    (budget : 2 * eT n z + ((j:ℤ)-6) ≤ m) : Win n m w q z := by
  have ht := agrees_eq eq
  rw [targetRow,cut_at] at hit
  rw [← ht] at hc hw
  apply table_win hn h.2.2.1 h.1 h.2.1 h.2.2.2.2.1
    (at_of_bit (t:=KU.atLayer) h hp (by rwa [code_count]) hc hj hw ?_) budget
  rw [ht]
  exact hit

theorem local_or_rare {n m : ℕ} {k r a b x : ℤ} {q z : V} (board : Board n k r)
    (p : Route k r a b x q) (ha : a ≤ 5) (h : Start n (place k a b) q z)
    (hi : cheb (place k a b) z ≤ 6)
    (c : cheb (place k a b) z ≤ 2 ∨ Center r a x)
    (hs : Small 8 (q-z)) (budget : 2*k+r-1+a-x ≤ m) :
    Win n m (place k a b) q z ∨
      (rareMask r a b x (place k a b-z)).testBit (slot (q-z)) = true := by
  have test := local_test board p ha h hi c
  have hp := dist_iff.mp hi
  have he := depth_eq board z
  have hr := board.parity
  have size := board.size
  have hn := board.large
  have hb := p.bounds
  have hx : x = 0 ∨ x = 1 := p.mode.imp_right And.left
  have hz : Small 8 (relative k z) := by
    simp only [Small,relative,place,Prod.fst_sub,Prod.snd_sub] at hp ⊢
    rcases c with low|cc
    · have hl := dist_iff.mp low
      simp only [Small,place,Prod.fst_sub,Prod.snd_sub] at hl
      omega
    · unfold Center at cc;omega
  let C := centerCode r (relative k z) (min 3 (eT n z).toNat)
  let j := min 26 (r-1+a-x-2*depth0 r (relative k z)+6).toNat
  have hc : unpackCode C = code n z := center_eq board h.2.2.1
  have hp8 : Small 8 (place k a b-z) := by unfold Small at hp ⊢;omega
  have valid : (initialRow C (place k a b-z) &&& _root_.UF.LOC).testBit (slot (q-z)) = true := by
    rw [Nat.testBit_and,initialRow,cut_at,start_bit h hc hp8,Bool.true_and,local_slot,(slot_point hs).1]
  have eq : (-a-(place k a b-z).1,-b-(place k a b-z).2) = relative k z := by
    ext <;> simp only [relative,place,Prod.fst_sub,Prod.snd_sub] <;> omega
  simp only [rowOK,eq,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at test
  rcases test with bad|⟨⟨⟨idx,ag⟩,lo⟩,ok⟩
  · exact (not_lt_of_ge (min_le_min le_rfl (Int.toNat_le_toNat (show 9-r+depth0 r (relative k z) ≤ eT n z by omega))) bad).elim
  have win : (targetRow KU.atLayer C (place k a b-z) j ||| rareMask r a b x (place k a b-z)).testBit
      (slot (q-z)) = true := by
    rcases ok with all|⟨rfl,some⟩
    · rw [← all,Nat.testBit_and,Bool.and_eq_true] at valid
      exact valid.2
    · have v := paid_bit p hs hz
      have both : ((initialRow C (place k a b-z) &&& _root_.UF.LOC) &&&
          paidMask r a (relative k z)).testBit (slot (q-z)) = true := by
        rw [Nat.testBit_and,valid,v];rfl
      rw [← some,Nat.testBit_and,Bool.and_eq_true] at both
      exact both.2
  rw [Nat.testBit_or,Bool.or_eq_true] at win
  rcases win with bit|rare
  · left
    apply target_win board.large h hp8 hc idx ag (j:=j) (by unfold j;omega) lo bit
    have e : depth0 r (relative k z) ≤ 0 := by unfold depth0;omega
    unfold j
    omega
  exact .inr rare

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.S_oeis_a225551 OMA.KQK.LowerSec2

def here (k : ℤ) (w : V) : V := (k,k) + w

def centerHit (t : Layers) (r m : ℤ) (b p : V) (s E : ℕ) : Bool :=
  let e := depth0 r b
  let c := centerCode r b E
  let i := indexOfCode c
  let j := min 26 (m-2*e+6).toNat
  E < min 3 (9-r+e).toNat ||
   (UC.cheb p.1 p.2 ≤ 8 &&
   (!(initialRow c p).testBit s ||
    (i < 247 && agrees (UC.codes.getD i default) c && 7 ≤ j+2*E &&
      2*e + j ≤ m+6 && (targetRow t c p j).testBit s)))

def centerAll (t : Layers) (r m : ℤ) (b p : V) (s : ℕ) : Bool :=
  (List.range 4).all (centerHit t r m b p s)

lemma rel_here (k : ℤ) (w : V) : relative k (here k w) = w := by
  ext <;> simp [relative,here]

lemma center_win {n M : ℕ} {k r m : ℤ} {w q b : V}
    (board : Board n k r) (budget : 2*k+m ≤ M)
    (h : Start n (here k w) (here k q) (here k b))
    (hit : centerAll KU.atLayer r m b (w-b) (slot (q-b)) = true) :
    Win n M (here k w) (here k q) (here k b) := by
  let z := here k b
  let E := min 3 (eT n z).toNat
  let C := centerCode r b E
  let j := min 26 (m-2*depth0 r b+6).toNat
  have hw : here k w - here k b = w-b := add_sub_add_left_eq_sub _ _ _
  have hq : here k q - here k b = q-b := add_sub_add_left_eq_sub _ _ _
  have he := depth_eq board z
  have hc := center_eq board h.2.2.1
  rw [show relative k z = b from rel_here k b] at he
  rw [rel_here] at hc
  have hr := board.parity
  have hn := board.large
  have size := board.size
  have step := List.all_eq_true.mp hit E (List.mem_range.mpr (by unfold E;omega))
  simp only [centerHit,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at step
  rcases step with bad|⟨hp,ill|⟨⟨⟨⟨idx,ag⟩,lo⟩,bd⟩,bit⟩⟩
  · exact (not_lt_of_ge (min_le_min le_rfl (Int.toNat_le_toNat (show 9-r+depth0 r b ≤ eT n z by omega))) bad).elim
  · have hp8 : Small 8 (here k w-here k b) := by rw [hw];unfold Small;unfold UC.cheb at hp;omega
    have ok : (initialRow C (w-b)).testBit (slot (q-b)) = true := by
      rw [← hw,← hq,initialRow,cut_at];exact start_bit h hc hp8
    exact (Bool.false_ne_true (ill.symm.trans ok)).elim
  · have hp8 : Small 8 (here k w-here k b) := by rw [hw];unfold Small;unfold UC.cheb at hp;omega
    apply target_win hn h hp8 hc idx ag (j:=j) (by unfold j;omega) lo
    · rw [hw,hq];exact bit
    · change 2*depth0 r b + j ≤ m+6 at bd
      change 2*eT n z + ((j:ℤ)-6) ≤ M
      omega

def postCheck (t : Layers) (r m : ℤ) (w q b : V) (xs : List V) : Bool :=
  (List.range 8).all fun i =>
    let z := b + dir i
    xs.contains z || centerAll t r m z (w-z) (slot (q-z))

def Post (n M : ℕ) (k : ℤ) (w q b : V) : Prop :=
  ∀ z, KAdj (here k b) z → Start n (here k w) (here k q) z → Win n M (here k w) (here k q) z

theorem post_transfer {n M : ℕ} {k r m : ℤ} {w q q' b : V} {xs : List V}
    (board : Board n k r) (budget : 2*k+m ≤ M)
    (hit : postCheck KU.atLayer r m w q' b xs = true)
    (same : ∀ i < 8, slot (q'-(b+dir i)) = slot (q-(b+dir i)))
    (other : ∀ z ∈ xs, Start n (here k w) (here k q) (here k z) →
      Win n M (here k w) (here k q) (here k z)) :
    Post n M k w q b := by
  intro y adj start
  have hz : KAdj O (y-here k b) := by
    rw [← kadj_trans (here k b),show O = (0:V) from rfl,add_zero,add_sub_cancel]
    exact adj
  obtain ⟨i,hi,e⟩ := dir_coverage hz
  have hy : y = here k (b+dir i) := by rw [e];unfold here;abel
  subst y
  have test := List.all_eq_true.mp hit i (List.mem_range.mpr hi)
  simp only [Bool.or_eq_true] at test
  rcases test with mem|good
  · exact other _ (by simpa using mem) start
  rw [same i hi] at good
  exact center_win board budget start good

theorem post_win {n M : ℕ} {k r m : ℤ} {w q b : V} {xs : List V}
    (board : Board n k r) (budget : 2*k+m ≤ M)
    (hit : postCheck KU.atLayer r m w q b xs = true)
    (other : ∀ z ∈ xs, Start n (here k w) (here k q) (here k z) →
      Win n M (here k w) (here k q) (here k z)) :
    Post n M k w q b := post_transfer board budget hit (fun _ _ => rfl) other

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.S_oeis_a225551 OMA.KQK.LowerSec2

def line (m : ℤ) (w q b : V) (xs : List V) :=
  postCheck KU.atLayer 1 m w q b xs

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem line1 : ∀ j < 10, 4 ≤ j →
    line (-1) (1,-1) (0,-((j:ℕ):ℤ)) (2,1) [(2,2)] = true := by decide +kernel
theorem line2 : line (-2) (1,-1) (0,2) (2,2) [(2,3),(3,3)] = true := by decide +kernel
theorem line3 : line (-3) (2,0) (0,2) (2,3) [(3,3),(3,4),(1,4)] = true ∧
    line (-3) (2,0) (0,2) (3,3) [(3,4),(2,3)] = true := by decide +kernel
theorem line4 : line (-4) (3,1) (0,2) (3,3) [(2,3)] = true ∧
    line (-4) (3,1) (0,2) (3,4) [(3,3),(2,3)] = true ∧
    line (-4) (3,1) (0,2) (1,4) [(2,3)] = true ∧
    line (-4) (3,1) (0,2) (2,3) [(3,3)] = true := by decide +kernel
theorem line5 : line (-5) (4,2) (0,2) (2,3) [] = true ∧
    line (-5) (3,1) (2,2) (3,3) [] = true := by decide +kernel
theorem lineDiagonal : ∀ j < 12, 5 ≤ j →
    line 0 (-1,-1) ((j:ℕ),1) (1,0) [] = true := by decide +kernel
end

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.S_oeis_a225551 OMA.KQK.LowerSec2

lemma inner_here {n : ℕ} {k r : ℤ} {w : V} (board : Board n k r) (h : Small 6 w) :
    OnBoard n (here k w) ∧ Interior n (here k w) := by
  have hr := board.parity
  have hn := board.large
  have size := board.size
  simp only [OnBoard,Interior,here,Prod.fst_add,Prod.snd_add,Small] at h ⊢
  omega

lemma here_cheb (k : ℤ) (w b : V) : cheb (here k w) (here k b) = cheb w b := by
  simp [here,cheb]

lemma play_king {n M : ℕ} {k r : ℤ} {w q b u : V} (board : Board n k r)
    (h : Start n (here k w) (here k q) (here k b))
    (pos : Small 6 u) (inside : Small 6 b) (move : KAdj w u) (ne : u ≠ q)
    (safe : 2 ≤ cheb u b) (cost : cheb w b ≤ M)
    (next : Post n M k u q b) :
    Win n (M+1) (here k w) (here k q) (here k b) := by
  have hu := (inner_here board pos).1
  have gap : 2 ≤ cheb (here k u) (here k b) := by rwa [here_cheb]
  have diff : here k u ≠ here k q := fun e => ne (add_left_cancel e)
  rcases live_or_corner (m:=M+1) board.large h hu gap (.inl (inner_here board inside).2)
      (by rw [here_cheb];omega) with win|live
  · exact win
  refine ⟨here k u,here k q,.inl ⟨rfl,hu,(kadj_trans _ _ _).mpr move,diff,king_far.mp gap⟩,.inr live,?_⟩
  intro z hz
  have nc : z ≠ here k q := by
    intro e;subst z
    have a := hz.2.1
    exact (king_far.mp (safe_queen h)).2 ⟨a.1.symm,by rw [abs_sub_comm];exact a.2.1,
      by rw [abs_sub_comm];exact a.2.2⟩
  exact ⟨nc,next z hz.2.1 (reply_start hu h.2.1 diff hz nc)⟩

lemma play_queen {n M : ℕ} {k : ℤ} {w q b u : V}
    (h : Start n (here k w) (here k q) (here k b))
    (pos : OnBoard n (here k u)) (ne : u ≠ w) (nz : u ≠ b)
    (path : Reach (fun s => s = here k w ∨ s = here k b) (here k q) (here k u))
    (live : Attacked (here k w) (here k u) (here k b) ∨ ∃ z, BMove n (here k w) (here k u) (here k b) z)
    (safe : 2 ≤ cheb u b ∨ KAdj u w)
    (next : Post n M k w u b) :
    Win n (M+1) (here k w) (here k q) (here k b) := by
  have diff : here k u ≠ here k w := fun e => ne (add_left_cancel e)
  refine ⟨here k w,here k u,.inr ⟨rfl,pos,diff,fun e => nz (add_left_cancel e),path⟩,live,?_⟩
  intro z hz
  have nc : z ≠ here k u := by
    intro e;subst z
    rcases safe with gap|adj
    · have a := hz.2.1
      rw [← here_cheb k] at gap
      exact (king_far.mp gap).2 ⟨a.1.symm,by rw [abs_sub_comm];exact a.2.1,
        by rw [abs_sub_comm];exact a.2.2⟩
    exact hz.2.2.2.1 ((kadj_trans _ _ _).mpr adj)
  exact ⟨nc,next z hz.2.1 (reply_start h.1 pos diff.symm hz nc)⟩

lemma thin_slot {x y : ℤ} (hx : -4 ≤ x ∧ x ≤ 4) (hy : y ≤ -9 ∨ 9 ≤ y) :
    slot (x,y) = UC.gi x (if y < 0 then -9 else 9) := by
  have ax : |x| = max x (-x) := abs_eq_max_neg
  have ay : |y| = max y (-y) := abs_eq_max_neg
  have e : qcore (x,y) = (x, if y < 0 then -12 else 12) := by
    simp only [qcore, OMA.KQK.Upper.core, ax, ay, if_neg (by omega : ¬ max y (-y) ≤ max x (-x)),
      OMA.KQK.Upper.wedge, if_neg (by omega : ¬ max y (-y) ≤ 8),
      if_pos (by omega : max x (-x) ≤ 4),Prod.swap]
    simp only [Prod.mk.injEq, and_true]
    split_ifs <;> omega
  rw [slot,e]
  by_cases hl : y < 0 <;> simp [fastSlot,hl,show x.natAbs ≤ 4 by omega,
    show max x.natAbs 12 = 12 by omega] <;> unfold UC.gi <;> omega

lemma wide_slot {x y : ℤ} (hx : x ≤ -9 ∨ 9 ≤ x) (hy : -4 ≤ y ∧ y ≤ 4) :
    slot (x,y) = UC.gi (if x < 0 then -9 else 9) y := by
  have ax : |x| = max x (-x) := abs_eq_max_neg
  have ay : |y| = max y (-y) := abs_eq_max_neg
  have yy : (if y < 0 then -max y (-y) else max y (-y)) = y := by split <;> omega
  have e : qcore (x,y) = (if x < 0 then -12 else 12,y) := by
    simp only [qcore, OMA.KQK.Upper.core, ax, ay, if_pos (by omega : max y (-y) ≤ max x (-x)),
      OMA.KQK.Upper.wedge, if_neg (by omega : ¬ max x (-x) ≤ 8),
      if_pos (by omega : max y (-y) ≤ 4),yy]
  rw [slot,e]
  by_cases hl : x < 0 <;> simp [fastSlot,hl,show y.natAbs ≤ 4 by omega,
    show max 12 y.natAbs = 12 by omega] <;> unfold UC.gi <;> omega

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.S_oeis_a225551 OMA.KQK.LowerSec2

lemma end_line {n M : ℕ} {k : ℤ} (board : Board n k 1) (budget : 2*k-4 ≤ M)
    (b : V) (hb : b = (2,3) ∨ b = (3,3))
    (h : Start n (here k (3,1)) (here k (0,2)) (here k b)) :
    Win n M (here k (3,1)) (here k (0,2)) (here k b) := by
  have size := board.size
  have hn := board.large
  cases M with
  | zero => omega
  | succ M =>
    rcases hb with rfl|rfl
    · apply play_king (u:=(4,2)) board h
      · norm_num [Small]
      · norm_num [Small]
      · norm_num [KAdj,Ne,Prod.ext_iff]
      · decide
      · norm_num [cheb]
      · norm_num [cheb];omega
      exact post_win board (m:=-5) (by omega) line5.1 (by simp)
    · refine play_queen (u:=(2,2)) h (inner_here board (by norm_num [Small])).1 (by decide) (by decide)
        ?_ (.inl ?_) (.inr (by norm_num [KAdj,Ne,Prod.ext_iff]))
        (post_win board (m:=-5) (by omega) line5.2 (by simp))
      · refine horizontal (by simp [here]) rfl ?_
        intro t;simp only [here,Prod.fst_add,Prod.snd_add,Prod.ext_iff];omega
      · refine ⟨(1,1),by decide,1,le_rfl,?_,by omega⟩
        ext <;> simp [here] <;> omega

lemma fourth {n M : ℕ} {k : ℤ} (board : Board n k 1) (budget : 2*k-3 ≤ M)
    (b : V) (hb : b = (3,3) ∨ b = (3,4) ∨ b = (1,4) ∨ b = (2,3))
    (h : Start n (here k (2,0)) (here k (0,2)) (here k b)) :
    Win n M (here k (2,0)) (here k (0,2)) (here k b) := by
  have size := board.size
  have hn := board.large
  cases M with
  | zero => omega
  | succ M =>
    have cert : ∃ xs : List V, line (-4) (3,1) (0,2) b xs = true ∧
        ∀ z ∈ xs, z = (2,3) ∨ z = (3,3) := by
      rcases hb with rfl|rfl|rfl|rfl
      · exact ⟨_,line4.1,by simp⟩
      · exact ⟨_,line4.2.1,by simp⟩
      · exact ⟨_,line4.2.2.1,by simp⟩
      · exact ⟨_,line4.2.2.2,by simp⟩
    obtain ⟨xs,ok,sub⟩ := cert
    apply play_king (u:=(3,1)) board h (by norm_num [Small]) _
      (by norm_num [KAdj,Ne,Prod.ext_iff]) (by decide) _ _
    · exact post_win board (m:=-4) (by omega) ok fun z hz => end_line board (by omega) z (sub z hz)
    all_goals rcases hb with rfl|rfl|rfl|rfl <;> norm_num [Small,cheb] <;> omega

lemma third {n M : ℕ} {k : ℤ} (board : Board n k 1) (budget : 2*k-2 ≤ M)
    (b : V) (hb : b = (2,3) ∨ b = (3,3))
    (h : Start n (here k (1,-1)) (here k (0,2)) (here k b)) :
    Win n M (here k (1,-1)) (here k (0,2)) (here k b) := by
  have size := board.size
  have hn := board.large
  cases M with
  | zero => omega
  | succ M =>
    have cert : ∃ xs : List V, line (-3) (2,0) (0,2) b xs = true ∧
        ∀ z ∈ xs, z = (3,3) ∨ z = (3,4) ∨ z = (1,4) ∨ z = (2,3) := by
      rcases hb with rfl|rfl
      · exact ⟨_,line3.1,by simp⟩
      · exact ⟨_,line3.2,by simp⟩
    obtain ⟨xs,ok,sub⟩ := cert
    apply play_king (u:=(2,0)) board h (by norm_num [Small]) _
      (by norm_num [KAdj,Ne,Prod.ext_iff]) (by decide) _ _
    · exact post_win board (m:=-3) (by omega) ok fun z hz => fourth board (by omega) z (sub z hz)
    all_goals rcases hb with rfl|rfl <;> norm_num [Small,cheb] <;> omega

lemma second_line {n M : ℕ} {k j : ℤ} (board : Board n k 1) (budget : 2*k-1 ≤ M)
    (hj : 4 ≤ j)
    (h : Start n (here k (1,-1)) (here k (0,-j)) (here k (2,2))) :
    Win n M (here k (1,-1)) (here k (0,-j)) (here k (2,2)) := by
  have size := board.size
  have hn := board.large
  cases M with
  | zero => omega
  | succ M =>
    refine play_queen (u:=(0,2)) h (inner_here board (by norm_num [Small])).1 (by decide) (by decide)
      ?_ (.inl ?_) (.inl (by norm_num [cheb]))
      (post_win board (m:=-2) (by omega) line2 ?_)
    · refine vertical rfl (by simp [here];omega) ?_
      intro t; simp only [here,Prod.fst_add,Prod.snd_add,Prod.ext_iff];omega
    · refine horizontal (by simp [here]) rfl ?_
      intro t; simp only [here,Prod.fst_add,Prod.snd_add,Prod.ext_iff];omega
    · intro z hz
      exact third board (by omega) z (by simpa using hz)

lemma dir_bound {i : ℕ} (hi : i < 8) :
    -1 ≤ (dir i).1 ∧ (dir i).1 ≤ 1 ∧ -1 ≤ (dir i).2 ∧ (dir i).2 ≤ 1 := by
  have := direction_coord i hi
  simp only [dir];omega

theorem five_moves {n M : ℕ} {k j : ℤ} (board : Board n k 1) (budget : 2*k ≤ M)
    (hj : 4 ≤ j)
    (h : Start n (here k (0,0)) (here k (0,-j)) (here k (2,1))) :
    Win n M (here k (0,0)) (here k (0,-j)) (here k (2,1)) := by
  have size := board.size
  have hn := board.large
  cases M with
  | zero => omega
  | succ M =>
    refine play_king (u:=(1,-1)) board h (by norm_num [Small]) (by norm_num [Small])
      (by norm_num [KAdj,Ne,Prod.ext_iff]) (by simp) (by norm_num [cheb]) (by norm_num [cheb];omega) ?_
    let l := min 9 j.toNat
    have hl : (l:ℤ) = min 9 j := by unfold l;omega
    apply post_transfer board (m:=-1) (by omega) (line1 l (by omega) (by omega))
    · intro i hi
      by_cases near : j ≤ 9
      · rw [show (l:ℤ) = j by omega]
      have bounds := dir_bound hi
      change slot (0-(2+(dir i).1),-(l:ℤ)-(1+(dir i).2)) =
        slot (0-(2+(dir i).1),-j-(1+(dir i).2))
      rw [thin_slot (by omega) (by omega),thin_slot (by omega) (by omega),
        if_pos (by omega),if_pos (by omega)]
    · intro z hz
      simp only [List.mem_singleton] at hz
      subst z
      apply second_line board (by omega) hj

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.S_oeis_a225551 OMA.KQK.LowerSec2

theorem diagonal_finish {n M : ℕ} {k j : ℤ} (board : Board n k 1) (budget : 2*k+1 ≤ M)
    (hj : 5 ≤ j)
    (h : Start n (here k (-1,-1)) (here k (-1,-j)) (here k (1,0))) :
    Win n M (here k (-1,-1)) (here k (-1,-j)) (here k (1,0)) := by
  have size := board.size
  have hn := board.large
  have jq := h.2.1
  simp only [OnBoard,here,Prod.fst_add,Prod.snd_add] at jq
  cases M with
  | zero => omega
  | succ M =>
    have pos : OnBoard n (here k (j,1)) := by
      simp only [OnBoard,here,Prod.fst_add,Prod.snd_add];omega
    refine play_queen (u:=(j,1)) h pos (by simp [Ne,Prod.ext_iff])
      (by simp [Ne,Prod.ext_iff]) ?_ (.inr ?_) (.inl ?_) ?_
    · refine ⟨(1,1),by decide,(j+1).toNat,by omega,?_,?_⟩
      · ext <;> simp [here] <;> omega
      · intro a _ _
        simp only [here,Prod.ext_iff,Prod.fst_add,Prod.snd_add,mul_one]
        omega
    · refine ⟨here k (2,0),(inner_here board (by norm_num [Small])).1,
        (kadj_trans _ _ _).mpr (by norm_num [KAdj,Ne,Prod.ext_iff]),?_,?_,.inr ?_⟩
      · simp [here]
      · unfold here;rw [kadj_trans];norm_num [KAdj]
      · apply off_line <;> simp only [here,Prod.fst_add,Prod.snd_add] <;> omega
    · simp only [cheb];split <;> omega
    · let l := min 11 j.toNat
      have hl : (l:ℤ) = min 11 j := by unfold l;omega
      apply post_transfer board (m:=0) (by omega) (lineDiagonal l (by omega) (by omega))
      · intro i hi
        by_cases near : j ≤ 11
        · rw [show (l:ℤ) = j by omega]
        have bounds := dir_bound hi
        change slot ((l:ℤ)-(1+(dir i).1),1-(0+(dir i).2)) =
          slot (j-(1+(dir i).1),1-(0+(dir i).2))
        rw [wide_slot (by omega) (by omega),wide_slot (by omega) (by omega),
          if_neg (by omega),if_neg (by omega)]
      · simp

def Fork (k a : ℤ) (w q z : V) :=
  w = here k (-a,-a) ∧ z = here k (2-a,1-a) ∧ ∃ j : ℤ, 4+a ≤ j ∧ q = here k (-a,-j)

lemma fork_win {n M : ℕ} {k a : ℤ} {w q z : V} (board : Board n k 1)
    (budget : 2*k+a ≤ M) (ha : 0 ≤ a) (small : a ≤ 1) (h : Start n w q z)
    (f : Fork k a w q z) : Win n M w q z := by
  obtain ⟨rfl,rfl,j,hj,rfl⟩ := f
  interval_cases a
  · exact five_moves board (by omega) (by omega) h
  · exact diagonal_finish board (by omega) (by omega) h

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.S_oeis_a225551 OMA.KQK.LowerSec2
open OMA.KQK.UF (testBit_sbox)

lemma rare_win {n M : ℕ} {k r a b x : ℤ} {q z : V}
    (board : Board n k r) (ha : 0 ≤ a)
    (h : Start n (place k a b) q z) (hs : Small 8 (q-z))
    (budget : 2*k+r-1+a-x ≤ M)
    (hit : (rareMask r a b x (place k a b-z)).testBit (slot (q-z)) = true) :
    Win n M (place k a b) q z := by
  unfold rareMask at hit
  split at hit
  case isFalse => simp at hit
  rename_i cond
  obtain ⟨rfl,rfl,small,rfl⟩ := cond
  rw [local_index hs,show UC.gi (q-z).1 (q-z).2 =
      19*((q-z).1+9).toNat+((q-z).2+9).toNat by unfold UC.gi;unfold Small at hs;omega] at hit
  have hy : ((q-z).2+9).toNat < 19 := by unfold Small at hs;omega
  split at hit
  · rename_i pos
    rw [testBit_sbox hy (by omega)] at hit
    apply fork_win board (by omega) ha small h
    simp only [Small,Prod.fst_sub,Prod.snd_sub,place,Prod.ext_iff] at hs hit pos
    refine ⟨?_,?_,k-q.2,?_,?_⟩ <;>
      (try simp only [Prod.ext_iff,place,here,Prod.fst_add,Prod.snd_add]) <;> omega
  split at hit
  · rename_i pos
    rw [testBit_sbox hy (by decide)] at hit
    have flip := (symSq_start (n:=n) (op:=1) (by decide)).mpr h
    have w : Win n M (symSq n 1 (place k a a)) (symSq n 1 q) (symSq n 1 z) := by
      apply fork_win board (by omega) ha small flip
      simp only [Small,Prod.fst_sub,Prod.snd_sub,place,Prod.ext_iff] at hs hit pos
      refine ⟨?_,?_,k-q.1,?_,?_⟩ <;>
        (try simp [Prod.ext_iff,place,here,symSq]) <;> omega
    exact symSq_win (op:=1) (by decide) w
  simp at hit

/-- All entries now have a queen outside the local radius. -/
theorem upper_or_remote {n : ℕ} {k r : ℤ} (board : Board n k r) :
    (a n : ℤ) ≤ 2*n-3-((n/2:ℕ):ℤ) ∨
    ∃ (m : ℕ) (a b x t : ℤ) (w q z : V),
    Route k r a b x q ∧ 2*k+r-1+a-x-t ≤ m ∧ Start n w q z ∧ ¬ Win n m w q z ∧
    a ≤ 5 ∧ cheb w z ≤ 6 ∧ ¬ Small 8 (q-z) ∧
    ((t = 0 ∧ w = place k a b ∧ (cheb w z ≤ 2 ∨ Center r a x)) ∨
     (t = 1 ∧ x = 1 ∧ Center r a x ∧ 5 ≤ cheb w z ∧ Chase 1 (place k a b) w q z false)) := by
  rcases upper_or_short board with win|⟨m,a,b,x,t,w,q,z,p,budget,h,fail,ha,hi,s⟩
  · exact .inl win
  right
  refine ⟨m,a,b,x,t,w,q,z,p,budget,h,fail,ha,hi,?_⟩
  rcases s with ⟨rfl,rfl,c⟩|⟨e,d,c,g,far,ch⟩
  · refine ⟨?_,.inl ⟨rfl,rfl,c⟩⟩
    intro hs
    rw [sub_zero] at budget
    have hb := p.bounds
    have rare := (local_or_rare board p ha h hi c hs budget).resolve_left fail
    exact fail (rare_win board (by omega) h hs budget rare)
  exact ⟨far,.inr ⟨e,d,c,g,ch⟩⟩

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.S_oeis_a225551 OMA.KQK.LowerSec2 OMA.KQK.UB

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.S_oeis_a225551 OMA.KQK.LowerSec2 OMA.KQK.UB

lemma inter_mem {α : Type} {xs : List α} {f : α → ℕ} {s : ℕ}
    (hit : (interBits xs f).testBit s = true) {i : α} (hi : i ∈ xs) :
    (f i).testBit s = true := by
  have aux (v : ℕ) :
      (xs.foldl (fun a b => a &&& f b) v).testBit s = true →
        v.testBit s = true ∧ ∀ i ∈ xs, (f i).testBit s = true := by
    clear hit hi
    induction xs generalizing v with
    | nil => simp
    | cons a xs ih =>
      intro h
      obtain ⟨step,all⟩ := ih _ h
      rw [Nat.testBit_and,Bool.and_eq_true] at step
      exact ⟨step.1,by simpa using And.intro step.2 all⟩
  exact (aux _ hit).2 i hi

lemma slide_start {n : ℕ} {w q b : V} {c : UC.Code}
    (h : Start n w q b) (hc : unpackCode c = code n b) (hp : Small 8 (w-b)) :
    (slideRow c (w-b)).testBit (slot (q-b)) = true := by
  have far : ¬ UC.cheb (w-b).1 (w-b).2 < 2 := by
    have := king_far.mpr ⟨h.2.2.2.2.2.1,h.2.2.2.2.2.2.1⟩
    intro bad
    have small : Small 1 (w-b) := by unfold UC.cheb at bad;unfold Small;omega
    have := dist_iff.mpr small
    omega
  have ok := start_bit h hc hp
  have hi := (gi_small hp).1
  have hs := (slot_spec (q-b)).1
  rw [initial,_root_.UF.validB,Nat.testBit_and,Nat.testBit_and,Nat.testBit_and,
    Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  rw [slideRow,if_neg far,Nat.testBit_and,Bool.and_eq_true,cut_at,Nat.testBit_and,
    Bool.and_eq_true]
  refine ⟨?_,ok.1.2,ok.2⟩
  have hq := ok.1.1.2
  rw [squareBit,rep_at (qp_bound _) (by omega) hi] at hq
  exact hq

lemma win_cover {n M : ℕ} {k r m : ℤ} {w q b : V}
    (board : Board n k r) (budget : 2*k+m ≤ M)
    (h : Start n w q b) (hp : Small 8 (w-b))
    (hit : (cover KU.atLayer r m (relative k b) (w-b)).testBit (slot (q-b)) = true) :
    Win n M w q b := by
  have he := depth_eq board b
  have hn := board.large
  have hr := board.parity
  have size := board.size
  let E := min 3 (eT n b).toNat
  let z := relative k b
  let j := min 26 (m-2*depth0 r z+6).toNat
  have step := inter_mem hit (i:=E) (List.mem_range.mpr (by unfold E;omega))
  have le : min 3 (9-r+depth0 r z).toNat ≤ E :=
    min_le_min le_rfl (Int.toNat_le_toNat (by unfold z;omega))
  have hc := center_eq board h.2.2.1
  change unpackCode (centerCode r z E) = code n b at hc
  dsimp only at step
  rw [if_neg (not_lt_of_ge le)] at step
  split at step
  case isFalse => simp at step
  rename_i safe
  simp only [Bool.and_eq_true,decide_eq_true_eq] at safe
  obtain ⟨⟨⟨idx,ag⟩,lo⟩,bd⟩ := safe
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_xor,slide_start h hc hp,
    _root_.UF.ALLS,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
    decide_eq_true (show slot (q-b) < 384 by have := (slot_spec (q-b)).1;omega)] at step
  apply target_win hn h hp hc idx ag (j:=j) (by unfold j;omega) lo (step.resolve_left (by decide))
  change 2*depth0 r z + j ≤ m+6 at bd
  change eT n b = k+depth0 r z at he
  omega

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.S_oeis_a225551 OMA.KQK.LowerSec2 OMA.KQK.UB
open OMA.KQK.UF (testBit_sbox)

lemma side_test {x y l : ℤ} (xx : -9 ≤ x ∧ x ≤ 9) (yy : -9 ≤ y ∧ y ≤ 9)
    (ll : -9 ≤ l ∧ l ≤ 9) :
    ((vertSide l).testBit (UC.gi x y) = true ↔ x = l ∧ -3 ≤ y ∧ y ≤ 3) ∧
    ((horizSide l).testBit (UC.gi x y) = true ↔ y = l ∧ -3 ≤ x ∧ x ≤ 3) := by
  rw [show UC.gi x y = 19*(x+9).toNat+(y+9).toNat by unfold UC.gi;omega,
    vertSide,horizSide,testBit_sbox (by omega) (by decide),testBit_sbox (by omega) (by omega)]
  omega

lemma ps_grid {x y X Y delta : ℤ} {v : ℕ}
    (xx : -9 ≤ x ∧ x ≤ 9) (yy : -9 ≤ y ∧ y ≤ 9)
    (xx' : -9 ≤ X ∧ X ≤ 9) (yy' : -9 ≤ Y ∧ Y ≤ 9)
    (eq : 19*X+Y = 19*x+y+delta) (h : (ps v delta).testBit (UC.gi x y) = true) :
    v.testBit (UC.gi X Y) = true := by
  rw [← testBit_ps (i:=UC.gi x y) (d:=delta) (by unfold UC.gi;omega)
    (by unfold UC.gi NB;omega)]
  exact h

lemma shift_result {x y dx dy : ℤ} {v : ℕ}
    (hx : -1 ≤ dx ∧ dx ≤ 1) (hy : -1 ≤ dy ∧ dy ≤ 1)
    (near : (-2 ≤ x ∧ x ≤ 2) ∨ (-2 ≤ y ∧ y ≤ 2))
    (h : (shiftTo v (dx,dy)).testBit (UC.gi (clip9 x) (clip9 y)) = true) :
    v.testBit (UC.gi (clip9 (x-dx)) (clip9 (y-dy))) = true := by
  have a : -9 ≤ clip9 x ∧ clip9 x ≤ 9 := by unfold clip9;omega
  have b : -9 ≤ clip9 y ∧ clip9 y ≤ 9 := by unfold clip9;omega
  have c : -9 ≤ clip9 (x-dx) ∧ clip9 (x-dx) ≤ 9 := by unfold clip9;omega
  have d : -9 ≤ clip9 (y-dy) ∧ clip9 (y-dy) ≤ 9 := by unfold clip9;omega
  have s : UC.gi (clip9 x) (clip9 y) < 384 := by unfold UC.gi;omega
  simp only [shiftTo,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,_root_.UF.ALLS,
    Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true s,Bool.true_xor,
    Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨raw,u⟩,w⟩ := h
  by_cases X : clip9 (x-dx) = clip9 x - dx
  · by_cases Y : clip9 (y-dy) = clip9 y - dy
    · apply ps_grid (delta:=-19*dx-dy) a b c d (by omega)
      rcases raw with (v|v)|v
      · exact v
      · split at v
        · simp at v
        have := ((side_test a b (l:=-9*dx) (by omega)).1.mp v).1
        omega
      · split at v
        · simp at v
        have := ((side_test a b (l:=-9*dy) (by omega)).2.mp v).1
        omega
    · have cy : clip9 (y-dy) = clip9 y ∧ (clip9 y = 9 ∨ clip9 y = -9) := by
        unfold clip9 at Y ⊢;omega
      have short : -3 ≤ clip9 x ∧ clip9 x ≤ 3 := by unfold clip9 at cy ⊢;omega
      apply ps_grid (delta:=-19*dx) a b c d (by omega)
      apply w.resolve_right
      intro e
      have g : bothEnds.testBit (UC.gi (clip9 x) (clip9 y)) = true := by
        rw [bothEnds,Nat.testBit_or,Bool.or_eq_true]
        exact cy.2.imp (fun l => (side_test a b (by decide)).2.mpr ⟨l,short⟩)
          (fun l => (side_test a b (by decide)).2.mpr ⟨l,short⟩)
      simp [g] at e
  · have cx : clip9 (x-dx) = clip9 x ∧ (clip9 x = 9 ∨ clip9 x = -9) := by
      unfold clip9 at X ⊢;omega
    have short : -3 ≤ clip9 y ∧ clip9 y ≤ 3 ∧ clip9 (y-dy) = clip9 y - dy := by
      unfold clip9 at cx ⊢;omega
    apply ps_grid (delta:=-dy) a b c d (by omega)
    apply u.resolve_right
    intro e
    have g : bothSides.testBit (UC.gi (clip9 x) (clip9 y)) = true := by
      rw [bothSides,Nat.testBit_or,Bool.or_eq_true]
      exact cx.2.imp (fun l => (side_test a b (by decide)).1.mpr ⟨l,short.1,short.2.1⟩)
        (fun l => (side_test a b (by decide)).1.mpr ⟨l,short.1,short.2.1⟩)
    simp [g] at e

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.S_oeis_a225551 OMA.KQK.LowerSec2

def strip3 (p : V) := (-3 ≤ p.1 ∧ p.1 ≤ 3) ∨ (-3 ≤ p.2 ∧ p.2 ≤ 3)

lemma strip_slot {p : V} (hp : strip3 p) : slot p = UC.gi (clip9 p.1) (clip9 p.2) := by
  obtain ⟨x,y⟩ := p
  simp only [strip3] at hp
  by_cases X : x ≤ -9 ∨ 9 ≤ x
  · rw [wide_slot X (by omega)]
    simp only [clip9]
    split <;> congr 1 <;> omega
  by_cases Y : y ≤ -9 ∨ 9 ≤ y
  · rw [thin_slot (by omega) Y]
    simp only [clip9]
    split <;> congr 1 <;> omega
  rw [local_index (by simp only [Small];omega)]
  simp only [clip9]
  congr 1 <;> omega

lemma interior_reply {n : ℕ} {w q b : V} (inside : Interior n b)
    (gap : 2 ≤ cheb w b) (dist : 2 ≤ cheb q b) : ∃ z, BMove n w q b z := by
  obtain ⟨op,ho,hx⟩ := face_right (n:=n) gap
  have d : 2 ≤ cheb (symSq n op q) (symSq n op b) := by rwa [sym_dist ho]
  obtain ⟨z,m⟩ := interior_live (sym_interior ho inside) d hx
  refine ⟨symSq n (invOp op) z,(symSq_bmove ho).mp ?_⟩
  rwa [symSq_inv' ho]

lemma slide_replies {n M : ℕ} {k r m : ℤ} {w t b : V}
    (board : Board n k r) (budget : 2*k+m ≤ M) (hp : Small 6 (w-b))
    (near : (-2 ≤ (t-b).1 ∧ (t-b).1 ≤ 2) ∨ (-2 ≤ (t-b).2 ∧ (t-b).2 ≤ 2))
    (hit : (afterSlide KU.atLayer r m (relative k b) (w-b)).testBit (slot (t-b)) = true)
    (z : V) (adj : KAdj b z) (h : Start n w t z) : Win n (M-1) w t z := by
  have hz : KAdj O (z-b) := by
    rw [← kadj_trans b,show O = (0:V) from rfl,add_zero,add_sub_cancel];exact adj
  obtain ⟨i,hi,e⟩ := dir_coverage hz
  have d := dir_bound hi
  have step := inter_mem hit (i:=i) (List.mem_range.mpr hi)
  have a : strip3 (t-b) := by unfold strip3;omega
  rw [strip_slot a] at step
  have ok := shift_result (dx:=(dir i).1) (dy:=(dir i).2) ⟨d.1,d.2.1⟩ d.2.2 near step
  have eq : relative k b + dir i = relative k z := by
    rw [e];ext <;> simp [relative] <;> omega
  have e1 : w-b-dir i = w-z := by rw [e];abel
  have e2 : (t-b).1-(dir i).1 = (t-z).1 := by rw [e];simp
  have e3 : (t-b).2-(dir i).2 = (t-z).2 := by rw [e];simp
  have a' : strip3 (t-z) := by unfold strip3;omega
  have small : Small 7 (w-z) := shift_small (d:=6) hp adj
  apply win_cover (m:=m-1) board (by omega) h (by unfold Small at small ⊢;omega)
  rw [strip_slot a',← e2,← e3,← e1,← eq]
  exact ok

lemma use_slide {n M : ℕ} {k r m : ℤ} {w q b t : V}
    (board : Board n k r) (budget : 2*k+m ≤ M) (hM : 1 ≤ M)
    (h : Start n w q b) (hp : Small 6 (w-b))
    (pos : OnBoard n t) (ne : w ≠ t) (d : 2 ≤ cheb t b)
    (path : Reach (fun s => s = w ∨ s = b) q t)
    (live : Aligned t b ∨ Interior n b)
    (near : (-2 ≤ (t-b).1 ∧ (t-b).1 ≤ 2) ∨ (-2 ≤ (t-b).2 ∧ (t-b).2 ≤ 2))
    (hit : (afterSlide KU.atLayer r m (relative k b) (w-b)).testBit (slot (t-b)) = true) :
    Win n M w q b := by
  cases M with
  | zero => omega
  | succ M =>
    refine ⟨w,t,.inr ⟨rfl,pos,ne.symm,(king_far.mp d).1,path⟩,?_,?_⟩
    · rcases live with l|l
      · exact live_aligned board.large h.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 l
      exact .inr (interior_reply l (king_far.mpr ⟨h.2.2.2.2.2.1,h.2.2.2.2.2.2.1⟩) d)
    intro z step
    have nc : z ≠ t := by
      intro eq;subst z
      have a := step.2.1
      exact (king_far.mp d).2 ⟨a.1.symm,by rw [abs_sub_comm];exact a.2.1,
        by rw [abs_sub_comm];exact a.2.2⟩
    exact ⟨nc,slide_replies board budget hp near hit z step.2.1 (reply_start h.1 pos ne step nc)⟩

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.S_oeis_a225551 OMA.KQK.LowerSec2

lemma turned_slot {q : V} {f : Bool} (h : -4 ≤ (turnV f q).2 ∧ (turnV f q).2 ≤ 4) :
    slot q = aimSlot f (clip9 (turnV f q).1) (turnV f q).2 := by
  cases f <;> simp only [aimSlot,turnV,Bool.false_eq_true,if_false,if_true,Prod.fst_swap,
    Prod.snd_swap] at h ⊢
  · obtain ⟨x,y⟩ := q
    by_cases far : x ≤ -9 ∨ 9 ≤ x
    · rw [wide_slot far h];dsimp;unfold clip9;split <;> congr 1 <;> omega
    simp only at h ⊢
    rw [local_index (by simp only [Small];omega)]
    unfold clip9;congr 1 <;> omega
  · obtain ⟨x,y⟩ := q
    by_cases far : y ≤ -9 ∨ 9 ≤ y
    · rw [thin_slot h far];dsimp;unfold clip9;split <;> congr 1 <;> omega
    simp only at h ⊢
    rw [local_index (by simp only [Small];omega)]
    unfold clip9;congr 1 <;> omega

lemma move_arm {n M : ℕ} {k r m j : ℤ} {w q b : V} (f : Bool)
    (board : Board n k r) (budget : 2*k+m ≤ M) (hM : 1 ≤ M)
    (h : Start n w q b) (hp : Small 6 (w-b))
    (long : 4 ≤ (clip9 (turnV f (q-b)).1).natAbs)
    (clear : clip9 (turnV f (q-b)).1 ≠ (turnV f (w-b)).1)
    (change' : j ≠ (turnV f (q-b)).2)
    (short : -2 ≤ j ∧ j ≤ 2)
    (room : 2 ≤ eT n b ∨ (j = 0 ∧ 9 ≤ (clip9 (turnV f (q-b)).1).natAbs))
    (hit : (afterSlide KU.atLayer r m (relative k b) (w-b)).testBit
      (aimSlot f (clip9 (turnV f (q-b)).1) j) = true) : Win n M w q b := by
  have hq := h.2.1
  have hb := eT_facts h.2.2.1
  have hb' := h.2.2.1
  unfold OnBoard at hb'
  have ix : 0 ≤ b.1+j ∧ b.1+j < n := by omega
  have iy : 0 ≤ b.2+j ∧ b.2+j < n := by omega
  have inside : 2 ≤ eT n b → Interior n b := by unfold Interior;omega
  cases f
  · let t : V := (q.1,b.2+j)
    have offset : t-b = (q.1-b.1,j) := by ext <;> simp [t]
    simp only [turnV,Bool.false_eq_true,if_false,Prod.fst_sub,Prod.snd_sub] at long clear change' room hit
    have far : q.1+4 ≤ b.1 ∨ b.1+4 ≤ q.1 := by unfold clip9 at long;omega
    have ne : w.1 ≠ q.1 := by simp only [Small,Prod.fst_sub] at hp;unfold clip9 at clear;omega
    apply use_slide (t:=t) board budget hM h hp
    · exact ⟨hq.1,hq.2.1,iy⟩
    · intro e;have := congrArg Prod.fst e;exact ne this
    · unfold cheb;simp only [t];split <;> omega
    · refine vertical rfl (by simp only [t];omega) ?_
      intro l;simp only [Prod.ext_iff];omega
    · rcases room with deep|⟨e,g⟩
      · exact .inr (inside deep)
      · exact .inl (.inl ⟨by simp [t,e],by simp only [t];unfold clip9 at g;omega⟩)
    · rw [offset];exact .inr short
    · rw [offset,turned_slot (f:=false) (by simp [turnV];omega)];exact hit
  · let t : V := (b.1+j,q.2)
    have offset : t-b = (j,q.2-b.2) := by ext <;> simp [t]
    simp only [turnV,if_true,Prod.fst_swap,Prod.snd_swap,Prod.fst_sub,Prod.snd_sub] at long clear change' room hit
    have far : q.2+4 ≤ b.2 ∨ b.2+4 ≤ q.2 := by unfold clip9 at long;omega
    have ne : w.2 ≠ q.2 := by simp only [Small,Prod.snd_sub] at hp;unfold clip9 at clear;omega
    apply use_slide (t:=t) board budget hM h hp
    · exact ⟨ix.1,ix.2,hq.2.2⟩
    · intro e;have := congrArg Prod.snd e;exact ne this
    · unfold cheb;simp only [t];split <;> omega
    · refine horizontal (by simp only [t];omega) rfl ?_
      intro l;simp only [Prod.ext_iff];omega
    · rcases room with deep|⟨e,g⟩
      · exact .inr (inside deep)
      · exact .inl (.inr ⟨by simp [t,e],by simp only [t];unfold clip9 at g;omega⟩)
    · rw [offset];exact .inl short
    · rw [offset,turned_slot (f:=true) (by simp [turnV];omega)];exact hit

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.S_oeis_a225551 OMA.KQK.LowerSec2

lemma slot_same {v u : V} (h : OMA.KQK.Upper.matchQ 8 v u) : slot v = slot u := by
  unfold slot qcore
  rw [OMA.KQK.Upper.core_eq (x:=v.1) (y:=v.2) (u:=u.1) (v:=u.2) h]

def twinTarget (y : ℤ) : V := (3-|y|,2+y)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem twin_check : ∀ i < 25, let y := ((i:ℕ):ℤ)-12
    4 ≤ |y| → line (-1) (0,0) (twinTarget y) (2,2) [] = true := by decide +kernel

lemma twin_line {n M : ℕ} {k x y : ℤ} (board : Board n k 1) (budget : 2*k ≤ M)
    (long : 4 ≤ |y|) (order : |y| ≤ |x|)
    (h : Start n (here k (0,0)) (here k (2+x,2+y)) (here k (2,2))) :
    Win n M (here k (0,0)) (here k (2+x,2+y)) (here k (2,2)) := by
  have size := board.size
  have hn := board.large
  have on := h.2.1
  simp only [OnBoard,here,Prod.fst_add,Prod.snd_add] at on
  simp only [abs_eq_max_neg] at long order
  have pos : OnBoard n (here k (twinTarget y)) := by
    simp only [OnBoard,here,twinTarget,Prod.fst_add,Prod.snd_add,abs_eq_max_neg];omega
  have gap : 2 ≤ cheb (twinTarget y) (2,2) := by
    by_contra! bad
    have hs := dist_iff.mp (show cheb (twinTarget y) (2,2) ≤ 1 by omega)
    simp only [Small,twinTarget,Prod.fst_sub,Prod.snd_sub,abs_eq_max_neg] at hs
    omega
  cases M with
  | zero => omega
  | succ M =>
    apply play_queen (u:=twinTarget y) h pos
      (by simp only [Ne,twinTarget,Prod.mk.injEq,abs_eq_max_neg];omega)
      (by simp only [Ne,twinTarget,Prod.mk.injEq,abs_eq_max_neg];omega) _ _
      (.inl gap)
    · let i := (max (-12) (min 12 y)+12).toNat
      have hi : (i:ℤ)-12 = max (-12) (min 12 y) := by unfold i;omega
      have test := twin_check i (by omega) (by rw [hi,abs_eq_max_neg];omega)
      apply post_transfer board (m:=-1) (by omega) test
      · intro a ha
        have bd := dir_bound ha
        apply slot_same
        simp only [OMA.KQK.Upper.matchQ,OMA.KQK.Upper.same,Prod.fst_sub,Prod.snd_sub,
          twinTarget,Prod.fst_add,Prod.snd_add,abs_eq_max_neg]
        by_cases l : y < -12
        · omega
        by_cases u : 12 < y
        · omega
        rw [show (i:ℤ)-12 = y by omega]
        simp
      · simp
    · refine horizontal (by simp only [here,twinTarget,Prod.fst_add,abs_eq_max_neg];omega) rfl ?_
      intro j
      simp only [here,Prod.ext_iff,Prod.snd_add,Prod.fst_add]
      omega
    · right
      apply interior_reply (inner_here board (by norm_num [Small])).2 (by rw [here_cheb];norm_num [cheb])
      rwa [here_cheb]

theorem twin_win {n M : ℕ} {k : ℤ} {q : V} (board : Board n k 1) (budget : 2*k ≤ M)
    (hx : 4 ≤ |q.1-(k+2)|) (hy : 4 ≤ |q.2-(k+2)|)
    (h : Start n (here k (0,0)) q (here k (2,2))) :
    Win n M (here k (0,0)) q (here k (2,2)) := by
  obtain ⟨a,d⟩ := q
  simp only at hx hy
  let x := a-(k+2)
  let y := d-(k+2)
  have eq : (a,d) = here k (2+x,2+y) := by ext <;> simp [here,x,y] <;> omega
  rw [eq] at h ⊢
  rcases le_total |y| |x| with le|le
  · exact twin_line board budget hy le h
  have hs := (symSq_start (n:=n) (op:=1) (by decide)).mpr h
  have win := twin_line (x:=y) (y:=x) board budget hx le hs
  exact symSq_win (op:=1) (by decide) win

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.S_oeis_a225551 OMA.KQK.LowerSec2

structure EntryData (n M : ℕ) (k r a b x t : ℤ) (w q z : V) : Prop where
  board : Board n k r
  route : Route k r a b x q
  start : Start n w q z
  budget : 2*k+(r-1+a-x-t) ≤ M
  pos : 1 ≤ M
  close : Small 6 (w-z)
  far : ¬ Small 8 (q-z)
  origin : t = 0 → w = place k a b
  free : x = 0 → t = 0

def Unusual (r a b x : ℤ) (z : V) (f : Bool) (u v : ℤ) :=
  r = 1 ∧ a = b ∧ a ≤ 1 ∧ x = 0 ∧
    ((a = 0 ∧ z = (2,2) ∧ 4 ≤ v.natAbs) ∨
      (turnV f z = (1-a,2-a) ∧ u = -9 ∧ v = -2))

variable {n M : ℕ} {k r a b x t : ℤ} {w q z : V}

lemma unusual_win (d : EntryData n M k r a b x t w q z) (f : Bool)
    (long : 9 ≤ (turnV f (q-z)).1.natAbs)
    (rare : Unusual r a b x (relative k z) f (clip9 (turnV f (q-z)).1) (clip9 (turnV f (q-z)).2)) :
    Win n M w q z := by
  obtain ⟨rfl,rfl,sm,rfl,s⟩ := rare
  have eq := d.free rfl
  subst t
  have orig := d.origin rfl
  subst w
  have budget := d.budget
  have h := d.start
  have board := d.board
  have bounds := d.route.bounds
  rcases s with ⟨rfl,e,lo⟩|⟨e,l,u⟩
  · have ez : z = here k (2,2) := by
      simp only [relative,Prod.ext_iff] at e
      ext <;> simp [here] <;> omega
    subst z
    apply twin_win board (by omega) _ _ h
    all_goals cases f <;> simp [turnV,clip9,here,abs_eq_max_neg] at lo long ⊢ <;> omega
  · cases f
    · have flip := (symSq_start (n:=n) (op:=1) (by decide)).mpr h
      have win : Win n M (symSq n 1 (place k a a)) (symSq n 1 q) (symSq n 1 z) := by
        apply fork_win board (by omega) (by omega) sm flip
        simp [turnV,relative,clip9] at e l u
        refine ⟨?_,?_,k-q.1,?_,?_⟩ <;> (try simp [Prod.ext_iff,here,symSq,place]) <;> omega
      exact symSq_win (op:=1) (by decide) win
    · apply fork_win board (by omega) (by omega) sm h
      simp [turnV,relative,clip9] at e l u
      refine ⟨?_,?_,k-q.2,?_,?_⟩ <;> (try simp [Prod.ext_iff,here,place]) <;> omega

lemma offset_small {j : ℤ} (h : j ∈ offsets) : -2 ≤ j ∧ j ≤ 2 := by
  simp [offsets] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> decide

lemma arm_win (d : EntryData n M k r a b x t w q z) (f : Bool)
    (long : 9 ≤ (turnV f (q-z)).1.natAbs)
    (ok : arm (cover KU.atLayer r (r-1+a-x-t) (relative k z) (w-z))
        (afterSlide KU.atLayer r (r-1+a-x-t) (relative k z) (w-z))
        r a b x (relative k z) (w-z) f (clip9 (turnV f (q-z)).1)
        (decide (2 ≤ 9-r+depth0 r (relative k z))) = true) :
    Win n M w q z := by
  let u := clip9 (turnV f (q-z)).1
  let v := clip9 (turnV f (q-z)).2
  let D := cover KU.atLayer r (r-1+a-x-t) (relative k z) (w-z)
  let G := afterSlide KU.atLayer r (r-1+a-x-t) (relative k z) (w-z)
  let deep := decide (2 ≤ 9-r+depth0 r (relative k z))
  have size := d.board.size
  have hr := d.board.parity
  have hn := d.board.large
  have he := depth_eq d.board z
  have room : deep = true → 2 ≤ eT n z := by unfold deep;rw [decide_eq_true_eq];omega
  have hp := d.close
  have hp8 : Small 8 (w-z) := by unfold Small at hp ⊢;omega
  have direct (j : ℤ) (h : -4 ≤ j ∧ j ≤ 4) (eq : j = (turnV f (q-z)).2)
      (hit : D.testBit (aimSlot f u j) = true) : Win n M w q z := by
    apply win_cover d.board d.budget d.start hp8
    rw [turned_slot (f:=f) (by omega),← eq]
    exact hit
  have use (j : ℤ) (mem : j ∈ offsets) (s : possible G f u j deep = true)
      (ne : j ≠ (turnV f (q-z)).2) : Win n M w q z := by
    simp only [possible,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at s
    have bound : -6 ≤ (turnV f (w-z)).1 ∧ (turnV f (w-z)).1 ≤ 6 := by
      cases f <;> simp only [Small,turnV,Bool.false_eq_true,if_false,if_true,Prod.fst_swap] at hp ⊢ <;> omega
    apply move_arm f d.board d.budget d.pos d.start hp _ _ ne (offset_small mem) _ s.2
    · unfold clip9;omega
    · unfold clip9;omega
    rcases s.1 with e|e
    · exact .inr ⟨e,by unfold clip9;omega⟩
    exact .inl (room e)
  change arm D G r a b x (relative k z) (w-z) f u deep = true at ok
  rw [arm,Bool.or_eq_true] at ok
  rcases ok with basic|other
  · simp only [ordinary,List.any_eq_true,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne] at basic
    obtain ⟨j,mj,s,choice⟩ := basic
    by_cases e : j = (turnV f (q-z)).2
    · rcases choice with hit|⟨l,ml,ne,other⟩
      · exact direct j (by have := offset_small mj;omega) e hit
      exact use l ml other (by omega)
    exact use j mj s e
  have vb : -9 ≤ v ∧ v ≤ 9 := by unfold v clip9;omega
  have ex := List.all_eq_true.mp other (v+9).toNat (List.mem_range.mpr (by omega))
  rw [show (((v+9).toNat:ℤ)-9) = v by omega] at ex
  simp only [exceptional,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq,bne_iff_ne,List.any_eq_true] at ex
  rcases ex with (⟨sm,hit⟩|⟨⟨⟨far,dp⟩,ne⟩,j,mj,hit⟩)|⟨⟨⟨⟨e1,e2⟩,e3⟩,e4⟩,choice⟩
  · exact direct v (by omega) (by unfold v clip9 at sm ⊢;omega) hit
  · have eq : (turnV (!f) (q-z)).1 = (turnV f (q-z)).2 := by cases f <;> rfl
    have eq' : (turnV (!f) (w-z)).1 = (turnV f (w-z)).2 := by cases f <;> rfl
    have last : (turnV (!f) (q-z)).2 = (turnV f (q-z)).1 := by cases f <;> rfl
    apply move_arm (!f) d.board d.budget d.pos d.start hp _ _ _ (offset_small mj) (.inl (room dp))
    · rw [eq]; exact hit
    · rw [eq]; exact far
    · rw [eq,eq']; exact ne
    · have := offset_small mj;omega
  apply unusual_win d f long
  unfold Unusual
  exact ⟨e1,e2,e3,e4,choice.imp (fun t => ⟨t.1.1,t.1.2,t.2⟩) (fun t => ⟨t.1.1,t.1.2,t.2⟩)⟩

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.S_oeis_a225551 OMA.KQK.LowerSec2

variable {n M : ℕ} {k r a b x t : ℤ} {w q z : V}

lemma paid_remote {j : ℤ} {v : V} (hv : Small 8 v) (hj : j ≤ 0)
    (far : ¬ Small 8 (j-v.1,j-v.2)) :
    ∃ i < 21, let y := -((i:ℕ):ℤ)
              j ≤ y ∧ (y = j ∨ y = -20) ∧ 9 ≤ UC.cheb (y-v.1) (y-v.2) ∧
              slot (y-v.1,y-v.2) = slot (j-v.1,j-v.2) := by
  simp only [Small] at hv far
  refine ⟨min 20 (-j).toNat,by omega,?_⟩
  dsimp only
  refine ⟨by omega,by omega,by unfold UC.cheb;omega,?_⟩
  by_cases h : -20 ≤ j
  · rw [show -((min 20 (-j).toNat:ℕ):ℤ) = j by omega]
  apply slot_same
  simp only [OMA.KQK.Upper.matchQ,OMA.KQK.Upper.same]
  omega

lemma compass_win (d : EntryData n M k r a b x t w q z)
    (hz : Small 8 (relative k z))
    (ok : compass KU.atLayer r a b x t (relative k w) (w-z) = true) :
    Win n M w q z := by
  have eq : relative k w - (w-z) = relative k z := by
    ext <;> simp [relative] <;> omega
  simp only [compass,eq,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  rcases ok with all|⟨⟨⟨rfl,rfl⟩,rfl⟩,paid⟩
  · have pick : ∃ f, 9 ≤ (turnV f (q-z)).1.natAbs := by
      have far := d.far
      unfold Small at far
      by_cases h : 9 ≤ (q-z).1.natAbs
      · exact ⟨false,h⟩
      exact ⟨true,show 9 ≤ (q-z).2.natAbs by omega⟩
    obtain ⟨f,lo⟩ := pick
    apply arm_win d f lo
    apply List.all_eq_true.mp (List.all_eq_true.mp all f (by cases f <;> simp))
    simp only [List.mem_cons,List.not_mem_nil,or_false,clip9]
    omega
  have p := d.route
  have bounds := p.bounds
  obtain ⟨j,hj,e⟩ : ∃ j, j ≤ 1-a ∧ q = mark k j := by
    rcases p.mode with bad|⟨_,⟨bad,_⟩|⟨_,_,j,_,le,e⟩⟩
    · contradiction
    · contradiction
    exact ⟨j,le,e⟩
  have a1 : 1 ≤ a := by
    rcases p.mode with bad|⟨_,⟨bad,_⟩|⟨_,be,_⟩⟩ <;> omega
  have qz : q-z = (j-(relative k z).1,j-(relative k z).2) := by
    rw [e];ext <;> simp [relative,mark] <;> omega
  have far := d.far
  rw [qz] at far
  have ha : a ≤ 14 := by
    have orig := d.origin rfl
    have hp := d.close
    simp only [Small,relative,orig,place,Prod.fst_sub] at hp hz
    omega
  obtain ⟨i,hi,le,mode,big,same⟩ := paid_remote hz (by omega : j ≤ 0) far
  have hit := List.all_eq_true.mp paid i (List.mem_range.mpr hi)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at hit
  have hp : Small 8 (w-z) := by have := d.close;unfold Small at this ⊢;omega
  apply win_cover d.board d.budget d.start hp
  rw [qz,← same]
  exact hit.resolve_left (by omega)

lemma run_win (d : EntryData n M k r a b x t w q z)
    (hz : Small 8 (relative k z))
    (ok : runEntry KU.atLayer r a b x t (relative k w) (w-z) = true) :
    Win n M w q z := by
  have bd := d.budget
  have he := depth_eq d.board z
  have eq : relative k w - (w-z) = relative k z := by ext <;> simp [relative] <;> omega
  unfold runEntry at ok
  dsimp only at ok
  rw [Bool.or_eq_true,Bool.or_eq_true] at ok
  rcases ok with (bad|high)|comp
  · simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,eq] at bad
    obtain ⟨⟨rfl,rfl⟩,e⟩ := bad
    have far := d.far
    rcases d.route.mode with h|⟨_,⟨_,i,lo,hi,rfl⟩|⟨h,_⟩⟩
    · contradiction
    · simp only [depth0,relative] at e
      simp only [Small,mark,Prod.fst_sub,Prod.snd_sub] at far
      omega
    contradiction
  · rw [eq] at high
    split at high
    · apply any_two d.board.large d.start
      · unfold Small;unfold UC.cheb at *;omega
      · simp only [decide_eq_true_eq] at high;omega
    split at high
    · apply any_five d.board.large d.start
      · unfold Small;unfold UC.cheb at *;omega
      · simp only [decide_eq_true_eq] at high;omega
    apply any_six d.board.large d.start d.close
    simp only [decide_eq_true_eq] at high;omega
  exact compass_win d hz comp

end OMA.KQK.UpperSound2

namespace OMA.KQK.UpperSound2
open OMA.S_oeis_a225551 OMA.KQK.LowerSec2

lemma start_gap {n : ℕ} {w q z : V} (h : Start n w q z) : ¬ Small 1 (w-z) := by
  intro close
  have := dist_iff.mpr close
  have := king_far.mpr ⟨h.2.2.2.2.2.1,h.2.2.2.2.2.2.1⟩
  omega

lemma arms_win {n M : ℕ} {k r a b x : ℤ} {q z : V}
    (d : EntryData n M k r a b x 0 (place k a b) q z)
    (ha : a ≤ 5) (c : cheb (place k a b) z ≤ 2 ∨ Center r a x) :
    Win n M (place k a b) q z := by
  have p := d.route
  have hb := p.bounds
  have hx : x = 0 ∨ x = 1 := p.mode.imp_right And.left
  have hp := d.close
  have hz : Small 8 (relative k z) := by
    rcases c with low|cc
    · have hl := dist_iff.mp low
      simp only [Small,relative,place,Prod.fst_sub,Prod.snd_sub] at hl ⊢
      omega
    · simp only [Small,relative,place,Prod.fst_sub,Prod.snd_sub] at hp ⊢
      unfold Center at cc;omega
  have scan := scanArms d.board.parity (by omega : 0 ≤ a) ha (stripe (place k a b-z))
  simp only [armsTest,List.all_eq_true,List.mem_range] at scan
  have g := scan b.toNat (by omega) x.toNat (by omega)
  rw [show (b.toNat:ℤ) = b by omega,show (x.toNat:ℤ) = x by omega,Bool.or_eq_true] at g
  have valid := g.resolve_left (by
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
    rcases p.mode with e|⟨_,⟨e,_⟩|⟨_,e,_⟩⟩ <;> omega)
  apply run_win d hz
  rw [show relative k (place k a b) = (-a,-b) by ext <;> simp [relative,place] <;> omega]
  have hit := grid_test valid (p:=place k a b-z) (by
    split
    · exact hp
    apply dist_iff.mp
    unfold Center at c
    omega) (start_gap d.start)
  simpa only [bne_self_eq_false, Bool.false_or] using hit

lemma first_win {n M : ℕ} {k r a b : ℤ} {q z w : V}
    (d : EntryData n M k r a b 1 1 w q z)
    (c : Center r a 1) (lo : 5 ≤ cheb w z)
    (ch : Chase 1 (place k a b) w q z false) :
    Win n M w q z := by
  have p := d.route
  have hb := p.bounds
  have hr := d.board.parity
  have shape : b = 0 ∧ a = 1-r := by
    unfold Center at c
    rcases p.mode with e|⟨_,⟨e,_⟩|⟨e,f,_⟩⟩ <;> omega
  obtain ⟨rfl,ha⟩ := shape
  let i := (w.1-k+a+1).toNat
  let j := (w.2-k+1).toNat
  have X := ch.x
  have Y := ch.y
  simp only [Track,place,Bool.false_eq_true,if_false] at X Y
  have hi : i < 3 ∧ (i:ℤ)-1 = w.1-k+a := by unfold i;omega
  have hj : j < 3 ∧ (j:ℤ)-1 = w.2-k := by unfold j;omega
  have scan := scanChase hr ha hi.1 (stripe (w-z))
  have test := List.all_eq_true.mp scan j (List.mem_range.mpr hj.1)
  have hp := d.close
  have g := grid_test test hp (start_gap d.start)
  simp only [bne_self_eq_false,Bool.false_or,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at g
  have hz : Small 8 (relative k z) := by
    simp only [relative,Small,Prod.fst_sub,Prod.snd_sub] at hp ⊢
    omega
  apply run_win d hz
  rw [show relative k w = ((i:ℤ)-1-a,(j:ℤ)-1) by ext <;> simp only [relative] <;> omega]
  apply g.resolve_left
  rintro (small|bad)
  · have close : Small 4 (w-z) := by unfold Small;unfold UC.cheb at small;omega
    have := dist_iff.mpr close;omega
  · have good : follows ((i:ℤ)-1) (w-z).1 && follows ((j:ℤ)-1) (w-z).2 := by
      simp only [follows,Prod.fst_sub,Prod.snd_sub,Bool.and_eq_true,Bool.or_eq_true,
        decide_eq_true_eq,beq_iff_eq]
      omega
    exact Bool.false_ne_true (bad.symm.trans good)

theorem upper_large (n : ℕ) (hn : 18 ≤ n) :
    (a n : ℤ) ≤ 2 * (n:ℤ) - 3 - ((n / 2 : ℕ) : ℤ) := by
  let k : ℤ := ((n-1)/2 : ℕ)
  let r := (n:ℤ)-2*k-1
  have board : Board n k r := ⟨hn,by unfold r;omega,by unfold r k;omega⟩
  apply (upper_or_remote board).resolve_right
  rintro ⟨M,a,b,x,t,w,q,z,p,budget,h,fail,ha,hi,far,stop⟩
  have hr := board.parity
  have size := board.size
  have bounds := p.bounds
  have hx : x = 0 ∨ x = 1 := p.mode.imp_right And.left
  have times : t = 0 ∨ t = 1 := stop.imp And.left And.left
  have d : EntryData n M k r a b x t w q z := by
    refine ⟨board,p,h,by omega,by omega,dist_iff.mp hi,far,?_,?_⟩
    · rintro rfl
      exact (stop.resolve_right (fun h => by have := h.1;omega)).2.1
    · intro e
      exact (stop.resolve_right (fun h => by have := h.2.1;omega)).1
  apply fail
  rcases stop with ⟨rfl,rfl,c⟩|⟨rfl,rfl,c,g,ch⟩
  · exact arms_win d ha c
  exact first_win d c g ch

end OMA.KQK.UpperSound2

theorem OMA.solution : OMA.R_oeis_a225551_R2.H2 := OMA.KQK.UpperSound2.upper_large
