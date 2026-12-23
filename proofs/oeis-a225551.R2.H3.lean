import OMAReductions.R_oeis_a225551_R2

namespace OMA.KQK.SmallBoards

open OMA.S_oeis_a225551

/-!
# Small Boards (`9 ≤ n ≤ 17`) via 4D Super-Bitboard Retrograde
-/

-- ============================================================================
-- 1. Core bitboard definitions (pure Nat, lint-clean)
-- ============================================================================

def repBlock (v w : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => v ||| (repBlock v w k <<< w)

def mkBM (n : Nat) : Nat :=
  repBlock ((1 <<< n) - 1) (n + 1) n

def broadcastQ (n b : Nat) : Nat :=
  let sB := n + 1
  let bBits := sB * sB
  let oneQRow := repBlock b bBits n
  repBlock oneQRow (sB * bBits) n

def allBM (n : Nat) : Nat := broadcastQ n (mkBM n)

def bitB (sB bx by_ : Nat) : Nat := 1 <<< (by_ * sB + bx)

def qOff (sQ bBits qx qy : Nat) : Nat := (qy * sQ + qx) * bBits

def pos (n qx qy bx by_ : Nat) : Nat :=
  (qy * (n + 1) + qx) * ((n + 1) * (n + 1)) + by_ * (n + 1) + bx

def dilateAllB (bmAll sB x : Nat) : Nat :=
  let h := (x <<< 1) ||| (x >>> 1)
  let bh := x ||| h
  ((bh <<< sB) ||| (bh >>> sB) ||| h) &&& bmAll

def fillQL (qStep pass x : Nat) : Nat :=
  let s0 := (x <<< qStep) &&& pass
  let p0 := pass &&& (pass <<< qStep)
  let s1 := s0 ||| ((s0 <<< qStep) &&& p0)
  let p1 := p0 &&& (p0 <<< qStep)
  let s2 := s1 ||| ((s1 <<< (2 * qStep)) &&& p1)
  let p2 := p1 &&& (p1 <<< (2 * qStep))
  let s3 := s2 ||| ((s2 <<< (4 * qStep)) &&& p2)
  let p3 := p2 &&& (p2 <<< (4 * qStep))
  s3 ||| ((s3 <<< (8 * qStep)) &&& p3)

def fillQR (qStep pass x : Nat) : Nat :=
  let s0 := (x >>> qStep) &&& pass
  let p0 := pass &&& (pass >>> qStep)
  let s1 := s0 ||| ((s0 >>> qStep) &&& p0)
  let p1 := p0 &&& (p0 >>> qStep)
  let s2 := s1 ||| ((s1 >>> (2 * qStep)) &&& p1)
  let p2 := p1 &&& (p1 >>> (2 * qStep))
  let s3 := s2 ||| ((s2 >>> (4 * qStep)) &&& p2)
  let p3 := p2 &&& (p2 >>> (4 * qStep))
  s3 ||| ((s3 >>> (8 * qStep)) &&& p3)

def queenWinAll (sQ bBits pass x : Nat) : Nat :=
  let rStep := sQ * bBits
  fillQL bBits pass x ||| fillQR bBits pass x |||
  fillQL rStep pass x ||| fillQR rStep pass x |||
  fillQL (rStep + bBits) pass x ||| fillQR (rStep + bBits) pass x |||
  fillQL (rStep - bBits) pass x ||| fillQR (rStep - bBits) pass x

def kingSafeB (bm sB wx wy : Nat) : Nat :=
  let wb := bitB sB wx wy
  let adj := wb ||| dilateAllB bm sB wb
  bm &&& (bm ^^^ adj)

def mkDiagQB (n : Nat) : Nat :=
  let sB := n + 1
  let bBits := sB * sB
  let row := repBlock 1 (bBits + 1) n
  repBlock row (sB * bBits + sB) n

structure WStatic where
  wx : Nat
  wy : Nat
  pass : Nat
  leg : Nat
  cap : Nat
  kq : Nat
  notStale : Nat

def mkWStatic (n bmAll diagQB bm : Nat) (wx wy : Nat) : WStatic :=
  let sB := n + 1
  let bBits := sB * sB
  let wSlotMask := bm <<< (qOff sB bBits wx wy)
  let pass := bmAll ^^^ wSlotMask
  let ks := kingSafeB bm sB wx wy
  let ksAll := (broadcastQ n ks) &&& pass
  let qbAll := diagQB &&& pass
  let attAll := (queenWinAll sB bBits pass qbAll) &&& pass
  let leg := ksAll &&& (bmAll ^^^ attAll) &&& (bmAll ^^^ qbAll)
  let cap := ksAll &&& qbAll
  let kq := ksAll &&& (bmAll ^^^ qbAll)
  let dLeg := dilateAllB bmAll sB (leg ||| cap)
  let notStale := (ksAll &&& (bmAll ^^^ leg)) ||| dLeg
  { wx := wx, wy := wy, pass := pass, leg := leg, cap := cap, kq := kq, notStale := notStale }

def stepW (bmAll sB sQ bBits : Nat) (st : WStatic) (xSelf kingWin : Nat) : Nat × Bool :=
  let qw := queenWinAll sQ bBits st.pass xSelf
  let win := qw ||| kingWin
  let esc := st.leg &&& (bmAll ^^^ win)
  let dEsc := dilateAllB bmAll sB (esc ||| st.cap)
  let y := st.kq &&& st.notStale &&& (bmAll ^^^ dEsc)
  (y, esc == 0)

def zipOr : List Nat → List Nat → List Nat
  | a :: as_, b :: bs => (a ||| b) :: zipOr as_ bs
  | _, _ => []

def zeroRow : Nat → List Nat
  | 0 => []
  | k + 1 => 0 :: zeroRow k

def shiftRDropL : List Nat → List Nat
  | [] => []
  | [_] => []
  | a :: r => a :: shiftRDropL r

def shiftR : List Nat → List Nat
  | [] => []
  | xs => 0 :: shiftRDropL xs

def shiftL : List Nat → List Nat
  | [] => []
  | _ :: xs => xs ++ [0]

def dilateWRow (r : List Nat) : List Nat :=
  zipOr (shiftL r) (shiftR r)

def dilateWGridGo : List Nat → List (List Nat) → List (List Nat)
  | _, [] => []
  | prev, [cur] =>
    let h := dilateWRow cur
    let up := zipOr prev (dilateWRow prev)
    [zipOr h up]
  | prev, cur :: nxt :: rest =>
    let h := dilateWRow cur
    let up := zipOr prev (dilateWRow prev)
    let dn := zipOr nxt (dilateWRow nxt)
    zipOr h (zipOr up dn) :: dilateWGridGo cur (nxt :: rest)

def dilateWGrid (n : Nat) (g : List (List Nat)) : List (List Nat) :=
  dilateWGridGo (zeroRow n) g

def mkAllStaticsRow (n bmAll diagQB bm wy : Nat) : Nat → List WStatic
  | 0 => []
  | kx + 1 =>
    let wx := n - 1 - kx
    mkWStatic n bmAll diagQB bm wx wy :: mkAllStaticsRow n bmAll diagQB bm wy kx

def mkAllStaticsRows (n bmAll diagQB bm : Nat) : Nat → List (List WStatic)
  | 0 => []
  | ky + 1 =>
    let wy := n - 1 - ky
    mkAllStaticsRow n bmAll diagQB bm wy n :: mkAllStaticsRows n bmAll diagQB bm ky

def mkAllStatics (n : Nat) : List (List WStatic) :=
  let bm := mkBM n
  let bmAll := allBM n
  let diagQB := mkDiagQB n
  mkAllStaticsRows n bmAll diagQB bm n

def stepRowCols (bmAll sB sQ bBits : Nat) :
    List WStatic → List Nat → List Nat → List Nat × Bool
  | st :: sts, xf :: xfs, kw :: kws =>
    let (y, aw1) := stepW bmAll sB sQ bBits st xf kw
    let (ys, aw2) := stepRowCols bmAll sB sQ bBits sts xfs kws
    (y :: ys, aw1 && aw2)
  | _, _, _ => ([], true)

def stepAllRows (bmAll sB sQ bBits : Nat) :
    List (List WStatic) → List (List Nat) → List (List Nat) → List (List Nat) × Bool
  | stR :: stRs, xR :: xRs, kwR :: kwRs =>
    let (yR, aw1) := stepRowCols bmAll sB sQ bBits stR xR kwR
    let (yRs, aw2) := stepAllRows bmAll sB sQ bBits stRs xRs kwRs
    (yR :: yRs, aw1 && aw2)
  | _, _, _ => ([], true)

def initX (n : Nat) : List (List Nat) :=
  let sB := n + 1
  let bmAll := allBM n
  let statics := mkAllStatics n
  statics.map fun row => row.map fun st =>
    let dEsc := dilateAllB bmAll sB (st.leg ||| st.cap)
    st.kq &&& st.notStale &&& (bmAll ^^^ dEsc)

def runSuperLoop (n : Nat) (statics : List (List WStatic)) :
    Nat → List (List Nat) → Bool → Bool × Bool
  | 0, _, prev => (prev, false)
  | r + 1, curX, prev =>
    let sB := n + 1
    let bBits := sB * sB
    let bmAll := allBM n
    let kingWins := dilateWGrid n curX
    let (nextX, allWon) := stepAllRows bmAll sB sB bBits statics curX kingWins
    if r == 0 then (allWon, prev)
    else runSuperLoop n statics r nextX allWon

def runSuper (n rounds : Nat) : Bool × Bool :=
  runSuperLoop n (mkAllStatics n) rounds (initX n) false

-- ============================================================================


abbrev Grid := List (List Nat)
def advanceGrid (n : Nat) (x : Grid) : Grid :=
  (stepAllRows (allBM n) (n+1) (n+1) ((n+1)*(n+1)) (mkAllStatics n) x (dilateWGrid n x)).1
def advanceN (n : Nat) : Nat → Grid → Grid
  | 0, x => x
  | k+1, x => advanceN n k (advanceGrid n x)
theorem advance_eq (n r k : Nat) (x : Grid) (b : Bool) :
    runSuperLoop n (mkAllStatics n) (r+2+k) x b =
    runSuperLoop n (mkAllStatics n) (r+2) (advanceN n k x) false := by
  induction k generalizing x b with
  | zero => rw [Nat.add_zero, advanceN]; conv => lhs; rw [runSuperLoop]
            conv => rhs; rw [runSuperLoop]
            simp
  | succ k ih =>
    rw [← Nat.add_assoc, runSuperLoop, advanceN]
    simp only [Nat.add_eq_zero, Nat.succ_ne_zero, false_and, ↓reduceIte, beq_iff_eq]
    exact ih _ _


set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board17after3 : Grid := eval% advanceN 17 3 (initX 17)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board17after6 : Grid := eval% advanceN 17 3 board17after3
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board17after9 : Grid := eval% advanceN 17 3 board17after6
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board17after12 : Grid := eval% advanceN 17 3 board17after9
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board17after15 : Grid := eval% advanceN 17 3 board17after12
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board17after18 : Grid := eval% advanceN 17 3 board17after15
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board17after21 : Grid := eval% advanceN 17 3 board17after18
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem board17after3_ok : board17after3 = advanceN 17 3 (initX 17) := by decide +kernel
theorem board17after6_ok : board17after6 = advanceN 17 3 board17after3 := by decide +kernel
theorem board17after9_ok : board17after9 = advanceN 17 3 board17after6 := by decide +kernel
theorem board17after12_ok : board17after12 = advanceN 17 3 board17after9 := by decide +kernel
theorem board17after15_ok : board17after15 = advanceN 17 3 board17after12 := by decide +kernel
theorem board17after18_ok : board17after18 = advanceN 17 3 board17after15 := by decide +kernel
theorem board17after21_ok : board17after21 = advanceN 17 3 board17after18 := by decide +kernel
theorem last17 : runSuperLoop 17 (mkAllStatics 17) 2 board17after21 false = (true, false) := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
lemma run_n17 : runSuper 17 23 = (true, false) := by
  unfold runSuper
  rw [advance_eq 17 18 3, ← board17after3_ok,
    advance_eq 17 15 3, ← board17after6_ok,
    advance_eq 17 12 3, ← board17after9_ok,
    advance_eq 17 9 3, ← board17after12_ok,
    advance_eq 17 6 3, ← board17after15_ok,
    advance_eq 17 3 3, ← board17after18_ok,
    advance_eq 17 0 3, ← board17after21_ok]
  exact last17

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board16after3 : Grid := eval% advanceN 16 3 (initX 16)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board16after6 : Grid := eval% advanceN 16 3 board16after3
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board16after9 : Grid := eval% advanceN 16 3 board16after6
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board16after12 : Grid := eval% advanceN 16 3 board16after9
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board16after15 : Grid := eval% advanceN 16 3 board16after12
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board16after18 : Grid := eval% advanceN 16 3 board16after15
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem board16after3_ok : board16after3 = advanceN 16 3 (initX 16) := by decide +kernel
theorem board16after6_ok : board16after6 = advanceN 16 3 board16after3 := by decide +kernel
theorem board16after9_ok : board16after9 = advanceN 16 3 board16after6 := by decide +kernel
theorem board16after12_ok : board16after12 = advanceN 16 3 board16after9 := by decide +kernel
theorem board16after15_ok : board16after15 = advanceN 16 3 board16after12 := by decide +kernel
theorem board16after18_ok : board16after18 = advanceN 16 3 board16after15 := by decide +kernel
theorem last16 : runSuperLoop 16 (mkAllStatics 16) 3 board16after18 false = (true, false) := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
lemma run_n16 : runSuper 16 21 = (true, false) := by
  unfold runSuper
  rw [advance_eq 16 16 3, ← board16after3_ok,
    advance_eq 16 13 3, ← board16after6_ok,
    advance_eq 16 10 3, ← board16after9_ok,
    advance_eq 16 7 3, ← board16after12_ok,
    advance_eq 16 4 3, ← board16after15_ok,
    advance_eq 16 1 3, ← board16after18_ok]
  exact last16

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board15after3 : Grid := eval% advanceN 15 3 (initX 15)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board15after6 : Grid := eval% advanceN 15 3 board15after3
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board15after9 : Grid := eval% advanceN 15 3 board15after6
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board15after12 : Grid := eval% advanceN 15 3 board15after9
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board15after15 : Grid := eval% advanceN 15 3 board15after12
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board15after18 : Grid := eval% advanceN 15 3 board15after15
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem board15after3_ok : board15after3 = advanceN 15 3 (initX 15) := by decide +kernel
theorem board15after6_ok : board15after6 = advanceN 15 3 board15after3 := by decide +kernel
theorem board15after9_ok : board15after9 = advanceN 15 3 board15after6 := by decide +kernel
theorem board15after12_ok : board15after12 = advanceN 15 3 board15after9 := by decide +kernel
theorem board15after15_ok : board15after15 = advanceN 15 3 board15after12 := by decide +kernel
theorem board15after18_ok : board15after18 = advanceN 15 3 board15after15 := by decide +kernel
theorem last15 : runSuperLoop 15 (mkAllStatics 15) 2 board15after18 false = (true, false) := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
lemma run_n15 : runSuper 15 20 = (true, false) := by
  unfold runSuper
  rw [advance_eq 15 15 3, ← board15after3_ok,
    advance_eq 15 12 3, ← board15after6_ok,
    advance_eq 15 9 3, ← board15after9_ok,
    advance_eq 15 6 3, ← board15after12_ok,
    advance_eq 15 3 3, ← board15after15_ok,
    advance_eq 15 0 3, ← board15after18_ok]
  exact last15

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board14after3 : Grid := eval% advanceN 14 3 (initX 14)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board14after6 : Grid := eval% advanceN 14 3 board14after3
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board14after9 : Grid := eval% advanceN 14 3 board14after6
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board14after12 : Grid := eval% advanceN 14 3 board14after9
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board14after15 : Grid := eval% advanceN 14 3 board14after12
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem board14after3_ok : board14after3 = advanceN 14 3 (initX 14) := by decide +kernel
theorem board14after6_ok : board14after6 = advanceN 14 3 board14after3 := by decide +kernel
theorem board14after9_ok : board14after9 = advanceN 14 3 board14after6 := by decide +kernel
theorem board14after12_ok : board14after12 = advanceN 14 3 board14after9 := by decide +kernel
theorem board14after15_ok : board14after15 = advanceN 14 3 board14after12 := by decide +kernel
theorem last14 : runSuperLoop 14 (mkAllStatics 14) 3 board14after15 false = (true, false) := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
lemma run_n14 : runSuper 14 18 = (true, false) := by
  unfold runSuper
  rw [advance_eq 14 13 3, ← board14after3_ok,
    advance_eq 14 10 3, ← board14after6_ok,
    advance_eq 14 7 3, ← board14after9_ok,
    advance_eq 14 4 3, ← board14after12_ok,
    advance_eq 14 1 3, ← board14after15_ok]
  exact last14

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board13after3 : Grid := eval% advanceN 13 3 (initX 13)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board13after6 : Grid := eval% advanceN 13 3 board13after3
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board13after9 : Grid := eval% advanceN 13 3 board13after6
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board13after12 : Grid := eval% advanceN 13 3 board13after9
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board13after15 : Grid := eval% advanceN 13 3 board13after12
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem board13after3_ok : board13after3 = advanceN 13 3 (initX 13) := by decide +kernel
theorem board13after6_ok : board13after6 = advanceN 13 3 board13after3 := by decide +kernel
theorem board13after9_ok : board13after9 = advanceN 13 3 board13after6 := by decide +kernel
theorem board13after12_ok : board13after12 = advanceN 13 3 board13after9 := by decide +kernel
theorem board13after15_ok : board13after15 = advanceN 13 3 board13after12 := by decide +kernel
theorem last13 : runSuperLoop 13 (mkAllStatics 13) 2 board13after15 false = (true, false) := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
lemma run_n13 : runSuper 13 17 = (true, false) := by
  unfold runSuper
  rw [advance_eq 13 12 3, ← board13after3_ok,
    advance_eq 13 9 3, ← board13after6_ok,
    advance_eq 13 6 3, ← board13after9_ok,
    advance_eq 13 3 3, ← board13after12_ok,
    advance_eq 13 0 3, ← board13after15_ok]
  exact last13

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board12after3 : Grid := eval% advanceN 12 3 (initX 12)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board12after6 : Grid := eval% advanceN 12 3 board12after3
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board12after9 : Grid := eval% advanceN 12 3 board12after6
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board12after12 : Grid := eval% advanceN 12 3 board12after9
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem board12after3_ok : board12after3 = advanceN 12 3 (initX 12) := by decide +kernel
theorem board12after6_ok : board12after6 = advanceN 12 3 board12after3 := by decide +kernel
theorem board12after9_ok : board12after9 = advanceN 12 3 board12after6 := by decide +kernel
theorem board12after12_ok : board12after12 = advanceN 12 3 board12after9 := by decide +kernel
theorem last12 : runSuperLoop 12 (mkAllStatics 12) 3 board12after12 false = (true, false) := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
lemma run_n12 : runSuper 12 15 = (true, false) := by
  unfold runSuper
  rw [advance_eq 12 10 3, ← board12after3_ok,
    advance_eq 12 7 3, ← board12after6_ok,
    advance_eq 12 4 3, ← board12after9_ok,
    advance_eq 12 1 3, ← board12after12_ok]
  exact last12

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board11after3 : Grid := eval% advanceN 11 3 (initX 11)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board11after6 : Grid := eval% advanceN 11 3 board11after3
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board11after9 : Grid := eval% advanceN 11 3 board11after6
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board11after12 : Grid := eval% advanceN 11 3 board11after9
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem board11after3_ok : board11after3 = advanceN 11 3 (initX 11) := by decide +kernel
theorem board11after6_ok : board11after6 = advanceN 11 3 board11after3 := by decide +kernel
theorem board11after9_ok : board11after9 = advanceN 11 3 board11after6 := by decide +kernel
theorem board11after12_ok : board11after12 = advanceN 11 3 board11after9 := by decide +kernel
theorem last11 : runSuperLoop 11 (mkAllStatics 11) 2 board11after12 false = (true, false) := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
lemma run_n11 : runSuper 11 14 = (true, false) := by
  unfold runSuper
  rw [advance_eq 11 9 3, ← board11after3_ok,
    advance_eq 11 6 3, ← board11after6_ok,
    advance_eq 11 3 3, ← board11after9_ok,
    advance_eq 11 0 3, ← board11after12_ok]
  exact last11

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board10after3 : Grid := eval% advanceN 10 3 (initX 10)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board10after6 : Grid := eval% advanceN 10 3 board10after3
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board10after9 : Grid := eval% advanceN 10 3 board10after6
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem board10after3_ok : board10after3 = advanceN 10 3 (initX 10) := by decide +kernel
theorem board10after6_ok : board10after6 = advanceN 10 3 board10after3 := by decide +kernel
theorem board10after9_ok : board10after9 = advanceN 10 3 board10after6 := by decide +kernel
theorem last10 : runSuperLoop 10 (mkAllStatics 10) 3 board10after9 false = (true, false) := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
lemma run_n10 : runSuper 10 12 = (true, false) := by
  unfold runSuper
  rw [advance_eq 10 7 3, ← board10after3_ok,
    advance_eq 10 4 3, ← board10after6_ok,
    advance_eq 10 1 3, ← board10after9_ok]
  exact last10

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board9after3 : Grid := eval% advanceN 9 3 (initX 9)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board9after6 : Grid := eval% advanceN 9 3 board9after3
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def board9after9 : Grid := eval% advanceN 9 3 board9after6
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
theorem board9after3_ok : board9after3 = advanceN 9 3 (initX 9) := by decide +kernel
theorem board9after6_ok : board9after6 = advanceN 9 3 board9after3 := by decide +kernel
theorem board9after9_ok : board9after9 = advanceN 9 3 board9after6 := by decide +kernel
theorem last9 : runSuperLoop 9 (mkAllStatics 9) 2 board9after9 false = (true, false) := by decide +kernel
end
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
lemma run_n9 : runSuper 9 11 = (true, false) := by
  unfold runSuper
  rw [advance_eq 9 6 3, ← board9after3_ok,
    advance_eq 9 3 3, ← board9after6_ok,
    advance_eq 9 0 3, ← board9after9_ok]
  exact last9

-- 2. Basic chess & bitboard helpers
-- ============================================================================

lemma win_mono {n k1 k2 : Nat} {wk q bk : Int × Int} (h : k1 ≤ k2) :
    Win n k1 wk q bk → Win n k2 wk q bk := by
  induction k1 generalizing k2 wk q bk with
  | zero => intro hw; exact False.elim hw
  | succ k ih =>
    cases k2 with
    | zero => omega
    | succ k2' =>
      intro ⟨wk', q', hm, hns, hrep⟩
      refine ⟨wk', q', hm, hns, fun b hb => ?_⟩
      obtain ⟨hne, hw⟩ := hrep b hb
      exact ⟨hne, ih (by omega) hw⟩

lemma onBoard_nat {n : Nat} {s : Int × Int} (hs : OnBoard n s) :
    ∃ x y : Nat, x < n ∧ y < n ∧ s = ((x : Int), (y : Int)) := by
  unfold OnBoard at hs
  refine ⟨s.1.toNat, s.2.toNat, ?_, ?_, ?_⟩
  · omega
  · omega
  · ext <;> dsimp <;> omega

lemma onBoard_of_lt {n x y : Nat} (hx : x < n) (hy : y < n) :
    OnBoard n ((x : Int), (y : Int)) := by
  exact ⟨by omega, by omega, by omega, by omega⟩

lemma kadj_symm {a b : Int × Int} : KAdj a b ↔ KAdj b a := by
  unfold KAdj
  constructor <;> rintro ⟨hne, h1, h2⟩
  · exact ⟨hne.symm, by rw [abs_sub_comm]; exact h1, by rw [abs_sub_comm]; exact h2⟩
  · exact ⟨hne.symm, by rw [abs_sub_comm]; exact h1, by rw [abs_sub_comm]; exact h2⟩

lemma slide_symm {blk : Int × Int → Prop} {a b : Int × Int} :
    Slide blk a b ↔ Slide blk b a := by
  have symm1 : ∀ {u v : Int × Int}, Slide blk u v → Slide blk v u := by
    rintro u v ⟨d, hd, k, hk, heq, hnb⟩
    refine ⟨(-d.1, -d.2), ?_, k, hk, ?_, ?_⟩
    · simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp at h1 h2
      ext <;> dsimp <;> linarith
    · intro j hj1 hjk
      have hsub : 1 ≤ k - j ∧ k - j < k := by omega
      have h := hnb (k - j) hsub.1 hsub.2
      have hpt : (v.1 + (j : Int) * (-d.1), v.2 + (j : Int) * (-d.2)) =
          (u.1 + ((k - j : Nat) : Int) * d.1, u.2 + ((k - j : Nat) : Int) * d.2) := by
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        have hkj : ((k - j : Nat) : Int) = (k : Int) - (j : Int) := by omega
        dsimp at h1 h2
        ext <;> dsimp <;> rw [hkj] <;> linarith
      rwa [hpt]
  exact ⟨symm1, symm1⟩

lemma testBit_repBlock (v w : Nat) (hw : 0 < w) (hv : ∀ j, w ≤ j → v.testBit j = false) :
    ∀ k idx, (repBlock v w k).testBit idx = (decide (idx / w < k) && v.testBit (idx % w)) := by
  intro k
  induction k with
  | zero => intro idx; simp [repBlock]
  | succ k ih =>
    intro idx
    simp only [repBlock, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases h : idx < w
    · have hdiv : idx / w = 0 := Nat.div_eq_of_lt h
      have hmod : idx % w = idx := Nat.mod_eq_of_lt h
      have hge : ¬ (w ≤ idx) := by omega
      simp [hdiv, hmod, hge]
    · have hge : w ≤ idx := by omega
      have hv0 : v.testBit idx = false := hv idx hge
      have hdiv : idx / w = (idx - w) / w + 1 := by
        have := Nat.div_eq_sub_div hw hge; omega
      have hmod : (idx - w) % w = idx % w := by
        have := Nat.mod_eq_sub_mod hge; omega
      rw [hv0, Bool.false_or, decide_eq_true hge, Bool.true_and, ih (idx - w), hdiv, hmod]
      have hlt : ((idx - w) / w < k) ↔ ((idx - w) / w + 1 < k + 1) := by omega
      rw [decide_eq_decide.mpr hlt]

lemma testBit_pow2_sub_one (n j : Nat) : ((1 <<< n) - 1).testBit j = decide (j < n) := by
  rw [Nat.shiftLeft_eq, one_mul]
  exact Nat.testBit_two_pow_sub_one n j

lemma testBit_mkBM (n idx : Nat) :
    (mkBM n).testBit idx = (decide (idx / (n + 1) < n) && decide (idx % (n + 1) < n)) := by
  unfold mkBM
  rw [testBit_repBlock _ (n + 1) (by omega)]
  · rw [testBit_pow2_sub_one]
  · intro j hj; rw [testBit_pow2_sub_one]; simp; omega

lemma testBit_broadcastQ (n b idx : Nat) (hb : ∀ j, (n + 1) * (n + 1) ≤ j → b.testBit j = false) :
    let sB := n + 1
    let bBits := sB * sB
    (broadcastQ n b).testBit idx =
      (decide (idx / (sB * bBits) < n) &&
       decide ((idx % (sB * bBits)) / bBits < n) &&
       b.testBit (idx % bBits)) := by
  intro sB bBits
  unfold broadcastQ
  have hbBits_pos : 0 < bBits := by dsimp [bBits, sB]; positivity
  have hsB_pos : 0 < sB := by dsimp [sB]; omega
  have hrow_pos : 0 < sB * bBits := Nat.mul_pos hsB_pos hbBits_pos
  have hrow_bound : ∀ j, sB * bBits ≤ j → (repBlock b bBits n).testBit j = false := by
    intro j hj
    rw [testBit_repBlock b bBits hbBits_pos hb]
    have hdiv : n ≤ j / bBits := by
      have : n * bBits ≤ j := by
        have : n * bBits ≤ sB * bBits := Nat.mul_le_mul_right bBits (by dsimp [sB]; omega)
        omega
      exact (Nat.le_div_iff_mul_le hbBits_pos).mpr this
    have : ¬ (j / bBits < n) := by omega
    simp [this]
  rw [testBit_repBlock _ (sB * bBits) hrow_pos hrow_bound, testBit_repBlock b bBits hbBits_pos hb]
  have hmod : (idx % (sB * bBits)) % bBits = idx % bBits := Nat.mod_mul_left_mod idx sB bBits
  rw [hmod, Bool.and_assoc]

lemma pos_div_mod (n qx qy bx by_ : Nat)
    (hqx : qx < n) (hqy : qy < n) (hbx : bx < n) (hby : by_ < n) :
    pos n qx qy bx by_ % ((n + 1) * (n + 1)) = by_ * (n + 1) + bx ∧
    pos n qx qy bx by_ / ((n + 1) * (n + 1)) = qy * (n + 1) + qx ∧
    (pos n qx qy bx by_ % ((n + 1) * (n + 1))) / (n + 1) = by_ ∧
    (pos n qx qy bx by_ % ((n + 1) * (n + 1))) % (n + 1) = bx ∧
    (pos n qx qy bx by_ / ((n + 1) * (n + 1))) / (n + 1) = qy ∧
    (pos n qx qy bx by_ / ((n + 1) * (n + 1))) % (n + 1) = qx ∧
    pos n qx qy bx by_ / ((n + 1) * ((n + 1) * (n + 1))) = qy ∧
    (pos n qx qy bx by_ % ((n + 1) * ((n + 1) * (n + 1)))) / ((n + 1) * (n + 1)) = qx := by
  set sB := n + 1
  set bBits := sB * sB
  set idx := pos n qx qy bx by_
  have hsB : 0 < sB := by dsimp [sB]; omega
  have hbBits : 0 < bBits := Nat.mul_pos hsB hsB
  have hinner : by_ * sB + bx < bBits := by dsimp [bBits, sB]; nlinarith only [hbx, hby]
  have hidx_eq : idx = (qy * sB + qx) * bBits + (by_ * sB + bx) := by
    dsimp [idx, pos, bBits, sB]; ring
  have hmod1 : idx % bBits = by_ * sB + bx := by
    rw [hidx_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hinner]
  have hdiv1 : idx / bBits = qy * sB + qx := by
    rw [hidx_eq, mul_comm (qy * sB + qx) bBits, Nat.mul_add_div hbBits, Nat.div_eq_of_lt hinner, add_zero]
  have hdiv_in : (by_ * sB + bx) / sB = by_ := by
    rw [mul_comm by_ sB, Nat.mul_add_div hsB, Nat.div_eq_of_lt (by dsimp [sB]; omega), add_zero]
  have hmod_in : (by_ * sB + bx) % sB = bx := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by dsimp [sB]; omega)]
  have hdiv_q : (qy * sB + qx) / sB = qy := by
    rw [mul_comm qy sB, Nat.mul_add_div hsB, Nat.div_eq_of_lt (by dsimp [sB]; omega), add_zero]
  have hmod_q : (qy * sB + qx) % sB = qx := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by dsimp [sB]; omega)]
  have hdiv2 : idx / (sB * bBits) = qy := by
    rw [mul_comm sB bBits, ← Nat.div_div_eq_div_mul, hdiv1, hdiv_q]
  have hmod2 : (idx % (sB * bBits)) / bBits = qx := by
    have h1 : idx = qy * (sB * bBits) + (qx * bBits + (by_ * sB + bx)) := by
      rw [hidx_eq]; ring
    have h2 : qx * bBits + (by_ * sB + bx) < sB * bBits := by
      have : (qx + 1) * bBits ≤ sB * bBits := Nat.mul_le_mul_right bBits (by dsimp [sB]; omega)
      nlinarith only [this, hinner]
    rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h2,
        mul_comm qx bBits, Nat.mul_add_div hbBits, Nat.div_eq_of_lt hinner, add_zero]
  exact ⟨hmod1, hdiv1, by rw [hmod1]; exact hdiv_in, by rw [hmod1]; exact hmod_in,
         by rw [hdiv1]; exact hdiv_q, by rw [hdiv1]; exact hmod_q, hdiv2, hmod2⟩

lemma testBit_allBM_iff (n idx : Nat) :
    (allBM n).testBit idx = true ↔
      ∃ qx qy bx by_, qx < n ∧ qy < n ∧ bx < n ∧ by_ < n ∧ idx = pos n qx qy bx by_ := by
  unfold allBM
  have hbm_bound : ∀ j, (n + 1) * (n + 1) ≤ j → (mkBM n).testBit j = false := by
    intro j hj
    rw [testBit_mkBM]
    have : n ≤ j / (n + 1) := by
      have h1 : n * (n + 1) ≤ j := by
        have : n * (n + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega)
        omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
    have : ¬ (j / (n + 1) < n) := by omega
    simp [this]
  rw [testBit_broadcastQ n (mkBM n) idx hbm_bound, testBit_mkBM]
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hqy, hqx⟩, ⟨hby, hbx⟩⟩
    let sB := n + 1
    let bBits := sB * sB
    refine ⟨(idx % (sB * bBits)) / bBits, idx / (sB * bBits),
            (idx % bBits) % sB, (idx % bBits) / sB, hqx, hqy, hbx, hby, ?_⟩
    unfold pos
    have h1 : idx = (idx / (sB * bBits)) * (sB * bBits) + idx % (sB * bBits) := by
      have := (Nat.div_add_mod idx (sB * bBits)).symm; linarith
    have h2 : idx % (sB * bBits) =
        ((idx % (sB * bBits)) / bBits) * bBits + (idx % (sB * bBits)) % bBits := by
      have := (Nat.div_add_mod (idx % (sB * bBits)) bBits).symm; linarith
    have h3 : (idx % (sB * bBits)) % bBits = idx % bBits := Nat.mod_mul_left_mod idx sB bBits
    have h4 : idx % bBits = ((idx % bBits) / sB) * sB + (idx % bBits) % sB := by
      have := (Nat.div_add_mod (idx % bBits) sB).symm; linarith
    dsimp [sB, bBits] at h1 h2 h3 h4 ⊢
    nlinarith only [h1, h2, h3, h4]
  · rintro ⟨qx, qy, bx, by_, hqx, hqy, hbx, hby, rfl⟩
    have hm := pos_div_mod n qx qy bx by_ hqx hqy hbx hby
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by rw [hm.2.2.2.2.2.2.1]; exact hqy,
            by rw [hm.2.2.2.2.2.2.2]; exact hqx⟩,
           ⟨by rw [hm.2.2.1]; exact hby,
            by rw [hm.2.2.2.1]; exact hbx⟩⟩

lemma testBit_allBM_pos (n qx qy bx by_ : Nat)
    (hqx : qx < n) (hqy : qy < n) (hbx : bx < n) (hby : by_ < n) :
    (allBM n).testBit (pos n qx qy bx by_) = true :=
  (testBit_allBM_iff n _).mpr ⟨qx, qy, bx, by_, hqx, hqy, hbx, hby, rfl⟩

lemma testBit_mkDiagQB_iff (n idx : Nat) :
    (mkDiagQB n).testBit idx = true ↔
      ∃ qx qy, qx < n ∧ qy < n ∧ idx = pos n qx qy qx qy := by
  unfold mkDiagQB
  let sB := n + 1
  let bBits := sB * sB
  let w1 := bBits + 1
  let w2 := sB * bBits + sB
  have hw1 : 0 < w1 := by dsimp [w1, bBits, sB]; positivity
  have hw2 : 0 < w2 := by dsimp [w2, bBits, sB]; positivity
  have h1b : ∀ j, w1 ≤ j → (1 : Nat).testBit j = false := by
    intro j hj
    cases j with | zero => omega | succ m => simp [Nat.testBit_succ]
  have hrowb : ∀ j, w2 ≤ j → (repBlock 1 w1 n).testBit j = false := by
    intro j hj
    rw [testBit_repBlock 1 w1 hw1 h1b]
    have hle : n * w1 ≤ j := by
      have : n * w1 ≤ w2 := by dsimp [w1, w2, bBits, sB]; nlinarith
      omega
    have hdiv : n ≤ j / w1 := (Nat.le_div_iff_mul_le hw1).mpr hle
    have : ¬ (j / w1 < n) := by omega
    simp [this]
  rw [testBit_repBlock _ w2 hw2 hrowb, testBit_repBlock 1 w1 hw1 h1b]
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hqy, hqx, hbit⟩
    have hmod0 : (idx % w2) % w1 = 0 := by
      cases h' : (idx % w2) % w1 with
      | zero => rfl
      | succ m => rw [h', Nat.testBit_succ] at hbit; simp at hbit
    refine ⟨(idx % w2) / w1, idx / w2, hqx, hqy, ?_⟩
    have ha : idx = (idx / w2) * w2 + idx % w2 := by
      rw [mul_comm]; exact (Nat.div_add_mod idx w2).symm
    have hb : idx % w2 = ((idx % w2) / w1) * w1 + (idx % w2) % w1 := by
      rw [mul_comm]; exact (Nat.div_add_mod _ w1).symm
    rw [hmod0, add_zero] at hb
    unfold pos
    dsimp [w1, w2, bBits, sB] at ha hb ⊢
    nlinarith only [ha, hb]
  · rintro ⟨qx, qy, hqx, hqy, rfl⟩
    have hpos : pos n qx qy qx qy = qy * w2 + qx * w1 := by
      unfold pos; dsimp [w1, w2, bBits, sB]; ring
    have hlt : qx * w1 < w2 := by dsimp [w1, w2, bBits, sB]; nlinarith only [hqx]
    rw [hpos, mul_comm qy w2, Nat.mul_add_div hw2, Nat.div_eq_of_lt hlt, add_zero,
        mul_comm w2 qy, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt,
        Nat.mul_div_cancel _ hw1, Nat.mul_mod_left]
    simp [hqx, hqy]

def Clean (n x : Nat) : Prop := ∀ idx, x.testBit idx = true → (allBM n).testBit idx = true

lemma clean_and_allBM (n x : Nat) : Clean n (x &&& allBM n) := by
  intro idx h; simp only [Nat.testBit_and, Bool.and_eq_true] at h; exact h.2

lemma clean_and_left {n x y : Nat} (hx : Clean n x) : Clean n (x &&& y) := by
  intro idx h; simp only [Nat.testBit_and, Bool.and_eq_true] at h; exact hx idx h.1

lemma clean_and_right {n x y : Nat} (hy : Clean n y) : Clean n (x &&& y) := by
  intro idx h; simp only [Nat.testBit_and, Bool.and_eq_true] at h; exact hy idx h.2

lemma clean_or {n x y : Nat} (hx : Clean n x) (hy : Clean n y) : Clean n (x ||| y) := by
  intro idx h; simp only [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h; exact hx idx h; exact hy idx h

lemma clean_zero (n : Nat) : Clean n 0 := by intro idx h; simp at h

lemma testBit_xor_allBM {n x idx : Nat} (hbm : (allBM n).testBit idx = true) :
    (allBM n ^^^ x).testBit idx = !x.testBit idx := by
  rw [Nat.testBit_xor, hbm, Bool.true_xor]

lemma eq_zero_iff_clean {n x : Nat} (hx : Clean n x) :
    x = 0 ↔ ∀ qx qy bx by_, qx < n → qy < n → bx < n → by_ < n →
      x.testBit (pos n qx qy bx by_) = false := by
  constructor
  · intro h0; subst h0; intros; simp
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro idx
    simp only [Nat.zero_testBit]
    cases h : x.testBit idx with
    | false => rfl
    | true =>
      obtain ⟨qx, qy, bx, by_, hqx, hqy, hbx, hby, rfl⟩ := (testBit_allBM_iff n idx).mp (hx idx h)
      rw [hall qx qy bx by_ hqx hqy hbx hby] at h
      contradiction

-- ============================================================================
-- 3. Dilation in B-space (exact characterization)
-- ============================================================================

lemma clean_testBit_B_shift {n x qx qy bx by_ : Nat} (hx : Clean n x)
    (hqx : qx < n) (hqy : qy < n) (hbx : bx < n) (hby : by_ < n)
    (dx dy : Int) (hdx : -1 ≤ dx ∧ dx ≤ 1) (hdy : -1 ≤ dy ∧ dy ≤ 1) :
    ∀ idx' : Nat, (idx' : Int) = (pos n qx qy bx by_ : Int) + dy * (n + 1 : Int) + dx →
      (x.testBit idx' = true ↔
        ∃ bx' by_', bx' < n ∧ by_' < n ∧
          (bx' : Int) = (bx : Int) + dx ∧ (by_' : Int) = (by_ : Int) + dy ∧
          x.testBit (pos n qx qy bx' by_') = true) := by
  intro idx' hidx'
  constructor
  · intro ht
    obtain ⟨qx', qy', bx', by_', hqx', hqy', hbx', hby', heq⟩ := (testBit_allBM_iff n idx').mp (hx idx' ht)
    have hpos : (pos n qx' qy' bx' by_' : Int) = (pos n qx qy bx by_ : Int) + dy * (n + 1) + dx := by
      omega
    unfold pos at hpos
    push_cast at hpos
    set s : Int := (n : Int) + 1
    set B : Int := s * s
    set sl : Int := (qy : Int) * s + qx
    set sl' : Int := (qy' : Int) * s + qx'
    have hs_pos : 0 < s := by dsimp [s]; omega
    have hB_pos : 0 < B := mul_pos hs_pos hs_pos
    have hdiff : (sl' - sl) * B = ((by_ : Int) + dy - by_') * s + ((bx : Int) + dx - bx') := by
      linarith
    have hby_lo : -(n : Int) ≤ (by_ : Int) + dy - by_' := by omega
    have hby_hi : (by_ : Int) + dy - by_' ≤ (n : Int) := by omega
    have hbx_lo : -(n : Int) ≤ (bx : Int) + dx - bx' := by omega
    have hbx_hi : (bx : Int) + dx - bx' ≤ (n : Int) := by omega
    have hbound_lo : -B < ((by_ : Int) + dy - by_') * s + ((bx : Int) + dx - bx') := by
      have : -(n : Int) * s ≤ ((by_ : Int) + dy - by_') * s := mul_le_mul_of_nonneg_right hby_lo (le_of_lt hs_pos)
      dsimp [B, s] at this ⊢; linarith
    have hbound_hi : ((by_ : Int) + dy - by_') * s + ((bx : Int) + dx - bx') < B := by
      have : ((by_ : Int) + dy - by_') * s ≤ (n : Int) * s := mul_le_mul_of_nonneg_right hby_hi (le_of_lt hs_pos)
      dsimp [B, s] at this ⊢; linarith
    have hsl : sl' = sl := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : sl' - sl ≤ -1 := by omega
        have : (sl' - sl) * B ≤ -1 * B := mul_le_mul_of_nonneg_right hle (le_of_lt hB_pos)
        linarith
      · have hge : 1 ≤ sl' - sl := by omega
        have : 1 * B ≤ (sl' - sl) * B := mul_le_mul_of_nonneg_right hge (le_of_lt hB_pos)
        linarith
    have hinner : ((by_ : Int) + dy - by_') * s + ((bx : Int) + dx - bx') = 0 := by
      rw [hsl, sub_self, zero_mul] at hdiff; linarith
    have hby_eq : (by_' : Int) = (by_ : Int) + dy := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hge : 1 ≤ (by_ : Int) + dy - by_' := by omega
        have : 1 * s ≤ ((by_ : Int) + dy - by_') * s := mul_le_mul_of_nonneg_right hge (le_of_lt hs_pos)
        dsimp [s] at this; linarith
      · have hle : (by_ : Int) + dy - by_' ≤ -1 := by omega
        have : ((by_ : Int) + dy - by_') * s ≤ -1 * s := mul_le_mul_of_nonneg_right hle (le_of_lt hs_pos)
        dsimp [s] at this; linarith
    have hbx_eq : (bx' : Int) = (bx : Int) + dx := by
      rw [hby_eq] at hinner; linarith
    have hq_eq : qx' = qx ∧ qy' = qy := by
      have h1 : ((qy' : Int) - qy) * s + ((qx' : Int) - qx) = 0 := by
        dsimp [sl, sl'] at hsl; linarith
      have hqy_eq : qy' = qy := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : (qy' : Int) - qy ≤ -1 := by omega
          have : ((qy' : Int) - qy) * s ≤ -1 * s := mul_le_mul_of_nonneg_right hle (le_of_lt hs_pos)
          dsimp [s] at this; linarith
        · have hge : 1 ≤ (qy' : Int) - qy := by omega
          have : 1 * s ≤ ((qy' : Int) - qy) * s := mul_le_mul_of_nonneg_right hge (le_of_lt hs_pos)
          dsimp [s] at this; linarith
      have hqx_eq : qx' = qx := by
        subst hqy_eq; simp at h1; omega
      exact ⟨hqx_eq, hqy_eq⟩
    refine ⟨bx', by_', hbx', hby', hbx_eq, hby_eq, ?_⟩
    rw [← hq_eq.1, ← hq_eq.2, ← heq]
    exact ht
  · rintro ⟨bx', by_', _, _, hbx', hby', ht⟩
    have heq : idx' = pos n qx qy bx' by_' := by
      have : (idx' : Int) = (pos n qx qy bx' by_' : Int) := by
        unfold pos at hidx' ⊢; push_cast at hidx' ⊢; rw [hbx', hby']; linarith
      exact Int.ofNat.inj this
    rwa [heq]

-- Helper for a single shift-left / shift-right testBit on Clean bitboards
lemma testBit_shiftL_clean {n x qx qy bx by_ d : Nat} (hx : Clean n x)
    (hqx : qx < n) (hqy : qy < n) (hbx : bx < n) (hby : by_ < n)
    (dx dy : Int) (hdx : -1 ≤ dx ∧ dx ≤ 1) (hdy : -1 ≤ dy ∧ dy ≤ 1)
    (hd : -(d : Int) = dy * (n + 1 : Int) + dx) :
    (x <<< d).testBit (pos n qx qy bx by_) = true ↔
      ∃ bx' by_', bx' < n ∧ by_' < n ∧
        (bx' : Int) = (bx : Int) + dx ∧ (by_' : Int) = (by_ : Int) + dy ∧
        x.testBit (pos n qx qy bx' by_') = true := by
  rw [Nat.testBit_shiftLeft]
  by_cases hle : d ≤ pos n qx qy bx by_
  · simp only [decide_eq_true hle, Bool.true_and]
    exact clean_testBit_B_shift hx hqx hqy hbx hby dx dy hdx hdy (pos n qx qy bx by_ - d) (by omega)
  · simp only [decide_eq_false hle, Bool.false_and, Bool.false_eq_true, false_iff]
    rintro ⟨bx', by_', _, _, hbx', hby', _⟩
    have : (pos n qx qy bx' by_' : Int) = (pos n qx qy bx by_ : Int) - (d : Int) := by
      unfold pos; push_cast; nlinarith
    omega

lemma testBit_shiftR_clean {n x qx qy bx by_ d : Nat} (hx : Clean n x)
    (hqx : qx < n) (hqy : qy < n) (hbx : bx < n) (hby : by_ < n)
    (dx dy : Int) (hdx : -1 ≤ dx ∧ dx ≤ 1) (hdy : -1 ≤ dy ∧ dy ≤ 1)
    (hd : (d : Int) = dy * (n + 1 : Int) + dx) :
    (x >>> d).testBit (pos n qx qy bx by_) = true ↔
      ∃ bx' by_', bx' < n ∧ by_' < n ∧
        (bx' : Int) = (bx : Int) + dx ∧ (by_' : Int) = (by_ : Int) + dy ∧
        x.testBit (pos n qx qy bx' by_') = true := by
  rw [Nat.testBit_shiftRight]
  exact clean_testBit_B_shift hx hqx hqy hbx hby dx dy hdx hdy (d + pos n qx qy bx by_) (by omega)

lemma testBit_dilateAllB_iff {n x qx qy bx by_ : Nat} (hx : Clean n x)
    (hqx : qx < n) (hqy : qy < n) (hbx : bx < n) (hby : by_ < n) :
    (dilateAllB (allBM n) (n + 1) x).testBit (pos n qx qy bx by_) = true ↔
      ∃ bx' by_', bx' < n ∧ by_' < n ∧
        KAdj ((bx : Int), (by_ : Int)) ((bx' : Int), (by_' : Int)) ∧
        x.testBit (pos n qx qy bx' by_') = true := by
  unfold dilateAllB
  have hbm := testBit_allBM_pos n qx qy bx by_ hqx hqy hbx hby
  simp only [Nat.testBit_and, hbm, Bool.and_true, Nat.testBit_or, Bool.or_eq_true]
  -- Expand the 8 shifts!
  have h_l1 := testBit_shiftL_clean hx hqx hqy hbx hby (-1) 0 (by omega) (by omega) (d := 1) (by omega)
  have h_r1 := testBit_shiftR_clean hx hqx hqy hbx hby 1 0 (by omega) (by omega) (d := 1) (by omega)
  have h_ls := testBit_shiftL_clean hx hqx hqy hbx hby 0 (-1) (by omega) (by omega) (d := n + 1) (by omega)
  have h_rs := testBit_shiftR_clean hx hqx hqy hbx hby 0 1 (by omega) (by omega) (d := n + 1) (by omega)
  have h_lsl : ((x <<< 1) <<< (n + 1)).testBit (pos n qx qy bx by_) = true ↔
      ∃ bx' by_', bx' < n ∧ by_' < n ∧ (bx' : Int) = (bx : Int) + (-1) ∧ (by_' : Int) = (by_ : Int) + (-1) ∧
        x.testBit (pos n qx qy bx' by_') = true := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, mul_assoc, ← Nat.pow_add, ← Nat.shiftLeft_eq]
    exact testBit_shiftL_clean hx hqx hqy hbx hby (-1) (-1) (by omega) (by omega) (d := 1 + (n + 1)) (by omega)
  have h_rsl : ((x >>> 1) <<< (n + 1)).testBit (pos n qx qy bx by_) = true ↔
      ∃ bx' by_', bx' < n ∧ by_' < n ∧ (bx' : Int) = (bx : Int) + 1 ∧ (by_' : Int) = (by_ : Int) + (-1) ∧
        x.testBit (pos n qx qy bx' by_') = true := by
    rw [Nat.testBit_shiftLeft]
    by_cases hle : n + 1 ≤ pos n qx qy bx by_
    · simp only [decide_eq_true hle, Bool.true_and, Nat.testBit_shiftRight]
      exact clean_testBit_B_shift hx hqx hqy hbx hby 1 (-1) (by omega) (by omega)
        (1 + (pos n qx qy bx by_ - (n + 1))) (by omega)
    · simp only [decide_eq_false hle, Bool.false_and, Bool.false_eq_true, false_iff]
      rintro ⟨bx', by_', _, _, hbx', hby', _⟩
      have : (pos n qx qy bx' by_' : Int) = (pos n qx qy bx by_ : Int) - (n + 1 : Int) + 1 := by
        unfold pos; push_cast; nlinarith
      -- If by_ = 0 then by_' = -1 impossible; so by_ >= 1 => pos >= n+1, contradicting hle!
      have hby1 : 1 ≤ by_ := by omega
      have hle2 : 1 * (n + 1) ≤ by_ * (n + 1) := Nat.mul_le_mul_right (n + 1) hby1
      unfold pos at hle; omega
  have h_lsr : ((x <<< 1) >>> (n + 1)).testBit (pos n qx qy bx by_) = true ↔
      ∃ bx' by_', bx' < n ∧ by_' < n ∧ (bx' : Int) = (bx : Int) + (-1) ∧ (by_' : Int) = (by_ : Int) + 1 ∧
        x.testBit (pos n qx qy bx' by_') = true := by
    rw [Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    have hle : 1 ≤ (n + 1) + pos n qx qy bx by_ := by omega
    simp only [decide_eq_true hle, Bool.true_and]
    exact clean_testBit_B_shift hx hqx hqy hbx hby (-1) 1 (by omega) (by omega)
      ((n + 1) + pos n qx qy bx by_ - 1) (by omega)
  have h_rsr : ((x >>> 1) >>> (n + 1)).testBit (pos n qx qy bx by_) = true ↔
      ∃ bx' by_', bx' < n ∧ by_' < n ∧ (bx' : Int) = (bx : Int) + 1 ∧ (by_' : Int) = (by_ : Int) + 1 ∧
        x.testBit (pos n qx qy bx' by_') = true := by
    rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight]
    exact clean_testBit_B_shift hx hqx hqy hbx hby 1 1 (by omega) (by omega)
      (1 + ((n + 1) + pos n qx qy bx by_)) (by omega)
  -- Distribute shiftLeft / shiftRight over |||
  have distL : ∀ (a b s idx : Nat), ((a ||| b) <<< s).testBit idx = ((a <<< s).testBit idx || (b <<< s).testBit idx) := by
    intro a b s idx
    simp only [Nat.testBit_shiftLeft, Nat.testBit_or]
    by_cases h : s ≤ idx <;> simp [h]
  have distR : ∀ (a b s idx : Nat), ((a ||| b) >>> s).testBit idx = ((a >>> s).testBit idx || (b >>> s).testBit idx) := by
    intro a b s idx
    simp only [Nat.testBit_shiftRight, Nat.testBit_or]
  rw [distL, distL, distR, distR]
  simp only [Bool.or_eq_true, h_l1, h_r1, h_ls, h_rs, h_lsl, h_rsl, h_lsr, h_rsr]
  constructor
  · intro h
    rcases h with (((h | h | h) | (h | h | h)) | (h | h))
    all_goals
      obtain ⟨bx', by_', hbx', hby', h1, h2, ht⟩ := h
      refine ⟨bx', by_', hbx', hby', ⟨?_, ?_, ?_⟩, ht⟩
      · intro heq; have := congrArg Prod.fst heq; have := congrArg Prod.snd heq; dsimp at *; omega
      · rw [abs_le]; omega
      · rw [abs_le]; omega
  · rintro ⟨bx', by_', hbx', hby', ⟨hne, h1, h2⟩, ht⟩
    rw [abs_le] at h1 h2
    have hdx : (bx' : Int) - bx = -1 ∨ (bx' : Int) - bx = 0 ∨ (bx' : Int) - bx = 1 := by omega
    have hdy : (by_' : Int) - by_ = -1 ∨ (by_' : Int) - by_ = 0 ∨ (by_' : Int) - by_ = 1 := by omega
    rcases hdy with hdy | hdy | hdy <;> rcases hdx with hdx | hdx | hdx
    · left; left; right; left; exact ⟨bx', by_', hbx', hby', by omega, by omega, ht⟩
    · left; left; left; exact ⟨bx', by_', hbx', hby', by omega, by omega, ht⟩
    · left; left; right; right; exact ⟨bx', by_', hbx', hby', by omega, by omega, ht⟩
    · right; left; exact ⟨bx', by_', hbx', hby', by omega, by omega, ht⟩
    · exfalso; apply hne; ext <;> dsimp <;> omega
    · right; right; exact ⟨bx', by_', hbx', hby', by omega, by omega, ht⟩
    · left; right; right; left; exact ⟨bx', by_', hbx', hby', by omega, by omega, ht⟩
    · left; right; left; exact ⟨bx', by_', hbx', hby', by omega, by omega, ht⟩
    · left; right; right; right; exact ⟨bx', by_', hbx', hby', by omega, by omega, ht⟩

-- Single-board kingSafeB characterization
lemma testBit_kingSafeB (n wx wy bx by_ : Nat)
    (hwx : wx < n) (hwy : wy < n) (hbx : bx < n) (hby : by_ < n) :
    (kingSafeB (mkBM n) (n + 1) wx wy).testBit (by_ * (n + 1) + bx) = true ↔
      ((bx : Int), (by_ : Int)) ≠ ((wx : Int), (wy : Int)) ∧
      ¬ KAdj ((bx : Int), (by_ : Int)) ((wx : Int), (wy : Int)) := by
  -- Use broadcastQ embedding at qx=0, qy=0 (since n >= 1)!
  have hn : 0 < n := by omega
  have hbm_pos : (mkBM n).testBit (by_ * (n + 1) + bx) = true := by
    rw [testBit_mkBM]
    have hdiv : (by_ * (n + 1) + bx) / (n + 1) = by_ := by
      rw [mul_comm by_ (n + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    have hmod : (by_ * (n + 1) + bx) % (n + 1) = bx := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    simp [hdiv, hmod, hbx, hby]
  unfold kingSafeB
  dsimp only
  rw [Nat.testBit_and, Nat.testBit_xor, hbm_pos, Bool.true_and, Bool.true_xor]
  simp only [Bool.not_eq_true', Nat.testBit_or, Bool.or_eq_false_iff]
  have hwb_clean : Clean n (bitB (n + 1) wx wy) := by
    intro idx h
    unfold bitB at h
    rw [Nat.testBit_shiftLeft] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have h0 : idx - (wy * (n + 1) + wx) = 0 := by
      cases hh : idx - (wy * (n + 1) + wx) with
      | zero => rfl
      | succ m => rw [hh, Nat.testBit_succ] at h; simp at h
    have heq : idx = pos n 0 0 wx wy := by unfold pos; omega
    rw [heq]
    exact testBit_allBM_pos n 0 0 wx wy hn hn hwx hwy
  have hwb_eq : ∀ bx' by_', bx' < n → by_' < n →
      ((bitB (n + 1) wx wy).testBit (by_' * (n + 1) + bx') = true ↔
        ((bx' : Int), (by_' : Int)) = ((wx : Int), (wy : Int))) := by
    intro bx' by_' hbx' hby'
    unfold bitB
    rw [Nat.testBit_shiftLeft]
    constructor
    · intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have h0 : by_' * (n + 1) + bx' - (wy * (n + 1) + wx) = 0 := by
        cases hh : by_' * (n + 1) + bx' - (wy * (n + 1) + wx) with
        | zero => rfl
        | succ m => rw [hh, Nat.testBit_succ] at h; simp at h
      have heq : by_' * (n + 1) + bx' = wy * (n + 1) + wx := by omega
      have h1 : by_' = wy := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · nlinarith only [heq, hbx', hwx, hlt]
        · nlinarith only [heq, hbx', hwx, hgt]
      have h2 : bx' = wx := by subst h1; omega
      rw [h1, h2]
    · intro h
      have h1 : bx' = wx := by have := congrArg Prod.fst h; dsimp at this; omega
      have h2 : by_' = wy := by have := congrArg Prod.snd h; dsimp at this; omega
      subst h1; subst h2; simp
  have hdil_eq : (dilateAllB (mkBM n) (n + 1) (bitB (n + 1) wx wy)).testBit (by_ * (n + 1) + bx) =
      (dilateAllB (allBM n) (n + 1) (bitB (n + 1) wx wy)).testBit (pos n 0 0 bx by_) := by
    have hp : pos n 0 0 bx by_ = by_ * (n + 1) + bx := by unfold pos; ring
    rw [hp]
    unfold dilateAllB
    rw [Nat.testBit_and, Nat.testBit_and, hbm_pos,
        show (allBM n).testBit (by_ * (n + 1) + bx) = true from hp ▸ testBit_allBM_pos n 0 0 bx by_ hn hn hbx hby]
  rw [hdil_eq]
  have hdil_iff := testBit_dilateAllB_iff hwb_clean hn hn hbx hby
  have hdil_kadj : (dilateAllB (allBM n) (n + 1) (bitB (n + 1) wx wy)).testBit (pos n 0 0 bx by_) = true ↔
      KAdj ((bx : Int), (by_ : Int)) ((wx : Int), (wy : Int)) := by
    rw [hdil_iff]
    constructor
    · rintro ⟨bx', by_', hbx', hby', hadj, ht⟩
      have hp : pos n 0 0 bx' by_' = by_' * (n + 1) + bx' := by unfold pos; ring
      rw [hp, hwb_eq bx' by_' hbx' hby'] at ht
      rwa [← ht]
    · intro hadj
      refine ⟨wx, wy, hwx, hwy, hadj, ?_⟩
      have hp : pos n 0 0 wx wy = wy * (n + 1) + wx := by unfold pos; ring
      rw [hp, hwb_eq wx wy hwx hwy]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro heq; rw [← hwb_eq bx by_ hbx hby] at heq; rw [heq] at h1; contradiction
    · intro hadj; rw [← hdil_kadj] at hadj; rw [hadj] at h2; contradiction
  · rintro ⟨hne, hnadj⟩
    constructor
    · cases h : (bitB (n + 1) wx wy).testBit (by_ * (n + 1) + bx) with
      | false => rfl
      | true => exact absurd ((hwb_eq bx by_ hbx hby).mp h) hne
    · cases h : (dilateAllB (allBM n) (n + 1) (bitB (n + 1) wx wy)).testBit (pos n 0 0 bx by_) with
      | false => rfl
      | true => exact absurd (hdil_kadj.mp h) hnadj

-- ============================================================================
-- 4. Kogge-Stone ray fill characterization (fillQL, fillQR, queenWinAll)
-- ============================================================================

def ReachL (qStep pass x m idx : Nat) : Prop :=
  ∃ k, 1 ≤ k ∧ k ≤ m ∧ k * qStep ≤ idx ∧ x.testBit (idx - k * qStep) = true ∧
    ∀ j, j < k → pass.testBit (idx - j * qStep) = true

def PassL (qStep pass m idx : Nat) : Prop :=
  m * qStep ≤ idx ∧ ∀ j, j ≤ m → pass.testBit (idx - j * qStep) = true

lemma ks_stepL {qStep pass x s p m : Nat}
    (hs : ∀ idx, s.testBit idx = true ↔ ReachL qStep pass x m idx)
    (hp : ∀ idx, p.testBit idx = true ↔ PassL qStep pass m idx) :
    (∀ idx, (s ||| ((s <<< (m * qStep)) &&& p)).testBit idx = true ↔ ReachL qStep pass x (2 * m) idx) ∧
    (∀ idx, (p &&& (p <<< (m * qStep))).testBit idx = true ↔ PassL qStep pass (2 * m) idx) := by
  constructor
  · intro idx
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
               decide_eq_true_eq, hs, hp]
    constructor
    · rintro (⟨k, hk1, hkm, hle, hx, hpass⟩ | ⟨⟨hle, ⟨k, hk1, hkm, hle2, hx, hpass1⟩⟩, ⟨_, hpass2⟩⟩)
      · exact ⟨k, hk1, by omega, hle, hx, hpass⟩
      · refine ⟨k + m, by omega, by omega, ?_, ?_, ?_⟩
        · have : (k + m) * qStep = k * qStep + m * qStep := add_mul k m qStep
          omega
        · have heq : idx - m * qStep - k * qStep = idx - (k + m) * qStep := by
            have : (k + m) * qStep = m * qStep + k * qStep := by ring
            omega
          rwa [← heq]
        · intro j hj
          by_cases hjm : j ≤ m
          · exact hpass2 j hjm
          · have h1 := hpass1 (j - m) (by omega)
            have heq : idx - m * qStep - (j - m) * qStep = idx - j * qStep := by
              have : m * qStep + (j - m) * qStep = j * qStep := by
                rw [← add_mul]; congr 1; omega
              omega
            rwa [← heq]
    · rintro ⟨k, hk1, hk2m, hle, hx, hpass⟩
      by_cases hkm : k ≤ m
      · left; exact ⟨k, hk1, hkm, hle, hx, hpass⟩
      · right
        have hle1 : m * qStep ≤ idx := le_trans (Nat.mul_le_mul_right qStep (by omega)) hle
        refine ⟨⟨hle1, ⟨k - m, by omega, by omega, ?_, ?_, ?_⟩⟩, ⟨hle1, fun j hj => hpass j (by omega)⟩⟩
        · have : (k - m) * qStep + m * qStep = k * qStep := by rw [← add_mul]; congr 1; omega
          omega
        · have heq : idx - m * qStep - (k - m) * qStep = idx - k * qStep := by
            have : m * qStep + (k - m) * qStep = k * qStep := by rw [← add_mul]; congr 1; omega
            omega
          rwa [heq]
        · intro j hj
          have heq : idx - m * qStep - j * qStep = idx - (m + j) * qStep := by
            have : (m + j) * qStep = m * qStep + j * qStep := by ring
            omega
          rw [heq]; exact hpass (m + j) (by omega)
  · intro idx
    simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, hp]
    constructor
    · rintro ⟨⟨hle1, hp1⟩, hle2, hle3, hp2⟩
      refine ⟨?_, fun j hj => ?_⟩
      · have : 2 * m * qStep = m * qStep + m * qStep := by ring
        omega
      · by_cases hjm : j ≤ m
        · exact hp1 j hjm
        · have h := hp2 (j - m) (by omega)
          have heq : idx - m * qStep - (j - m) * qStep = idx - j * qStep := by
            have : m * qStep + (j - m) * qStep = j * qStep := by rw [← add_mul]; congr 1; omega
            omega
          rwa [← heq]
    · rintro ⟨hle, hp_all⟩
      have h2m : 2 * m * qStep = m * qStep + m * qStep := by ring
      have hle1 : m * qStep ≤ idx := by omega
      refine ⟨⟨hle1, fun j hj => hp_all j (by omega)⟩, hle1, by omega, fun j hj => ?_⟩
      have heq : idx - m * qStep - j * qStep = idx - (m + j) * qStep := by
        have : (m + j) * qStep = m * qStep + j * qStep := by ring
        omega
      rw [heq]; exact hp_all (m + j) (by omega)

lemma testBit_fillQL (qStep pass x idx : Nat) :
    (fillQL qStep pass x).testBit idx = true ↔ ReachL qStep pass x 16 idx := by
  unfold fillQL
  have hs0 : ∀ i, ((x <<< qStep) &&& pass).testBit i = true ↔ ReachL qStep pass x 1 i := by
    intro i
    simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hle, hx⟩, hp⟩
      exact ⟨1, le_refl 1, le_refl 1, by simpa using hle, by simpa using hx, fun j hj => by
        have h0 : j = 0 := by omega
        subst h0; simpa using hp⟩
    · rintro ⟨k, hk1, hkm, hle, hx, hp⟩
      have hk : k = 1 := by omega
      subst hk
      exact ⟨⟨by simpa using hle, by simpa using hx⟩, by simpa using hp 0 (by omega)⟩
  have hp0 : ∀ i, (pass &&& (pass <<< qStep)).testBit i = true ↔ PassL qStep pass 1 i := by
    intro i
    simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hp0, hle, hp1⟩
      exact ⟨by simpa using hle, fun j hj => by
        have : j = 0 ∨ j = 1 := by omega
        rcases this with rfl | rfl <;> simpa⟩
    · rintro ⟨hle, hp⟩
      exact ⟨by simpa using hp 0 (by omega), by simpa using hle, by simpa using hp 1 (by omega)⟩
  have h1 := ks_stepL hs0 hp0
  simp only [one_mul] at h1
  have h2 := ks_stepL h1.1 h1.2
  have h3 := ks_stepL h2.1 h2.2
  have h4 := ks_stepL h3.1 h3.2
  exact h4.1 idx

def ReachR (qStep pass x m idx : Nat) : Prop :=
  ∃ k, 1 ≤ k ∧ k ≤ m ∧ x.testBit (idx + k * qStep) = true ∧
    ∀ j, j < k → pass.testBit (idx + j * qStep) = true

def PassR (qStep pass m idx : Nat) : Prop :=
  ∀ j, j ≤ m → pass.testBit (idx + j * qStep) = true

lemma ks_stepR {qStep pass x s p m : Nat}
    (hs : ∀ idx, s.testBit idx = true ↔ ReachR qStep pass x m idx)
    (hp : ∀ idx, p.testBit idx = true ↔ PassR qStep pass m idx) :
    (∀ idx, (s ||| ((s >>> (m * qStep)) &&& p)).testBit idx = true ↔ ReachR qStep pass x (2 * m) idx) ∧
    (∀ idx, (p &&& (p >>> (m * qStep))).testBit idx = true ↔ PassR qStep pass (2 * m) idx) := by
  constructor
  · intro idx
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Bool.or_eq_true, Bool.and_eq_true,
               hs, hp]
    constructor
    · rintro (⟨k, hk1, hkm, hx, hpass⟩ | ⟨⟨k, hk1, hkm, hx, hpass1⟩, hpass2⟩)
      · exact ⟨k, hk1, by omega, hx, hpass⟩
      · refine ⟨k + m, by omega, by omega, ?_, ?_⟩
        · have heq : m * qStep + idx + k * qStep = idx + (k + m) * qStep := by ring
          rwa [← heq]
        · intro j hj
          by_cases hjm : j ≤ m
          · exact hpass2 j hjm
          · have h1 := hpass1 (j - m) (by omega)
            have heq : m * qStep + idx + (j - m) * qStep = idx + j * qStep := by
              have : m * qStep + (j - m) * qStep = j * qStep := by rw [← add_mul]; congr 1; omega
              omega
            rwa [← heq]
    · rintro ⟨k, hk1, hk2m, hx, hpass⟩
      by_cases hkm : k ≤ m
      · left; exact ⟨k, hk1, hkm, hx, hpass⟩
      · right
        refine ⟨⟨k - m, by omega, by omega, ?_, ?_⟩, fun j hj => hpass j (by omega)⟩
        · have heq : m * qStep + idx + (k - m) * qStep = idx + k * qStep := by
            have : m * qStep + (k - m) * qStep = k * qStep := by rw [← add_mul]; congr 1; omega
            omega
          rwa [heq]
        · intro j hj
          have heq : m * qStep + idx + j * qStep = idx + (m + j) * qStep := by ring
          rw [heq]; exact hpass (m + j) (by omega)
  · intro idx
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true, hp]
    constructor
    · rintro ⟨hp1, hp2⟩ j hj
      by_cases hjm : j ≤ m
      · exact hp1 j hjm
      · have h := hp2 (j - m) (by omega)
        have heq : m * qStep + idx + (j - m) * qStep = idx + j * qStep := by
          have : m * qStep + (j - m) * qStep = j * qStep := by rw [← add_mul]; congr 1; omega
          omega
        rwa [← heq]
    · intro hp_all
      refine ⟨fun j hj => hp_all j (by omega), fun j hj => ?_⟩
      have heq : m * qStep + idx + j * qStep = idx + (m + j) * qStep := by ring
      rw [heq]; exact hp_all (m + j) (by omega)

lemma testBit_fillQR (qStep pass x idx : Nat) :
    (fillQR qStep pass x).testBit idx = true ↔ ReachR qStep pass x 16 idx := by
  unfold fillQR
  have hs0 : ∀ i, ((x >>> qStep) &&& pass).testBit i = true ↔ ReachR qStep pass x 1 i := by
    intro i
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
    constructor
    · rintro ⟨hx, hp⟩
      exact ⟨1, le_refl 1, le_refl 1, by rw [one_mul, add_comm]; exact hx, fun j hj => by
        have h0 : j = 0 := by omega
        subst h0; simpa using hp⟩
    · rintro ⟨k, hk1, hkm, hx, hp⟩
      have hk : k = 1 := by omega
      subst hk
      rw [one_mul, add_comm] at hx
      exact ⟨hx, by simpa using hp 0 (by omega)⟩
  have hp0 : ∀ i, (pass &&& (pass >>> qStep)).testBit i = true ↔ PassR qStep pass 1 i := by
    intro i
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
    constructor
    · rintro ⟨hp0, hp1⟩ j hj
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl
      · simpa using hp0
      · rw [one_mul, add_comm]; exact hp1
    · intro hp
      exact ⟨by simpa using hp 0 (by omega), by have := hp 1 (by omega); rw [one_mul, add_comm] at this; exact this⟩
  have h1 := ks_stepR hs0 hp0
  simp only [one_mul] at h1
  have h2 := ks_stepR h1.1 h1.2
  have h3 := ks_stepR h2.1 h2.2
  have h4 := ks_stepR h3.1 h3.2
  exact h4.1 idx

-- Pass mask for fixed W = (wx, wy)
def passW (n wx wy : Nat) : Nat :=
  allBM n ^^^ (mkBM n <<< qOff (n + 1) ((n + 1) * (n + 1)) wx wy)

lemma testBit_passW_iff (n wx wy idx : Nat) (hwx : wx < n) (hwy : wy < n) :
    (passW n wx wy).testBit idx = true ↔
      ∃ qx qy bx by_, qx < n ∧ qy < n ∧ bx < n ∧ by_ < n ∧
        (qx ≠ wx ∨ qy ≠ wy) ∧ idx = pos n qx qy bx by_ := by
  unfold passW
  have hslot : ∀ i, (mkBM n <<< qOff (n + 1) ((n + 1) * (n + 1)) wx wy).testBit i = true ↔
      ∃ bx by_, bx < n ∧ by_ < n ∧ i = pos n wx wy bx by_ := by
    intro i
    rw [Nat.testBit_shiftLeft, testBit_mkBM]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hle, hby, hbx⟩
      let o := qOff (n + 1) ((n + 1) * (n + 1)) wx wy
      refine ⟨(i - o) % (n + 1), (i - o) / (n + 1), hbx, hby, ?_⟩
      unfold pos
      have h1 : i - o = ((i - o) / (n + 1)) * (n + 1) + (i - o) % (n + 1) := by
        rw [mul_comm]; exact (Nat.div_add_mod (i - o) (n + 1)).symm
      dsimp [o, qOff] at hle h1 ⊢
      omega
    · rintro ⟨bx, by_, hbx, hby, rfl⟩
      have hsub : pos n wx wy bx by_ - qOff (n + 1) ((n + 1) * (n + 1)) wx wy = by_ * (n + 1) + bx := by
        unfold pos qOff; omega
      have hle : qOff (n + 1) ((n + 1) * (n + 1)) wx wy ≤ pos n wx wy bx by_ := by
        unfold pos qOff; omega
      refine ⟨hle, ?_, ?_⟩
      · rw [hsub, mul_comm by_ (n + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]; exact hby
      · rw [hsub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]; exact hbx
  rw [Nat.testBit_xor]
  constructor
  · intro h
    cases ha : (allBM n).testBit idx with
    | false =>
      rw [ha, Bool.false_xor] at h
      obtain ⟨bx, by_, hbx, hby, rfl⟩ := (hslot idx).mp h
      rw [testBit_allBM_pos n wx wy bx by_ hwx hwy hbx hby] at ha
      contradiction
    | true =>
      rw [ha, Bool.true_xor, Bool.not_eq_true'] at h
      obtain ⟨qx, qy, bx, by_, hqx, hqy, hbx, hby, rfl⟩ := (testBit_allBM_iff n idx).mp ha
      refine ⟨qx, qy, bx, by_, hqx, hqy, hbx, hby, ?_, rfl⟩
      by_contra hEq
      have h1 : qx = wx ∧ qy = wy := by omega
      have ht : (mkBM n <<< qOff (n + 1) ((n + 1) * (n + 1)) wx wy).testBit (pos n qx qy bx by_) = true :=
        (hslot _).mpr ⟨bx, by_, hbx, hby, by rw [h1.1, h1.2]⟩
      rw [ht] at h; contradiction
  · rintro ⟨qx, qy, bx, by_, hqx, hqy, hbx, hby, hne, rfl⟩
    rw [testBit_allBM_pos n qx qy bx by_ hqx hqy hbx hby, Bool.true_xor, Bool.not_eq_true']
    cases ht : (mkBM n <<< qOff (n + 1) ((n + 1) * (n + 1)) wx wy).testBit (pos n qx qy bx by_) with
    | false => rfl
    | true =>
      obtain ⟨bx', by_', hbx', hby', heq⟩ := (hslot _).mp ht
      have hm := pos_div_mod n qx qy bx by_ hqx hqy hbx hby
      have hm' := pos_div_mod n wx wy bx' by_' hwx hwy hbx' hby'
      rw [heq] at hm
      have h1 : qx = wx := by rw [← hm.2.2.2.2.2.2.2, hm'.2.2.2.2.2.2.2]
      have h2 : qy = wy := by rw [← hm.2.2.2.2.2.2.1, hm'.2.2.2.2.2.2.1]
      omega

lemma clean_passW (n wx wy : Nat) (hwx : wx < n) (hwy : wy < n) : Clean n (passW n wx wy) := by
  intro idx h
  obtain ⟨qx, qy, bx, by_, hqx, hqy, hbx, hby, _, rfl⟩ := (testBit_passW_iff n wx wy idx hwx hwy).mp h
  exact testBit_allBM_pos n qx qy bx by_ hqx hqy hbx hby

-- Step one Q-coordinate along direction (dx, dy) ∈ {-1, 0, 1}^2 \ {(0, 0)}
lemma clean_Q_step {n x qx qy bx by_ : Nat} (hx : Clean n x)
    (hqx : qx < n) (hqy : qy < n) (hbx : bx < n) (hby : by_ < n)
    (dx dy : Int) (hdx : -1 ≤ dx ∧ dx ≤ 1) (hdy : -1 ≤ dy ∧ dy ≤ 1)
    (idx' : Nat) (hidx' : (idx' : Int) = (pos n qx qy bx by_ : Int) +
      (dy * (n + 1 : Int) + dx) * ((n + 1) * (n + 1) : Int)) :
    x.testBit idx' = true ↔
      ∃ qx' qy', qx' < n ∧ qy' < n ∧
        (qx' : Int) = (qx : Int) + dx ∧ (qy' : Int) = (qy : Int) + dy ∧
        x.testBit (pos n qx' qy' bx by_) = true := by
  constructor
  · intro ht
    obtain ⟨qx', qy', bx', by_', hqx', hqy', hbx', hby', heq⟩ := (testBit_allBM_iff n idx').mp (hx idx' ht)
    have hpos : (pos n qx' qy' bx' by_' : Int) = (pos n qx qy bx by_ : Int) +
        (dy * (n + 1 : Int) + dx) * ((n + 1) * (n + 1) : Int) := by omega
    unfold pos at hpos; push_cast at hpos
    set s : Int := (n : Int) + 1
    set B : Int := s * s
    set dsl : Int := ((qy' : Int) * s + qx') - ((qy : Int) * s + qx + dy * s + dx)
    have hs_pos : 0 < s := by dsimp [s]; omega
    have hB_pos : 0 < B := mul_pos hs_pos hs_pos
    have hdiff : dsl * B = ((by_ : Int) - by_') * s + ((bx : Int) - bx') := by
      dsimp [dsl]; linarith
    have hby_lo : -(n : Int) ≤ (by_ : Int) - by_' := by omega
    have hby_hi : (by_ : Int) - by_' ≤ (n : Int) := by omega
    have hblo : -B < ((by_ : Int) - by_') * s + ((bx : Int) - bx') := by
      have : -(n : Int) * s ≤ ((by_ : Int) - by_') * s := mul_le_mul_of_nonneg_right hby_lo (le_of_lt hs_pos)
      dsimp [B, s] at this ⊢; linarith
    have hbhi : ((by_ : Int) - by_') * s + ((bx : Int) - bx') < B := by
      have : ((by_ : Int) - by_') * s ≤ (n : Int) * s := mul_le_mul_of_nonneg_right hby_hi (le_of_lt hs_pos)
      dsimp [B, s] at this ⊢; linarith
    have hdsl0 : dsl = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : dsl ≤ -1 := by omega
        have : dsl * B ≤ -1 * B := mul_le_mul_of_nonneg_right hle (le_of_lt hB_pos)
        linarith
      · have hge : 1 ≤ dsl := by omega
        have : 1 * B ≤ dsl * B := mul_le_mul_of_nonneg_right hge (le_of_lt hB_pos)
        linarith
    have hinner0 : ((by_ : Int) - by_') * s + ((bx : Int) - bx') = 0 := by
      rw [hdsl0, zero_mul] at hdiff; linarith
    have hby_eq : by_' = by_ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hge : 1 ≤ (by_ : Int) - by_' := by omega
        have : 1 * s ≤ ((by_ : Int) - by_') * s := mul_le_mul_of_nonneg_right hge (le_of_lt hs_pos)
        dsimp [s] at this; linarith
      · have hle : (by_ : Int) - by_' ≤ -1 := by omega
        have : ((by_ : Int) - by_') * s ≤ -1 * s := mul_le_mul_of_nonneg_right hle (le_of_lt hs_pos)
        dsimp [s] at this; linarith
    have hbx_eq : bx' = bx := by subst hby_eq; simp at hinner0; omega
    have hqeq : ((qy' : Int) - (qy + dy)) * s + ((qx' : Int) - (qx + dx)) = 0 := by
      dsimp [dsl] at hdsl0; linarith
    have hqy_eq : (qy' : Int) = (qy : Int) + dy := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (qy' : Int) - (qy + dy) ≤ -1 := by omega
        have : ((qy' : Int) - (qy + dy)) * s ≤ -1 * s := mul_le_mul_of_nonneg_right hle (le_of_lt hs_pos)
        dsimp [s] at this; linarith
      · have hge : 1 ≤ (qy' : Int) - (qy + dy) := by omega
        have : 1 * s ≤ ((qy' : Int) - (qy + dy)) * s := mul_le_mul_of_nonneg_right hge (le_of_lt hs_pos)
        dsimp [s] at this; linarith
    have hqx_eq : (qx' : Int) = (qx : Int) + dx := by rw [hqy_eq] at hqeq; linarith
    refine ⟨qx', qy', hqx', hqy', hqx_eq, hqy_eq, ?_⟩
    rw [← hbx_eq, ← hby_eq, ← heq]; exact ht
  · rintro ⟨qx', qy', _, _, hqx', hqy', ht⟩
    have heq : idx' = pos n qx' qy' bx by_ := by
      have : (idx' : Int) = (pos n qx' qy' bx by_ : Int) := by
        unfold pos at hidx' ⊢; push_cast at hidx' ⊢; rw [hqx', hqy']; linarith
      exact Int.ofNat.inj this
    rwa [heq]

-- Characterize a single ray (ReachL or ReachR) on Clean x and pass = passW n wx wy
lemma ray_dir_iff {n wx wy x qx qy bx by_ : Nat} (hn : n ≤ 17)
    (hwx : wx < n) (hwy : wy < n) (hx : Clean n x)
    (hsub : ∀ idx, x.testBit idx = true → (passW n wx wy).testBit idx = true)
    (hqx : qx < n) (hqy : qy < n) (hbx : bx < n) (hby : by_ < n)
    (hqw : qx ≠ wx ∨ qy ≠ wy)
    (dx dy : Int) (hdx : -1 ≤ dx ∧ dx ≤ 1) (hdy : -1 ≤ dy ∧ dy ≤ 1)
    (hne0 : dx ≠ 0 ∨ dy ≠ 0) :
    (∃ k : Nat, 1 ≤ k ∧ k ≤ 16 ∧
      (0 : Int) ≤ (pos n qx qy bx by_ : Int) + (k : Int) * ((dy * (n + 1 : Int) + dx) * ((n + 1) * (n + 1) : Int)) ∧
      x.testBit ((pos n qx qy bx by_ : Int) + (k : Int) * ((dy * (n + 1 : Int) + dx) * ((n + 1) * (n + 1) : Int))).toNat = true ∧
      ∀ j : Nat, j < k →
        (passW n wx wy).testBit ((pos n qx qy bx by_ : Int) + (j : Int) * ((dy * (n + 1 : Int) + dx) * ((n + 1) * (n + 1) : Int))).toNat = true)
    ↔
    (∃ k : Nat, 1 ≤ k ∧
      ∃ qx' qy' : Nat, qx' < n ∧ qy' < n ∧ (qx' ≠ wx ∨ qy' ≠ wy) ∧
        (qx' : Int) = (qx : Int) + (k : Int) * dx ∧ (qy' : Int) = (qy : Int) + (k : Int) * dy ∧
        (∀ j : Nat, 1 ≤ j → j < k →
          ((qx : Int) + (j : Int) * dx, (qy : Int) + (j : Int) * dy) ≠ ((wx : Int), (wy : Int))) ∧
        x.testBit (pos n qx' qy' bx by_) = true) := by
  have hpass_clean := clean_passW n wx wy hwx hwy
  set step : Int := (dy * (n + 1 : Int) + dx) * ((n + 1) * (n + 1) : Int)
  constructor
  · rintro ⟨k, hk1, _, hnn, hxk, hpass⟩
    have hchain : ∀ j, j ≤ k →
        ∃ qxj qyj : Nat, qxj < n ∧ qyj < n ∧ (qxj ≠ wx ∨ qyj ≠ wy) ∧
          (qxj : Int) = (qx : Int) + (j : Int) * dx ∧ (qyj : Int) = (qy : Int) + (j : Int) * dy ∧
          ((pos n qx qy bx by_ : Int) + (j : Int) * step).toNat = pos n qxj qyj bx by_ := by
      intro j
      induction j with
      | zero =>
        intro _
        exact ⟨qx, qy, hqx, hqy, hqw, by simp, by simp, by simp⟩
      | succ j ih =>
        intro hjk
        obtain ⟨qxj, qyj, hqxj, hqyj, _, hqxj_eq, hqyj_eq, hpos_j⟩ := ih (by omega)
        have hpt_pass : (passW n wx wy).testBit ((pos n qx qy bx by_ : Int) + ((j + 1 : Nat) : Int) * step).toNat = true := by
          by_cases hlt : j + 1 < k
          · exact hpass (j + 1) hlt
          · have heq : j + 1 = k := by omega
            rw [heq]; exact hsub _ hxk
        have hpos_j_int : (pos n qxj qyj bx by_ : Int) = (pos n qx qy bx by_ : Int) + (j : Int) * step := by
          unfold pos at ⊢
          push_cast
          dsimp [step]
          rw [hqxj_eq, hqyj_eq]
          ring
        have hnn_next : (0 : Int) ≤ (pos n qx qy bx by_ : Int) + ((j + 1 : Nat) : Int) * step := by
          by_cases hstep_pos : 0 ≤ step
          · have h1 : (0 : Int) ≤ (pos n qx qy bx by_ : Int) := Int.natCast_nonneg _
            have h2 : (0 : Int) ≤ ((j + 1 : Nat) : Int) * step := mul_nonneg (Int.natCast_nonneg _) hstep_pos
            linarith
          · have hle : ((j + 1 : Nat) : Int) ≤ (k : Int) := Int.ofNat_le.mpr hjk
            have hmul : (k : Int) * step ≤ ((j + 1 : Nat) : Int) * step :=
              mul_le_mul_of_nonpos_right hle (le_of_lt (not_le.mp hstep_pos))
            linarith
        have hidx_next : (((pos n qx qy bx by_ : Int) + ((j + 1 : Nat) : Int) * step).toNat : Int) =
            (pos n qxj qyj bx by_ : Int) + step := by
          rw [Int.toNat_of_nonneg hnn_next, hpos_j_int]
          push_cast; ring
        obtain ⟨qx', qy', hqx', hqy', hqx'_eq, hqy'_eq, ht'⟩ :=
          (clean_Q_step hpass_clean hqxj hqyj hbx hby dx dy hdx hdy _ hidx_next).mp hpt_pass
        obtain ⟨qx2, qy2, bx2, by2, hqx2, hqy2, hbx2, hby2, hne2, hpeq⟩ :=
          (testBit_passW_iff n wx wy _ hwx hwy).mp ht'
        have hm := pos_div_mod n qx' qy' bx by_ hqx' hqy' hbx hby
        have hm2 := pos_div_mod n qx2 qy2 bx2 by2 hqx2 hqy2 hbx2 hby2
        rw [hpeq] at hm
        have hqeq1 : qx' = qx2 := by rw [← hm.2.2.2.2.2.2.2, hm2.2.2.2.2.2.2.2]
        have hqeq2 : qy' = qy2 := by rw [← hm.2.2.2.2.2.2.1, hm2.2.2.2.2.2.2.1]
        have hne' : qx' ≠ wx ∨ qy' ≠ wy := by rw [hqeq1, hqeq2]; exact hne2
        refine ⟨qx', qy', hqx', hqy', hne', ?_, ?_, ?_⟩
        · push_cast; linarith
        · push_cast; linarith
        · apply Int.ofNat.inj
          change (((pos n qx qy bx by_ : Int) + ((j + 1 : Nat) : Int) * step).toNat : Int) = (pos n qx' qy' bx by_ : Int)
          rw [hidx_next]
          unfold pos; push_cast; dsimp [step]; rw [hqx'_eq, hqy'_eq]; ring
    obtain ⟨qx', qy', hqx', hqy', hne', hqx'_eq, hqy'_eq, hpos_k⟩ := hchain k (le_refl k)
    refine ⟨k, hk1, qx', qy', hqx', hqy', hne', hqx'_eq, hqy'_eq, ?_, ?_⟩
    · intro j hj1 hjk
      obtain ⟨qxj, qyj, _, _, hnej, hqxj_eq, hqyj_eq, _⟩ := hchain j (le_of_lt hjk)
      intro heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp at h1 h2
      omega
    · rwa [← hpos_k]
  · rintro ⟨k, hk1, qx', qy', hqx', hqy', _, hqx'_eq, hqy'_eq, hnb, hxk⟩
    have hk16 : k ≤ 16 := by
      rcases hne0 with hdx0 | hdy0
      · have : dx = 1 ∨ dx = -1 := by omega
        rcases this with rfl | rfl <;> omega
      · have : dy = 1 ∨ dy = -1 := by omega
        rcases this with rfl | rfl <;> omega
    have hpos_k : (pos n qx qy bx by_ : Int) + (k : Int) * step = (pos n qx' qy' bx by_ : Int) := by
      unfold pos; push_cast; dsimp [step]; rw [hqx'_eq, hqy'_eq]; ring
    refine ⟨k, hk1, hk16, by rw [hpos_k]; exact Int.natCast_nonneg _, ?_, ?_⟩
    · rw [hpos_k, Int.toNat_natCast]; exact hxk
    · intro j hj
      have hqxj_b : 0 ≤ (qx : Int) + (j : Int) * dx ∧ (qx : Int) + (j : Int) * dx < n := by
        rcases (show dx = -1 ∨ dx = 0 ∨ dx = 1 by omega) with rfl | rfl | rfl <;> omega
      have hqyj_b : 0 ≤ (qy : Int) + (j : Int) * dy ∧ (qy : Int) + (j : Int) * dy < n := by
        rcases (show dy = -1 ∨ dy = 0 ∨ dy = 1 by omega) with rfl | rfl | rfl <;> omega
      let qxj : Nat := ((qx : Int) + (j : Int) * dx).toNat
      let qyj : Nat := ((qy : Int) + (j : Int) * dy).toNat
      have hqxj_lt : qxj < n := by dsimp [qxj]; omega
      have hqyj_lt : qyj < n := by dsimp [qyj]; omega
      have hqxj_eq : (qxj : Int) = (qx : Int) + (j : Int) * dx := by dsimp [qxj]; omega
      have hqyj_eq : (qyj : Int) = (qy : Int) + (j : Int) * dy := by dsimp [qyj]; omega
      have hpos_j : (pos n qx qy bx by_ : Int) + (j : Int) * step = (pos n qxj qyj bx by_ : Int) := by
        unfold pos; push_cast; dsimp [step]; rw [hqxj_eq, hqyj_eq]; ring
      rw [hpos_j, Int.toNat_natCast]
      refine (testBit_passW_iff n wx wy _ hwx hwy).mpr ⟨qxj, qyj, bx, by_, hqxj_lt, hqyj_lt, hbx, hby, ?_, rfl⟩
      by_cases hj0 : j = 0
      · subst hj0
        have : qxj = qx ∧ qyj = qy := by omega
        rw [this.1, this.2]; exact hqw
      · have hne := hnb j (by omega) hj
        by_contra hEq
        apply hne
        ext <;> dsimp <;> omega

lemma testBit_queenWinAll_iff {n wx wy x qx qy bx by_ : Nat} (hn : n ≤ 17)
    (hwx : wx < n) (hwy : wy < n) (hx : Clean n x)
    (hsub : ∀ idx, x.testBit idx = true → (passW n wx wy).testBit idx = true)
    (hqx : qx < n) (hqy : qy < n) (hbx : bx < n) (hby : by_ < n)
    (hqw : qx ≠ wx ∨ qy ≠ wy) :
    (queenWinAll (n + 1) ((n + 1) * (n + 1)) (passW n wx wy) x).testBit (pos n qx qy bx by_) = true ↔
      ∃ qx' qy' : Nat, qx' < n ∧ qy' < n ∧ (qx' ≠ wx ∨ qy' ≠ wy) ∧
        Reach (fun s => s = ((wx : Int), (wy : Int))) ((qx : Int), (qy : Int)) ((qx' : Int), (qy' : Int)) ∧
        x.testBit (pos n qx' qy' bx by_) = true := by
  unfold queenWinAll
  simp only [Nat.testBit_or, Bool.or_eq_true, testBit_fillQL, testBit_fillQR]
  set s := n + 1
  set B := s * s
  have mkL : ∀ (dx dy : Int) (qStep : Nat),
      -1 ≤ dx ∧ dx ≤ 1 → -1 ≤ dy ∧ dy ≤ 1 → (dx ≠ 0 ∨ dy ≠ 0) →
      (-(qStep : Int) = (dy * (n + 1 : Int) + dx) * ((n + 1) * (n + 1) : Int)) →
      (ReachL qStep (passW n wx wy) x 16 (pos n qx qy bx by_) ↔
        ∃ k : Nat, 1 ≤ k ∧ ∃ qx' qy' : Nat, qx' < n ∧ qy' < n ∧ (qx' ≠ wx ∨ qy' ≠ wy) ∧
          (qx' : Int) = (qx : Int) + (k : Int) * dx ∧ (qy' : Int) = (qy : Int) + (k : Int) * dy ∧
          (∀ j : Nat, 1 ≤ j → j < k →
            ((qx : Int) + (j : Int) * dx, (qy : Int) + (j : Int) * dy) ≠ ((wx : Int), (wy : Int))) ∧
          x.testBit (pos n qx' qy' bx by_) = true) := by
    intro dx dy qStep hdx hdy hne0 hqs
    rw [← ray_dir_iff hn hwx hwy hx hsub hqx hqy hbx hby hqw dx dy hdx hdy hne0]
    unfold ReachL
    constructor
    · rintro ⟨k, hk1, hk16, hle, hxk, hp⟩
      have h1 : (pos n qx qy bx by_ : Int) + (k : Int) * ((dy * (n + 1 : Int) + dx) * ((n + 1) * (n + 1) : Int)) =
          ((pos n qx qy bx by_ - k * qStep : Nat) : Int) := by
        rw [← hqs]
        have hkq : (k : Int) * -(qStep : Int) = -((k * qStep : Nat) : Int) := by push_cast; ring
        omega
      refine ⟨k, hk1, hk16, by rw [h1]; exact Int.natCast_nonneg _, by rw [h1, Int.toNat_natCast]; exact hxk, ?_⟩
      intro j hj
      have hjle : j * qStep ≤ pos n qx qy bx by_ := le_trans (Nat.mul_le_mul_right qStep (le_of_lt hj)) hle
      have h2 : (pos n qx qy bx by_ : Int) + (j : Int) * ((dy * (n + 1 : Int) + dx) * ((n + 1) * (n + 1) : Int)) =
          ((pos n qx qy bx by_ - j * qStep : Nat) : Int) := by
        rw [← hqs]
        have hjq : (j : Int) * -(qStep : Int) = -((j * qStep : Nat) : Int) := by push_cast; ring
        omega
      rw [h2, Int.toNat_natCast]; exact hp j hj
    · rintro ⟨k, hk1, hk16, hnn, hxk, hp⟩
      rw [← hqs] at hnn hxk hp
      have hle : k * qStep ≤ pos n qx qy bx by_ := by
        have : (k : Int) * -(qStep : Int) = -((k * qStep : Nat) : Int) := by push_cast; ring
        omega
      refine ⟨k, hk1, hk16, hle, ?_, ?_⟩
      · have h1 : ((pos n qx qy bx by_ : Int) + (k : Int) * -(qStep : Int)).toNat =
            pos n qx qy bx by_ - k * qStep := by
          have : (k : Int) * -(qStep : Int) = -((k * qStep : Nat) : Int) := by push_cast; ring
          omega
        rwa [← h1]
      · intro j hj
        have hjle : j * qStep ≤ pos n qx qy bx by_ := le_trans (Nat.mul_le_mul_right qStep (le_of_lt hj)) hle
        have h2 : ((pos n qx qy bx by_ : Int) + (j : Int) * -(qStep : Int)).toNat =
            pos n qx qy bx by_ - j * qStep := by
          have : (j : Int) * -(qStep : Int) = -((j * qStep : Nat) : Int) := by push_cast; ring
          omega
        have := hp j hj
        rwa [h2] at this
  have mkR : ∀ (dx dy : Int) (qStep : Nat),
      -1 ≤ dx ∧ dx ≤ 1 → -1 ≤ dy ∧ dy ≤ 1 → (dx ≠ 0 ∨ dy ≠ 0) →
      ((qStep : Int) = (dy * (n + 1 : Int) + dx) * ((n + 1) * (n + 1) : Int)) →
      (ReachR qStep (passW n wx wy) x 16 (pos n qx qy bx by_) ↔
        ∃ k : Nat, 1 ≤ k ∧ ∃ qx' qy' : Nat, qx' < n ∧ qy' < n ∧ (qx' ≠ wx ∨ qy' ≠ wy) ∧
          (qx' : Int) = (qx : Int) + (k : Int) * dx ∧ (qy' : Int) = (qy : Int) + (k : Int) * dy ∧
          (∀ j : Nat, 1 ≤ j → j < k →
            ((qx : Int) + (j : Int) * dx, (qy : Int) + (j : Int) * dy) ≠ ((wx : Int), (wy : Int))) ∧
          x.testBit (pos n qx' qy' bx by_) = true) := by
    intro dx dy qStep hdx hdy hne0 hqs
    rw [← ray_dir_iff hn hwx hwy hx hsub hqx hqy hbx hby hqw dx dy hdx hdy hne0]
    unfold ReachR
    constructor
    · rintro ⟨k, hk1, hk16, hxk, hp⟩
      have h1 : (pos n qx qy bx by_ : Int) + (k : Int) * ((dy * (n + 1 : Int) + dx) * ((n + 1) * (n + 1) : Int)) =
          ((pos n qx qy bx by_ + k * qStep : Nat) : Int) := by
        rw [← hqs]; push_cast; ring
      refine ⟨k, hk1, hk16, by rw [h1]; exact Int.natCast_nonneg _, by rw [h1, Int.toNat_natCast]; exact hxk, ?_⟩
      intro j hj
      have h2 : (pos n qx qy bx by_ : Int) + (j : Int) * ((dy * (n + 1 : Int) + dx) * ((n + 1) * (n + 1) : Int)) =
          ((pos n qx qy bx by_ + j * qStep : Nat) : Int) := by
        rw [← hqs]; push_cast; ring
      rw [h2, Int.toNat_natCast]; exact hp j hj
    · rintro ⟨k, hk1, hk16, _, hxk, hp⟩
      rw [← hqs] at hxk hp
      refine ⟨k, hk1, hk16, ?_, ?_⟩
      · have h1 : ((pos n qx qy bx by_ : Int) + (k : Int) * (qStep : Int)).toNat =
            pos n qx qy bx by_ + k * qStep := by
          have : (pos n qx qy bx by_ : Int) + (k : Int) * (qStep : Int) =
              ((pos n qx qy bx by_ + k * qStep : Nat) : Int) := by push_cast; ring
          rw [this, Int.toNat_natCast]
        rwa [← h1]
      · intro j hj
        have h2 : ((pos n qx qy bx by_ : Int) + (j : Int) * (qStep : Int)).toNat =
            pos n qx qy bx by_ + j * qStep := by
          have : (pos n qx qy bx by_ : Int) + (j : Int) * (qStep : Int) =
              ((pos n qx qy bx by_ + j * qStep : Nat) : Int) := by push_cast; ring
          rw [this, Int.toNat_natCast]
        have := hp j hj
        rwa [h2] at this
  have h1 := mkL (-1) 0 B (by omega) (by omega) (by omega) (by dsimp [B, s]; push_cast; ring)
  have h2 := mkR 1 0 B (by omega) (by omega) (by omega) (by dsimp [B, s]; push_cast; ring)
  have h3 := mkL 0 (-1) (s * B) (by omega) (by omega) (by omega) (by dsimp [B, s]; push_cast; ring)
  have h4 := mkR 0 1 (s * B) (by omega) (by omega) (by omega) (by dsimp [B, s]; push_cast; ring)
  have h5 := mkL (-1) (-1) (s * B + B) (by omega) (by omega) (by omega) (by dsimp [B, s]; push_cast; ring)
  have h6 := mkR 1 1 (s * B + B) (by omega) (by omega) (by omega) (by dsimp [B, s]; push_cast; ring)
  have h7 := mkL 1 (-1) (s * B - B) (by omega) (by omega) (by omega) (by
    have hge : B ≤ s * B := Nat.le_mul_of_pos_left B (by dsimp [s]; omega)
    rw [Nat.cast_sub hge]; dsimp [B, s]; push_cast; ring)
  have h8 := mkR (-1) 1 (s * B - B) (by omega) (by omega) (by omega) (by
    have hge : B ≤ s * B := Nat.le_mul_of_pos_left B (by dsimp [s]; omega)
    rw [Nat.cast_sub hge]; dsimp [B, s]; push_cast; ring)
  dsimp only [s, B] at h1 h2 h3 h4 h5 h6 h7 h8
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  have mkD : ∀ (dx dy : Int), (dx, dy) ∈ dirs →
      (∃ k : Nat, 1 ≤ k ∧ ∃ qx' qy' : Nat, qx' < n ∧ qy' < n ∧ (qx' ≠ wx ∨ qy' ≠ wy) ∧
        (qx' : Int) = (qx : Int) + (k : Int) * dx ∧ (qy' : Int) = (qy : Int) + (k : Int) * dy ∧
        (∀ j : Nat, 1 ≤ j → j < k →
          ((qx : Int) + (j : Int) * dx, (qy : Int) + (j : Int) * dy) ≠ ((wx : Int), (wy : Int))) ∧
        x.testBit (pos n qx' qy' bx by_) = true) →
      ∃ qx' qy' : Nat, qx' < n ∧ qy' < n ∧ (qx' ≠ wx ∨ qy' ≠ wy) ∧
        Reach (fun s => s = ((wx : Int), (wy : Int))) ((qx : Int), (qy : Int)) ((qx' : Int), (qy' : Int)) ∧
        x.testBit (pos n qx' qy' bx by_) = true := by
    rintro dx dy hd ⟨k, hk1, qx', qy', hqx', hqy', hne', hqx'_eq, hqy'_eq, hnb, hxk⟩
    exact ⟨qx', qy', hqx', hqy', hne', ⟨(dx, dy), hd, k, hk1, by ext <;> dsimp <;> omega, hnb⟩, hxk⟩
  constructor
  · intro h
    rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h
    · exact mkD (-1) 0 (by simp [dirs]) h
    · exact mkD 1 0 (by simp [dirs]) h
    · exact mkD 0 (-1) (by simp [dirs]) h
    · exact mkD 0 1 (by simp [dirs]) h
    · exact mkD (-1) (-1) (by simp [dirs]) h
    · exact mkD 1 1 (by simp [dirs]) h
    · exact mkD 1 (-1) (by simp [dirs]) h
    · exact mkD (-1) 1 (by simp [dirs]) h
  · unfold Reach Slide
    rintro ⟨qx', qy', hqx', hqy', hne', ⟨d, hd, k, hk1, heq, hnb⟩, hxk⟩
    have hx' := congrArg Prod.fst heq
    have hy' := congrArg Prod.snd heq
    dsimp at hx' hy'
    simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · left; left; left; left; left; left; right; exact ⟨k, hk1, qx', qy', hqx', hqy', hne', hx', hy', hnb, hxk⟩
    · left; left; left; left; left; left; left; exact ⟨k, hk1, qx', qy', hqx', hqy', hne', hx', hy', hnb, hxk⟩
    · left; left; left; left; right; exact ⟨k, hk1, qx', qy', hqx', hqy', hne', hx', hy', hnb, hxk⟩
    · left; left; left; left; left; right; exact ⟨k, hk1, qx', qy', hqx', hqy', hne', hx', hy', hnb, hxk⟩
    · left; left; right; exact ⟨k, hk1, qx', qy', hqx', hqy', hne', hx', hy', hnb, hxk⟩
    · left; right; exact ⟨k, hk1, qx', qy', hqx', hqy', hne', hx', hy', hnb, hxk⟩
    · right; exact ⟨k, hk1, qx', qy', hqx', hqy', hne', hx', hy', hnb, hxk⟩
    · left; left; left; right; exact ⟨k, hk1, qx', qy', hqx', hqy', hne', hx', hy', hnb, hxk⟩

lemma clean_queenWinAll {n wx wy x : Nat} (hwx : wx < n) (hwy : wy < n) :
    Clean n (queenWinAll (n + 1) ((n + 1) * (n + 1)) (passW n wx wy) x) := by
  have hpc := clean_passW n wx wy hwx hwy
  have hL : ∀ qStep, Clean n (fillQL qStep (passW n wx wy) x) := by
    intro qStep idx h
    obtain ⟨k, hk1, _, _, _, hp⟩ := (testBit_fillQL qStep (passW n wx wy) x idx).mp h
    exact hpc idx (by simpa using hp 0 (by omega))
  have hR : ∀ qStep, Clean n (fillQR qStep (passW n wx wy) x) := by
    intro qStep idx h
    obtain ⟨k, hk1, _, _, hp⟩ := (testBit_fillQR qStep (passW n wx wy) x idx).mp h
    exact hpc idx (by simpa using hp 0 (by omega))
  unfold queenWinAll
  exact clean_or (clean_or (clean_or (clean_or (clean_or (clean_or (clean_or
    (hL _) (hR _)) (hL _)) (hR _)) (hL _)) (hR _)) (hL _)) (hR _)

-- ============================================================================
-- 5. Static masks (`mkWStatic`) exact characterization
-- ============================================================================

lemma mkWStatic_spec (n wx wy : Nat) (hn : n ≤ 17) (hwx : wx < n) (hwy : wy < n) :
    let st := mkWStatic n (allBM n) (mkDiagQB n) (mkBM n) wx wy
    st.wx = wx ∧ st.wy = wy ∧ st.pass = passW n wx wy ∧
    Clean n st.leg ∧ Clean n st.cap ∧ Clean n st.kq ∧ Clean n st.notStale ∧
    (∀ idx, st.kq.testBit idx = true → st.pass.testBit idx = true) ∧
    (∀ qx qy bx by_, qx < n → qy < n → bx < n → by_ < n →
      (st.leg.testBit (pos n qx qy bx by_) = true ↔
        Start n ((wx : Int), (wy : Int)) ((qx : Int), (qy : Int)) ((bx : Int), (by_ : Int))) ∧
      (st.cap.testBit (pos n qx qy bx by_) = true ↔
        (qx ≠ wx ∨ qy ≠ wy) ∧ (bx = qx ∧ by_ = qy) ∧
        ((bx : Int), (by_ : Int)) ≠ ((wx : Int), (wy : Int)) ∧
        ¬ KAdj ((bx : Int), (by_ : Int)) ((wx : Int), (wy : Int))) ∧
      (st.kq.testBit (pos n qx qy bx by_) = true ↔
        (qx ≠ wx ∨ qy ≠ wy) ∧ (bx ≠ qx ∨ by_ ≠ qy) ∧
        ((bx : Int), (by_ : Int)) ≠ ((wx : Int), (wy : Int)) ∧
        ¬ KAdj ((bx : Int), (by_ : Int)) ((wx : Int), (wy : Int))) ∧
      (st.notStale.testBit (pos n qx qy bx by_) = true ↔
        (((qx ≠ wx ∨ qy ≠ wy) ∧
          ((bx : Int), (by_ : Int)) ≠ ((wx : Int), (wy : Int)) ∧
          ¬ KAdj ((bx : Int), (by_ : Int)) ((wx : Int), (wy : Int)) ∧
          ¬ Start n ((wx : Int), (wy : Int)) ((qx : Int), (qy : Int)) ((bx : Int), (by_ : Int))) ∨
         ∃ b, BMove n ((wx : Int), (wy : Int)) ((qx : Int), (qy : Int)) ((bx : Int), (by_ : Int)) b ∧
              (qx ≠ wx ∨ qy ≠ wy)))) := by
  intro st
  have hpass : st.pass = passW n wx wy := rfl
  have hpc := clean_passW n wx wy hwx hwy
  have hks_clean : Clean n ((broadcastQ n (kingSafeB (mkBM n) (n + 1) wx wy)) &&& passW n wx wy) :=
    clean_and_right hpc
  have hleg_clean : Clean n st.leg := clean_and_left (clean_and_left hks_clean)
  have hcap_clean : Clean n st.cap := clean_and_left hks_clean
  have hkq_clean : Clean n st.kq := clean_and_left hks_clean
  have hns_clean : Clean n st.notStale :=
    clean_or (clean_and_left hks_clean) (clean_and_allBM n _)
  have hkq_sub : ∀ idx, st.kq.testBit idx = true → st.pass.testBit idx = true := by
    intro idx h
    dsimp [st, mkWStatic] at h
    simp only [Nat.testBit_and, Bool.and_eq_true] at h
    exact h.1.2
  have hks_bound : ∀ j, (n + 1) * (n + 1) ≤ j → (kingSafeB (mkBM n) (n + 1) wx wy).testBit j = false := by
    intro j hj
    unfold kingSafeB
    rw [Nat.testBit_and, testBit_mkBM]
    have hdiv : n ≤ j / (n + 1) := by
      have : n * (n + 1) ≤ j := by
        have : n * (n + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega)
        omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr this
    have : ¬ (j / (n + 1) < n) := by omega
    simp [this]
  have hks_iff : ∀ qx qy bx by_, qx < n → qy < n → bx < n → by_ < n →
      (((broadcastQ n (kingSafeB (mkBM n) (n + 1) wx wy)) &&& passW n wx wy).testBit (pos n qx qy bx by_) = true ↔
        (qx ≠ wx ∨ qy ≠ wy) ∧
        ((bx : Int), (by_ : Int)) ≠ ((wx : Int), (wy : Int)) ∧
        ¬ KAdj ((bx : Int), (by_ : Int)) ((wx : Int), (wy : Int))) := by
    intro qx qy bx by_ hqx hqy hbx hby
    rw [Nat.testBit_and, Bool.and_eq_true, testBit_broadcastQ n _ _ hks_bound,
        testBit_passW_iff n wx wy _ hwx hwy]
    have hm := pos_div_mod n qx qy bx by_ hqx hqy hbx hby
    simp only [Bool.and_eq_true, decide_eq_true_eq, hm.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2, hqx, hqy,
               true_and, testBit_kingSafeB n wx wy bx by_ hwx hwy hbx hby]
    constructor
    · rintro ⟨hks, qx', qy', bx', by_', hqx', hqy', hbx', hby', hne', heq⟩
      have hm' := pos_div_mod n qx' qy' bx' by_' hqx' hqy' hbx' hby'
      rw [← heq] at hm'
      have h1 : qx = qx' := by rw [← hm.2.2.2.2.2.2.2, hm'.2.2.2.2.2.2.2]
      have h2 : qy = qy' := by rw [← hm.2.2.2.2.2.2.1, hm'.2.2.2.2.2.2.1]
      exact ⟨by rw [h1, h2]; exact hne', hks⟩
    · rintro ⟨hne, hks⟩
      exact ⟨hks, qx, qy, bx, by_, hqx, hqy, hbx, hby, hne, rfl⟩
  have hqb_iff : ∀ qx qy bx by_, qx < n → qy < n → bx < n → by_ < n →
      ((mkDiagQB n &&& passW n wx wy).testBit (pos n qx qy bx by_) = true ↔
        (qx ≠ wx ∨ qy ≠ wy) ∧ bx = qx ∧ by_ = qy) := by
    intro qx qy bx by_ hqx hqy hbx hby
    rw [Nat.testBit_and, Bool.and_eq_true, testBit_mkDiagQB_iff, testBit_passW_iff n wx wy _ hwx hwy]
    have hm := pos_div_mod n qx qy bx by_ hqx hqy hbx hby
    constructor
    · rintro ⟨⟨qx', qy', hqx', hqy', heq1⟩, ⟨qx2, qy2, bx2, by2, hqx2, hqy2, hbx2, hby2, hne2, heq2⟩⟩
      have hm1 := pos_div_mod n qx' qy' qx' qy' hqx' hqy' hqx' hqy'
      have hm2 := pos_div_mod n qx2 qy2 bx2 by2 hqx2 hqy2 hbx2 hby2
      rw [← heq1] at hm1; rw [← heq2] at hm2
      have : qx = qx' ∧ qy = qy' ∧ bx = qx' ∧ by_ = qy' :=
        ⟨by rw [← hm.2.2.2.2.2.2.2, hm1.2.2.2.2.2.2.2],
         by rw [← hm.2.2.2.2.2.2.1, hm1.2.2.2.2.2.2.1],
         by rw [← hm.2.2.2.1, hm1.2.2.2.1],
         by rw [← hm.2.2.1, hm1.2.2.1]⟩
      have hq2 : qx = qx2 ∧ qy = qy2 :=
        ⟨by rw [← hm.2.2.2.2.2.2.2, hm2.2.2.2.2.2.2.2], by rw [← hm.2.2.2.2.2.2.1, hm2.2.2.2.2.2.2.1]⟩
      exact ⟨by rw [hq2.1, hq2.2]; exact hne2, by omega, by omega⟩
    · rintro ⟨hne, hbx_eq, hby_eq⟩
      rw [hbx_eq, hby_eq]
      exact ⟨⟨qx, qy, hqx, hqy, rfl⟩, ⟨qx, qy, qx, qy, hqx, hqy, hqx, hqy, hne, rfl⟩⟩
  have hatt_iff : ∀ qx qy bx by_, qx < n → qy < n → bx < n → by_ < n →
      (qx ≠ wx ∨ qy ≠ wy) → (bx ≠ wx ∨ by_ ≠ wy) →
      (((queenWinAll (n + 1) ((n + 1) * (n + 1)) (passW n wx wy) (mkDiagQB n &&& passW n wx wy)) &&& passW n wx wy).testBit (pos n qx qy bx by_) = true ↔
        Attacked ((wx : Int), (wy : Int)) ((qx : Int), (qy : Int)) ((bx : Int), (by_ : Int))) := by
    intro qx qy bx by_ hqx hqy hbx hby hqw hbw
    rw [Nat.testBit_and, Bool.and_eq_true]
    have hp : (passW n wx wy).testBit (pos n qx qy bx by_) = true :=
      (testBit_passW_iff n wx wy _ hwx hwy).mpr ⟨qx, qy, bx, by_, hqx, hqy, hbx, hby, hqw, rfl⟩
    simp only [hp, and_true]
    have hqb_clean : Clean n (mkDiagQB n &&& passW n wx wy) := clean_and_right hpc
    have hqb_sub : ∀ idx, (mkDiagQB n &&& passW n wx wy).testBit idx = true → (passW n wx wy).testBit idx = true := by
      intro idx h; simp only [Nat.testBit_and, Bool.and_eq_true] at h; exact h.2
    rw [testBit_queenWinAll_iff hn hwx hwy hqb_clean hqb_sub hqx hqy hbx hby hqw]
    unfold Attacked
    constructor
    · rintro ⟨qx', qy', hqx', hqy', _, hreach, hdiag⟩
      obtain ⟨_, hbx', hby'⟩ := (hqb_iff qx' qy' bx by_ hqx' hqy' hbx hby).mp hdiag
      subst hbx'; subst hby'; exact hreach
    · intro hreach
      refine ⟨bx, by_, hbx, hby, hbw, hreach, ?_⟩
      exact (hqb_iff bx by_ bx by_ hbx hby hbx hby).mpr ⟨hbw, rfl, rfl⟩
  have hpass_eq : allBM n ^^^ (mkBM n <<< qOff (n + 1) ((n + 1) * (n + 1)) wx wy) = passW n wx wy := rfl
  have hleg_all : ∀ qx qy bx by_, qx < n → qy < n → bx < n → by_ < n →
      (st.leg.testBit (pos n qx qy bx by_) = true ↔
        Start n ((wx : Int), (wy : Int)) ((qx : Int), (qy : Int)) ((bx : Int), (by_ : Int))) := by
    intro qx qy bx by_ hqx hqy hbx hby
    have hbm := testBit_allBM_pos n qx qy bx by_ hqx hqy hbx hby
    dsimp [st, mkWStatic]
    rw [hpass_eq, Nat.testBit_and, Nat.testBit_and, testBit_xor_allBM hbm, testBit_xor_allBM hbm]
    simp only [Bool.and_eq_true, Bool.not_eq_true', hks_iff qx qy bx by_ hqx hqy hbx hby]
    constructor
    · rintro ⟨⟨⟨hqw, hbw_ne, hbw_nadj⟩, hnatt⟩, hnqb⟩
      have hbw : bx ≠ wx ∨ by_ ≠ wy := by
        by_contra h; apply hbw_ne; ext <;> dsimp <;> omega
      have hqb_ne : ((qx : Int), (qy : Int)) ≠ ((bx : Int), (by_ : Int)) := by
        intro heq
        have h1 : bx = qx := by have := congrArg Prod.fst heq; dsimp at this; omega
        have h2 : by_ = qy := by have := congrArg Prod.snd heq; dsimp at this; omega
        have ht := (hqb_iff qx qy bx by_ hqx hqy hbx hby).mpr ⟨hqw, h1, h2⟩
        rw [ht] at hnqb; contradiction
      have hna : ¬ Attacked ((wx : Int), (wy : Int)) ((qx : Int), (qy : Int)) ((bx : Int), (by_ : Int)) := by
        intro ha
        have ht := (hatt_iff qx qy bx by_ hqx hqy hbx hby hqw hbw).mpr ha
        rw [ht] at hnatt; contradiction
      refine ⟨onBoard_of_lt hwx hwy, onBoard_of_lt hqx hqy, onBoard_of_lt hbx hby, ?_, hqb_ne,
              hbw_ne.symm, fun h => hbw_nadj (kadj_symm.mp h), hna⟩
      intro heq; have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp at h1 h2; omega
    · rintro ⟨_, _, _, hwq, hqb, hwb, hnadj, hna⟩
      have hqw : qx ≠ wx ∨ qy ≠ wy := by
        by_contra h; apply hwq; ext <;> dsimp <;> omega
      have hbw : bx ≠ wx ∨ by_ ≠ wy := by
        by_contra h; apply hwb; ext <;> dsimp <;> omega
      refine ⟨⟨⟨hqw, hwb.symm, fun h => hnadj (kadj_symm.mp h)⟩, ?_⟩, ?_⟩
      · cases h : (((queenWinAll (n + 1) ((n + 1) * (n + 1)) (passW n wx wy) (mkDiagQB n &&& passW n wx wy)) &&& passW n wx wy).testBit (pos n qx qy bx by_)) with
        | false => rfl
        | true => exact absurd ((hatt_iff qx qy bx by_ hqx hqy hbx hby hqw hbw).mp h) hna
      · cases h : ((mkDiagQB n &&& passW n wx wy).testBit (pos n qx qy bx by_)) with
        | false => rfl
        | true =>
          obtain ⟨_, h1, h2⟩ := (hqb_iff qx qy bx by_ hqx hqy hbx hby).mp h
          exact absurd (by ext <;> dsimp <;> omega) hqb
  have hcap_all : ∀ qx qy bx by_, qx < n → qy < n → bx < n → by_ < n →
      (st.cap.testBit (pos n qx qy bx by_) = true ↔
        (qx ≠ wx ∨ qy ≠ wy) ∧ (bx = qx ∧ by_ = qy) ∧
        ((bx : Int), (by_ : Int)) ≠ ((wx : Int), (wy : Int)) ∧
        ¬ KAdj ((bx : Int), (by_ : Int)) ((wx : Int), (wy : Int))) := by
    intro qx qy bx by_ hqx hqy hbx hby
    dsimp [st, mkWStatic]
    rw [hpass_eq, Nat.testBit_and, Bool.and_eq_true, hks_iff qx qy bx by_ hqx hqy hbx hby,
        hqb_iff qx qy bx by_ hqx hqy hbx hby]
    tauto
  refine ⟨rfl, rfl, hpass, hleg_clean, hcap_clean, hkq_clean, hns_clean, hkq_sub, ?_⟩
  intro qx qy bx by_ hqx hqy hbx hby
  have hbm := testBit_allBM_pos n qx qy bx by_ hqx hqy hbx hby
  have hleg_eq := hleg_all qx qy bx by_ hqx hqy hbx hby
  have hcap_eq := hcap_all qx qy bx by_ hqx hqy hbx hby
  have hkq_eq : st.kq.testBit (pos n qx qy bx by_) = true ↔
      (qx ≠ wx ∨ qy ≠ wy) ∧ (bx ≠ qx ∨ by_ ≠ qy) ∧
      ((bx : Int), (by_ : Int)) ≠ ((wx : Int), (wy : Int)) ∧
      ¬ KAdj ((bx : Int), (by_ : Int)) ((wx : Int), (wy : Int)) := by
    dsimp [st, mkWStatic]
    rw [hpass_eq, Nat.testBit_and, Bool.and_eq_true, testBit_xor_allBM hbm, Bool.not_eq_true',
        hks_iff qx qy bx by_ hqx hqy hbx hby]
    constructor
    · rintro ⟨⟨hqw, hne, hnadj⟩, hnqb⟩
      refine ⟨hqw, ?_, hne, hnadj⟩
      by_contra h
      have ht := (hqb_iff qx qy bx by_ hqx hqy hbx hby).mpr ⟨hqw, by omega, by omega⟩
      rw [ht] at hnqb; contradiction
    · rintro ⟨hqw, hneq, hne, hnadj⟩
      refine ⟨⟨hqw, hne, hnadj⟩, ?_⟩
      cases h : ((mkDiagQB n &&& passW n wx wy).testBit (pos n qx qy bx by_)) with
      | false => rfl
      | true =>
        obtain ⟨_, h1, h2⟩ := (hqb_iff qx qy bx by_ hqx hqy hbx hby).mp h
        omega
  have hns_eq : st.notStale.testBit (pos n qx qy bx by_) = true ↔
      (((qx ≠ wx ∨ qy ≠ wy) ∧
        ((bx : Int), (by_ : Int)) ≠ ((wx : Int), (wy : Int)) ∧
        ¬ KAdj ((bx : Int), (by_ : Int)) ((wx : Int), (wy : Int)) ∧
        ¬ Start n ((wx : Int), (wy : Int)) ((qx : Int), (qy : Int)) ((bx : Int), (by_ : Int))) ∨
       ∃ b, BMove n ((wx : Int), (wy : Int)) ((qx : Int), (qy : Int)) ((bx : Int), (by_ : Int)) b ∧
            (qx ≠ wx ∨ qy ≠ wy)) := by
    have hlc_iff : ∀ bx' by_', bx' < n → by_' < n →
        ((st.leg ||| st.cap).testBit (pos n qx qy bx' by_') = true ↔
          (qx ≠ wx ∨ qy ≠ wy) ∧
          ((bx' : Int), (by_' : Int)) ≠ ((wx : Int), (wy : Int)) ∧
          ¬ KAdj ((bx' : Int), (by_' : Int)) ((wx : Int), (wy : Int)) ∧
          (((bx' : Int), (by_' : Int)) = ((qx : Int), (qy : Int)) ∨
            ¬ Attacked ((wx : Int), (wy : Int)) ((qx : Int), (qy : Int)) ((bx' : Int), (by_' : Int)))) := by
      intro bx' by_' hbx' hby'
      rw [Nat.testBit_or, Bool.or_eq_true, hleg_all qx qy bx' by_' hqx hqy hbx' hby',
          hcap_all qx qy bx' by_' hqx hqy hbx' hby']
      constructor
      · rintro (hs | ⟨hqw, ⟨h1, h2⟩, hne, hnadj⟩)
        · have hqw : qx ≠ wx ∨ qy ≠ wy := by by_contra h; apply hs.2.2.2.1; ext <;> dsimp <;> omega
          exact ⟨hqw, hs.2.2.2.2.2.1.symm, fun h => hs.2.2.2.2.2.2.1 (kadj_symm.mp h), Or.inr hs.2.2.2.2.2.2.2⟩
        · exact ⟨hqw, hne, hnadj, Or.inl (by ext <;> dsimp <;> omega)⟩
      · rintro ⟨hqw, hne, hnadj, hEq | hna⟩
        · right
          have h1 : bx' = qx := by have := congrArg Prod.fst hEq; dsimp at this; omega
          have h2 : by_' = qy := by have := congrArg Prod.snd hEq; dsimp at this; omega
          exact ⟨hqw, ⟨h1, h2⟩, hne, hnadj⟩
        · by_cases heq : bx' = qx ∧ by_' = qy
          · right; exact ⟨hqw, heq, hne, hnadj⟩
          · left
            refine ⟨onBoard_of_lt hwx hwy, onBoard_of_lt hqx hqy, onBoard_of_lt hbx' hby', ?_, ?_,
                    hne.symm, fun h => hnadj (kadj_symm.mp h), hna⟩
            · intro h; have := congrArg Prod.fst h; have := congrArg Prod.snd h; dsimp at *; omega
            · intro h; have := congrArg Prod.fst h; have := congrArg Prod.snd h; dsimp at *; omega
    have hns_def : st.notStale = (((broadcastQ n (kingSafeB (mkBM n) (n + 1) wx wy)) &&& passW n wx wy) &&& (allBM n ^^^ st.leg)) |||
        dilateAllB (allBM n) (n + 1) (st.leg ||| st.cap) := rfl
    rw [hns_def, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true,
        testBit_xor_allBM hbm, Bool.not_eq_true',
        hks_iff qx qy bx by_ hqx hqy hbx hby,
        testBit_dilateAllB_iff (clean_or hleg_clean hcap_clean) hqx hqy hbx hby]
    constructor
    · rintro (⟨⟨hqw, hne, hnadj⟩, hnleg⟩ | ⟨bx', by_', hbx', hby', hadj, hlc⟩)
      · left
        refine ⟨hqw, hne, hnadj, fun hs => ?_⟩
        rw [hleg_eq.mpr hs] at hnleg; contradiction
      · right
        obtain ⟨hqw, hne, hnadj, hok⟩ := (hlc_iff bx' by_' hbx' hby').mp hlc
        exact ⟨((bx' : Int), (by_' : Int)), ⟨onBoard_of_lt hbx' hby', hadj, hne, hnadj, hok⟩, hqw⟩
    · rintro (⟨hqw, hne, hnadj, hns⟩ | ⟨b, ⟨hb, hadj, hne, hnadj, hok⟩, hqw⟩)
      · left
        refine ⟨⟨hqw, hne, hnadj⟩, ?_⟩
        cases h : st.leg.testBit (pos n qx qy bx by_) with
        | false => rfl
        | true => exact absurd (hleg_eq.mp h) hns
      · right
        obtain ⟨bx', by_', hbx', hby', rfl⟩ := onBoard_nat hb
        exact ⟨bx', by_', hbx', hby', hadj, (hlc_iff bx' by_' hbx' hby').mpr ⟨hqw, hne, hnadj, hok⟩⟩
  exact ⟨hleg_eq, hcap_eq, hkq_eq, hns_eq⟩

-- ============================================================================
-- 6. White-king grid dilation (`dilateWGrid`) and `mkAllStatics` specs
-- ============================================================================

lemma length_zeroRow (n : Nat) : (zeroRow n).length = n := by
  induction n with | zero => rfl | succ k ih => simp [zeroRow, ih]

lemma getD_zeroRow (n i : Nat) : (zeroRow n).getD i 0 = 0 := by
  induction n generalizing i with
  | zero => simp [zeroRow]
  | succ k ih =>
    cases i with
    | zero => simp [zeroRow]
    | succ i => simp only [zeroRow, List.getD_cons_succ]; exact ih i

lemma length_zipOr (a b : List Nat) (h : a.length = b.length) : (zipOr a b).length = a.length := by
  induction a generalizing b with
  | nil => simp [zipOr]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys => simp only [List.length_cons] at h; simp [zipOr, ih ys (by omega)]

lemma getD_zipOr (a b : List Nat) (h : a.length = b.length) (i : Nat) :
    (zipOr a b).getD i 0 = a.getD i 0 ||| b.getD i 0 := by
  induction a generalizing b i with
  | nil =>
    cases b with
    | nil => simp [zipOr]
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons] at h
      cases i with
      | zero => simp [zipOr]
      | succ i => simp only [zipOr, List.getD_cons_succ]; exact ih ys (by omega) i

lemma length_shiftR (a : List Nat) : (shiftR a).length = a.length := by
  cases a with
  | nil => rfl
  | cons x xs =>
    unfold shiftR
    simp only [List.length_cons]
    congr 1
    induction xs generalizing x with
    | nil => rfl
    | cons y ys ih => simp [shiftRDropL, ih y]

lemma getD_shiftR (a : List Nat) (i : Nat) (hi : i < a.length) :
    (shiftR a).getD i 0 = if i = 0 then 0 else a.getD (i - 1) 0 := by
  cases a with
  | nil => simp at hi
  | cons x xs =>
    unfold shiftR
    cases i with
    | zero => simp
    | succ j =>
      simp only [List.getD_cons_succ, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      simp only [List.length_cons] at hi
      have hdl : ∀ (u : Nat) (us : List Nat) (k : Nat), k < us.length →
          (shiftRDropL (u :: us)).getD k 0 = (u :: us).getD k 0 := by
        intro u us
        induction us generalizing u with
        | nil => intro k hk; simp at hk
        | cons v vs ih =>
          intro k hk
          cases k with
          | zero => simp [shiftRDropL]
          | succ k =>
            simp only [shiftRDropL, List.getD_cons_succ]
            simp only [List.length_cons] at hk
            exact ih v k (by omega)
      exact hdl x xs j (by omega)

lemma length_shiftL (a : List Nat) : (shiftL a).length = a.length := by
  cases a with | nil => rfl | cons x xs => simp [shiftL]

lemma getD_shiftL (a : List Nat) (i : Nat) (hi : i < a.length) :
    (shiftL a).getD i 0 = if i + 1 < a.length then a.getD (i + 1) 0 else 0 := by
  cases a with
  | nil => simp at hi
  | cons x xs =>
    unfold shiftL
    simp only [List.length_cons] at hi ⊢
    by_cases h : i < xs.length
    · have h1 : i + 1 < xs.length + 1 := by omega
      simp only [h1, ↓reduceIte, List.getD_cons_succ]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left h,
          ← List.getD_eq_getElem _ _ h]
    · have h1 : ¬ (i + 1 < xs.length + 1) := by omega
      have heq : i = xs.length := by omega
      subst heq
      simp only [h1, ↓reduceIte]
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (le_refl _)]
      simp

lemma length_dilateWRow (a : List Nat) : (dilateWRow a).length = a.length := by
  unfold dilateWRow
  rw [length_zipOr _ _ (by rw [length_shiftL, length_shiftR]), length_shiftL]

lemma getD_dilateWRow (a : List Nat) (i : Nat) (hi : i < a.length) :
    (dilateWRow a).getD i 0 =
      (if i + 1 < a.length then a.getD (i + 1) 0 else 0) |||
      (if i = 0 then 0 else a.getD (i - 1) 0) := by
  unfold dilateWRow
  rw [getD_zipOr _ _ (by rw [length_shiftL, length_shiftR]),
      getD_shiftL a i hi, getD_shiftR a i hi]

lemma dilateWGrid_spec (n : Nat) (g : List (List Nat))
    (hlen : g.length = n) (hrows : ∀ r ∈ g, r.length = n) :
    (dilateWGrid n g).length = n ∧
    (∀ r ∈ dilateWGrid n g, r.length = n) ∧
    (∀ wx wy idx, wx < n → wy < n →
      ((((dilateWGrid n g).getD wy []).getD wx 0).testBit idx = true ↔
        ∃ wx' wy', wx' < n ∧ wy' < n ∧
          KAdj ((wx : Int), (wy : Int)) ((wx' : Int), (wy' : Int)) ∧
          ((g.getD wy' []).getD wx' 0).testBit idx = true)) := by
  have hgo : ∀ (prev : List Nat) (rows : List (List Nat)),
      prev.length = n → (∀ r ∈ rows, r.length = n) →
      (dilateWGridGo prev rows).length = rows.length ∧
      (∀ r ∈ dilateWGridGo prev rows, r.length = n) ∧
      (∀ wy wx idx, wy < rows.length → wx < n →
        ((((dilateWGridGo prev rows).getD wy []).getD wx 0).testBit idx = true ↔
          (∃ wx', wx' < n ∧ (wx' = wx + 1 ∨ wx = wx' + 1) ∧ ((rows.getD wy []).getD wx' 0).testBit idx = true) ∨
          (∃ wx', wx' < n ∧ (wx' = wx ∨ wx' = wx + 1 ∨ wx = wx' + 1) ∧
            (if wy = 0 then prev.getD wx' 0 else (rows.getD (wy - 1) []).getD wx' 0).testBit idx = true) ∨
          (wy + 1 < rows.length ∧ ∃ wx', wx' < n ∧ (wx' = wx ∨ wx' = wx + 1 ∨ wx = wx' + 1) ∧
            ((rows.getD (wy + 1) []).getD wx' 0).testBit idx = true))) := by
    intro prev rows
    induction rows generalizing prev with
    | nil =>
      intro _ _
      exact ⟨rfl, by simp [dilateWGridGo], fun wy _ _ hwy _ => by simp at hwy⟩
    | cons cur rest ih =>
      intro hprev hrest
      have hcur : cur.length = n := hrest cur (List.mem_cons_self ..)
      cases rest with
      | nil =>
        refine ⟨rfl, ?_, ?_⟩
        · intro r hr
          simp only [dilateWGridGo, List.mem_singleton] at hr
          subst hr
          rw [length_zipOr _ _ (by rw [length_dilateWRow, length_zipOr _ _ (by rw [length_dilateWRow, hprev]), hcur, hprev]),
              length_dilateWRow, hcur]
        · intro wy wx idx hwy hwx
          simp only [List.length_singleton] at hwy
          have hwy0 : wy = 0 := by omega
          subst hwy0
          simp only [dilateWGridGo, List.getD_cons_zero, ↓reduceIte, List.length_singleton,
                     lt_self_iff_false, false_and, or_false]
          rw [getD_zipOr _ _ (by rw [length_dilateWRow, length_zipOr _ _ (by rw [length_dilateWRow, hprev]), hcur, hprev]),
              getD_zipOr _ _ (by rw [length_dilateWRow]),
              getD_dilateWRow cur wx (by omega), getD_dilateWRow prev wx (by omega)]
          simp only [hcur, hprev, Nat.testBit_or, Bool.or_eq_true]
          constructor
          · rintro ((h1 | h2) | (h3 | h4 | h5))
            · left; split_ifs at h1 with hc; exact ⟨wx + 1, hc, Or.inl rfl, h1⟩; simp at h1
            · left; split_ifs at h2 with hc; simp at h2; exact ⟨wx - 1, by omega, Or.inr (by omega), h2⟩
            · right; exact ⟨wx, hwx, Or.inl rfl, h3⟩
            · right; split_ifs at h4 with hc; exact ⟨wx + 1, hc, Or.inr (Or.inl rfl), h4⟩; simp at h4
            · right; split_ifs at h5 with hc; simp at h5; exact ⟨wx - 1, by omega, Or.inr (Or.inr (by omega)), h5⟩
          · rintro (⟨wx', hwx', h1 | h2, ht⟩ | ⟨wx', hwx', h1 | h2 | h3, ht⟩)
            · left; left; subst h1; rw [if_pos hwx']; exact ht
            · left; right
              have hne : wx ≠ 0 := by omega
              have hsub : wx' = wx - 1 := by omega
              rw [if_neg hne, ← hsub]; exact ht
            · right; left; subst h1; exact ht
            · right; right; left; subst h2; rw [if_pos hwx']; exact ht
            · right; right; right
              have hne : wx ≠ 0 := by omega
              have hsub : wx' = wx - 1 := by omega
              rw [if_neg hne, ← hsub]; exact ht
      | cons nxt rest' =>
        have hnxt : nxt.length = n := hrest nxt (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hih := ih cur hcur (fun r hr => hrest r (List.mem_cons_of_mem _ hr))
        refine ⟨by simp [dilateWGridGo, hih.1], ?_, ?_⟩
        · intro r hr
          simp only [dilateWGridGo, List.mem_cons] at hr
          rcases hr with rfl | hr
          · rw [length_zipOr _ _ (by
              rw [length_dilateWRow,
                  length_zipOr _ _ (by rw [length_zipOr _ _ (by rw [length_dilateWRow]), length_zipOr _ _ (by rw [length_dilateWRow]), hprev, hnxt]),
                  length_zipOr _ _ (by rw [length_dilateWRow]), hcur, hprev]),
                length_dilateWRow, hcur]
          · exact hih.2.1 r hr
        · intro wy wx idx hwy hwx
          cases wy with
          | zero =>
            have hlt1 : 0 + 1 < (cur :: nxt :: rest').length := by simp
            simp only [dilateWGridGo, List.getD_cons_zero, ↓reduceIte, hlt1, true_and, List.getD_cons_succ]
            rw [getD_zipOr _ _ (by
                rw [length_dilateWRow,
                    length_zipOr _ _ (by rw [length_zipOr _ _ (by rw [length_dilateWRow]), length_zipOr _ _ (by rw [length_dilateWRow]), hprev, hnxt]),
                    length_zipOr _ _ (by rw [length_dilateWRow]), hcur, hprev]),
                getD_zipOr _ _ (by rw [length_zipOr _ _ (by rw [length_dilateWRow]), length_zipOr _ _ (by rw [length_dilateWRow]), hprev, hnxt]),
                getD_zipOr _ _ (by rw [length_dilateWRow]),
                getD_zipOr _ _ (by rw [length_dilateWRow]),
                getD_dilateWRow cur wx (by omega), getD_dilateWRow prev wx (by omega),
                getD_dilateWRow nxt wx (by omega)]
            simp only [hcur, hprev, hnxt, Nat.testBit_or, Bool.or_eq_true]
            constructor
            · rintro ((h1 | h2) | ((h3 | h4 | h5) | (h6 | h7 | h8)))
              · left; split_ifs at h1 with hc; exact ⟨wx + 1, hc, Or.inl rfl, h1⟩; simp at h1
              · left; split_ifs at h2 with hc; simp at h2; exact ⟨wx - 1, by omega, Or.inr (by omega), h2⟩
              · right; left; exact ⟨wx, hwx, Or.inl rfl, h3⟩
              · right; left; split_ifs at h4 with hc; exact ⟨wx + 1, hc, Or.inr (Or.inl rfl), h4⟩; simp at h4
              · right; left; split_ifs at h5 with hc; simp at h5; exact ⟨wx - 1, by omega, Or.inr (Or.inr (by omega)), h5⟩
              · right; right; exact ⟨wx, hwx, Or.inl rfl, h6⟩
              · right; right; split_ifs at h7 with hc; exact ⟨wx + 1, hc, Or.inr (Or.inl rfl), h7⟩; simp at h7
              · right; right; split_ifs at h8 with hc; simp at h8; exact ⟨wx - 1, by omega, Or.inr (Or.inr (by omega)), h8⟩
            · rintro (⟨wx', hwx', h1 | h2, ht⟩ | ⟨wx', hwx', h1 | h2 | h3, ht⟩ | ⟨wx', hwx', h1 | h2 | h3, ht⟩)
              · left; left; subst h1; rw [if_pos hwx']; exact ht
              · left; right
                have hne : wx ≠ 0 := by omega
                have hsub : wx' = wx - 1 := by omega
                rw [if_neg hne, ← hsub]; exact ht
              · right; left; left; subst h1; exact ht
              · right; left; right; left; subst h2; rw [if_pos hwx']; exact ht
              · right; left; right; right
                have hne : wx ≠ 0 := by omega
                have hsub : wx' = wx - 1 := by omega
                rw [if_neg hne, ← hsub]; exact ht
              · right; right; left; subst h1; exact ht
              · right; right; right; left; subst h2; rw [if_pos hwx']; exact ht
              · right; right; right; right
                have hne : wx ≠ 0 := by omega
                have hsub : wx' = wx - 1 := by omega
                rw [if_neg hne, ← hsub]; exact ht
          | succ wy' =>
            simp only [dilateWGridGo, List.getD_cons_succ, Nat.succ_ne_zero, ↓reduceIte,
                       Nat.add_sub_cancel, List.length_cons] at hwy ⊢
            rw [hih.2.2 wy' wx idx (by simp only [List.length_cons]; omega) hwx]
            cases wy' with
            | zero => simp
            | succ wy'' => simp
  have hmain := hgo (zeroRow n) g (length_zeroRow n) hrows
  refine ⟨by rw [dilateWGrid, hmain.1, hlen], hmain.2.1, ?_⟩
  intro wx wy idx hwx hwy
  rw [dilateWGrid, hmain.2.2 wy wx idx (by omega) hwx]
  constructor
  · rintro (⟨wx', hwx', h1 | h2, ht⟩ | ⟨wx', hwx', h1 | h2 | h3, ht⟩ | ⟨hwy1, wx', hwx', h1 | h2 | h3, ht⟩)
    · exact ⟨wx', wy, hwx', hwy, ⟨by intro heq; have := congrArg Prod.fst heq; dsimp at *; omega, by rw [abs_le]; omega, by rw [abs_le]; omega⟩, ht⟩
    · exact ⟨wx', wy, hwx', hwy, ⟨by intro heq; have := congrArg Prod.fst heq; dsimp at *; omega, by rw [abs_le]; omega, by rw [abs_le]; omega⟩, ht⟩
    · split_ifs at ht with hz
      · rw [getD_zeroRow] at ht; simp at ht
      · exact ⟨wx', wy - 1, hwx', by omega, ⟨by intro heq; have := congrArg Prod.snd heq; dsimp at *; omega, by rw [abs_le]; omega, by rw [abs_le]; omega⟩, ht⟩
    · split_ifs at ht with hz
      · rw [getD_zeroRow] at ht; simp at ht
      · exact ⟨wx', wy - 1, hwx', by omega, ⟨by intro heq; have := congrArg Prod.snd heq; dsimp at *; omega, by rw [abs_le]; omega, by rw [abs_le]; omega⟩, ht⟩
    · split_ifs at ht with hz
      · rw [getD_zeroRow] at ht; simp at ht
      · exact ⟨wx', wy - 1, hwx', by omega, ⟨by intro heq; have := congrArg Prod.snd heq; dsimp at *; omega, by rw [abs_le]; omega, by rw [abs_le]; omega⟩, ht⟩
    · exact ⟨wx', wy + 1, hwx', by omega, ⟨by intro heq; have := congrArg Prod.snd heq; dsimp at *; omega, by rw [abs_le]; omega, by rw [abs_le]; omega⟩, ht⟩
    · exact ⟨wx', wy + 1, hwx', by omega, ⟨by intro heq; have := congrArg Prod.snd heq; dsimp at *; omega, by rw [abs_le]; omega, by rw [abs_le]; omega⟩, ht⟩
    · exact ⟨wx', wy + 1, hwx', by omega, ⟨by intro heq; have := congrArg Prod.snd heq; dsimp at *; omega, by rw [abs_le]; omega, by rw [abs_le]; omega⟩, ht⟩
  · rintro ⟨wx', wy', hwx', hwy', ⟨hne, h1, h2⟩, ht⟩
    rw [abs_le] at h1 h2
    have hy : wy' = wy ∨ wy' + 1 = wy ∨ wy' = wy + 1 := by omega
    have hx : wx' = wx ∨ wx' = wx + 1 ∨ wx = wx' + 1 := by omega
    rcases hy with rfl | hy | rfl
    · left
      rcases hx with rfl | hx | hx
      · exfalso; exact hne rfl
      · exact ⟨wx', hwx', Or.inl hx, ht⟩
      · exact ⟨wx', hwx', Or.inr hx, ht⟩
    · right; left
      have hne0 : wy ≠ 0 := by omega
      have hsub : wy - 1 = wy' := by omega
      refine ⟨wx', hwx', hx, ?_⟩
      rw [if_neg hne0, hsub]; exact ht
    · right; right
      exact ⟨by omega, wx', hwx', hx, ht⟩

lemma mkAllStatics_spec (n : Nat) :
    (mkAllStatics n).length = n ∧
    (∀ r ∈ mkAllStatics n, r.length = n) ∧
    (∀ wx wy, wx < n → wy < n →
      ∃ st, ((mkAllStatics n).getD wy []).getD wx st =
        mkWStatic n (allBM n) (mkDiagQB n) (mkBM n) wx wy) := by
  unfold mkAllStatics
  have hgoX : ∀ (wy kx : Nat), kx ≤ n →
      (mkAllStaticsRow n (allBM n) (mkDiagQB n) (mkBM n) wy kx).length = kx ∧
      (∀ i, i < kx → ∀ d,
        (mkAllStaticsRow n (allBM n) (mkDiagQB n) (mkBM n) wy kx).getD i d =
          mkWStatic n (allBM n) (mkDiagQB n) (mkBM n) (n - kx + i) wy) := by
    intro wy kx
    induction kx with
    | zero => intro _; exact ⟨rfl, fun i hi => by omega⟩
    | succ kx ih =>
      intro hle
      have hih := ih (by omega)
      refine ⟨by simp [mkAllStaticsRow, hih.1], fun i hi d => ?_⟩
      cases i with
      | zero =>
        simp only [mkAllStaticsRow, List.getD_cons_zero]
        congr 1; omega
      | succ i =>
        simp only [mkAllStaticsRow, List.getD_cons_succ]
        rw [hih.2 i (by omega) d]
        congr 1; omega
  have hgoY : ∀ (ky : Nat), ky ≤ n →
      (mkAllStaticsRows n (allBM n) (mkDiagQB n) (mkBM n) ky).length = ky ∧
      (∀ r ∈ mkAllStaticsRows n (allBM n) (mkDiagQB n) (mkBM n) ky, r.length = n) ∧
      (∀ j, j < ky →
        (mkAllStaticsRows n (allBM n) (mkDiagQB n) (mkBM n) ky).getD j [] =
          mkAllStaticsRow n (allBM n) (mkDiagQB n) (mkBM n) (n - ky + j) n) := by
    intro ky
    induction ky with
    | zero => intro _; exact ⟨rfl, by simp [mkAllStaticsRows], fun j hj => by omega⟩
    | succ ky ih =>
      intro hle
      have hih := ih (by omega)
      refine ⟨by simp [mkAllStaticsRows, hih.1], ?_, ?_⟩
      · intro r hr
        simp only [mkAllStaticsRows, List.mem_cons] at hr
        rcases hr with rfl | hr
        · exact (hgoX _ n (le_refl n)).1
        · exact hih.2.1 r hr
      · intro j hj
        cases j with
        | zero =>
          simp only [mkAllStaticsRows, List.getD_cons_zero]
          congr 1; omega
        | succ j =>
          simp only [mkAllStaticsRows, List.getD_cons_succ]
          rw [hih.2.2 j (by omega)]
          congr 1; omega
  have hy := hgoY n (le_refl n)
  refine ⟨hy.1, hy.2.1, fun wx wy hwx hwy => ?_⟩
  refine ⟨mkWStatic n (allBM n) (mkDiagQB n) (mkBM n) 0 0, ?_⟩
  rw [hy.2.2 wy hwy, (hgoX (n - n + wy) n (le_refl n)).2 wx hwx]
  simp

-- ============================================================================
-- 7. Main retrograde soundness & completeness induction
-- ============================================================================

def BTMWin (n k : Nat) (wk q bk : Int × Int) : Prop :=
  wk ≠ q ∧ bk ≠ wk ∧ ¬ KAdj bk wk ∧ bk ≠ q ∧
  (Attacked wk q bk ∨ ∃ b, BMove n wk q bk b) ∧
  ∀ b, BMove n wk q bk b → b ≠ q ∧ Win n k wk q b

def XGridSpec (n k : Nat) (X : List (List Nat)) : Prop :=
  X.length = n ∧ (∀ r ∈ X, r.length = n) ∧
  (∀ wx wy, wx < n → wy < n → Clean n ((X.getD wy []).getD wx 0)) ∧
  (∀ wx wy idx, wx < n → wy < n → ((X.getD wy []).getD wx 0).testBit idx = true →
    (passW n wx wy).testBit idx = true) ∧
  (∀ wx wy qx qy bx by_, wx < n → wy < n → qx < n → qy < n → bx < n → by_ < n →
    (((X.getD wy []).getD wx 0).testBit (pos n qx qy bx by_) = true ↔
      BTMWin n k ((wx : Int), (wy : Int)) ((qx : Int), (qy : Int)) ((bx : Int), (by_ : Int))))

lemma stepW_spec {n k wx wy : Nat} (hn : n ≤ 17) (hwx : wx < n) (hwy : wy < n)
    {X : List (List Nat)} (hX : XGridSpec n k X) :
    let st := mkWStatic n (allBM n) (mkDiagQB n) (mkBM n) wx wy
    let xSelf := (X.getD wy []).getD wx 0
    let kw := ((dilateWGrid n X).getD wy []).getD wx 0
    let res := stepW (allBM n) (n + 1) (n + 1) ((n + 1) * (n + 1)) st xSelf kw
    Clean n res.1 ∧
    (∀ idx, res.1.testBit idx = true → (passW n wx wy).testBit idx = true) ∧
    (res.2 = true ↔ ∀ qx qy bx by_, qx < n → qy < n → bx < n → by_ < n →
      Start n ((wx : Int), (wy : Int)) ((qx : Int), (qy : Int)) ((bx : Int), (by_ : Int)) →
      Win n (k + 1) ((wx : Int), (wy : Int)) ((qx : Int), (qy : Int)) ((bx : Int), (by_ : Int))) ∧
    (∀ qx qy bx by_, qx < n → qy < n → bx < n → by_ < n →
      (res.1.testBit (pos n qx qy bx by_) = true ↔
        BTMWin n (k + 1) ((wx : Int), (wy : Int)) ((qx : Int), (qy : Int)) ((bx : Int), (by_ : Int)))) := by
  intro st xSelf kw res
  have hst := mkWStatic_spec n wx wy hn hwx hwy
  have hdw := dilateWGrid_spec n X hX.1 hX.2.1
  have hxc : Clean n xSelf := hX.2.2.1 wx wy hwx hwy
  have hxsub : ∀ idx, xSelf.testBit idx = true → (passW n wx wy).testBit idx = true :=
    fun idx => hX.2.2.2.1 wx wy idx hwx hwy
  have hres_clean : Clean n res.1 := clean_and_left (clean_and_left hst.2.2.2.2.2.1)
  have hres_sub : ∀ idx, res.1.testBit idx = true → (passW n wx wy).testBit idx = true := by
    intro idx h
    dsimp [res, stepW] at h
    simp only [Nat.testBit_and, Bool.and_eq_true] at h
    exact hst.2.2.2.2.2.2.2.1 idx h.1.1
  -- Characterize `win = qw ||| kw` on Start positions!
  have hwin_iff : ∀ qx qy bx by_, qx < n → qy < n → bx < n → by_ < n →
      Start n ((wx : Int), (wy : Int)) ((qx : Int), (qy : Int)) ((bx : Int), (by_ : Int)) →
      ((queenWinAll (n + 1) ((n + 1) * (n + 1)) st.pass xSelf ||| kw).testBit (pos n qx qy bx by_) = true ↔
        Win n (k + 1) ((wx : Int), (wy : Int)) ((qx : Int), (qy : Int)) ((bx : Int), (by_ : Int))) := by
    intro qx qy bx by_ hqx hqy hbx hby hstart
    have hqw : qx ≠ wx ∨ qy ≠ wy := by
      by_contra h; apply hstart.2.2.2.1; ext <;> dsimp <;> omega
    rw [Nat.testBit_or, Bool.or_eq_true, hst.2.2.1,
        testBit_queenWinAll_iff hn hwx hwy hxc hxsub hqx hqy hbx hby hqw,
        hdw.2.2 wx wy _ hwx hwy]
    constructor
    · rintro (⟨qx', qy', hqx', hqy', hne', hreach, hxt⟩ | ⟨wx', wy', hwx', hwy', hadj, hxt⟩)
      · obtain ⟨hwq', hbw', hbnadj', hbq', hns', hrep'⟩ :=
          (hX.2.2.2.2 wx wy qx' qy' bx by_ hwx hwy hqx' hqy' hbx hby).mp hxt
        -- Queen move from Q to Q': check B does not block (else Q already attacks B!)
        have hreach_wb : Reach (fun s => s = ((wx : Int), (wy : Int)) ∨ s = ((bx : Int), (by_ : Int)))
            ((qx : Int), (qy : Int)) ((qx' : Int), (qy' : Int)) := by
          rcases hreach with ⟨d, hd, m, hm, heq, hnb⟩
          refine ⟨d, hd, m, hm, heq, fun j hj1 hjm hblk => ?_⟩
          rcases hblk with hbw | hbb
          · exact hnb j hj1 hjm hbw
          · apply hstart.2.2.2.2.2.2.2
            exact ⟨d, hd, j, hj1, hbb.symm, fun i hi1 hij => hnb i hi1 (lt_trans hij hjm)⟩
        refine ⟨((wx : Int), (wy : Int)), ((qx' : Int), (qy' : Int)),
                Or.inr ⟨rfl, onBoard_of_lt hqx' hqy', hwq'.symm, hbq'.symm, hreach_wb⟩, hns', hrep'⟩
      · obtain ⟨hwq', hbw', hbnadj', hbq', hns', hrep'⟩ :=
          (hX.2.2.2.2 wx' wy' qx qy bx by_ hwx' hwy' hqx hqy hbx hby).mp hxt
        refine ⟨((wx' : Int), (wy' : Int)), ((qx : Int), (qy : Int)),
                Or.inl ⟨rfl, onBoard_of_lt hwx' hwy', hadj, hwq', hbw'.symm, fun h => hbnadj' (kadj_symm.mp h)⟩,
                hns', hrep'⟩
    · rintro ⟨wk', q', hm, hns', hrep'⟩
      rcases hm with ⟨rfl, hwk'b, hadj, hne_q, hne_b, hnadj_b⟩ | ⟨rfl, hq'b, hne_w, hne_b, hreach_wb⟩
      · right
        obtain ⟨wx', wy', hwx', hwy', rfl⟩ := onBoard_nat hwk'b
        refine ⟨wx', wy', hwx', hwy', hadj, ?_⟩
        exact (hX.2.2.2.2 wx' wy' qx qy bx by_ hwx' hwy' hqx hqy hbx hby).mpr
          ⟨hne_q, hne_b.symm, fun h => hnadj_b (kadj_symm.mp h), hstart.2.2.2.2.1.symm, hns', hrep'⟩
      · left
        obtain ⟨qx', qy', hqx', hqy', rfl⟩ := onBoard_nat hq'b
        have hne' : qx' ≠ wx ∨ qy' ≠ wy := by
          by_contra h; apply hne_w; ext <;> dsimp <;> omega
        have hreach_w : Reach (fun s => s = ((wx : Int), (wy : Int)))
            ((qx : Int), (qy : Int)) ((qx' : Int), (qy' : Int)) := by
          rcases hreach_wb with ⟨d, hd, m, hm, heq, hnb⟩
          exact ⟨d, hd, m, hm, heq, fun j hj1 hjm hbw => hnb j hj1 hjm (Or.inl hbw)⟩
        refine ⟨qx', qy', hqx', hqy', hne', hreach_w, ?_⟩
        exact (hX.2.2.2.2 wx wy qx' qy' bx by_ hwx hwy hqx' hqy' hbx hby).mpr
          ⟨hne_w.symm, hstart.2.2.2.2.2.1.symm, fun h => hstart.2.2.2.2.2.2.1 (kadj_symm.mp h),
           hne_b.symm, hns', hrep'⟩
  -- Characterize `esc = st.leg &&& (allBM ^^^ win)`
  set win := queenWinAll (n + 1) ((n + 1) * (n + 1)) st.pass xSelf ||| kw
  set esc := st.leg &&& (allBM n ^^^ win)
  have hesc_clean : Clean n esc := clean_and_left hst.2.2.2.1
  have hesc_iff : ∀ qx qy bx by_, qx < n → qy < n → bx < n → by_ < n →
      (esc.testBit (pos n qx qy bx by_) = true ↔
        Start n ((wx : Int), (wy : Int)) ((qx : Int), (qy : Int)) ((bx : Int), (by_ : Int)) ∧
        ¬ Win n (k + 1) ((wx : Int), (wy : Int)) ((qx : Int), (qy : Int)) ((bx : Int), (by_ : Int))) := by
    intro qx qy bx by_ hqx hqy hbx hby
    have hbm := testBit_allBM_pos n qx qy bx by_ hqx hqy hbx hby
    dsimp [esc]
    rw [Nat.testBit_and, Bool.and_eq_true, testBit_xor_allBM hbm, Bool.not_eq_true',
        (hst.2.2.2.2.2.2.2.2 qx qy bx by_ hqx hqy hbx hby).1]
    constructor
    · rintro ⟨hs, hnw⟩
      refine ⟨hs, fun hw => ?_⟩
      rw [(hwin_iff qx qy bx by_ hqx hqy hbx hby hs).mpr hw] at hnw; contradiction
    · rintro ⟨hs, hnw⟩
      refine ⟨hs, ?_⟩
      cases h : win.testBit (pos n qx qy bx by_) with
      | false => rfl
      | true => exact absurd ((hwin_iff qx qy bx by_ hqx hqy hbx hby hs).mp h) hnw
  have haw_iff : res.2 = true ↔ ∀ qx qy bx by_, qx < n → qy < n → bx < n → by_ < n →
      Start n ((wx : Int), (wy : Int)) ((qx : Int), (qy : Int)) ((bx : Int), (by_ : Int)) →
      Win n (k + 1) ((wx : Int), (wy : Int)) ((qx : Int), (qy : Int)) ((bx : Int), (by_ : Int)) := by
    dsimp [res, stepW]
    rw [beq_iff_eq, eq_zero_iff_clean hesc_clean]
    constructor
    · intro h0 qx qy bx by_ hqx hqy hbx hby hs
      by_contra hnw
      have ht := (hesc_iff qx qy bx by_ hqx hqy hbx hby).mpr ⟨hs, hnw⟩
      rw [h0 qx qy bx by_ hqx hqy hbx hby] at ht; contradiction
    · intro hall qx qy bx by_ hqx hqy hbx hby
      cases h : esc.testBit (pos n qx qy bx by_) with
      | false => rfl
      | true =>
        obtain ⟨hs, hnw⟩ := (hesc_iff qx qy bx by_ hqx hqy hbx hby).mp h
        exact absurd (hall qx qy bx by_ hqx hqy hbx hby hs) hnw
  have hbtm_iff : ∀ qx qy bx by_, qx < n → qy < n → bx < n → by_ < n →
      (res.1.testBit (pos n qx qy bx by_) = true ↔
        BTMWin n (k + 1) ((wx : Int), (wy : Int)) ((qx : Int), (qy : Int)) ((bx : Int), (by_ : Int))) := by
    intro qx qy bx by_ hqx hqy hbx hby
    have hbm := testBit_allBM_pos n qx qy bx by_ hqx hqy hbx hby
    have hstq := hst.2.2.2.2.2.2.2.2 qx qy bx by_ hqx hqy hbx hby
    dsimp [res, stepW]
    rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true,
        testBit_xor_allBM hbm, Bool.not_eq_true',
        hstq.2.2.1, hstq.2.2.2]
    have hd_iff := testBit_dilateAllB_iff (clean_or hesc_clean hst.2.2.2.2.1) hqx hqy hbx hby
    have hrep_iff : (dilateAllB (allBM n) (n + 1) (esc ||| st.cap)).testBit (pos n qx qy bx by_) = false ↔
        ((qx ≠ wx ∨ qy ≠ wy) →
          ∀ b, BMove n ((wx : Int), (wy : Int)) ((qx : Int), (qy : Int)) ((bx : Int), (by_ : Int)) b →
            b ≠ ((qx : Int), (qy : Int)) ∧
            Win n (k + 1) ((wx : Int), (wy : Int)) ((qx : Int), (qy : Int)) b) := by
      constructor
      · intro hf hqw b hb
        obtain ⟨bx', by_', hbx', hby', rfl⟩ := onBoard_nat hb.1
        by_contra hbad
        have hbit : (esc ||| st.cap).testBit (pos n qx qy bx' by_') = true := by
          rw [Nat.testBit_or, Bool.or_eq_true]
          by_cases hbq : ((bx' : Int), (by_' : Int)) = ((qx : Int), (qy : Int))
          · right
            have h1 : bx' = qx := by have := congrArg Prod.fst hbq; dsimp at this; omega
            have h2 : by_' = qy := by have := congrArg Prod.snd hbq; dsimp at this; omega
            exact (hst.2.2.2.2.2.2.2.2 qx qy bx' by_' hqx hqy hbx' hby').2.1.mpr
              ⟨hqw, ⟨h1, h2⟩, hb.2.2.1, hb.2.2.2.1⟩
          · left
            have hna : ¬ Attacked ((wx : Int), (wy : Int)) ((qx : Int), (qy : Int)) ((bx' : Int), (by_' : Int)) := by
              rcases hb.2.2.2.2 with hEq | hna; exact absurd hEq hbq; exact hna
            have hs' : Start n ((wx : Int), (wy : Int)) ((qx : Int), (qy : Int)) ((bx' : Int), (by_' : Int)) :=
              ⟨onBoard_of_lt hwx hwy, onBoard_of_lt hqx hqy, hb.1,
               fun heq => by have := congrArg Prod.fst heq; have := congrArg Prod.snd heq; dsimp at *; omega,
               Ne.symm hbq, hb.2.2.1.symm, fun h => hb.2.2.2.1 (kadj_symm.mp h), hna⟩
            have hnw' : ¬ Win n (k + 1) ((wx : Int), (wy : Int)) ((qx : Int), (qy : Int)) ((bx' : Int), (by_' : Int)) :=
              fun hw => hbad ⟨hbq, hw⟩
            exact (hesc_iff qx qy bx' by_' hqx hqy hbx' hby').mpr ⟨hs', hnw'⟩
        have ht := hd_iff.mpr ⟨bx', by_', hbx', hby', hb.2.1, hbit⟩
        rw [ht] at hf; contradiction
      · intro hall
        cases h : (dilateAllB (allBM n) (n + 1) (esc ||| st.cap)).testBit (pos n qx qy bx by_) with
        | false => rfl
        | true =>
          obtain ⟨bx', by_', hbx', hby', hadj, hbit⟩ := hd_iff.mp h
          rw [Nat.testBit_or, Bool.or_eq_true] at hbit
          rcases hbit with hesc' | hcap'
          · obtain ⟨hs', hnw'⟩ := (hesc_iff qx qy bx' by_' hqx hqy hbx' hby').mp hesc'
            have hqw : qx ≠ wx ∨ qy ≠ wy := by
              by_contra hc; apply hs'.2.2.2.1; ext <;> dsimp <;> omega
            have hbm' : BMove n ((wx : Int), (wy : Int)) ((qx : Int), (qy : Int)) ((bx : Int), (by_ : Int))
                ((bx' : Int), (by_' : Int)) :=
              ⟨hs'.2.2.1, hadj, hs'.2.2.2.2.2.1.symm, fun h => hs'.2.2.2.2.2.2.1 (kadj_symm.mp h),
               Or.inr hs'.2.2.2.2.2.2.2⟩
            exact absurd (hall hqw _ hbm').2 hnw'
          · obtain ⟨hqw, ⟨h1, h2⟩, hne', hnadj'⟩ :=
              (hst.2.2.2.2.2.2.2.2 qx qy bx' by_' hqx hqy hbx' hby').2.1.mp hcap'
            have hbm' : BMove n ((wx : Int), (wy : Int)) ((qx : Int), (qy : Int)) ((bx : Int), (by_ : Int))
                ((bx' : Int), (by_' : Int)) :=
              ⟨onBoard_of_lt hbx' hby', hadj, hne', hnadj', Or.inl (by ext <;> dsimp <;> omega)⟩
            exact absurd (by ext <;> dsimp <;> omega) (hall hqw _ hbm').1
    rw [hrep_iff]
    unfold BTMWin
    constructor
    · rintro ⟨⟨⟨hqw, hbq, hbw_ne, hbw_nadj⟩, hns⟩, hrep⟩
      have hwq_ne : ((wx : Int), (wy : Int)) ≠ ((qx : Int), (qy : Int)) := by
        intro heq; have := congrArg Prod.fst heq; have := congrArg Prod.snd heq; dsimp at *; omega
      have hbq_ne : ((bx : Int), (by_ : Int)) ≠ ((qx : Int), (qy : Int)) := by
        intro heq; have := congrArg Prod.fst heq; have := congrArg Prod.snd heq; dsimp at *; omega
      refine ⟨hwq_ne, hbw_ne, hbw_nadj, hbq_ne, ?_, hrep hqw⟩
      rcases hns with ⟨_, _, _, hnotStart⟩ | ⟨b, hb, _⟩
      · left
        by_contra hna
        exact hnotStart ⟨onBoard_of_lt hwx hwy, onBoard_of_lt hqx hqy, onBoard_of_lt hbx hby,
          hwq_ne, hbq_ne.symm, hbw_ne.symm, fun h => hbw_nadj (kadj_symm.mp h), hna⟩
      · exact Or.inr ⟨b, hb⟩
    · rintro ⟨hwq_ne, hbw_ne, hbw_nadj, hbq_ne, hns, hrep⟩
      have hqw : qx ≠ wx ∨ qy ≠ wy := by
        by_contra h; apply hwq_ne; ext <;> dsimp <;> omega
      have hbq : bx ≠ qx ∨ by_ ≠ qy := by
        by_contra h; apply hbq_ne; ext <;> dsimp <;> omega
      refine ⟨⟨⟨hqw, hbq, hbw_ne, hbw_nadj⟩, ?_⟩, fun _ => hrep⟩
      rcases hns with hatt | ⟨b, hb⟩
      · exact Or.inl ⟨hqw, hbw_ne, hbw_nadj, fun hs => hs.2.2.2.2.2.2.2 hatt⟩
      · exact Or.inr ⟨b, hb, hqw⟩
  exact ⟨hres_clean, hres_sub, haw_iff, hbtm_iff⟩

lemma initX_spec {n : Nat} (hn : n ≤ 17) : XGridSpec n 0 (initX n) := by
  have hms := mkAllStatics_spec n
  have hlen : (initX n).length = n := by unfold initX; simp [hms.1]
  have hrows : ∀ r ∈ initX n, r.length = n := by
    unfold initX
    intro r hr
    rw [List.mem_map] at hr
    rcases hr with ⟨row, hrow, rfl⟩
    simp [hms.2.1 row hrow]
  have hget : ∀ wx wy, wx < n → wy < n →
      ((initX n).getD wy []).getD wx 0 =
        let st := mkWStatic n (allBM n) (mkDiagQB n) (mkBM n) wx wy
        st.kq &&& st.notStale &&& (allBM n ^^^ dilateAllB (allBM n) (n + 1) (st.leg ||| st.cap)) := by
    intro wx wy hwx hwy
    obtain ⟨st0, hst0⟩ := hms.2.2 wx wy hwx hwy
    unfold initX
    have hwy' : wy < (mkAllStatics n).length := by rw [hms.1]; exact hwy
    have hwx' : wx < ((mkAllStatics n)[wy]).length := by
      rw [hms.2.1 _ (List.getElem_mem hwy')]; exact hwx
    rw [List.getD_eq_getElem (l := (mkAllStatics n).map _) _ (by simp [hwy']), List.getElem_map,
        List.getD_eq_getElem (l := ((mkAllStatics n)[wy]).map _) _ (by simp [hwx']), List.getElem_map]
    have heq : (mkAllStatics n)[wy][wx] = mkWStatic n (allBM n) (mkDiagQB n) (mkBM n) wx wy := by
      rw [← hst0]
      rw [List.getD_eq_getElem _ _ hwy', List.getD_eq_getElem _ _ hwx']
    rw [heq]
  refine ⟨hlen, hrows, ?_, ?_, ?_⟩
  · intro wx wy hwx hwy
    rw [hget wx wy hwx hwy]
    exact clean_and_left (clean_and_left (mkWStatic_spec n wx wy hn hwx hwy).2.2.2.2.2.1)
  · intro wx wy idx hwx hwy h
    rw [hget wx wy hwx hwy] at h
    simp only [Nat.testBit_and, Bool.and_eq_true] at h
    exact (mkWStatic_spec n wx wy hn hwx hwy).2.2.2.2.2.2.2.1 idx h.1.1
  · intro wx wy qx qy bx by_ hwx hwy hqx hqy hbx hby
    rw [hget wx wy hwx hwy]
    set st := mkWStatic n (allBM n) (mkDiagQB n) (mkBM n) wx wy
    have hst := mkWStatic_spec n wx wy hn hwx hwy
    have hstq := hst.2.2.2.2.2.2.2.2 qx qy bx by_ hqx hqy hbx hby
    have hbm := testBit_allBM_pos n qx qy bx by_ hqx hqy hbx hby
    rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true,
        testBit_xor_allBM hbm, Bool.not_eq_true', hstq.2.2.1, hstq.2.2.2]
    have hd_iff := testBit_dilateAllB_iff (clean_or hst.2.2.2.1 hst.2.2.2.2.1) hqx hqy hbx hby
    have hrep0 : (dilateAllB (allBM n) (n + 1) (st.leg ||| st.cap)).testBit (pos n qx qy bx by_) = false ↔
        ((qx ≠ wx ∨ qy ≠ wy) →
          ∀ b, BMove n ((wx : Int), (wy : Int)) ((qx : Int), (qy : Int)) ((bx : Int), (by_ : Int)) b → False) := by
      constructor
      · intro hf hqw b hb
        obtain ⟨bx', by_', hbx', hby', rfl⟩ := onBoard_nat hb.1
        have hbit : (st.leg ||| st.cap).testBit (pos n qx qy bx' by_') = true := by
          rw [Nat.testBit_or, Bool.or_eq_true]
          by_cases hbq : ((bx' : Int), (by_' : Int)) = ((qx : Int), (qy : Int))
          · right
            have h1 : bx' = qx := by have := congrArg Prod.fst hbq; dsimp at this; omega
            have h2 : by_' = qy := by have := congrArg Prod.snd hbq; dsimp at this; omega
            exact (hst.2.2.2.2.2.2.2.2 qx qy bx' by_' hqx hqy hbx' hby').2.1.mpr
              ⟨hqw, ⟨h1, h2⟩, hb.2.2.1, hb.2.2.2.1⟩
          · left
            have hna : ¬ Attacked ((wx : Int), (wy : Int)) ((qx : Int), (qy : Int)) ((bx' : Int), (by_' : Int)) := by
              rcases hb.2.2.2.2 with hEq | hna; exact absurd hEq hbq; exact hna
            exact (hst.2.2.2.2.2.2.2.2 qx qy bx' by_' hqx hqy hbx' hby').1.mpr
              ⟨onBoard_of_lt hwx hwy, onBoard_of_lt hqx hqy, hb.1,
               fun heq => by have := congrArg Prod.fst heq; have := congrArg Prod.snd heq; dsimp at *; omega,
               Ne.symm hbq, hb.2.2.1.symm, fun h => hb.2.2.2.1 (kadj_symm.mp h), hna⟩
        have ht := hd_iff.mpr ⟨bx', by_', hbx', hby', hb.2.1, hbit⟩
        rw [ht] at hf; contradiction
      · intro hall
        cases h : (dilateAllB (allBM n) (n + 1) (st.leg ||| st.cap)).testBit (pos n qx qy bx by_) with
        | false => rfl
        | true =>
          obtain ⟨bx', by_', hbx', hby', hadj, hbit⟩ := hd_iff.mp h
          rw [Nat.testBit_or, Bool.or_eq_true] at hbit
          rcases hbit with hleg' | hcap'
          · have hs' := (hst.2.2.2.2.2.2.2.2 qx qy bx' by_' hqx hqy hbx' hby').1.mp hleg'
            have hqw : qx ≠ wx ∨ qy ≠ wy := by
              by_contra hc; apply hs'.2.2.2.1; ext <;> dsimp <;> omega
            exact False.elim (hall hqw _ ⟨hs'.2.2.1, hadj, hs'.2.2.2.2.2.1.symm,
              fun h => hs'.2.2.2.2.2.2.1 (kadj_symm.mp h), Or.inr hs'.2.2.2.2.2.2.2⟩)
          · obtain ⟨hqw, ⟨h1, h2⟩, hne', hnadj'⟩ :=
              (hst.2.2.2.2.2.2.2.2 qx qy bx' by_' hqx hqy hbx' hby').2.1.mp hcap'
            exact False.elim (hall hqw _ ⟨onBoard_of_lt hbx' hby', hadj, hne', hnadj', Or.inl (by ext <;> dsimp <;> omega)⟩)
    rw [hrep0]
    unfold BTMWin
    simp only [Win, and_false]
    constructor
    · rintro ⟨⟨⟨hqw, hbq, hbw_ne, hbw_nadj⟩, hns⟩, hrep⟩
      have hwq_ne : ((wx : Int), (wy : Int)) ≠ ((qx : Int), (qy : Int)) := by
        intro heq; have := congrArg Prod.fst heq; have := congrArg Prod.snd heq; dsimp at *; omega
      have hbq_ne : ((bx : Int), (by_ : Int)) ≠ ((qx : Int), (qy : Int)) := by
        intro heq; have := congrArg Prod.fst heq; have := congrArg Prod.snd heq; dsimp at *; omega
      refine ⟨hwq_ne, hbw_ne, hbw_nadj, hbq_ne, ?_, hrep hqw⟩
      rcases hns with ⟨_, _, _, hnotStart⟩ | ⟨b, hb, _⟩
      · left
        by_contra hna
        exact hnotStart ⟨onBoard_of_lt hwx hwy, onBoard_of_lt hqx hqy, onBoard_of_lt hbx hby,
          hwq_ne, hbq_ne.symm, hbw_ne.symm, fun h => hbw_nadj (kadj_symm.mp h), hna⟩
      · exact Or.inr ⟨b, hb⟩
    · rintro ⟨hwq_ne, hbw_ne, hbw_nadj, hbq_ne, hns, hrep⟩
      have hqw : qx ≠ wx ∨ qy ≠ wy := by
        by_contra h; apply hwq_ne; ext <;> dsimp <;> omega
      have hbq : bx ≠ qx ∨ by_ ≠ qy := by
        by_contra h; apply hbq_ne; ext <;> dsimp <;> omega
      refine ⟨⟨⟨hqw, hbq, hbw_ne, hbw_nadj⟩, ?_⟩, fun _ => hrep⟩
      rcases hns with hatt | ⟨b, hb⟩
      · exact Or.inl ⟨hqw, hbw_ne, hbw_nadj, fun hs => hs.2.2.2.2.2.2.2 hatt⟩
      · exact Or.inr ⟨b, hb, hqw⟩

lemma stepAllRows_spec {n k : Nat} (hn : n ≤ 17) {X : List (List Nat)} (hX : XGridSpec n k X) :
    let res := stepAllRows (allBM n) (n + 1) (n + 1) ((n + 1) * (n + 1))
      (mkAllStatics n) X (dilateWGrid n X)
    XGridSpec n (k + 1) res.1 ∧
    (res.2 = true ↔ ∀ wk q bk, Start n wk q bk → Win n (k + 1) wk q bk) := by
  have hms := mkAllStatics_spec n
  have hdw := dilateWGrid_spec n X hX.1 hX.2.1
  -- Structural lemma on stepAllRows.goCols and stepAllRows
  have hcols : ∀ (sts : List WStatic) (xs kws : List Nat),
      sts.length = xs.length → xs.length = kws.length →
      let r := stepRowCols (allBM n) (n + 1) (n + 1) ((n + 1) * (n + 1)) sts xs kws
      r.1.length = sts.length ∧
      (∀ i, i < sts.length → ∀ d,
        r.1.getD i 0 = (stepW (allBM n) (n + 1) (n + 1) ((n + 1) * (n + 1)) (sts.getD i d) (xs.getD i 0) (kws.getD i 0)).1) ∧
      (r.2 = true ↔ ∀ i, i < sts.length → ∀ d,
        (stepW (allBM n) (n + 1) (n + 1) ((n + 1) * (n + 1)) (sts.getD i d) (xs.getD i 0) (kws.getD i 0)).2 = true) := by
    intro sts xs kws h1 h2
    induction sts generalizing xs kws with
    | nil =>
      cases xs <;> cases kws <;> simp at h1 h2 ⊢
      exact ⟨rfl, by simp [stepRowCols]⟩
    | cons st sts ih =>
      cases xs with
      | nil => simp at h1
      | cons xf xfs =>
        cases kws with
        | nil => simp at h2
        | cons kw kws =>
          simp only [List.length_cons] at h1 h2
          have hih := ih xfs kws (by omega) (by omega)
          refine ⟨by simp [stepRowCols, hih.1], ?_, ?_⟩
          · intro i hi d
            simp only [List.length_cons] at hi
            cases i with
            | zero => simp [stepRowCols]
            | succ i => simp only [stepRowCols, List.getD_cons_succ]; exact hih.2.1 i (by omega) d
          · simp only [stepRowCols, Bool.and_eq_true, hih.2.2]
            constructor
            · rintro ⟨h0, hrest⟩ i hi d
              simp only [List.length_cons] at hi
              cases i with
              | zero => simpa
              | succ i => exact hrest i (by omega) d
            · intro hall
              exact ⟨hall 0 (by simp) st, fun i hi d => hall (i + 1) (by simp [hi]) d⟩
  have hrows : ∀ (stRs : List (List WStatic)) (xRs kwRs : List (List Nat)),
      stRs.length = xRs.length → xRs.length = kwRs.length →
      (∀ r ∈ stRs, r.length = n) → (∀ r ∈ xRs, r.length = n) → (∀ r ∈ kwRs, r.length = n) →
      let r := stepAllRows (allBM n) (n + 1) (n + 1) ((n + 1) * (n + 1)) stRs xRs kwRs
      r.1.length = stRs.length ∧
      (∀ row ∈ r.1, row.length = n) ∧
      (∀ wy wx, wy < stRs.length → wx < n → ∀ d,
        (r.1.getD wy []).getD wx 0 =
          (stepW (allBM n) (n + 1) (n + 1) ((n + 1) * (n + 1))
            ((stRs.getD wy []).getD wx d) ((xRs.getD wy []).getD wx 0) ((kwRs.getD wy []).getD wx 0)).1) ∧
      (r.2 = true ↔ ∀ wy wx, wy < stRs.length → wx < n → ∀ d,
        (stepW (allBM n) (n + 1) (n + 1) ((n + 1) * (n + 1))
          ((stRs.getD wy []).getD wx d) ((xRs.getD wy []).getD wx 0) ((kwRs.getD wy []).getD wx 0)).2 = true) := by
    intro stRs xRs kwRs h1 h2 hs hx hkw
    induction stRs generalizing xRs kwRs with
    | nil =>
      cases xRs <;> cases kwRs <;> simp at h1 h2 ⊢
      exact ⟨rfl, by simp [stepAllRows]⟩
    | cons stR stRs ih =>
      cases xRs with
      | nil => simp at h1
      | cons xR xRs =>
        cases kwRs with
        | nil => simp at h2
        | cons kwR kwRs =>
          simp only [List.length_cons] at h1 h2
          have hsr := hs stR (List.mem_cons_self ..)
          have hxr := hx xR (List.mem_cons_self ..)
          have hkwr := hkw kwR (List.mem_cons_self ..)
          have hc := hcols stR xR kwR (by omega) (by omega)
          have hih := ih xRs kwRs (by omega) (by omega)
            (fun r hr => hs r (List.mem_cons_of_mem _ hr))
            (fun r hr => hx r (List.mem_cons_of_mem _ hr))
            (fun r hr => hkw r (List.mem_cons_of_mem _ hr))
          refine ⟨by simp [stepAllRows, hih.1], ?_, ?_, ?_⟩
          · intro row hrow
            simp only [stepAllRows, List.mem_cons] at hrow
            rcases hrow with rfl | hrow
            · rw [hc.1, hsr]
            · exact hih.2.1 row hrow
          · intro wy wx hwy hwx d
            simp only [List.length_cons] at hwy
            cases wy with
            | zero =>
              simp only [stepAllRows, List.getD_cons_zero]
              exact hc.2.1 wx (by omega) d
            | succ wy =>
              simp only [stepAllRows, List.getD_cons_succ]
              exact hih.2.2.1 wy wx (by omega) hwx d
          · simp only [stepAllRows, Bool.and_eq_true, hc.2.2, hih.2.2.2]
            constructor
            · rintro ⟨h0, hrest⟩ wy wx hwy hwx d
              simp only [List.length_cons] at hwy
              cases wy with
              | zero => exact h0 wx (by omega) d
              | succ wy => exact hrest wy wx (by omega) hwx d
            · intro hall
              exact ⟨fun wx hwx d => hall 0 wx (by simp) (by omega) d,
                     fun wy wx hwy hwx d => hall (wy + 1) wx (by simp [hwy]) hwx d⟩
  have hr := hrows (mkAllStatics n) X (dilateWGrid n X)
    (by rw [hms.1, hX.1]) (by rw [hX.1, hdw.1]) hms.2.1 hX.2.1 hdw.2.1
  dsimp only
  constructor
  · refine ⟨by rw [hr.1, hms.1], hr.2.1, ?_, ?_, ?_⟩
    · intro wx wy hwx hwy
      obtain ⟨d, hd⟩ := hms.2.2 wx wy hwx hwy
      rw [hr.2.2.1 wy wx (by rw [hms.1]; exact hwy) hwx d, hd]
      exact (stepW_spec hn hwx hwy hX).1
    · intro wx wy idx hwx hwy
      obtain ⟨d, hd⟩ := hms.2.2 wx wy hwx hwy
      rw [hr.2.2.1 wy wx (by rw [hms.1]; exact hwy) hwx d, hd]
      exact (stepW_spec hn hwx hwy hX).2.1 idx
    · intro wx wy qx qy bx by_ hwx hwy hqx hqy hbx hby
      obtain ⟨d, hd⟩ := hms.2.2 wx wy hwx hwy
      rw [hr.2.2.1 wy wx (by rw [hms.1]; exact hwy) hwx d, hd]
      exact (stepW_spec hn hwx hwy hX).2.2.2 qx qy bx by_ hqx hqy hbx hby
  · rw [hr.2.2.2]
    constructor
    · intro hall wk q bk hs
      obtain ⟨wx, wy, hwx, hwy, rfl⟩ := onBoard_nat hs.1
      obtain ⟨qx, qy, hqx, hqy, rfl⟩ := onBoard_nat hs.2.1
      obtain ⟨bx, by_, hbx, hby, rfl⟩ := onBoard_nat hs.2.2.1
      obtain ⟨d, hd⟩ := hms.2.2 wx wy hwx hwy
      have h1 := hall wy wx (by rw [hms.1]; exact hwy) hwx d
      rw [hd] at h1
      exact (stepW_spec hn hwx hwy hX).2.2.1.mp h1 qx qy bx by_ hqx hqy hbx hby hs
    · intro hall wy wx hwy hwx d
      rw [hms.1] at hwy
      obtain ⟨d', hd'⟩ := hms.2.2 wx wy hwx hwy
      have heq : ((mkAllStatics n).getD wy []).getD wx d =
          mkWStatic n (allBM n) (mkDiagQB n) (mkBM n) wx wy := by
        have hwy' : wy < (mkAllStatics n).length := by rw [hms.1]; exact hwy
        have hwx' : wx < ((mkAllStatics n)[wy]).length := by
          rw [hms.2.1 _ (List.getElem_mem hwy')]; exact hwx
        rw [← hd', List.getD_eq_getElem _ _ hwy', List.getD_eq_getElem _ _ hwx',
            List.getD_eq_getElem _ _ hwx']
      rw [heq]
      exact (stepW_spec hn hwx hwy hX).2.2.1.mpr fun qx qy bx by_ _ _ _ _ hs => hall _ _ _ hs

lemma runSuperLoop_spec {n : Nat} (hn : n ≤ 17) :
    ∀ (rounds k : Nat) (X : List (List Nat)) (prev : Bool),
      1 ≤ rounds →
      XGridSpec n k X →
      (prev = true ↔ (k > 0 ∧ ∀ wk q bk, Start n wk q bk → Win n k wk q bk)) →
      let res := runSuperLoop n (mkAllStatics n) rounds X prev
      (res.1 = true ↔ ∀ wk q bk, Start n wk q bk → Win n (k + rounds) wk q bk) ∧
      (res.2 = true ↔ (k + rounds - 1 > 0 ∧ ∀ wk q bk, Start n wk q bk → Win n (k + rounds - 1) wk q bk)) := by
  intro rounds
  induction rounds with
  | zero => intro _ _ _ h1; omega
  | succ r ih =>
    intro k X prev _ hX hprev
    have hstep := stepAllRows_spec hn hX
    cases r with
    | zero =>
      simp only [runSuperLoop, beq_self_eq_true, ↓reduceIte, Nat.add_sub_cancel]
      exact ⟨hstep.2, hprev⟩
    | succ r' =>
      have hne : (r' + 1 == 0) = false := rfl
      dsimp only
      rw [runSuperLoop]
      dsimp only
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hih := ih (k + 1) _ _ (by omega) hstep.1 (by
        rw [hstep.2]; simp)
      have heq1 : k + 1 + (r' + 1) = k + (r' + 1 + 1) := by omega
      rw [heq1] at hih
      exact hih

lemma a_eq_of_runSuper {n T : Nat} (hn : n ≤ 17) (hT : 2 ≤ T)
    (hrun : runSuper n T = (true, false)) : a n = T := by
  have hspec := runSuperLoop_spec hn T 0 (initX n) false (by omega) (initX_spec hn) (by simp)
  unfold runSuper at hrun
  rw [hrun] at hspec
  simp only [Nat.zero_add, true_iff, Bool.false_eq_true, false_iff, not_and, not_forall] at hspec
  have hall : ∀ wk q bk, Start n wk q bk → Win n T wk q bk := hspec.1
  obtain ⟨wk0, q0, bk0, hs0, hnw0⟩ := hspec.2 (by omega)
  let S : Set Nat := {k | ∃ wk q bk, Start n wk q bk ∧ IsLeast {j | Win n j wk q bk} k}
  have hmem : T ∈ S := by
    refine ⟨wk0, q0, bk0, hs0, hall wk0 q0 bk0 hs0, ?_⟩
    intro j hj
    by_contra hlt
    exact hnw0 (win_mono (by omega : j ≤ T - 1) hj)
  have hbdd : ∀ k ∈ S, k ≤ T := by
    rintro k ⟨wk, q, bk, hs, _, hmin⟩
    exact hmin (hall wk q bk hs)
  unfold a
  exact le_antisymm (csSup_le ⟨T, hmem⟩ hbdd) (le_csSup ⟨T, hbdd⟩ hmem)

-- ============================================================================


theorem small_boards : ∀ n : Nat, 8 < n → n ≤ 17 → (a n : Int) = 2 * n - 3 - ((n / 2 : Nat) : Int) := by
  intro n hlo hhi
  have hcases : n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [a_eq_of_runSuper (by omega) (by omega) run_n9]; decide
  · rw [a_eq_of_runSuper (by omega) (by omega) run_n10]; decide
  · rw [a_eq_of_runSuper (by omega) (by omega) run_n11]; decide
  · rw [a_eq_of_runSuper (by omega) (by omega) run_n12]; decide
  · rw [a_eq_of_runSuper (by omega) (by omega) run_n13]; decide
  · rw [a_eq_of_runSuper (by omega) (by omega) run_n14]; decide
  · rw [a_eq_of_runSuper (by omega) (by omega) run_n15]; decide
  · rw [a_eq_of_runSuper (by omega) (by omega) run_n16]; decide
  · rw [a_eq_of_runSuper (by omega) (by omega) run_n17]; decide

end OMA.KQK.SmallBoards


theorem OMA.solution : OMA.R_oeis_a225551_R2.H3 := OMA.KQK.SmallBoards.small_boards

