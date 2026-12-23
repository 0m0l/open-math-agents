import OMAReductions.R_mo_234062_R2_H3_R1_H4_R1_H2_R1_H3_R1

/-! # mo-234062 path cells: H4 for 150 ≤ m ≤ 191 (4 m-groups)

Exact Nat fixed-point kernel checks of the path cells of each m-group (`decide +kernel`) plus a soundness layer that turns
the checks into the H4 inequality: interval semantics of the kit, Abel summation over the k-grids, block / point / row claims,
diagonal dominance, the two Jensen budgets. wDH, 9 Dec 2026. -/

namespace WDHPC5
def D : Nat := 18446744073709551616
abbrev I := Nat × Nat
def iadd (a b : I) : I := (Nat.add a.1 b.1, Nat.add a.2 b.2)
def isub (a b : I) : I := (Nat.sub a.1 b.2, Nat.sub a.2 b.1)
def imul (a b : I) : I := (Nat.div (Nat.mul a.1 b.1) D, Nat.div (Nat.add 18446744073709551615 (Nat.mul a.2 b.2)) D)
def idiv (a b : I) : I := (Nat.div (Nat.mul a.1 D) b.2, Nat.div (Nat.add (Nat.mul a.2 D) (Nat.sub b.1 1)) b.1)
def ONE : I := (D, D)
def iinv (b : I) : I := idiv ONE b
def isqAux : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | f + 1, n, x => let y := Nat.div (Nat.add x (Nat.div n x)) 2; if Nat.blt y x then isqAux f n y else x
/-- self-checking floor sqrt: a valid lower bound of √n whatever the Newton fuel did -/
def isqrt (n : Nat) : Nat := if n == 0 then 0 else
  let r := isqAux 20 n (Nat.mul (Nat.pow 2 (Nat.div (Nat.log2 n) 2)) 2)
  if Nat.ble (Nat.mul r r) n && Nat.blt n (Nat.mul (Nat.add r 1) (Nat.add r 1)) then r else Nat.pow 2 (Nat.div (Nat.log2 n) 2)
/-- self-checking upper bound of √n -/
def isqrtUp (n : Nat) : Nat := let r := isqrt n; let r2 := if Nat.blt (Nat.mul r r) n then Nat.add r 1 else r
  if Nat.ble n (Nat.mul r2 r2) then r2 else n
def isq (a : I) : I := (isqrt (Nat.mul a.1 D), isqrtUp (Nat.mul a.2 D))
def cq (p q : Nat) : I := (Nat.div (Nat.mul p D) q, Nat.div (Nat.add (Nat.mul p D) (Nat.sub q 1)) q)
def HALF : I := cq 1 2
def QUARTER : I := cq 1 4
def C008 : I := cq 2 25
def C016 : I := cq 4 25
def C2 : I := cq 2 1
def C4 : I := cq 4 1
def C116 : I := cq 1 16
def I3 : I := cq 1 3
def rOf : Nat → Nat → Nat → Nat
  | 0, _, r => r
  | f + 1, z, r => if Nat.ble z (Nat.shiftLeft (Nat.shiftRight D 2) r) then r else rOf f z (Nat.add r 1)
def sqUp : Nat → Nat → Nat
  | 0, h => h
  | n + 1, h => sqUp n (Nat.div (Nat.add 18446744073709551615 (Nat.mul h h)) D)
def sqDn : Nat → Nat → Nat
  | 0, h => h
  | n + 1, h => sqDn n (Nat.div (Nat.mul h h) D)
def expLoAux : Nat → I → I → I
  | 0, _, p => p
  | j + 1, Y, p => expLoAux j Y (iadd ONE (imul (imul Y (cq 1 (Nat.add j 1))) p))
def expLo (x : Nat) : Nat :=
  let r := rOf 80 x 0; let y := Nat.shiftRight x r; let p := expLoAux 8 (y, y) ONE
  sqDn r p.1
def expHiAux : Nat → Nat → I → I → Nat → Nat → Nat × Nat
  | 0, _, _, _, ev, od => (ev, od)
  | f + 1, j, Y, t, ev, od =>
    let t2 := imul (imul t Y) (cq 1 j)
    if Nat.beq (Nat.mod j 2) 0 then expHiAux f (Nat.add j 1) Y t2 (Nat.add ev t2.1) od else expHiAux f (Nat.add j 1) Y t2 ev (Nat.add od t2.2)
def expHi (x : Nat) : Nat :=
  let r := rOf 80 x 0; let y := Nat.shiftRight (Nat.sub (Nat.add x (Nat.shiftLeft 1 r)) 1) r
  let e := expHiAux 7 1 (y, y) ONE D 0; let L := max (Nat.sub e.1 e.2) 1
  sqUp r (Nat.div (Nat.add (Nat.mul D D) (Nat.sub L 1)) L)
def sinhK (un ud : Nat) : I :=
  let xl := Nat.div (Nat.mul un D) (Nat.mul 2 ud); let xh := Nat.div (Nat.add (Nat.mul un D) (Nat.sub (Nat.mul 2 ud) 1)) (Nat.mul 2 ud)
  let El := expLo xl; let Eh := expHi xh
  (Nat.div (Nat.sub El (Nat.div (Nat.add (Nat.mul D D) (Nat.sub El 1)) El)) 2, Nat.div (Nat.add (Nat.sub Eh (Nat.div (Nat.mul D D) Eh)) 1) 2)
def expnegUp (z : Nat) : Nat :=
  if Nat.ble (Nat.mul 45 D) z then 1 else
  let r := rOf 80 z 0; let y := Nat.shiftRight z r; let Y : I := (y, y)
  let p1 := iadd ONE (imul Y QUARTER); let p2 := iadd ONE (imul (imul Y I3) p1)
  let p3 := iadd ONE (imul (imul Y HALF) p2); let p := iadd ONE (imul Y p3)
  sqUp r (Nat.div (Nat.add (Nat.mul D D) (Nat.sub p.1 1)) p.1)
/-- Abel accumulation (from the last cell): (running suffix max, ΣΔα·U, ΣΔβ⁺·U, ΣΔβ⁻·U); exact grids skip the suffix max -/
def abelRev (ex : Bool) : List (Nat × Nat × Nat × Nat × Nat) → List Nat → Nat × Nat × Nat × Nat
  | [], _ => (0, 0, 0, 0)
  | _ :: _, [] => (0, 0, 0, 0)
  | c :: cs, u :: us =>
    let r := abelRev ex cs us
    let m := if ex then u else max u r.1
    (m, Nat.add r.2.1 (Nat.mul c.2.2.1 m), Nat.add r.2.2.1 (Nat.mul c.2.2.2.1 m), Nat.add r.2.2.2 (Nat.mul c.2.2.2.2 m))
def abel (ex : Bool) (cells : List (Nat × Nat × Nat × Nat × Nat)) (U : List Nat) : Nat × Nat × Nat :=
  let a := abelRev ex cells U; (Nat.div (Nat.add 18446744073709551615 a.2.1) D, a.2.2.1, a.2.2.2)
def cdiv (a b : Nat) : Nat := Nat.div (Nat.add a (Nat.sub b 1)) b
/-- upper bound of 2(P/m + Q/m²), Q = Q⁺ − Q⁻ as one signed number, over m ∈ [mlo, m2] -/
def corrUp (a : Nat × Nat × Nat) (mlo m2 : Nat) : Nat :=
  if Nat.ble a.2.2 a.2.1 then Nat.add (cdiv (Nat.mul 2 a.1) mlo) (cdiv (Nat.mul 2 (Nat.sub a.2.1 a.2.2)) (Nat.mul mlo mlo))
  else Nat.sub (cdiv (Nat.mul 2 a.1) mlo) (Nat.div (Nat.mul 2 (Nat.sub a.2.2 a.2.1)) (Nat.mul m2 m2))
def halfCorrUp (a : Nat × Nat × Nat) (mlo m2 : Nat) : Nat :=
  if Nat.ble a.2.2 a.2.1 then Nat.add (cdiv a.1 mlo) (cdiv (Nat.sub a.2.1 a.2.2) (Nat.mul mlo mlo))
  else Nat.sub (cdiv a.1 mlo) (Nat.div (Nat.sub a.2.2 a.2.1) (Nat.mul m2 m2))
def hoist (S : I) : I × I × I :=
  let s2 := imul S S
  if Nat.blt 0 S.1 then (let A := iinv S; let A2 := imul A A; (A2, isq (iadd ONE A2), s2)) else ((0, 0), (0, 0), s2)
/-- (n, iR, isk2, Yt, e, sk) -/
def prof2 (S K M iM : I) (H : I × I × I) : I × I × I × I × I × I :=
  let k2 := imul K K; let om := isub ONE k2; let isk2 := iinv (iadd ONE (imul H.2.2 k2))
  let t : I × I × I := if Nat.blt 0 H.1.1 then
      (let R := isq (iadd H.1 k2); (idiv om (iadd H.2.1 R), iinv R, (0, 0)))
    else (let sk := isq (iadd ONE (imul H.2.2 k2)); let s1 := isq (iadd ONE H.2.2); (idiv (imul S om) (iadd s1 sk), idiv S sk, sk))
  let Yt := imul t.1 (iadd (imul M HALF) (imul isk2 QUARTER))
  (t.1, t.2.1, isk2, Yt, imul C008 (imul t.2.1 iM), t.2.2)
def n0parts (S M iM : I) : I × I × I :=
  let s1 := isq (iadd ONE (imul S S))
  let n0 : I := if Nat.blt 0 S.1 then (let A := iinv S; let c := isq (iadd ONE (imul A A)); iinv (iadd c A)) else idiv S (iadd s1 ONE)
  let omn0 := idiv (iadd ONE (iinv (iadd s1 S))) (iadd s1 ONE); let h := imul HALF iM
  (imul n0 (iadd ONE h), isub omn0 (imul n0 h), s1)
def cellU (S M iM g0 Y0 s1 iM2 : I) (H : I × I × I) (ka kb : Nat) : Nat × Nat × Nat :=
  let K : I := (ka, kb); let p := prof2 S K M iM H; let W1 := iadd (isub ONE K) iM
  let iR := p.2.1; let Yt := p.2.2.2.1; let e := p.2.2.2.2.1
  let jf := imul W1 (iadd (imul C2 (imul Yt e)) (imul e e))
  let eoB : I := if Nat.blt 0 g0.1 then idiv (imul C016 (imul iR iM2)) g0
    else (let skx := isq (iadd ONE (imul H.2.2 (imul K K))); idiv (imul C016 (iadd s1 ONE)) (imul (imul M M) (imul skx (iadd ONE (imul HALF iM)))))
  let ef := imul W1 (imul (imul C008 iR) (iadd ONE eoB))
  let yf := imul W1 (imul (iadd Y0 e) e)
  (jf.2, ef.2, yf.2)
/-- block claim (Jn, Dn, B, J2c) -/
def blockVal (ex : Bool) (cells : List (Nat × Nat × Nat × Nat × Nat)) (S1 S2 mc m2 : Nat) : Nat × Nat × Nat × Nat :=
  let S : I := (S1, S2); let M : I := (Nat.mul mc D, Nat.mul m2 D); let iM := iinv M
  let q := n0parts S M iM; let g0 := q.1; let omg0 := q.2.1; let s1 := q.2.2; let Y0 := imul (imul M HALF) g0
  let H := hoist S; let iM2 := imul iM iM
  let U := cells.map (fun c => cellU S M iM g0 Y0 s1 iM2 H c.1 c.2.1)
  let a1 := abel ex cells (U.map (fun u => u.1))
  let a2 := abel ex cells (U.map (fun u => u.2.1))
  let a3 := abel ex cells (U.map (fun u => u.2.2))
  let main := imul (imul (iadd ONE iM) (imul omg0 (iadd ONE g0))) QUARTER
  (Nat.sub main.1 (corrUp a1 mc m2), Nat.sub (imul (imul (iadd ONE iM) omg0) HALF).1 (corrUp a2 mc m2), Y0.1,
   Nat.add (imul (imul (iadd ONE iM) (imul g0 g0)) C116).2 (halfCorrUp a3 mc m2))
/-- grid-point lists (Vv, nl, eh) at the point enclosure (S1, S2), m in [mc, m2] (eh: m in [m1, m2]) -/
def ptLists (cells : List (Nat × Nat × Nat × Nat × Nat)) (S1 S2 mc m1 m2 : Nat) : List (Nat × Nat × Nat) :=
  let Sp : I := (S1, S2); let s1p := isq (iadd ONE (imul Sp Sp)); let M : I := (Nat.mul mc D, Nat.mul m2 D); let iM := iinv M
  let iMall := iinv (Nat.mul m1 D, Nat.mul m2 D)
  cells.map (fun c =>
    let K : I := (c.1, c.2.1); let sk := isq (iadd ONE (imul (imul Sp Sp) (imul K K))); let om := isub ONE (imul K K)
    let Vn := iadd (idiv om (imul C4 (imul (iadd s1p sk) sk))) (imul C008 iM); let W1 := iadd (isub ONE K) iM
    ((imul W1 (imul Vn Vn)).2, (idiv (imul Sp om) (iadd s1p sk)).1, (imul C008 (imul (idiv Sp sk) iMall)).2))
def saOf (ex : Bool) (cells : List (Nat × Nat × Nat × Nat × Nat)) (Vv : List Nat) (mc : Nat) : Nat :=
  let a := abel ex cells Vv; Nat.add a.1 (cdiv (Nat.sub a.2.1 a.2.2) mc)
def ddOK (ex : Bool) (cells : List (Nat × Nat × Nat × Nat × Nat)) (S1 S2 mc m2 tp tq : Nat) : Bool :=
  let S : I := (S1, S2); let M : I := (Nat.mul mc D, Nat.mul m2 D); let iM := iinv M; let T := cq tp tq; let H := hoist S
  let U := cells.map (fun c =>
    let K : I := (c.1, c.2.1); let p := prof2 S K M iM H
    let n := p.1; let isk2 := p.2.2.1; let Yt := p.2.2.2.1; let e := p.2.2.2.2.1
    let X := iadd Yt e; let Gp := isub (isub (imul (imul M HALF) (isub ONE n)) (imul n (imul isk2 QUARTER))) e
    let e1 := expnegUp (imul T Gp).1; let e2 := expnegUp (imul (imul C2 T) X).1
    let W2 := isub ONE (imul K (idiv M (iadd M ONE)))
    (imul (imul C2 W2) (imul (e1, e1) (iadd ONE (e2, e2)))).2)
  let a := abel ex cells U
  let tl := expnegUp (imul T (imul (Nat.mul mc D, Nat.mul mc D) HALF)).1
  Nat.blt (Nat.add (Nat.add (Nat.mul a.1 m2) a.2.1) (cdiv (Nat.mul 4 tl) (Nat.add mc 1))) (Nat.add D a.2.2)
def pbOK (p q m2 Sb : Nat) (blks : List (Nat × Nat × Nat)) : Bool :=
  let pm := Nat.mul p m2
  let F : Nat × Nat := if Nat.blt (Nat.mul 2 q) pm then (Nat.mul (Nat.mul 2 q) (Nat.sub pm (Nat.mul 2 q)), Nat.mul pm pm) else (Nat.sub (Nat.mul 6 q) pm, Nat.mul 12 q)
  blks.all (fun b =>
    let eb := expnegUp (Nat.div (Nat.mul p b.2.1) q)
    (Nat.blt 0 b.1 && Nat.blt eb D &&
      Nat.blt (Nat.mul (Nat.mul (Nat.mul 2 (Nat.pow p 3)) (Nat.mul m2 m2)) (Nat.mul Sb D)) (Nat.mul (Nat.mul 24 (Nat.pow q 3)) (Nat.mul (Nat.sub D eb) b.1)))
    || Nat.blt (Nat.mul (Nat.mul (Nat.mul 8 m2) F.2) (Nat.add (Nat.mul (Nat.mul p p) (Nat.mul m2 Sb)) (Nat.mul (Nat.mul 24 (Nat.mul q q)) b.2.2)))
         (Nat.mul (Nat.mul (Nat.mul 24 (Nat.mul q q)) D) (Nat.mul (Nat.add m2 1) F.1)))
def chainOK : List (Nat × Nat × Nat × Nat) → Nat → Nat → Nat → Nat → Bool
  | [], pp, pq, tp, tq => Nat.beq (Nat.mul pp tq) (Nat.mul tp pq)
  | c :: r, pp, pq, tp, tq => Nat.beq (Nat.mul c.1 pq) (Nat.mul pp c.2.1) && chainOK r c.2.2.1 c.2.2.2 tp tq
def i0OK (un0 ud0 una uda p q i0 : Nat) : Bool :=
  Nat.beq i0 0 || Nat.ble (Nat.add (Nat.mul (Nat.mul un0 uda) q) (Nat.mul (Nat.mul p ud0) uda)) (Nat.mul (Nat.mul una ud0) q)
def ptOK (m1 : Nat) (x : Nat × Nat × Nat × Nat × Nat) : Bool :=
  Nat.blt 0 x.2.1 && Nat.ble m1 x.2.2.2.2 && (sinhK x.1 x.2.1 == (x.2.2.1, x.2.2.2.1)) &&
  (Nat.beq x.2.2.2.2 m1 || Nat.blt (Nat.mul (Nat.mul 2025 (Nat.pow (Nat.sub x.2.2.2.2 1) 3)) (Nat.pow D 4)) (Nat.mul 208 (Nat.pow x.2.2.1 4)))
/-- exp-refined Sb from the point lists of i0 (Vv, nl) and ib (eh) -/
def sbExp (ex : Bool) (cells : List (Nat × Nat × Nat × Nat × Nat)) (L0 Lb : List (Nat × Nat × Nat)) (tap taq mcr : Nat) : Nat :=
  let TA := cq tap taq; let mh : I := (Nat.div (Nat.mul mcr D) 2, Nat.div (Nat.mul mcr D) 2)
  let Ub := (L0.zip Lb).map (fun x =>
    let lo := isub (imul mh (x.1.2.1, x.1.2.1)) (x.2.2.2, x.2.2.2); let exv := expnegUp (imul TA lo).1
    (imul (x.1.1, x.1.1) (exv, exv)).2)
  let a := abel ex cells Ub; Nat.add a.1 (cdiv (Nat.sub a.2.1 a.2.2) mcr)

structure GD where
  m1 : Nat
  m2 : Nat
  gc : List (Nat × Nat × Nat × Nat × Nat)
  gm : List (Nat × Nat × Nat × Nat × Nat)
  gf : List (Nat × Nat × Nat × Nat × Nat)
  gd : List (Nat × Nat × Nat × Nat × Nat)
  xf : Bool
  UG : List (Nat × Nat × Nat × Nat × Nat)
  BC : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)
  SA : List (Nat × Nat)
  np : Nat
  RW : List (Bool × Nat × Nat × List (Nat × Nat × Nat × Nat × Nat × Nat))
def z5 : Nat × Nat × Nat × Nat × Nat := (0, 0, 0, 0, 0)
def z7 : Nat × Nat × Nat × Nat × Nat × Nat × Nat := (0, 0, 0, 0, 0, 0, 0)
def zr : Bool × Nat × Nat × List (Nat × Nat × Nat × Nat × Nat × Nat) := (false, 0, 1, [])
def GD.grid (G : GD) (c : Nat) : List (Nat × Nat × Nat × Nat × Nat) :=
  if Nat.beq c 0 then G.gc else if Nat.beq c 1 then G.gm else if Nat.beq c 2 then G.gf else G.gd
def GD.ex (G : GD) (c : Nat) : Bool := Nat.beq c 2 && G.xf
def lookSA : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | x :: r, i => if Nat.beq x.1 i then x.2 else lookSA r i
def hasSA : List (Nat × Nat) → Nat → Bool
  | [], _ => false
  | x :: r, i => Nat.beq x.1 i || hasSA r i
/-- block k: (i, i2, grid code (4 = irrelevant: no claims), Jn, Dn, B, J2c) recomputed -/
def blkOK (G : GD) (k : Nat) : Bool :=
  let b := G.BC.getD k z7; let u := G.UG.getD b.1 z5; let u2 := G.UG.getD b.2.1 z5
  Nat.beq b.2.2.1 4 || blockVal (G.ex b.2.2.1) (G.grid b.2.2.1) u.2.2.1 u2.2.2.2.1 u.2.2.2.2 G.m2 == b.2.2.2
def ptsOK (G : GD) (j : Nat) : Bool :=
  ((G.SA.drop (Nat.mul 8 j)).take 8).all (fun x =>
    let u := G.UG.getD x.1 z5
    saOf false G.gm ((ptLists G.gm u.2.2.1 u.2.2.2.1 u.2.2.2.2 G.m1 G.m2).map (fun y => y.1)) u.2.2.2.2 == x.2)
def ugOK (x y : Nat × Nat × Nat × Nat × Nat) : Bool :=
  Nat.blt (Nat.mul x.1 y.2.1) (Nat.mul y.1 x.2.1) && Nat.ble x.2.2.2.2 y.2.2.2.2
def bcOK (G : GD) : Bool :=
  Nat.blt 0 G.BC.length && Nat.beq (G.BC.headD z7).1 0 && Nat.beq (G.BC.getLastD z7).2.1 (Nat.sub G.UG.length 1) &&
  (G.BC.zip G.BC.tail).all (fun p => Nat.beq p.1.2.1 p.2.1) && G.BC.all (fun b => Nat.blt b.1 b.2.1)
def planOK (G : GD) : Bool :=
  Nat.ble 1 G.m1 && Nat.ble G.m1 G.m2 && Nat.beq (G.UG.headD z5).1 0 &&
  G.UG.all (ptOK G.m1) && (G.UG.zip G.UG.tail).all (fun p => ugOK p.1 p.2) && bcOK G &&
  Nat.ble G.SA.length (Nat.mul 8 G.np) && Nat.beq G.RW.length G.BC.length &&
  Nat.blt (Nat.mul (Nat.mul 2025 (Nat.pow G.m2 3)) (Nat.pow D 4)) (Nat.mul 208 (Nat.pow (G.UG.getLastD z5).2.2.1 4)) &&
  Nat.ble (Nat.mul 3 (expnegUp (Nat.div (Nat.mul 21973 D) 20000))) D
def minJn : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) → Nat → Nat
  | [], m => m
  | b :: r, m => minJn r (min m b.2.2.2.1)
/-- Jensen cells consecutive from 0 to τ_D, all denominators positive (replaces the kit's chainOK) -/
def chainP : List (Nat × Nat × Nat × Nat) → Nat → Nat → Nat → Nat → Bool
  | [], pp, pq, tp, tq => Nat.beq (Nat.mul pp tq) (Nat.mul tp pq)
  | c :: r, pp, pq, tp, tq => Nat.blt 0 c.2.1 && Nat.blt 0 c.2.2.2 && Nat.beq (Nat.mul c.1 pq) (Nat.mul pp c.2.1) && chainP r c.2.2.1 c.2.2.2 tp tq
/-- one Jensen cell (tap, taq, tbp, tbq, i0, exp grid code: 0 none, 1 mid, 2 fine) of row r = [ia, ib] -/
def cellOK (G : GD) (r ia ib Jl : Nat) (c : Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
  let p := c.2.2.1; let q := c.2.2.2.1; let i0 := c.2.2.2.2.1; let e := c.2.2.2.2.2
  let u0 := G.UG.getD i0 z5; let ua := G.UG.getD ia z5; let ub := G.UG.getD ib z5; let sa := lookSA G.SA i0
  let blks := ((G.BC.take (Nat.add r 1)).filter (fun b => Nat.blt i0 b.2.1)).map (fun b => (b.2.2.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2))
  hasSA G.SA i0 && i0OK u0.1 u0.2.1 ua.1 ua.2.1 p q i0 &&
  Nat.blt (Nat.mul (Nat.mul (Nat.mul p p) G.m2) sa) (Nat.mul (Nat.mul 6 (Nat.mul q q)) Jl) &&
  (if Nat.beq e 0 then pbOK p q G.m2 sa blks else
    pbOK p q G.m2 (sbExp (G.ex e) (G.grid e) (ptLists (G.grid e) u0.2.2.1 u0.2.2.2.1 u0.2.2.2.2 G.m1 G.m2)
      (ptLists (G.grid e) ub.2.2.1 ub.2.2.2.1 ub.2.2.2.2 G.m1 G.m2) c.1 c.2.1 ua.2.2.2.2) blks)
def rowOK (G : GD) (r ia ib : Nat) (dd : Bool) (tp tq : Nat) (cells : List (Nat × Nat × Nat × Nat × Nat × Nat)) : Bool :=
  let ua := G.UG.getD ia z5; let ub := G.UG.getD ib z5
  let Jl := minJn (G.BC.take (Nat.add r 1)) (Nat.pow D 3)
  Nat.blt 0 tq &&
  (!dd || ddOK false G.gd ua.2.2.1 ub.2.2.2.1 ua.2.2.2.2 G.m2 tp tq) &&
  chainP (cells.map (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1))) 0 1 tp tq &&
  (dd || Nat.ble (Nat.mul ub.1 tq) (Nat.mul tp ub.2.1) || Nat.ble (Nat.mul 21973 tq) (Nat.mul tp 10000)) &&
  cells.all (cellOK G r ia ib Jl)
/-- row of block r, all data read from G; an irrelevant block (code 4) only has to satisfy mc > m2 at its first point -/
def rowOK' (G : GD) (r : Nat) : Bool :=
  let b := G.BC.getD r z7; let w := G.RW.getD r zr
  if Nat.beq b.2.2.1 4 then Nat.blt G.m2 (G.UG.getD b.1 z5).2.2.2.2 else rowOK G r b.1 b.2.1 w.1 w.2.1 w.2.2.1 w.2.2.2
def allR (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => allR f n && f n
theorem allR_succ (f : Nat → Bool) (n : Nat) (h1 : allR f n = true) (h2 : f n = true) : allR f (n + 1) = true := by
  show (allR f n && f n) = true
  rw [h1, h2]; rfl
theorem allR_zero (f : Nat → Bool) : allR f 0 = true := rfl
/-- everything the soundness assembly (S5) needs from one group -/
def groupOK (G : GD) : Prop :=
  planOK G = true ∧ allR (blkOK G) G.BC.length = true ∧ allR (ptsOK G) G.np = true ∧ allR (rowOK' G) G.BC.length = true

def Mem (x : ℝ) (a : I) : Prop := (a.1 : ℝ) ≤ x * D ∧ x * D ≤ a.2
def Lo (x : ℝ) (a : I) : Prop := (a.1 : ℝ) ≤ x * D
lemma D_pos : (0 : ℝ) < (D : ℝ) := by unfold D; norm_num
lemma D_posN : 0 < D := by unfold D; norm_num
lemma D_eq : (D : ℝ) = 2 ^ 64 := by unfold D; norm_num
lemma D_eqN : D = 2 ^ 64 := by unfold D; norm_num
lemma le_ceil_div (m n : ℕ) (hn : 0 < n) : (m : ℝ) / n ≤ (((m + (n - 1)) / n : ℕ) : ℝ) := by
  have h1 := Nat.div_add_mod (m + (n - 1)) n
  have h2 := Nat.mod_lt (m + (n - 1)) hn
  have key : m ≤ (m + (n - 1)) / n * n := by
    rw [Nat.mul_comm]
    generalize n * ((m + (n - 1)) / n) = t at h1 ⊢
    generalize (m + (n - 1)) % n = r at h1 h2
    omega
  rw [div_le_iff₀ (by exact_mod_cast hn)]
  exact_mod_cast key
lemma le_ceil_divD (m : ℕ) : (m : ℝ) / D ≤ (((18446744073709551615 + m) / D : ℕ) : ℝ) := by
  have h : (18446744073709551615 : ℕ) = D - 1 := by unfold D; norm_num
  rw [h, Nat.add_comm]; exact le_ceil_div m D D_posN
lemma mem_add {x y : ℝ} {a b : I} (hx : Mem x a) (hy : Mem y b) : Mem (x + y) (iadd a b) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  refine ⟨?_, ?_⟩ <;> simp only [iadd, Nat.add_eq, Nat.cast_add] <;> linarith
lemma lo_add {x y : ℝ} {a b : I} (hx : Lo x a) (hy : Lo y b) : Lo (x + y) (iadd a b) := by
  unfold Lo at *; simp only [iadd, Nat.add_eq, Nat.cast_add]; linarith
lemma mem_sub {x y : ℝ} {a b : I} (hx : Mem x a) (hy : Mem y b) : Mem (max (x - y) 0) (isub a b) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  have hD := D_pos
  refine ⟨?_, ?_⟩ <;> simp only [isub, Nat.sub_eq]
  · rcases le_total a.1 b.2 with h | h
    · rw [Nat.sub_eq_zero_of_le h]; push_cast; exact mul_nonneg (le_max_right _ _) hD.le
    · rw [Nat.cast_sub h]
      have : x * D - y * D ≤ max (x - y) 0 * D := by
        rw [← sub_mul]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hD.le
      linarith
  · rcases le_total (x - y) 0 with h | h
    · rw [max_eq_right h, zero_mul]; exact Nat.cast_nonneg _
    · rw [max_eq_left h]
      have hxy : y * D ≤ x * D := mul_le_mul_of_nonneg_right (by linarith) hD.le
      have hba : b.1 ≤ a.2 := by
        have : (b.1 : ℝ) ≤ a.2 := by linarith
        exact_mod_cast this
      rw [Nat.cast_sub hba, sub_mul]; linarith
lemma mem_sub' {x y : ℝ} {a b : I} (hxy : y ≤ x) (hx : Mem x a) (hy : Mem y b) : Mem (x - y) (isub a b) := by
  have h := mem_sub hx hy
  rwa [max_eq_left (by linarith)] at h
lemma mem_mul {x y : ℝ} {a b : I} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : Mem x a) (hy : Mem y b) : Mem (x * y) (imul a b) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  have hxD : 0 ≤ x * D := mul_nonneg hx0 hD.le
  have hyD : 0 ≤ y * D := mul_nonneg hy0 hD.le
  have e : x * D * (y * D) / D = x * y * D := by rw [div_eq_iff hD0]; ring
  refine ⟨?_, ?_⟩ <;> simp only [imul, Nat.mul_eq, Nat.add_eq]
  · calc ((a.1 * b.1 / D : ℕ) : ℝ) ≤ ((a.1 * b.1 : ℕ) : ℝ) / D := Nat.cast_div_le
      _ = (a.1 : ℝ) * b.1 / D := by push_cast; ring
      _ ≤ x * D * (y * D) / D := by
          rw [div_le_div_iff_of_pos_right hD]
          exact mul_le_mul h1 h3 (Nat.cast_nonneg _) hxD
      _ = x * y * D := e
  · calc x * y * D = x * D * (y * D) / D := e.symm
      _ ≤ (a.2 : ℝ) * b.2 / D := by
          rw [div_le_div_iff_of_pos_right hD]
          exact mul_le_mul h2 h4 hyD (le_trans hxD h2)
      _ = ((a.2 * b.2 : ℕ) : ℝ) / D := by push_cast; ring
      _ ≤ _ := le_ceil_divD _
lemma lo_mul {x y : ℝ} {a b : I} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : Lo x a) (hy : Lo y b) : Lo (x * y) (imul a b) := by
  unfold Lo at *
  have hD := D_pos
  have hxD : 0 ≤ x * D := mul_nonneg hx0 hD.le
  have e : x * D * (y * D) / D = x * y * D := by rw [div_eq_iff hD.ne']; ring
  simp only [imul, Nat.mul_eq, Nat.add_eq]
  calc ((a.1 * b.1 / D : ℕ) : ℝ) ≤ ((a.1 * b.1 : ℕ) : ℝ) / D := Nat.cast_div_le
    _ = (a.1 : ℝ) * b.1 / D := by push_cast; ring
    _ ≤ x * D * (y * D) / D := by
        rw [div_le_div_iff_of_pos_right hD]
        exact mul_le_mul hx hy (Nat.cast_nonneg _) hxD
    _ = x * y * D := e
lemma mem_div {x y : ℝ} {a b : I} (hx0 : 0 ≤ x) (hy0 : 0 < y) (hb : 0 < b.1) (hx : Mem x a) (hy : Mem y b) :
    Mem (x / y) (idiv a b) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  have hD := D_pos
  have hb1 : (0 : ℝ) < b.1 := by exact_mod_cast hb
  have hb2 : (0 : ℝ) < b.2 := lt_of_lt_of_le hb1 (le_trans h3 h4)
  have hq : 0 ≤ x / y * D := mul_nonneg (div_nonneg hx0 hy0.le) hD.le
  have e : x / y * D * (y * D) = x * D * D := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hy0.ne']; ring
  refine ⟨?_, ?_⟩ <;> simp only [idiv, Nat.mul_eq, Nat.add_eq, Nat.sub_eq]
  · calc ((a.1 * D / b.2 : ℕ) : ℝ) ≤ ((a.1 * D : ℕ) : ℝ) / b.2 := Nat.cast_div_le
      _ ≤ x / y * D := by
          rw [div_le_iff₀ hb2]
          calc ((a.1 * D : ℕ) : ℝ) = (a.1 : ℝ) * D := by push_cast; ring
            _ ≤ x * D * D := mul_le_mul_of_nonneg_right h1 hD.le
            _ = x / y * D * (y * D) := e.symm
            _ ≤ x / y * D * b.2 := mul_le_mul_of_nonneg_left h4 hq
  · calc x / y * D ≤ ((a.2 * D : ℕ) : ℝ) / b.1 := by
          rw [le_div_iff₀ hb1]
          calc x / y * D * b.1 ≤ x / y * D * (y * D) := mul_le_mul_of_nonneg_left h3 hq
            _ = x * D * D := e
            _ ≤ (a.2 : ℝ) * D := mul_le_mul_of_nonneg_right h2 hD.le
            _ = ((a.2 * D : ℕ) : ℝ) := by push_cast; ring
      _ ≤ _ := le_ceil_div _ _ hb
lemma mem_cq (p q : ℕ) (hq : 0 < q) : Mem ((p : ℝ) / q) (cq p q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  refine ⟨?_, ?_⟩ <;> simp only [cq, Nat.mul_eq, Nat.add_eq, Nat.sub_eq]
  · calc ((p * D / q : ℕ) : ℝ) ≤ ((p * D : ℕ) : ℝ) / q := Nat.cast_div_le
      _ = (p : ℝ) / q * D := by push_cast; ring
  · calc (p : ℝ) / q * D = ((p * D : ℕ) : ℝ) / q := by push_cast; ring
      _ ≤ _ := le_ceil_div _ _ hq
lemma mem_ONE : Mem 1 ONE := by unfold Mem ONE; simp
lemma mem_pt (y : ℕ) : Mem ((y : ℝ) / D) (y, y) := by
  have hD := D_pos
  show (y : ℝ) ≤ (y : ℝ) / D * D ∧ (y : ℝ) / D * D ≤ y
  rw [div_mul_cancel₀ _ hD.ne']; exact ⟨le_rfl, le_rfl⟩
lemma pow_half_log2_sq_le (n : ℕ) (hn : n ≠ 0) : 2 ^ (Nat.log2 n / 2) * 2 ^ (Nat.log2 n / 2) ≤ n := by
  rw [← pow_add, ← two_mul]
  calc 2 ^ (2 * (Nat.log2 n / 2)) ≤ 2 ^ Nat.log2 n := Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le _ _)
    _ ≤ n := Nat.log2_self_le hn
lemma isqrt_spec (n : ℕ) : isqrt n * isqrt n ≤ n ∧ (n ≠ 0 → 2 ^ (Nat.log2 n / 2) ≤ isqrt n) := by
  unfold isqrt
  split
  · rename_i h
    have h0 : n = 0 := by simpa using h
    subst h0; simp
  · rename_i h
    have hn : n ≠ 0 := by simpa using h
    have hp := pow_half_log2_sq_le n hn
    dsimp only
    generalize isqAux 20 n (Nat.mul (Nat.pow 2 (Nat.div (Nat.log2 n) 2)) 2) = r
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
      obtain ⟨h1, h2⟩ := hc
      have h1' : r * r ≤ n := h1
      have h2' : n < (r + 1) * (r + 1) := h2
      refine ⟨h1', fun _ => ?_⟩
      by_contra hlt
      push_neg at hlt
      have h3 : (r + 1) * (r + 1) ≤ 2 ^ (Nat.log2 n / 2) * 2 ^ (Nat.log2 n / 2) := Nat.mul_le_mul hlt hlt
      exact absurd (lt_of_lt_of_le h2' (le_trans h3 hp)) (lt_irrefl n)
    · exact ⟨hp, fun _ => le_refl _⟩
lemma isqrt_sq_le (n : ℕ) : isqrt n * isqrt n ≤ n := (isqrt_spec n).1
lemma one_le_isqrt (n : ℕ) (hn : 1 ≤ n) : 1 ≤ isqrt n :=
  le_trans (Nat.one_le_two_pow) ((isqrt_spec n).2 (by omega))
lemma D_le_isqrt (n : ℕ) (h : D * D ≤ n) : D ≤ isqrt n := by
  have hn : n ≠ 0 := by
    intro h0; rw [h0] at h; have := Nat.mul_pos D_posN D_posN; omega
  have h' : 2 ^ 128 ≤ n := by
    have e : D * D = 2 ^ 128 := by rw [D_eqN]; norm_num
    rw [← e]; exact h
  have h128 : 128 ≤ Nat.log2 n := by
    first
      | exact (Nat.le_log2 hn).2 h'
      | (by_contra hc; push_neg at hc
         have h1 := Nat.lt_log2_self (n := n)
         have h2 : 2 ^ (Nat.log2 n + 1) ≤ 2 ^ 128 := Nat.pow_le_pow_right (by norm_num) (by omega)
         omega)
  have h2 := (isqrt_spec n).2 hn
  rw [D_eqN]
  calc 2 ^ 64 ≤ 2 ^ (Nat.log2 n / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ isqrt n := h2
lemma sqrt_le_of (n r : ℕ) (h : n ≤ r * r) : Real.sqrt n ≤ r := by
  calc Real.sqrt n ≤ Real.sqrt ((r : ℝ) * r) := Real.sqrt_le_sqrt (by exact_mod_cast h)
    _ = r := Real.sqrt_mul_self (Nat.cast_nonneg r)
lemma le_sqrt_of (n r : ℕ) (h : r * r ≤ n) : (r : ℝ) ≤ Real.sqrt n := by
  calc (r : ℝ) = Real.sqrt ((r : ℝ) * r) := (Real.sqrt_mul_self (Nat.cast_nonneg r)).symm
    _ ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast h)
lemma isqrt_le (n : ℕ) : (isqrt n : ℝ) ≤ Real.sqrt n := le_sqrt_of n _ (isqrt_sq_le n)
lemma sqrt_le_sel (n r2 : ℕ) : Real.sqrt n ≤ (((if Nat.ble n (Nat.mul r2 r2) = true then r2 else n : ℕ)) : ℝ) := by
  split
  · rename_i h; exact sqrt_le_of n r2 (by simpa [Nat.mul_eq] using Nat.le_of_ble_eq_true h)
  · exact sqrt_le_of n n (Nat.le_mul_self n)
lemma sqrt_le_isqrtUp (n : ℕ) : Real.sqrt n ≤ (isqrtUp n : ℝ) := by
  unfold isqrtUp
  exact sqrt_le_sel n _
lemma mem_sqrt {x : ℝ} {a : I} (hx0 : 0 ≤ x) (hx : Mem x a) : Mem (Real.sqrt x) (isq a) := by
  obtain ⟨h1, h2⟩ := hx
  have hD := D_pos
  have hsq : Real.sqrt (x * D * D) = Real.sqrt x * D := by
    rw [mul_assoc, Real.sqrt_mul hx0, Real.sqrt_mul_self hD.le]
  refine ⟨?_, ?_⟩ <;> simp only [isq, Nat.mul_eq]
  · calc ((isqrt (a.1 * D)) : ℝ) ≤ Real.sqrt ((a.1 * D : ℕ) : ℝ) := isqrt_le _
      _ ≤ Real.sqrt (x * D * D) := by
          apply Real.sqrt_le_sqrt; push_cast; exact mul_le_mul_of_nonneg_right h1 hD.le
      _ = Real.sqrt x * D := hsq
  · calc Real.sqrt x * D = Real.sqrt (x * D * D) := hsq.symm
      _ ≤ Real.sqrt ((a.2 * D : ℕ) : ℝ) := by
          apply Real.sqrt_le_sqrt; push_cast; exact mul_le_mul_of_nonneg_right h2 hD.le
      _ ≤ _ := sqrt_le_isqrtUp _
lemma D_le_isq_one_add (x : I) : D ≤ (isq (iadd ONE x)).1 := by
  show D ≤ isqrt (Nat.mul (Nat.add D x.1) D)
  apply D_le_isqrt
  rw [Nat.mul_eq, Nat.add_eq]
  exact Nat.mul_le_mul_right D (Nat.le_add_right D x.1)
lemma sqDn_le (n : ℕ) : ∀ (h : ℕ) (t : ℝ), (h : ℝ) ≤ D * Real.exp t → (sqDn n h : ℝ) ≤ D * Real.exp (2 ^ n * t) := by
  have hD := D_pos
  induction n with
  | zero =>
    intro h t hh
    have e : sqDn 0 h = h := rfl
    rw [e, pow_zero, one_mul]; exact hh
  | succ n ih =>
    intro h t hh
    have e : sqDn (n + 1) h = sqDn n (Nat.div (Nat.mul h h) D) := rfl
    rw [e]
    have h1 : ((Nat.div (Nat.mul h h) D : ℕ) : ℝ) ≤ D * Real.exp (2 * t) := by
      calc ((Nat.div (Nat.mul h h) D : ℕ) : ℝ) ≤ ((h * h : ℕ) : ℝ) / D := Nat.cast_div_le
        _ = (h : ℝ) * h / D := by push_cast; ring
        _ ≤ (D * Real.exp t) * (D * Real.exp t) / D := by
            rw [div_le_div_iff_of_pos_right hD]
            exact mul_le_mul hh hh (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) hh)
        _ = D * Real.exp (2 * t) := by
            rw [show (2 : ℝ) * t = t + t by ring, Real.exp_add]; field_simp
    calc (sqDn n (Nat.div (Nat.mul h h) D) : ℝ) ≤ D * Real.exp (2 ^ n * (2 * t)) := ih _ _ h1
      _ = D * Real.exp (2 ^ (n + 1) * t) := by rw [pow_succ]; ring_nf
lemma sqUp_ge (n : ℕ) : ∀ (h : ℕ) (t : ℝ), D * Real.exp t ≤ (h : ℝ) → D * Real.exp (2 ^ n * t) ≤ (sqUp n h : ℝ) := by
  have hD := D_pos
  induction n with
  | zero =>
    intro h t hh
    have e : sqUp 0 h = h := rfl
    rw [e, pow_zero, one_mul]; exact hh
  | succ n ih =>
    intro h t hh
    have e : sqUp (n + 1) h = sqUp n (Nat.div (Nat.add 18446744073709551615 (Nat.mul h h)) D) := rfl
    rw [e]
    simp only [Nat.add_eq, Nat.mul_eq]
    have h0 : 0 ≤ D * Real.exp t := by positivity
    have h1 : D * Real.exp (2 * t) ≤ (((18446744073709551615 + h * h) / D : ℕ) : ℝ) := by
      calc D * Real.exp (2 * t) = (D * Real.exp t) * (D * Real.exp t) / D := by
            rw [show (2 : ℝ) * t = t + t by ring, Real.exp_add]; field_simp
        _ ≤ (h : ℝ) * h / D := by
            rw [div_le_div_iff_of_pos_right hD]
            exact mul_le_mul hh hh h0 (le_trans h0 hh)
        _ = ((h * h : ℕ) : ℝ) / D := by push_cast; ring
        _ ≤ _ := le_ceil_divD _
    calc D * Real.exp (2 ^ (n + 1) * t) = D * Real.exp (2 ^ n * (2 * t)) := by rw [pow_succ]; ring_nf
      _ ≤ _ := ih _ _ h1
noncomputable def horL (w : ℝ) : ℕ → ℝ → ℝ
  | 0, h => h
  | j + 1, h => horL w j (1 + w * (1 / ((j : ℝ) + 1)) * h)
lemma lo_cq1 (j : ℕ) : Lo (1 / ((j : ℝ) + 1)) (cq 1 (Nat.add j 1)) := by
  have h := (mem_cq 1 (Nat.add j 1) (Nat.succ_pos j)).1
  unfold Lo; simpa [Nat.add_eq] using h
lemma expLoAux_lo (y : ℕ) (w : ℝ) (hw0 : 0 ≤ w) (hy : (y : ℝ) ≤ w * D) :
    ∀ (j : ℕ) (p : I) (h : ℝ), 0 ≤ h → Lo h p → Lo (horL w j h) (expLoAux j (y, y) p) := by
  intro j
  induction j with
  | zero => intro p h _ hp; exact hp
  | succ j ih =>
    intro p h h0 hp
    have e : expLoAux (j + 1) (y, y) p = expLoAux j (y, y) (iadd ONE (imul (imul (y, y) (cq 1 (Nat.add j 1))) p)) := rfl
    rw [e, show horL w (j + 1) h = horL w j (1 + w * (1 / ((j : ℝ) + 1)) * h) from rfl]
    have hj : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) := by positivity
    have hm : 0 ≤ w * (1 / ((j : ℝ) + 1)) * h := mul_nonneg (mul_nonneg hw0 hj) h0
    apply ih _ _ (by linarith)
    apply lo_add (mem_ONE.1)
    apply lo_mul (mul_nonneg hw0 hj) h0 _ hp
    exact lo_mul hw0 hj hy (lo_cq1 j)
lemma horL8 (w : ℝ) : horL w 8 1 = ∑ i ∈ Finset.range 9, w ^ i / (i.factorial : ℝ) := by
  first
    | (simp only [horL, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_ofNat]; push_cast; ring)
    | (norm_num [horL, Finset.sum_range_succ, Nat.factorial]; ring)
    | (simp [horL, Finset.sum_range_succ, Nat.factorial]; ring)
lemma sum_le_exp' (w : ℝ) (hw : 0 ≤ w) (n : ℕ) : ∑ i ∈ Finset.range n, w ^ i / (i.factorial : ℝ) ≤ Real.exp w := by
  first
    | exact Real.sum_le_exp_of_nonneg hw n
    | exact Real.sum_div_factorial_le_exp hw n
lemma shiftR_mul_le (x r : ℕ) : Nat.shiftRight x r * 2 ^ r ≤ x := by
  have h : Nat.shiftRight x r = x / 2 ^ r := Nat.shiftRight_eq_div_pow x r
  rw [h]; exact Nat.div_mul_le_self x (2 ^ r)
lemma expLo_le (x : ℕ) : (expLo x : ℝ) ≤ D * Real.exp ((x : ℝ) / D) := by
  have hD := D_pos
  unfold expLo
  dsimp only
  generalize hr : rOf 80 x 0 = r
  generalize hy : Nat.shiftRight x r = y
  have hw0 : (0 : ℝ) ≤ (y : ℝ) / D := by positivity
  have hyw : (y : ℝ) ≤ (y : ℝ) / D * D := le_of_eq (by rw [div_mul_cancel₀ _ hD.ne'])
  have hp := expLoAux_lo y ((y : ℝ) / D) hw0 hyw 8 ONE 1 zero_le_one mem_ONE.1
  rw [horL8] at hp
  have hp2 : ((expLoAux 8 (y, y) ONE).1 : ℝ) ≤ D * Real.exp ((y : ℝ) / D) := by
    have := sum_le_exp' ((y : ℝ) / D) hw0 9
    calc _ ≤ (∑ i ∈ Finset.range 9, ((y : ℝ) / D) ^ i / (i.factorial : ℝ)) * D := hp
      _ ≤ Real.exp ((y : ℝ) / D) * D := mul_le_mul_of_nonneg_right this hD.le
      _ = D * Real.exp ((y : ℝ) / D) := mul_comm _ _
  have hy2 : (y : ℝ) * 2 ^ r ≤ x := by
    have := shiftR_mul_le x r
    rw [hy] at this
    exact_mod_cast this
  calc (sqDn r (expLoAux 8 (y, y) ONE).1 : ℝ) ≤ D * Real.exp (2 ^ r * ((y : ℝ) / D)) := sqDn_le r _ _ hp2
    _ ≤ D * Real.exp ((x : ℝ) / D) := by
      apply mul_le_mul_of_nonneg_left _ hD.le
      apply Real.exp_le_exp.mpr
      calc (2 : ℝ) ^ r * ((y : ℝ) / D) = ((y : ℝ) * 2 ^ r) / D := by ring
        _ ≤ (x : ℝ) / D := by rw [div_le_div_iff_of_pos_right hD]; exact hy2
lemma exp45 : (2 : ℝ) ^ 64 ≤ Real.exp 45 := by
  have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h2 : Real.exp 45 = Real.exp 1 ^ 45 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  calc (2 : ℝ) ^ 64 ≤ (2.7 : ℝ) ^ 45 := by norm_num
    _ ≤ Real.exp 1 ^ 45 := by
      first
        | exact pow_le_pow_left₀ (by norm_num) h1.le 45
        | exact pow_le_pow_left (by norm_num) h1.le 45
        | (have h1' := h1.le; gcongr)
lemma P4_le_exp (w : ℝ) (hw : 0 ≤ w) : 1 + w * (1 + w * (1 / 2) * (1 + w * (1 / 3) * (1 + w * (1 / 4)))) ≤ Real.exp w := by
  have h := sum_le_exp' w hw 5
  have e : ∑ i ∈ Finset.range 5, w ^ i / (i.factorial : ℝ) = 1 + w * (1 + w * (1 / 2) * (1 + w * (1 / 3) * (1 + w * (1 / 4)))) := by
    first
      | (simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_ofNat]; push_cast; ring)
      | (norm_num [Finset.sum_range_succ, Nat.factorial]; ring)
  linarith
lemma p4_bounds (y : ℕ) :
    D ≤ (iadd ONE (imul (y, y) (iadd ONE (imul (imul (y, y) HALF) (iadd ONE (imul (imul (y, y) I3) (iadd ONE (imul (y, y) QUARTER)))))))).1 ∧
    (((iadd ONE (imul (y, y) (iadd ONE (imul (imul (y, y) HALF) (iadd ONE (imul (imul (y, y) I3) (iadd ONE (imul (y, y) QUARTER)))))))).1 : ℕ) : ℝ)
      ≤ D * Real.exp ((y : ℝ) / D) := by
  have hD := D_pos
  refine ⟨Nat.le_add_right D _, ?_⟩
  set w : ℝ := (y : ℝ) / D with hw
  have hw0 : 0 ≤ w := by positivity
  have hY : Lo w (y, y) := by
    show (y : ℝ) ≤ w * D
    exact le_of_eq (by rw [hw, div_mul_cancel₀ _ hD.ne'])
  have hq4 : Lo (1 / 4) QUARTER := by
    have := (mem_cq 1 4 (by norm_num)).1; unfold Lo QUARTER; simpa using this
  have hq3 : Lo (1 / 3) I3 := by
    have := (mem_cq 1 3 (by norm_num)).1; unfold Lo I3; simpa using this
  have hq2 : Lo (1 / 2) HALF := by
    have := (mem_cq 1 2 (by norm_num)).1; unfold Lo HALF; simpa using this
  have v1 : 0 ≤ 1 + w * (1 / 4) := by have := mul_nonneg hw0 (by norm_num : (0 : ℝ) ≤ 1 / 4); linarith
  have v2 : 0 ≤ 1 + w * (1 / 3) * (1 + w * (1 / 4)) := by
    have := mul_nonneg (mul_nonneg hw0 (by norm_num : (0 : ℝ) ≤ 1 / 3)) v1; linarith
  have v3 : 0 ≤ 1 + w * (1 / 2) * (1 + w * (1 / 3) * (1 + w * (1 / 4))) := by
    have := mul_nonneg (mul_nonneg hw0 (by norm_num : (0 : ℝ) ≤ 1 / 2)) v2; linarith
  have hp1 := lo_add mem_ONE.1 (lo_mul hw0 (by norm_num) hY hq4)
  have hp2 := lo_add mem_ONE.1 (lo_mul (mul_nonneg hw0 (by norm_num)) v1 (lo_mul hw0 (by norm_num) hY hq3) hp1)
  have hp3 := lo_add mem_ONE.1 (lo_mul (mul_nonneg hw0 (by norm_num)) v2 (lo_mul hw0 (by norm_num) hY hq2) hp2)
  have hp := lo_add mem_ONE.1 (lo_mul hw0 v3 hY hp3)
  have := P4_le_exp w hw0
  unfold Lo at hp
  calc _ ≤ (1 + w * (1 + w * (1 / 2) * (1 + w * (1 / 3) * (1 + w * (1 / 4))))) * D := hp
    _ ≤ Real.exp w * D := mul_le_mul_of_nonneg_right this hD.le
    _ = D * Real.exp w := mul_comm _ _
lemma expneg_tail (z r y : ℕ) (p : I) (hpD : D ≤ p.1) (hpe : (p.1 : ℝ) ≤ D * Real.exp ((y : ℝ) / D)) (hyz : y * 2 ^ r ≤ z) :
    D * Real.exp (-((z : ℝ) / D)) ≤ (sqUp r (Nat.div (Nat.add (Nat.mul D D) (Nat.sub p.1 1)) p.1) : ℝ) := by
  have hD := D_pos
  have hpos : (0 : ℝ) < p.1 := by have := D_posN; exact_mod_cast (lt_of_lt_of_le this hpD)
  have hpN : 0 < p.1 := by exact_mod_cast hpos
  set w : ℝ := (y : ℝ) / D with hw
  have hh0 : D * Real.exp (-w) ≤ ((Nat.div (Nat.add (Nat.mul D D) (Nat.sub p.1 1)) p.1 : ℕ) : ℝ) := by
    have hc := le_ceil_div (D * D) p.1 hpN
    calc D * Real.exp (-w) = ((D : ℝ) * D) / (D * Real.exp w) := by rw [Real.exp_neg]; field_simp
      _ ≤ ((D : ℝ) * D) / p.1 := div_le_div_of_nonneg_left (by positivity) hpos hpe
      _ = ((D * D : ℕ) : ℝ) / p.1 := by push_cast; ring
      _ ≤ _ := hc
  have hfin := sqUp_ge r _ (-w) hh0
  have hy2 : (y : ℝ) * 2 ^ r ≤ z := by exact_mod_cast hyz
  calc D * Real.exp (-((z : ℝ) / D)) ≤ D * Real.exp (2 ^ r * -w) := by
        apply mul_le_mul_of_nonneg_left _ hD.le
        apply Real.exp_le_exp.mpr
        have : (2 : ℝ) ^ r * w ≤ (z : ℝ) / D := by
          rw [hw]
          calc (2 : ℝ) ^ r * ((y : ℝ) / D) = ((y : ℝ) * 2 ^ r) / D := by ring
            _ ≤ (z : ℝ) / D := by rw [div_le_div_iff_of_pos_right hD]; exact hy2
        linarith
    _ ≤ _ := hfin
lemma expnegUp_ge (z : ℕ) : D * Real.exp (-((z : ℝ) / D)) ≤ (expnegUp z : ℝ) := by
  have hD := D_pos
  unfold expnegUp
  split
  · rename_i h
    have h' : 45 * D ≤ z := by simpa [Nat.mul_eq] using Nat.le_of_ble_eq_true h
    have hz : (45 : ℝ) ≤ (z : ℝ) / D := by
      rw [le_div_iff₀ hD]; exact_mod_cast h'
    calc D * Real.exp (-((z : ℝ) / D)) ≤ D * Real.exp (-45) := by
          apply mul_le_mul_of_nonneg_left _ hD.le; apply Real.exp_le_exp.mpr; linarith
      _ = D / Real.exp 45 := by rw [Real.exp_neg]; ring
      _ ≤ D / 2 ^ 64 := by
          first
            | exact div_le_div_of_nonneg_left hD.le (by positivity) exp45
            | (rw [div_le_div_iff₀ (Real.exp_pos 45) (by positivity)]; nlinarith [exp45])
      _ = ((1 : ℕ) : ℝ) := by rw [D_eq]; norm_num
  · dsimp only
    have hb := p4_bounds (Nat.shiftRight z (rOf 80 z 0))
    exact expneg_tail z (rOf 80 z 0) (Nat.shiftRight z (rOf 80 z 0))
      (iadd ONE (imul (Nat.shiftRight z (rOf 80 z 0), Nat.shiftRight z (rOf 80 z 0)) (iadd ONE (imul (imul (Nat.shiftRight z (rOf 80 z 0), Nat.shiftRight z (rOf 80 z 0)) HALF)
        (iadd ONE (imul (imul (Nat.shiftRight z (rOf 80 z 0), Nat.shiftRight z (rOf 80 z 0)) I3) (iadd ONE (imul (Nat.shiftRight z (rOf 80 z 0), Nat.shiftRight z (rOf 80 z 0)) QUARTER))))))))
      hb.1 hb.2 (shiftR_mul_le z _)
noncomputable def Tn (k : ℕ) (w : ℝ) : ℝ := ∑ i ∈ Finset.range k, (-1) ^ i * w ^ i / (i.factorial : ℝ)
lemma Tn_succ (k : ℕ) (w : ℝ) : Tn (k + 1) w = Tn k w + (-1) ^ k * w ^ k / (k.factorial : ℝ) := by
  simp only [Tn]; rw [Finset.sum_range_succ]
lemma hasDerivAt_Tn (k : ℕ) (w : ℝ) : HasDerivAt (Tn (k + 1)) (-(Tn k w)) w := by
  induction k with
  | zero =>
    have e1 : Tn (0 + 1) = fun _ => (1 : ℝ) := by funext v; simp [Tn]
    have e0 : Tn 0 w = 0 := by simp [Tn]
    rw [e1, e0, neg_zero]
    exact hasDerivAt_const w (1 : ℝ)
  | succ k ih =>
    have e : Tn (k + 1 + 1) = fun v => Tn (k + 1) v + ((-1) ^ (k + 1) / ((k + 1).factorial : ℝ)) * v ^ (k + 1) := by
      funext v; rw [Tn_succ]; ring
    rw [e]
    have hp := (hasDerivAt_pow (k + 1) w).const_mul ((-1) ^ (k + 1) / ((k + 1).factorial : ℝ))
    have hs := ih.add hp
    apply hs.congr_deriv
    rw [Tn_succ, Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
lemma alt_exp (k : ℕ) : ∀ w : ℝ, 0 ≤ w → 0 ≤ (-1) ^ k * (Real.exp (-w) - Tn k w) := by
  induction k with
  | zero =>
    intro w _
    simp only [Tn, pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, sub_zero]
    exact (Real.exp_pos _).le
  | succ k ih =>
    have hder : ∀ w, HasDerivAt (fun w => (-1) ^ (k + 1) * (Real.exp (-w) - Tn (k + 1) w))
        ((-1) ^ k * (Real.exp (-w) - Tn k w)) w := by
      intro w
      have h1 : HasDerivAt (fun w => Real.exp (-w)) (Real.exp (-w) * (-1)) w := (hasDerivAt_neg w).exp
      have h2 := (h1.sub (hasDerivAt_Tn k w)).const_mul ((-1 : ℝ) ^ (k + 1))
      exact h2.congr_deriv (by ring)
    have hmono : MonotoneOn (fun w => (-1) ^ (k + 1) * (Real.exp (-w) - Tn (k + 1) w)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun x _ => (hder x).continuousAt.continuousWithinAt
      · exact fun x _ => (hder x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        rw [(hder x).deriv]
        exact ih x (Set.mem_Ioi.mp hx).le
    intro w hw
    have h0 : (-1 : ℝ) ^ (k + 1) * (Real.exp (-0) - Tn (k + 1) 0) = 0 := by
      have : Tn (k + 1) 0 = 1 := by
        simp only [Tn]; rw [Finset.sum_range_succ']; simp
      rw [this, neg_zero, Real.exp_zero, sub_self, mul_zero]
    have h : (-1 : ℝ) ^ (k + 1) * (Real.exp (-0) - Tn (k + 1) 0) ≤ (-1) ^ (k + 1) * (Real.exp (-w) - Tn (k + 1) w) :=
      hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hw) hw
    rw [h0] at h
    exact h
lemma Tn8_le (w : ℝ) (hw : 0 ≤ w) : Tn 8 w ≤ Real.exp (-w) := by
  have := alt_exp 8 w hw
  norm_num at this
  linarith
lemma rOf_spec (x : ℕ) : ∀ (f r0 : ℕ), x ≤ Nat.shiftLeft (Nat.shiftRight D 2) (rOf f x r0) ∨ rOf f x r0 = r0 + f := by
  intro f
  induction f with
  | zero => intro r0; right; rfl
  | succ f ih =>
    intro r0
    have e : rOf (f + 1) x r0 = if Nat.ble x (Nat.shiftLeft (Nat.shiftRight D 2) r0) then r0 else rOf f x (Nat.add r0 1) := rfl
    rw [e]
    split
    · rename_i h; left; exact Nat.le_of_ble_eq_true h
    · rcases ih (Nat.add r0 1) with h | h
      · left; exact h
      · right; rw [h]; show r0 + 1 + f = r0 + (f + 1); omega
lemma shiftR_D2 : Nat.shiftRight D 2 = 2 ^ 62 := by
  first
    | rfl
    | (rw [show Nat.shiftRight D 2 = D / 2 ^ 2 from Nat.shiftRight_eq_div_pow D 2, D_eqN]; norm_num)
lemma expHiAux_bd (y : ℕ) (w : ℝ) (hw0 : 0 ≤ w) (hy : (y : ℝ) = w * D) :
    ∀ (f j : ℕ) (t : I) (ev od : ℕ), 1 ≤ j → Mem (w ^ (j - 1) / ((j - 1).factorial : ℝ)) t →
      ((expHiAux f j (y, y) t ev od).1 : ℝ) - (expHiAux f j (y, y) t ev od).2 ≤
        (ev : ℝ) - od + D * ∑ i ∈ Finset.Ico j (j + f), (-w) ^ i / (i.factorial : ℝ) := by
  have hD := D_pos
  intro f
  induction f with
  | zero => intro j t ev od _ _; simp [expHiAux]
  | succ f ih =>
    intro j t ev od hj ht
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hY : Mem w (y, y) := by
      show (y : ℝ) ≤ w * D ∧ w * D ≤ y
      rw [hy]; exact ⟨le_rfl, le_rfl⟩
    have hc : Mem (1 / ((j' : ℝ) + 1)) (cq 1 (j' + 1)) := by
      have := mem_cq 1 (j' + 1) (Nat.succ_pos j'); push_cast at this; simpa using this
    have hjf : (0 : ℝ) ≤ w ^ j' / (j'.factorial : ℝ) := by positivity
    simp only [Nat.add_sub_cancel] at ht
    have ht2 : Mem (w ^ (j' + 1) / ((j' + 1).factorial : ℝ)) (imul (imul t (y, y)) (cq 1 (j' + 1))) := by
      have h := mem_mul (mul_nonneg hjf hw0) (by positivity) (mem_mul hjf hw0 ht hY) hc
      have e : w ^ j' / (j'.factorial : ℝ) * w * (1 / ((j' : ℝ) + 1)) = w ^ (j' + 1) / ((j' + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast
        have : (j'.factorial : ℝ) ≠ 0 := by positivity
        field_simp; ring
      rwa [e] at h
    have hsplit : ∑ i ∈ Finset.Ico (j' + 1) (j' + 1 + (f + 1)), (-w) ^ i / (i.factorial : ℝ) =
        (-w) ^ (j' + 1) / ((j' + 1).factorial : ℝ) + ∑ i ∈ Finset.Ico (j' + 1 + 1) (j' + 1 + 1 + f), (-w) ^ i / (i.factorial : ℝ) := by
      rw [show j' + 1 + (f + 1) = j' + 1 + 1 + f by omega, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have e : expHiAux (f + 1) (j' + 1) (y, y) t ev od =
        (if Nat.beq (Nat.mod (j' + 1) 2) 0 = true then
            expHiAux f (Nat.add (j' + 1) 1) (y, y) (imul (imul t (y, y)) (cq 1 (j' + 1))) (Nat.add ev (imul (imul t (y, y)) (cq 1 (j' + 1))).1) od
         else expHiAux f (Nat.add (j' + 1) 1) (y, y) (imul (imul t (y, y)) (cq 1 (j' + 1))) ev (Nat.add od (imul (imul t (y, y)) (cq 1 (j' + 1))).2)) := rfl
    rw [e, hsplit]
    have hjj : 1 ≤ Nat.add (j' + 1) 1 := by show 1 ≤ j' + 1 + 1; omega
    have ht2' : Mem (w ^ (Nat.add (j' + 1) 1 - 1) / ((Nat.add (j' + 1) 1 - 1).factorial : ℝ)) (imul (imul t (y, y)) (cq 1 (j' + 1))) := by
      have e2 : Nat.add (j' + 1) 1 - 1 = j' + 1 := by show j' + 1 + 1 - 1 = j' + 1; omega
      rw [e2]; exact ht2
    rcases Nat.even_or_odd (j' + 1) with hE | hO
    · have hcnd : Nat.beq (Nat.mod (j' + 1) 2) 0 = true := by
        rw [Nat.beq_eq]; exact Nat.even_iff.mp hE
      rw [if_pos hcnd]
      have h := ih (Nat.add (j' + 1) 1) _ (Nat.add ev (imul (imul t (y, y)) (cq 1 (j' + 1))).1) od hjj ht2'
      have e3 : Nat.add (j' + 1) 1 = j' + 1 + 1 := rfl
      rw [e3] at h ⊢
      rw [hE.neg_pow]
      have hl : ((imul (imul t (y, y)) (cq 1 (j' + 1))).1 : ℝ) ≤ w ^ (j' + 1) / ((j' + 1).factorial : ℝ) * D := ht2.1
      have hcast : ((Nat.add ev (imul (imul t (y, y)) (cq 1 (j' + 1))).1 : ℕ) : ℝ) = (ev : ℝ) + (imul (imul t (y, y)) (cq 1 (j' + 1))).1 := by
        show ((ev + (imul (imul t (y, y)) (cq 1 (j' + 1))).1 : ℕ) : ℝ) = _; push_cast; ring
      rw [hcast] at h
      linarith
    · have h1 : (j' + 1) % 2 = 1 := Nat.odd_iff.mp hO
      have hcnd : ¬ (Nat.beq (Nat.mod (j' + 1) 2) 0 = true) := by
        rw [Nat.beq_eq]; intro h; have h' : (j' + 1) % 2 = 0 := h; omega
      rw [if_neg hcnd]
      have h := ih (Nat.add (j' + 1) 1) _ ev (Nat.add od (imul (imul t (y, y)) (cq 1 (j' + 1))).2) hjj ht2'
      have e3 : Nat.add (j' + 1) 1 = j' + 1 + 1 := rfl
      rw [e3] at h ⊢
      rw [hO.neg_pow]
      have hu : w ^ (j' + 1) / ((j' + 1).factorial : ℝ) * D ≤ ((imul (imul t (y, y)) (cq 1 (j' + 1))).2 : ℝ) := ht2.2
      have hcast : ((Nat.add od (imul (imul t (y, y)) (cq 1 (j' + 1))).2 : ℕ) : ℝ) = (od : ℝ) + (imul (imul t (y, y)) (cq 1 (j' + 1))).2 := by
        show ((od + (imul (imul t (y, y)) (cq 1 (j' + 1))).2 : ℕ) : ℝ) = _; push_cast; ring
      rw [hcast] at h
      have hneg : (-(w ^ (j' + 1))) / ((j' + 1).factorial : ℝ) = -(w ^ (j' + 1) / ((j' + 1).factorial : ℝ)) := by ring
      rw [hneg]
      linarith
lemma g_mono {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 ≤ c) : a - c / a ≤ b - c / b := by
  have : c / b ≤ c / a := div_le_div_of_nonneg_left hc ha hab
  linarith
lemma exphi_tail (x r y : ℕ) (e : ℕ × ℕ) (hyx : x ≤ y * 2 ^ r) (hy62 : y ≤ 2 ^ 62)
    (hb : (e.1 : ℝ) - e.2 ≤ D * Tn 8 ((y : ℝ) / D)) :
    D * Real.exp ((x : ℝ) / D) ≤
      (sqUp r (Nat.div (Nat.add (Nat.mul D D) (Nat.sub (max (Nat.sub e.1 e.2) 1) 1)) (max (Nat.sub e.1 e.2) 1)) : ℝ) := by
  have hD := D_pos
  set w : ℝ := (y : ℝ) / D with hw
  have hw0 : 0 ≤ w := by positivity
  have hw4 : w ≤ 1 / 4 := by
    rw [hw, div_le_iff₀ hD, D_eq]
    have : (y : ℝ) ≤ 2 ^ 62 := by exact_mod_cast hy62
    linarith
  have hE := Tn8_le w hw0
  have hexp1 : 1 ≤ D * Real.exp (-w) := by
    have h1 : 1 - w ≤ Real.exp (-w) := by have := Real.add_one_le_exp (-w); linarith
    rw [D_eq]
    first | linarith | nlinarith
  have hL : ((max (Nat.sub e.1 e.2) 1 : ℕ) : ℝ) ≤ D * Real.exp (-w) := by
    rw [Nat.cast_max]
    apply max_le _ (by simpa using hexp1)
    rcases le_total e.2 e.1 with h | h
    · rw [Nat.sub_eq, Nat.cast_sub h]
      have : D * Tn 8 w ≤ D * Real.exp (-w) := mul_le_mul_of_nonneg_left hE hD.le
      linarith
    · rw [Nat.sub_eq, Nat.sub_eq_zero_of_le h, Nat.cast_zero]
      positivity
  generalize hLd : max (Nat.sub e.1 e.2) 1 = L at hL ⊢
  have hL1 : 1 ≤ L := by rw [← hLd]; exact le_max_right _ _
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL1)
  have hh0 : D * Real.exp w ≤ ((Nat.div (Nat.add (Nat.mul D D) (Nat.sub L 1)) L : ℕ) : ℝ) := by
    have hc := le_ceil_div (D * D) L (by omega)
    calc D * Real.exp w = ((D : ℝ) * D) / (D * Real.exp (-w)) := by rw [Real.exp_neg]; field_simp
      _ ≤ ((D : ℝ) * D) / L := div_le_div_of_nonneg_left (by positivity) hLpos hL
      _ = ((D * D : ℕ) : ℝ) / L := by push_cast; ring
      _ ≤ _ := hc
  have hfin := sqUp_ge r _ w hh0
  calc D * Real.exp ((x : ℝ) / D) ≤ D * Real.exp (2 ^ r * w) := by
        apply mul_le_mul_of_nonneg_left _ hD.le
        apply Real.exp_le_exp.mpr
        rw [hw]
        have : (x : ℝ) ≤ y * 2 ^ r := by exact_mod_cast hyx
        calc (x : ℝ) / D ≤ ((y : ℝ) * 2 ^ r) / D := by rw [div_le_div_iff_of_pos_right hD]; exact this
          _ = 2 ^ r * ((y : ℝ) / D) := by ring
    _ ≤ _ := hfin
lemma ceil80_lt (x : ℕ) (hx : x ≤ 2 ^ 140) : x + 2 ^ 80 - 1 < Nat.succ (2 ^ 62) * 2 ^ 80 := by
  have h1 : x + 2 ^ 80 - 1 ≤ x + 2 ^ 80 := Nat.sub_le _ _
  have h2 : x + 2 ^ 80 ≤ 2 ^ 140 + 2 ^ 80 := Nat.add_le_add_right hx _
  have h3 : 2 ^ 140 + 2 ^ 80 < Nat.succ (2 ^ 62) * 2 ^ 80 := by norm_num
  exact lt_of_le_of_lt (le_trans h1 h2) h3
lemma expHi_ge (x : ℕ) (hx : x ≤ 2 ^ 140) : D * Real.exp ((x : ℝ) / D) ≤ (expHi x : ℝ) := by
  have hD := D_pos
  unfold expHi
  dsimp only
  have hrs := rOf_spec x 80 0
  generalize hr : rOf 80 x 0 = r at hrs ⊢
  rw [shiftR_D2] at hrs
  have hP : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hyd : Nat.shiftRight (Nat.sub (Nat.add x (Nat.shiftLeft 1 r)) 1) r = (x + 2 ^ r - 1) / 2 ^ r := by
    show (x + (1 <<< r) - 1) >>> r = (x + 2 ^ r - 1) / 2 ^ r
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul]
  generalize hy : Nat.shiftRight (Nat.sub (Nat.add x (Nat.shiftLeft 1 r)) 1) r = y at hyd ⊢
  have hyx : x ≤ y * 2 ^ r := by
    rw [hyd]
    have h1 := Nat.div_add_mod (x + 2 ^ r - 1) (2 ^ r)
    have h2 := Nat.mod_lt (x + 2 ^ r - 1) (show 0 < 2 ^ r by positivity)
    rw [Nat.mul_comm]
    generalize 2 ^ r * ((x + 2 ^ r - 1) / 2 ^ r) = t at h1 ⊢
    generalize (x + 2 ^ r - 1) % 2 ^ r = q at h1 h2
    generalize 2 ^ r = P at h1 h2 hP ⊢
    omega
  have hy62 : y ≤ 2 ^ 62 := by
    rw [hyd]
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    rcases hrs with h | h
    · have e1 : Nat.shiftLeft (2 ^ 62) r = 2 ^ 62 * 2 ^ r := Nat.shiftLeft_eq _ _
      rw [e1] at h
      rw [Nat.succ_mul]
      generalize 2 ^ 62 * 2 ^ r = Q at h ⊢
      generalize 2 ^ r = P at h hP ⊢
      omega
    · have h80 : r = 80 := by omega
      subst h80
      exact ceil80_lt x hx
  have hw0 : (0 : ℝ) ≤ (y : ℝ) / D := by positivity
  have hyw : (y : ℝ) = (y : ℝ) / D * D := by rw [div_mul_cancel₀ _ hD.ne']
  have hb := expHiAux_bd y ((y : ℝ) / D) hw0 hyw 7 1 ONE D 0 le_rfl (by simpa using mem_ONE)
  have hT : D * Tn 8 ((y : ℝ) / D) = (D : ℝ) + D * ∑ i ∈ Finset.Ico 1 (1 + 7), (-((y : ℝ) / D)) ^ i / (i.factorial : ℝ) := by
    have hs : Tn 8 ((y : ℝ) / D) = ∑ i ∈ Finset.range 8, (-((y : ℝ) / D)) ^ i / (i.factorial : ℝ) := by
      unfold Tn; exact Finset.sum_congr rfl (fun i _ => by rw [neg_pow ((y : ℝ) / D)])
    rw [hs, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by norm_num : 0 < 8)]
    simp only [Nat.reduceAdd, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    ring
  have hb2 : ((expHiAux 7 1 (y, y) ONE D 0).1 : ℝ) - (expHiAux 7 1 (y, y) ONE D 0).2 ≤ D * Tn 8 ((y : ℝ) / D) := by
    push_cast at hb; linarith
  exact exphi_tail x r y (expHiAux 7 1 (y, y) ONE D 0) hyx hy62 hb2
lemma sinhK_mem (un ud : ℕ) (hud : 0 < ud) (hx : un * D ≤ 2 ^ 141 * ud) :
    Mem (Real.sinh ((un : ℝ) / ud / 2)) (sinhK un ud) := by
  have hD := D_pos
  have hud' : (0 : ℝ) < ud := by exact_mod_cast hud
  set v : ℝ := (un : ℝ) / ud / 2 with hv
  have hv0 : 0 ≤ v := by positivity
  have hsinh : 2 * D * Real.sinh v = D * Real.exp v - D * Real.exp (-v) := by rw [Real.sinh_eq]; ring
  have hsh0 : 0 ≤ Real.sinh v := Real.sinh_nonneg_iff.mpr hv0
  have h2D : 0 ≤ 2 * D * Real.sinh v := by have := mul_nonneg hD.le hsh0; linarith
  have hDe : (D : ℝ) * D / (D * Real.exp v) = D * Real.exp (-v) := by rw [Real.exp_neg]; field_simp
  unfold sinhK
  dsimp only
  have h2ud : 0 < 2 * ud := by omega
  have hxlv : ((Nat.div (Nat.mul un D) (Nat.mul 2 ud) : ℕ) : ℝ) / D ≤ v := by
    have : ((Nat.div (Nat.mul un D) (Nat.mul 2 ud) : ℕ) : ℝ) ≤ ((un * D : ℕ) : ℝ) / ((2 * ud : ℕ) : ℝ) := Nat.cast_div_le
    rw [div_le_iff₀ hD, hv]
    calc _ ≤ ((un * D : ℕ) : ℝ) / ((2 * ud : ℕ) : ℝ) := this
      _ = (un : ℝ) / ud / 2 * D := by push_cast; field_simp
  have hxhv : v ≤ ((Nat.div (Nat.add (Nat.mul un D) (Nat.sub (Nat.mul 2 ud) 1)) (Nat.mul 2 ud) : ℕ) : ℝ) / D := by
    have := le_ceil_div (un * D) (2 * ud) h2ud
    rw [le_div_iff₀ hD, hv]
    calc (un : ℝ) / ud / 2 * D = ((un * D : ℕ) : ℝ) / ((2 * ud : ℕ) : ℝ) := by push_cast; field_simp
      _ ≤ _ := this
  have hxh140 : Nat.div (Nat.add (Nat.mul un D) (Nat.sub (Nat.mul 2 ud) 1)) (Nat.mul 2 ud) ≤ 2 ^ 140 := by
    simp only [Nat.mul_eq, Nat.add_eq, Nat.sub_eq]
    show (un * D + (2 * ud - 1)) / (2 * ud) ≤ 2 ^ 140
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul h2ud]
    have e1 : Nat.succ (2 ^ 140) * (2 * ud) = 2 ^ 141 * ud + 2 * ud := by ring
    rw [e1]
    generalize un * D = A at hx ⊢
    generalize 2 ^ 141 * ud = B at hx ⊢
    omega
  generalize Nat.div (Nat.mul un D) (Nat.mul 2 ud) = xl at hxlv ⊢
  generalize Nat.div (Nat.add (Nat.mul un D) (Nat.sub (Nat.mul 2 ud) 1)) (Nat.mul 2 ud) = xh at hxhv hxh140 ⊢
  have hEl' : (expLo xl : ℝ) ≤ D * Real.exp v :=
    le_trans (expLo_le xl) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxlv) hD.le)
  have hEh' : D * Real.exp v ≤ (expHi xh : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxhv) hD.le) (expHi_ge xh hxh140)
  generalize expLo xl = El at hEl' ⊢
  generalize expHi xh = Eh at hEh' ⊢
  refine ⟨?_, ?_⟩
  · show ((Nat.div (Nat.sub El (Nat.div (Nat.add (Nat.mul D D) (Nat.sub El 1)) El)) 2 : ℕ) : ℝ) ≤ Real.sinh v * D
    generalize hc : Nat.div (Nat.add (Nat.mul D D) (Nat.sub El 1)) El = c
    have key : ((Nat.sub El c : ℕ) : ℝ) ≤ 2 * D * Real.sinh v := by
      rcases le_total El c with h | h
      · rw [Nat.sub_eq, Nat.sub_eq_zero_of_le h, Nat.cast_zero]; exact h2D
      · rcases Nat.eq_zero_or_pos El with h0 | hpos
        · rw [Nat.sub_eq, h0, Nat.zero_sub, Nat.cast_zero]; exact h2D
        · rw [Nat.sub_eq, Nat.cast_sub h]
          have hEp : (0 : ℝ) < El := by exact_mod_cast hpos
          have hcge : (D : ℝ) * D / El ≤ c := by
            have := le_ceil_div (D * D) El hpos
            rw [← hc]; push_cast at this; exact this
          have hg := g_mono hEp hEl' (by positivity : (0 : ℝ) ≤ D * D)
          rw [hDe] at hg
          linarith
    calc ((Nat.div (Nat.sub El c) 2 : ℕ) : ℝ) ≤ ((Nat.sub El c : ℕ) : ℝ) / 2 := Nat.cast_div_le
      _ ≤ 2 * D * Real.sinh v / 2 := by linarith
      _ = Real.sinh v * D := by ring
  · show Real.sinh v * D ≤ ((Nat.div (Nat.add (Nat.sub Eh (Nat.div (Nat.mul D D) Eh)) 1) 2 : ℕ) : ℝ)
    have hEp : (0 : ℝ) < Eh := lt_of_lt_of_le (by positivity) hEh'
    have hfl : ((Nat.div (Nat.mul D D) Eh : ℕ) : ℝ) ≤ (D : ℝ) * D / Eh := by
      have := (Nat.cast_div_le : ((D * D / Eh : ℕ) : ℝ) ≤ ((D * D : ℕ) : ℝ) / Eh); push_cast at this; exact this
    have hg := g_mono (by positivity) hEh' (by positivity : (0 : ℝ) ≤ D * D)
    rw [hDe] at hg
    have hsub : (Eh : ℝ) - ((Nat.div (Nat.mul D D) Eh : ℕ) : ℝ) ≤ ((Nat.sub Eh (Nat.div (Nat.mul D D) Eh) : ℕ) : ℝ) := by
      rcases le_total (Nat.div (Nat.mul D D) Eh) Eh with h | h
      · rw [Nat.sub_eq, Nat.cast_sub h]
      · rw [Nat.sub_eq, Nat.sub_eq_zero_of_le h, Nat.cast_zero]
        have : (Eh : ℝ) ≤ ((Nat.div (Nat.mul D D) Eh : ℕ) : ℝ) := by exact_mod_cast h
        linarith
    generalize Nat.sub Eh (Nat.div (Nat.mul D D) Eh) = N at hsub ⊢
    have hN : (N : ℝ) / 2 ≤ ((Nat.div (Nat.add N 1) 2 : ℕ) : ℝ) := by
      have h3 : N ≤ 2 * ((N + 1) / 2) := by omega
      have h4 : (N : ℝ) ≤ 2 * (((N + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h3
      have e4 : ((Nat.div (Nat.add N 1) 2 : ℕ) : ℝ) = (((N + 1) / 2 : ℕ) : ℝ) := rfl
      rw [e4]; linarith
    calc Real.sinh v * D = (D * Real.exp v - D * Real.exp (-v)) / 2 := by linarith
      _ ≤ ((Eh : ℝ) - D * D / Eh) / 2 := by linarith
      _ ≤ (N : ℝ) / 2 := by linarith
      _ ≤ _ := hN
noncomputable def s1f (s : ℝ) : ℝ := Real.sqrt (1 + s ^ 2)
noncomputable def skf (s κ : ℝ) : ℝ := Real.sqrt (1 + s ^ 2 * κ ^ 2)
noncomputable def nf (s κ : ℝ) : ℝ := s * (1 - κ ^ 2) / (s1f s + skf s κ)
noncomputable def iRf (s κ : ℝ) : ℝ := s / skf s κ
noncomputable def isk2f (s κ : ℝ) : ℝ := 1 / (1 + s ^ 2 * κ ^ 2)
noncomputable def Ytf (m s κ : ℝ) : ℝ := nf s κ * (m * (1 / 2) + isk2f s κ * (1 / 4))
noncomputable def ef (m s κ : ℝ) : ℝ := 2 / 25 * (iRf s κ * (1 / m))
lemma s1f_pos (s : ℝ) : 0 < s1f s := Real.sqrt_pos.mpr (by positivity)
lemma skf_pos (s κ : ℝ) : 0 < skf s κ := Real.sqrt_pos.mpr (by positivity)
lemma nf_nonneg (s κ : ℝ) (hs : 0 ≤ s) (hκ : κ ^ 2 ≤ 1) : 0 ≤ nf s κ := by
  unfold nf
  exact div_nonneg (mul_nonneg hs (by linarith)) (add_pos (s1f_pos s) (skf_pos s κ)).le
lemma lt_of_blt {a b : ℕ} (h : Nat.blt a b = true) : a < b := by rw [Nat.blt_eq] at h; exact h
lemma sqrt_inv_sq_add (s x : ℝ) (hs : 0 < s) (hx : 0 ≤ x) : Real.sqrt (1 / s ^ 2 + x) = Real.sqrt (1 + s ^ 2 * x) / s := by
  have e : 1 / s ^ 2 + x = (1 + s ^ 2 * x) / s ^ 2 := by field_simp
  rw [e, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hs.le]
lemma mem_inv {y : ℝ} {b : I} (hy0 : 0 < y) (hb : 0 < b.1) (hy : Mem y b) : Mem (1 / y) (iinv b) :=
  mem_div zero_le_one hy0 hb mem_ONE hy
lemma mem_sq {x : ℝ} {a : I} (hx0 : 0 ≤ x) (hx : Mem x a) : Mem (x ^ 2) (imul a a) := by
  rw [sq]; exact mem_mul hx0 hx0 hx hx
lemma mem_one_add {x : ℝ} {a : I} (hx : Mem x a) : Mem (1 + x) (iadd ONE a) := mem_add mem_ONE hx
lemma mem_HALF : Mem (1 / 2) HALF := by have := mem_cq 1 2 (by norm_num); unfold HALF; simpa using this
lemma mem_QUARTER : Mem (1 / 4) QUARTER := by have := mem_cq 1 4 (by norm_num); unfold QUARTER; simpa using this
lemma mem_C008 : Mem (2 / 25) C008 := by have := mem_cq 2 25 (by norm_num); unfold C008; simpa using this
lemma one_add_lo (x : I) : 0 < (iadd ONE x).1 := by
  show 0 < D + x.1; have := D_posN; omega
def HOK (s : ℝ) (H : I × I × I) : Prop :=
  Mem (s ^ 2) H.2.2 ∧ (0 < H.1.1 → 0 < s ∧ Mem (1 / s ^ 2) H.1 ∧ Mem (Real.sqrt (1 + 1 / s ^ 2)) H.2.1)
lemma hoist_ok {s : ℝ} {S : I} (hs : 0 ≤ s) (hS : Mem s S) : HOK s (hoist S) := by
  have hD := D_pos
  have hs2 : Mem (s ^ 2) (imul S S) := mem_sq hs hS
  unfold hoist
  dsimp only
  split
  · rename_i h
    have hS1 : 0 < S.1 := lt_of_blt h
    have hsp : 0 < s := by
      have h1 : (0 : ℝ) < S.1 := by exact_mod_cast hS1
      have h2 := hS.1
      by_contra hc; push_neg at hc
      have : s * D ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hD.le
      linarith
    have hA : Mem (1 / s) (iinv S) := mem_inv hsp hS1 hS
    have hA2 : Mem (1 / s ^ 2) (imul (iinv S) (iinv S)) := by
      have := mem_sq (div_pos one_pos hsp).le hA; rwa [div_pow, one_pow] at this
    refine ⟨hs2, fun _ => ⟨hsp, hA2, ?_⟩⟩
    exact mem_sqrt (by positivity) (mem_one_add hA2)
  · exact ⟨hs2, fun h => absurd h (lt_irrefl 0)⟩
def prof2T (S K : I) (H : I × I × I) : I × I × I :=
  let k2 := imul K K; let om := isub ONE k2
  if Nat.blt 0 H.1.1 then
      (let R := isq (iadd H.1 k2); (idiv om (iadd H.2.1 R), iinv R, (0, 0)))
    else (let sk := isq (iadd ONE (imul H.2.2 k2)); let s1 := isq (iadd ONE H.2.2); (idiv (imul S om) (iadd s1 sk), idiv S sk, sk))
lemma prof2_eq (S K M iM : I) (H : I × I × I) : prof2 S K M iM H =
    ((prof2T S K H).1, (prof2T S K H).2.1, iinv (iadd ONE (imul H.2.2 (imul K K))),
     imul (prof2T S K H).1 (iadd (imul M HALF) (imul (iinv (iadd ONE (imul H.2.2 (imul K K)))) QUARTER)),
     imul C008 (imul (prof2T S K H).2.1 iM), (prof2T S K H).2.2) := rfl
lemma prof2T_mem {s κ : ℝ} {S K : I} {H : I × I × I} (hs : 0 ≤ s) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hS : Mem s S) (hK : Mem κ K) (hH : HOK s H) :
    Mem (nf s κ) (prof2T S K H).1 ∧ Mem (iRf s κ) (prof2T S K H).2.1 := by
  have hD := D_pos
  have hk2 : Mem (κ ^ 2) (imul K K) := mem_sq hκ0 hK
  have hκ2 : κ ^ 2 ≤ 1 := by nlinarith
  have hom : Mem (1 - κ ^ 2) (isub ONE (imul K K)) := mem_sub' hκ2 mem_ONE hk2
  have hsk : Mem (skf s κ) (isq (iadd ONE (imul H.2.2 (imul K K)))) := by
    unfold skf; exact mem_sqrt (by positivity) (mem_one_add (mem_mul (by positivity) (by positivity) hH.1 hk2))
  have hs1 : Mem (s1f s) (isq (iadd ONE H.2.2)) := by
    unfold s1f; exact mem_sqrt (by positivity) (mem_one_add hH.1)
  unfold prof2T
  dsimp only
  split
  · rename_i h
    have hA := hH.2 (lt_of_blt h)
    obtain ⟨hsp, hA2, hc⟩ := hA
    have hR : Mem (Real.sqrt (1 / s ^ 2 + κ ^ 2)) (isq (iadd H.1 (imul K K))) :=
      mem_sqrt (by positivity) (mem_add hA2 hk2)
    have hRlo : 0 < (isq (iadd H.1 (imul K K))).1 := by
      show 0 < isqrt (Nat.mul (Nat.add H.1.1 (imul K K).1) D)
      have h1 := D_posN; have h2 := lt_of_blt h
      have h3 : 1 ≤ Nat.mul (Nat.add H.1.1 (imul K K).1) D := by
        rw [Nat.mul_eq, Nat.add_eq]
        exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      exact one_le_isqrt _ h3
    have eR : Real.sqrt (1 / s ^ 2 + κ ^ 2) = skf s κ / s := by
      unfold skf; rw [sqrt_inv_sq_add s (κ ^ 2) hsp (by positivity)]
    have ec : Real.sqrt (1 + 1 / s ^ 2) = s1f s / s := by
      unfold s1f; rw [add_comm, sqrt_inv_sq_add s 1 hsp zero_le_one, mul_one]
    rw [eR] at hR
    rw [ec] at hc
    have hRpos : 0 < skf s κ / s := div_pos (skf_pos s κ) hsp
    have hsum : Mem (s1f s / s + skf s κ / s) (iadd H.2.1 (isq (iadd H.1 (imul K K)))) := mem_add hc hR
    have hsumlo : 0 < (iadd H.2.1 (isq (iadd H.1 (imul K K)))).1 := by
      show 0 < H.2.1.1 + (isq (iadd H.1 (imul K K))).1; omega
    have hn := mem_div (by linarith) (add_pos (div_pos (s1f_pos s) hsp) (div_pos (skf_pos s κ) hsp)) hsumlo hom hsum
    have hiR := mem_inv hRpos hRlo hR
    have en : (1 - κ ^ 2) / (s1f s / s + skf s κ / s) = nf s κ := by
      unfold nf; rw [← add_div, div_div_eq_mul_div]; ring
    have eiR : 1 / (skf s κ / s) = iRf s κ := by unfold iRf; rw [one_div_div]
    rw [en] at hn; rw [eiR] at hiR
    exact ⟨hn, hiR⟩
  · have hsklo : 0 < (isq (iadd ONE (imul H.2.2 (imul K K)))).1 := lt_of_lt_of_le D_posN (D_le_isq_one_add _)
    have hsum : Mem (s1f s + skf s κ) (iadd (isq (iadd ONE H.2.2)) (isq (iadd ONE (imul H.2.2 (imul K K))))) := mem_add hs1 hsk
    have hsumlo : 0 < (iadd (isq (iadd ONE H.2.2)) (isq (iadd ONE (imul H.2.2 (imul K K))))).1 := by
      have := D_le_isq_one_add H.2.2
      show 0 < (isq (iadd ONE H.2.2)).1 + (isq (iadd ONE (imul H.2.2 (imul K K)))).1
      have := D_posN; omega
    have hn := mem_div (mul_nonneg hs (by linarith)) (add_pos (s1f_pos s) (skf_pos s κ)) hsumlo
      (mem_mul hs (by linarith) hS hom) hsum
    have hiR := mem_div hs (skf_pos s κ) hsklo hS hsk
    exact ⟨hn, hiR⟩
lemma prof2_mem {s κ m : ℝ} {S K M iM : I} {H : I × I × I} (hs : 0 ≤ s) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hm : 0 < m)
    (hS : Mem s S) (hK : Mem κ K) (hM : Mem m M) (hiM : Mem (1 / m) iM) (hH : HOK s H) :
    Mem (nf s κ) (prof2 S K M iM H).1 ∧ Mem (iRf s κ) (prof2 S K M iM H).2.1 ∧
    Mem (isk2f s κ) (prof2 S K M iM H).2.2.1 ∧ Mem (Ytf m s κ) (prof2 S K M iM H).2.2.2.1 ∧
    Mem (ef m s κ) (prof2 S K M iM H).2.2.2.2.1 := by
  rw [prof2_eq]
  obtain ⟨hn, hiR⟩ := prof2T_mem hs hκ0 hκ1 hS hK hH
  have hk2 : Mem (κ ^ 2) (imul K K) := mem_sq hκ0 hK
  have hisk : Mem (isk2f s κ) (iinv (iadd ONE (imul H.2.2 (imul K K)))) := by
    unfold isk2f
    exact mem_inv (by positivity) (one_add_lo _) (mem_one_add (mem_mul (by positivity) (by positivity) hH.1 hk2))
  have hκ2 : κ ^ 2 ≤ 1 := by nlinarith
  have hn0 := nf_nonneg s κ hs hκ2
  have hiR0 : 0 ≤ iRf s κ := div_nonneg hs (skf_pos s κ).le
  have hisk0 : 0 ≤ isk2f s κ := by unfold isk2f; positivity
  refine ⟨hn, hiR, hisk, ?_, ?_⟩
  · unfold Ytf
    exact mem_mul hn0 (add_nonneg (mul_nonneg hm.le (by norm_num)) (mul_nonneg hisk0 (by norm_num))) hn
      (mem_add (mem_mul hm.le (by norm_num) hM mem_HALF) (mem_mul hisk0 (by norm_num) hisk mem_QUARTER))
  · unfold ef
    exact mem_mul (by norm_num) (mul_nonneg hiR0 (div_pos one_pos hm).le) mem_C008 (mem_mul hiR0 (div_pos one_pos hm).le hiR hiM)
lemma R_eq (s κ : ℝ) (hs : 0 < s) : Real.sqrt ((1 / s) ^ 2 + κ ^ 2) = skf s κ / s := by
  rw [div_pow, one_pow]; unfold skf; exact sqrt_inv_sq_add s (κ ^ 2) hs (by positivity)
lemma c_eq (s : ℝ) (hs : 0 < s) : Real.sqrt (1 + (1 / s) ^ 2) = s1f s / s := by
  rw [div_pow, one_pow, add_comm]; unfold s1f; rw [sqrt_inv_sq_add s 1 hs zero_le_one, mul_one]
lemma n_eq (s κ : ℝ) (hs : 0 < s) : Real.sqrt (1 + (1 / s) ^ 2) - Real.sqrt ((1 / s) ^ 2 + κ ^ 2) = nf s κ := by
  rw [c_eq s hs, R_eq s κ hs]
  unfold nf
  have h1 := s1f_pos s; have h2 := skf_pos s κ
  have hsq1 : s1f s ^ 2 = 1 + s ^ 2 := by unfold s1f; rw [Real.sq_sqrt (by positivity)]
  have hsq2 : skf s κ ^ 2 = 1 + s ^ 2 * κ ^ 2 := by unfold skf; rw [Real.sq_sqrt (by positivity)]
  have hp : s1f s + skf s κ ≠ 0 := (add_pos h1 h2).ne'
  have hs0 : s ≠ 0 := hs.ne'
  have hdiff : s1f s - skf s κ = s ^ 2 * (1 - κ ^ 2) / (s1f s + skf s κ) := by
    rw [eq_div_iff hp]; linear_combination hsq1 - hsq2
  calc s1f s / s - skf s κ / s = (s1f s - skf s κ) / s := by ring
    _ = s * (1 - κ ^ 2) / (s1f s + skf s κ) := by
      rw [hdiff]
      first | (field_simp; ring) | field_simp | (rw [div_div, eq_div_iff (mul_ne_zero hp hs0)]; field_simp; ring)
lemma isk_eq (s κ : ℝ) (hs : 0 < s) : (1 / s) ^ 2 / ((1 / s) ^ 2 + κ ^ 2) = isk2f s κ := by
  unfold isk2f
  have hs0 : s ≠ 0 := hs.ne'
  have hp : 1 + s ^ 2 * κ ^ 2 ≠ 0 := by positivity
  rw [div_pow, one_pow]
  first | (field_simp; ring) | field_simp | (rw [div_eq_div_iff (by positivity) hp]; field_simp; ring)
lemma Y_eq (m s κ : ℝ) (hs : 0 < s) (hm : 0 < m) :
    m / 2 * ((Real.sqrt (1 + (1 / s) ^ 2) - Real.sqrt ((1 / s) ^ 2 + κ ^ 2)) *
      (1 + (1 / s) ^ 2 / (2 * m * ((1 / s) ^ 2 + κ ^ 2)))) = Ytf m s κ := by
  rw [n_eq s κ hs]
  have h := isk_eq s κ hs
  have hm0 : m ≠ 0 := hm.ne'
  have hq : (1 / s) ^ 2 + κ ^ 2 ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg (pow_pos (div_pos one_pos hs) 2) (sq_nonneg κ))
  have e : (1 / s) ^ 2 / (2 * m * ((1 / s) ^ 2 + κ ^ 2)) = isk2f s κ / (2 * m) := by
    rw [← h, div_div, mul_comm (2 * m)]
  rw [e]; unfold Ytf
  first | (field_simp; ring) | field_simp | ring
lemma e_eq (m s κ : ℝ) (hs : 0 < s) (hm : 0 < m) :
    2 / 25 / (m * Real.sqrt ((1 / s) ^ 2 + κ ^ 2)) = ef m s κ := by
  rw [R_eq s κ hs]; unfold ef iRf
  have := skf_pos s κ
  have hm0 : m ≠ 0 := hm.ne'
  have hs0 : s ≠ 0 := hs.ne'
  have hk0 : skf s κ ≠ 0 := this.ne'
  first | (field_simp; ring) | field_simp | ring
lemma V_eq (m s κ : ℝ) (hs : 0 < s) :
    m * (1 / s) ^ 2 * (Real.sqrt (1 + (1 / s) ^ 2) - Real.sqrt ((1 / s) ^ 2 + κ ^ 2)) / (4 * Real.sqrt ((1 / s) ^ 2 + κ ^ 2)) + 2 / 25 =
      m * (1 - κ ^ 2) / (4 * (s1f s + skf s κ) * skf s κ) + 2 / 25 := by
  rw [n_eq s κ hs, R_eq s κ hs]; unfold nf
  have h1 := s1f_pos s; have h2 := skf_pos s κ
  have hs0 : s ≠ 0 := hs.ne'
  have hp : s1f s + skf s κ ≠ 0 := (add_pos h1 h2).ne'
  have hk0 : skf s κ ≠ 0 := h2.ne'
  first | (field_simp; ring) | field_simp | ring
noncomputable def n0f (s : ℝ) : ℝ := s / (s1f s + 1)
noncomputable def g0f (m s : ℝ) : ℝ := n0f s * (1 + 1 / 2 * (1 / m))
lemma n0f_nonneg (s : ℝ) (hs : 0 ≤ s) : 0 ≤ n0f s := by
  unfold n0f; exact div_nonneg hs (by linarith [s1f_pos s])
lemma s1f_sq (s : ℝ) : s1f s ^ 2 = 1 + s ^ 2 := by unfold s1f; rw [Real.sq_sqrt (by positivity)]
lemma inv_s1_add (s : ℝ) (hs : 0 ≤ s) : 1 / (s1f s + s) = s1f s - s := by
  have h1 := s1f_pos s
  have hp : s1f s + s ≠ 0 := by linarith
  rw [div_eq_iff hp]
  linear_combination -(s1f_sq s)
lemma omn0_eq (s : ℝ) (hs : 0 ≤ s) : (1 + 1 / (s1f s + s)) / (s1f s + 1) = 1 - n0f s := by
  rw [inv_s1_add s hs]; unfold n0f
  have hp : s1f s + 1 ≠ 0 := by linarith [s1f_pos s]
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hp]; ring
lemma n0parts_mem {s m : ℝ} {S M iM : I} (hs : 0 ≤ s) (hm : 0 < m) (hS : Mem s S) (hM : Mem m M) (hiM : Mem (1 / m) iM) :
    Mem (g0f m s) (n0parts S M iM).1 ∧ Mem (max (1 - g0f m s) 0) (n0parts S M iM).2.1 ∧ Mem (s1f s) (n0parts S M iM).2.2 := by
  have hD := D_pos
  have hs1 : Mem (s1f s) (isq (iadd ONE (imul S S))) := by
    unfold s1f; exact mem_sqrt (by positivity) (mem_one_add (mem_sq hs hS))
  have hs1lo : D ≤ (isq (iadd ONE (imul S S))).1 := D_le_isq_one_add _
  have hn0 : Mem (n0f s) (if Nat.blt 0 S.1 = true then
      iinv (iadd (isq (iadd ONE (imul (iinv S) (iinv S)))) (iinv S)) else idiv S (iadd (isq (iadd ONE (imul S S))) ONE)) := by
    split
    · rename_i h
      have hS1 : 0 < S.1 := lt_of_blt h
      have hsp : 0 < s := by
        have h1 : (0 : ℝ) < S.1 := by exact_mod_cast hS1
        have h2 := hS.1
        by_contra hc; push_neg at hc
        have : s * D ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hD.le
        linarith
      have hA : Mem (1 / s) (iinv S) := mem_inv hsp hS1 hS
      have hc : Mem (Real.sqrt (1 + (1 / s) ^ 2)) (isq (iadd ONE (imul (iinv S) (iinv S)))) :=
        mem_sqrt (by positivity) (mem_one_add (mem_sq (div_pos one_pos hsp).le hA))
      rw [c_eq s hsp] at hc
      have hsum := mem_add hc hA
      have hlo : 0 < (iadd (isq (iadd ONE (imul (iinv S) (iinv S)))) (iinv S)).1 := by
        have := D_le_isq_one_add (imul (iinv S) (iinv S)); have := D_posN
        show 0 < (isq (iadd ONE (imul (iinv S) (iinv S)))).1 + (iinv S).1; omega
      have h := mem_inv (add_pos (div_pos (s1f_pos s) hsp) (div_pos one_pos hsp)) hlo hsum
      have e : 1 / (s1f s / s + 1 / s) = n0f s := by
        unfold n0f; rw [← add_div, one_div_div]
      rwa [e] at h
    · have hlo : 0 < (iadd (isq (iadd ONE (imul S S))) ONE).1 := by
        have := D_posN; show 0 < (isq (iadd ONE (imul S S))).1 + D; omega
      exact mem_div hs (by linarith [s1f_pos s]) hlo hS (mem_add hs1 mem_ONE)
  have hh : Mem (1 / 2 * (1 / m)) (imul HALF iM) := mem_mul (by norm_num) (div_pos one_pos hm).le mem_HALF hiM
  have hh0 : 0 ≤ 1 / 2 * (1 / m) := mul_nonneg (by norm_num) (div_pos one_pos hm).le
  have hn00 := n0f_nonneg s hs
  have hom : Mem (1 - n0f s) (idiv (iadd ONE (iinv (iadd (isq (iadd ONE (imul S S))) S))) (iadd (isq (iadd ONE (imul S S))) ONE)) := by
    have hlo1 : 0 < (iadd (isq (iadd ONE (imul S S))) S).1 := by
      have := D_posN; show 0 < (isq (iadd ONE (imul S S))).1 + S.1; omega
    have hlo2 : 0 < (iadd (isq (iadd ONE (imul S S))) ONE).1 := by
      have := D_posN; show 0 < (isq (iadd ONE (imul S S))).1 + D; omega
    have hi := mem_inv (by linarith [s1f_pos s]) hlo1 (mem_add hs1 hS)
    have hpi : 0 ≤ 1 + 1 / (s1f s + s) := by
      have := div_pos one_pos (show 0 < s1f s + s by linarith [s1f_pos s]); linarith
    have h := mem_div hpi (by linarith [s1f_pos s]) hlo2 (mem_one_add hi) (mem_add hs1 mem_ONE)
    rwa [omn0_eq s hs] at h
  have e1 : (n0parts S M iM).1 = imul (if Nat.blt 0 S.1 = true then
      iinv (iadd (isq (iadd ONE (imul (iinv S) (iinv S)))) (iinv S)) else idiv S (iadd (isq (iadd ONE (imul S S))) ONE)) (iadd ONE (imul HALF iM)) := rfl
  have e2 : (n0parts S M iM).2.1 = isub (idiv (iadd ONE (iinv (iadd (isq (iadd ONE (imul S S))) S))) (iadd (isq (iadd ONE (imul S S))) ONE))
      (imul (if Nat.blt 0 S.1 = true then
        iinv (iadd (isq (iadd ONE (imul (iinv S) (iinv S)))) (iinv S)) else idiv S (iadd (isq (iadd ONE (imul S S))) ONE)) (imul HALF iM)) := rfl
  have e3 : (n0parts S M iM).2.2 = isq (iadd ONE (imul S S)) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; unfold g0f; exact mem_mul hn00 (by linarith) hn0 (mem_one_add hh)
  · rw [e2]
    have h := mem_sub hom (mem_mul hn00 hh0 hn0 hh)
    have e : 1 - n0f s - n0f s * (1 / 2 * (1 / m)) = 1 - g0f m s := by unfold g0f; ring
    rwa [e] at h
  · rw [e3]; exact hs1
lemma Y0_eq (m s : ℝ) (hs : 0 < s) (hm : 0 < m) :
    m / 2 * ((Real.sqrt (1 + (1 / s) ^ 2) - Real.sqrt ((1 / s) ^ 2 + (0 : ℝ) ^ 2)) *
      (1 + (1 / s) ^ 2 / (2 * m * ((1 / s) ^ 2 + (0 : ℝ) ^ 2)))) = m * (1 / 2) * g0f m s := by
  rw [Y_eq m s 0 hs hm]
  unfold Ytf nf isk2f g0f n0f skf
  have hm0 : m ≠ 0 := hm.ne'
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, Real.sqrt_one, sub_zero, mul_one, div_one]
  first | (field_simp; ring) | field_simp | ring
noncomputable def cntF (m : ℕ) (x : ℝ) : ℕ := ((Finset.Ico 1 m).filter (fun k : ℕ => (k : ℝ) / m * D < x)).card
def zD : Nat × Nat × Nat × Nat × Nat := (D, 0, 0, 0, 0)
def abelOK (m : ℕ) (f : ℝ → ℝ) : ℝ → List (ℕ × ℕ × ℕ × ℕ × ℕ) → List ℕ → Prop
  | _, [], _ => True
  | _, _ :: _, [] => False
  | Gh, c :: rest, u :: us =>
      c.1 ≤ c.2.1 ∧
      (∀ k ∈ Finset.Ico 1 m, (c.1 : ℝ) ≤ (k : ℝ) / m * D → (k : ℝ) / m * D ≤ c.2.1 → f ((k : ℝ) / m) ≤ (u : ℝ) / D) ∧
      (cntF m c.2.1 : ℝ) ≤ Gh + (c.2.2.1 : ℝ) * m / D + c.2.2.2.1 - c.2.2.2.2 ∧
      (rest.headD zD).1 = c.2.1 ∧
      abelOK m f (Gh + (c.2.2.1 : ℝ) * m / D + c.2.2.2.1 - c.2.2.2.2) rest us
lemma cntF_mono (m : ℕ) {x y : ℝ} (h : x ≤ y) : cntF m x ≤ cntF m y := by
  unfold cntF
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, lt_of_lt_of_le hk.2 h⟩
lemma card_cell (m : ℕ) {x0 x1 : ℝ} (h : x0 ≤ x1) :
    (((Finset.Ico 1 m).filter (fun k : ℕ => x0 ≤ (k : ℝ) / m * D)).filter (fun k : ℕ => (k : ℝ) / m * D < x1)).card + cntF m x0 = cntF m x1 := by
  unfold cntF
  rw [Finset.filter_filter]
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.Ico 1 m).filter (fun k : ℕ => (k : ℝ) / m * D < x1))
    (fun k : ℕ => (k : ℝ) / m * D < x0)
  rw [Finset.filter_filter, Finset.filter_filter] at h1
  have e1 : (Finset.Ico 1 m).filter (fun k : ℕ => (k : ℝ) / m * D < x1 ∧ (k : ℝ) / m * D < x0) =
      (Finset.Ico 1 m).filter (fun k : ℕ => (k : ℝ) / m * D < x0) := by
    apply Finset.filter_congr; intro k _; constructor
    · exact fun h' => h'.2
    · exact fun h' => ⟨lt_of_lt_of_le h' h, h'⟩
  have e2 : (Finset.Ico 1 m).filter (fun k : ℕ => (k : ℝ) / m * D < x1 ∧ ¬ (k : ℝ) / m * D < x0) =
      (Finset.Ico 1 m).filter (fun k : ℕ => x0 ≤ (k : ℝ) / m * D ∧ (k : ℝ) / m * D < x1) := by
    apply Finset.filter_congr; intro k _; constructor
    · exact fun h' => ⟨not_lt.mp h'.2, h'.1⟩
    · exact fun h' => ⟨h'.2, not_lt.mpr h'.1⟩
  rw [e1, e2] at h1
  omega
theorem abel_sound (m : ℕ) (hm : 0 < m) (f : ℝ → ℝ) : ∀ (cs : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (us : List ℕ) (Gh : ℝ),
    abelOK m f Gh cs us →
    ∑ k ∈ (Finset.Ico 1 m).filter (fun k : ℕ => ((cs.headD zD).1 : ℝ) ≤ (k : ℝ) / m * D), f ((k : ℝ) / m) ≤
      ((m : ℝ) * (abelRev false cs us).2.1 / D + (abelRev false cs us).2.2.1 - (abelRev false cs us).2.2.2) / D +
      (Gh - cntF m ((cs.headD zD).1)) * (abelRev false cs us).1 / D := by
  have hD := D_pos
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  intro cs
  induction cs with
  | nil =>
    intro us Gh _
    have hempty : (Finset.Ico 1 m).filter (fun k : ℕ => ((([] : List (ℕ × ℕ × ℕ × ℕ × ℕ)).headD zD).1 : ℝ) ≤ (k : ℝ) / m * D) = ∅ := by
      apply Finset.filter_false_of_mem
      intro k hk
      simp only [Finset.mem_Ico] at hk
      have hk' : (k : ℝ) < m := by exact_mod_cast hk.2
      have : (k : ℝ) / m * D < D := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hmR]; nlinarith
      show ¬ ((D : ℕ) : ℝ) ≤ (k : ℝ) / m * D
      push_neg; exact this
    rw [hempty, Finset.sum_empty]
    have e : abelRev false [] us = (0, 0, 0, 0) := rfl
    rw [e]; simp
  | cons c rest ih =>
    intro us Gh hOK
    cases us with
    | nil => exact (hOK : False).elim
    | cons u us' =>
      obtain ⟨hle, hcell, hG, hhead, hrest⟩ := hOK
      set Gn : ℝ := Gh + (c.2.2.1 : ℝ) * m / D + c.2.2.2.1 - c.2.2.2.2 with hGn
      have IH := ih us' Gn hrest
      rw [hhead] at IH
      set r := abelRev false rest us' with hr
      have e : abelRev false (c :: rest) (u :: us') =
          (max u r.1, Nat.add r.2.1 (Nat.mul c.2.2.1 (max u r.1)), Nat.add r.2.2.1 (Nat.mul c.2.2.2.1 (max u r.1)),
            Nat.add r.2.2.2 (Nat.mul c.2.2.2.2 (max u r.1))) := rfl
      rw [e]
      simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul]
      set M : ℕ := max u r.1 with hM
      show ∑ k ∈ (Finset.Ico 1 m).filter (fun k : ℕ => (c.1 : ℝ) ≤ (k : ℝ) / m * D), f ((k : ℝ) / m) ≤
        ((m : ℝ) * ((r.2.1 : ℝ) + (c.2.2.1 : ℝ) * (M : ℝ)) / D + ((r.2.2.1 : ℝ) + (c.2.2.2.1 : ℝ) * (M : ℝ)) -
          ((r.2.2.2 : ℝ) + (c.2.2.2.2 : ℝ) * (M : ℝ))) / D + (Gh - (cntF m (c.1 : ℝ) : ℝ)) * (M : ℝ) / D
      have hMu : (u : ℝ) ≤ M := by exact_mod_cast le_max_left u r.1
      have hMr : (r.1 : ℝ) ≤ M := by exact_mod_cast le_max_right u r.1
      have hx : (c.1 : ℝ) ≤ c.2.1 := by exact_mod_cast hle
      set T := (Finset.Ico 1 m).filter (fun k : ℕ => (c.1 : ℝ) ≤ (k : ℝ) / m * D) with hT
      have hsplit := Finset.sum_filter_add_sum_filter_not T (fun k : ℕ => (k : ℝ) / m * D < c.2.1) (fun k : ℕ => f ((k : ℝ) / m))
      have hrestset : T.filter (fun k : ℕ => ¬ (k : ℝ) / m * D < c.2.1) =
          (Finset.Ico 1 m).filter (fun k : ℕ => ((c.2.1 : ℕ) : ℝ) ≤ (k : ℝ) / m * D) := by
        rw [hT, Finset.filter_filter]
        apply Finset.filter_congr; intro k _; constructor
        · exact fun h' => not_lt.mp h'.2
        · exact fun h' => ⟨le_trans hx h', not_lt.mpr h'⟩
      rw [hrestset] at hsplit
      have hcellsum : ∑ k ∈ T.filter (fun k : ℕ => (k : ℝ) / m * D < c.2.1), f ((k : ℝ) / m) ≤
          ((T.filter (fun k : ℕ => (k : ℝ) / m * D < c.2.1)).card : ℝ) * ((M : ℝ) / D) := by
        have := Finset.sum_le_card_nsmul (T.filter (fun k : ℕ => (k : ℝ) / m * D < c.2.1)) (fun k : ℕ => f ((k : ℝ) / m)) ((M : ℝ) / D) (by
          intro k hk
          simp only [hT, Finset.mem_filter] at hk
          have h1 := hcell k hk.1.1 hk.1.2 hk.2.le
          calc f ((k : ℝ) / m) ≤ (u : ℝ) / D := h1
            _ ≤ (M : ℝ) / D := by rw [div_le_div_iff_of_pos_right hD]; exact hMu)
        simpa [nsmul_eq_mul] using this
      have hcard := card_cell m hx
      have hcardR : ((T.filter (fun k : ℕ => (k : ℝ) / m * D < c.2.1)).card : ℝ) = (cntF m c.2.1 : ℝ) - cntF m c.1 := by
        have : ((T.filter (fun k : ℕ => (k : ℝ) / m * D < c.2.1)).card : ℝ) + cntF m c.1 = cntF m c.2.1 := by exact_mod_cast hcard
        linarith
      rw [hcardR] at hcellsum
      have hGnF : 0 ≤ Gn - cntF m c.2.1 := by linarith
      have hIH2 : (Gn - cntF m c.2.1) * r.1 / D ≤ (Gn - cntF m c.2.1) * M / D := by
        rw [div_le_div_iff_of_pos_right hD]; exact mul_le_mul_of_nonneg_left hMr hGnF
      have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
      rw [← hsplit]
      have key : ((cntF m c.2.1 : ℝ) - cntF m c.1) * ((M : ℝ) / D) + (Gn - cntF m c.2.1) * M / D =
          ((c.2.2.1 : ℝ) * m / D + c.2.2.2.1 - c.2.2.2.2) * M / D + (Gh - cntF m c.1) * M / D := by
        rw [hGn]; ring
      have hfin : ((m : ℝ) * (r.2.1 + c.2.2.1 * M) / D + (r.2.2.1 + c.2.2.2.1 * M) - (r.2.2.2 + c.2.2.2.2 * M)) / D =
          ((m : ℝ) * r.2.1 / D + r.2.2.1 - r.2.2.2) / D + ((c.2.2.1 : ℝ) * m / D + c.2.2.2.1 - c.2.2.2.2) * M / D := by
        ring
      linarith [hfin, key, hIH2, IH, hcellsum]
def gstep (m2 : Nat) : List (Nat × Nat × Nat × Nat × Nat) → Nat → Nat → Nat → Bool
  | [], _, _, _ => true
  | c :: r, A, Bp, Bn =>
    let A' := Nat.add A c.2.2.1; let Bp' := Nat.add Bp c.2.2.2.1; let Bn' := Nat.add Bn c.2.2.2.2
    Nat.ble c.1 c.2.1 && Nat.beq (r.headD zD).1 c.2.1 &&
    ((Nat.ble c.2.1 A' && Nat.ble Bn' Bp') ||
      (Nat.ble Bn' Bp' && Nat.ble (Nat.mul m2 c.2.1) (Nat.mul (Nat.add (Nat.sub Bp' Bn') 1) D)) ||
      (Nat.beq c.2.1 D && Nat.ble D A' && Nat.ble Bn' (Nat.add Bp' 1))) &&
    gstep m2 r A' Bp' Bn'
def gridOK1 (m2 : Nat) (g : List (Nat × Nat × Nat × Nat × Nat)) : Bool :=
  Nat.beq (g.headD zD).1 0 && gstep m2 g 0 0 0
lemma cntF_le_m (m : ℕ) (x : ℝ) : (cntF m x : ℝ) ≤ (m : ℝ) - 1 ∨ m = 0 := by
  rcases Nat.eq_zero_or_pos m with h | h
  · right; exact h
  · left
    have : cntF m x ≤ m - 1 := by
      unfold cntF
      calc ((Finset.Ico 1 m).filter _).card ≤ (Finset.Ico 1 m).card := Finset.card_filter_le _ _
        _ = m - 1 := Nat.card_Ico 1 m
    have h1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [← h1]; exact_mod_cast this
lemma cntF_le_real (m : ℕ) (hm : 0 < m) (x : ℝ) (hx : 0 ≤ x) : (cntF m x : ℝ) ≤ x * m / D := by
  have hD := D_pos
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set y : ℝ := x * m / D with hy
  have hsub : (Finset.Ico 1 m).filter (fun k : ℕ => (k : ℝ) / m * D < x) ⊆ Finset.Ico 1 (Nat.ceil y) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
    refine ⟨hk.1.1, ?_⟩
    have h1 : (k : ℝ) < y := by
      rw [hy]; have := hk.2
      rw [div_mul_eq_mul_div, div_lt_iff₀ hmR] at this
      rw [lt_div_iff₀ hD]; linarith
    exact Nat.lt_ceil.mpr h1
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hc
  unfold cntF
  have h2 : ((Nat.ceil y - 1 : ℕ) : ℝ) ≤ y := by
    rcases Nat.eq_zero_or_pos (Nat.ceil y) with h0 | hpos
    · rw [h0]; simp; positivity
    · rw [Nat.cast_sub (by omega)]
      have := Nat.ceil_lt_add_one (show 0 ≤ y by positivity)
      push_cast; linarith
  calc (((Finset.Ico 1 m).filter (fun k : ℕ => (k : ℝ) / m * D < x)).card : ℝ) ≤ ((Nat.ceil y - 1 : ℕ) : ℝ) := by exact_mod_cast hc
    _ ≤ y := h2
lemma cntF_le_nat (m m2 n : ℕ) (hm : 0 < m) (hmm : m ≤ m2) (x : ℝ) (hx : (m2 : ℝ) * x ≤ ((n : ℝ) + 1) * D) :
    (cntF m x : ℝ) ≤ n := by
  have hD := D_pos
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmm' : (m : ℝ) ≤ m2 := by exact_mod_cast hmm
  have hsub : (Finset.Ico 1 m).filter (fun k : ℕ => (k : ℝ) / m * D < x) ⊆ Finset.Ico 1 (n + 1) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
    refine ⟨hk.1.1, ?_⟩
    have h1 : (k : ℝ) * D < x * m := by
      have := hk.2; rw [div_mul_eq_mul_div, div_lt_iff₀ hmR] at this; linarith
    have hx0 : 0 ≤ x := by
      by_contra hc; push_neg at hc
      have : (k : ℝ) * D ≥ 0 := by positivity
      nlinarith
    have h2 : x * m ≤ x * m2 := mul_le_mul_of_nonneg_left hmm' hx0
    have h3 : (k : ℝ) * D < ((n : ℝ) + 1) * D := by nlinarith
    have h4 : (k : ℝ) < (n : ℝ) + 1 := by
      by_contra hc; push_neg at hc; nlinarith
    exact_mod_cast h4
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hc
  unfold cntF
  have : ((Finset.Ico 1 m).filter (fun k : ℕ => (k : ℝ) / m * D < x)).card ≤ n := by omega
  exact_mod_cast this
theorem gstep_sound (m m2 : ℕ) (hm : 0 < m) (hmm : m ≤ m2) (f : ℝ → ℝ) (F : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) :
    ∀ (cs : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (A Bp Bn : ℕ), gstep m2 cs A Bp Bn = true →
      (∀ c ∈ cs, ∀ k ∈ Finset.Ico 1 m, (c.1 : ℝ) ≤ (k : ℝ) / m * D → (k : ℝ) / m * D ≤ c.2.1 → f ((k : ℝ) / m) ≤ ((F c : ℕ) : ℝ) / D) →
      abelOK m f ((A : ℝ) * m / D + Bp - Bn) cs (cs.map F) := by
  have hD := D_pos
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  intro cs
  induction cs with
  | nil => intro A Bp Bn _ _; trivial
  | cons c rest ih =>
    intro A Bp Bn hg hcell
    show abelOK m f ((A : ℝ) * m / D + Bp - Bn) (c :: rest) (F c :: rest.map F)
    · have e : gstep m2 (c :: rest) A Bp Bn =
          (Nat.ble c.1 c.2.1 && Nat.beq (rest.headD zD).1 c.2.1 &&
          ((Nat.ble c.2.1 (Nat.add A c.2.2.1) && Nat.ble (Nat.add Bn c.2.2.2.2) (Nat.add Bp c.2.2.2.1)) ||
            (Nat.ble (Nat.add Bn c.2.2.2.2) (Nat.add Bp c.2.2.2.1) &&
              Nat.ble (Nat.mul m2 c.2.1) (Nat.mul (Nat.add (Nat.sub (Nat.add Bp c.2.2.2.1) (Nat.add Bn c.2.2.2.2)) 1) D)) ||
            (Nat.beq c.2.1 D && Nat.ble D (Nat.add A c.2.2.1) && Nat.ble (Nat.add Bn c.2.2.2.2) (Nat.add (Nat.add Bp c.2.2.2.1) 1))) &&
          gstep m2 rest (Nat.add A c.2.2.1) (Nat.add Bp c.2.2.2.1) (Nat.add Bn c.2.2.2.2)) := rfl
      rw [e] at hg
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at hg
      obtain ⟨⟨⟨hle, hhead⟩, hcases⟩, hgr⟩ := hg
      have hGn : ((A : ℝ) * m / D + Bp - Bn) + (c.2.2.1 : ℝ) * m / D + c.2.2.2.1 - c.2.2.2.2 =
          (((A + c.2.2.1 : ℕ) : ℝ) * m / D + ((Bp + c.2.2.2.1 : ℕ) : ℝ) - ((Bn + c.2.2.2.2 : ℕ) : ℝ)) := by
        push_cast; ring
      refine ⟨hle, ?_, ?_, hhead, ?_⟩
      · intro k hk h1 h2
        exact hcell c (List.mem_cons.mpr (Or.inl rfl)) k hk h1 h2
      · rw [hGn]
        set A' := A + c.2.2.1
        set Bp' := Bp + c.2.2.2.1
        set Bn' := Bn + c.2.2.2.2
        rcases hcases with (⟨ha, hb⟩ | ⟨hb, hc⟩) | ⟨⟨hd, he⟩, hf⟩
        · -- (a)
          have h1 := cntF_le_real m hm (c.2.1 : ℝ) (Nat.cast_nonneg _)
          have h2 : (c.2.1 : ℝ) * m / D ≤ (A' : ℝ) * m / D := by
            rw [div_le_div_iff_of_pos_right hD]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hmR.le
          have h3 : (Bn' : ℝ) ≤ Bp' := by exact_mod_cast hb
          linarith
        · -- (b)
          have hx : (m2 : ℝ) * (c.2.1 : ℝ) ≤ (((Bp' - Bn' : ℕ) : ℝ) + 1) * D := by
            have : ((m2 * c.2.1 : ℕ) : ℝ) ≤ (((Bp' - Bn' + 1) * D : ℕ) : ℝ) := by exact_mod_cast hc
            push_cast at this; linarith
          have h1 := cntF_le_nat m m2 (Bp' - Bn') hm hmm (c.2.1 : ℝ) hx
          have h2 : ((Bp' - Bn' : ℕ) : ℝ) = (Bp' : ℝ) - Bn' := by rw [Nat.cast_sub hb]
          have h3 : (0 : ℝ) ≤ (A' : ℝ) * m / D := by positivity
          linarith
        · -- (c)
          have hD' : (c.2.1 : ℝ) = D := by exact_mod_cast hd
          have hcnt : (cntF m c.2.1 : ℝ) ≤ (m : ℝ) - 1 := by
            rcases cntF_le_m m c.2.1 with h | h
            · exact h
            · omega
          have h2 : (m : ℝ) ≤ (A' : ℝ) * m / D := by
            rw [le_div_iff₀ hD]
            have : (D : ℝ) ≤ A' := by exact_mod_cast he
            nlinarith
          have h3 : (Bn' : ℝ) ≤ Bp' + 1 := by exact_mod_cast hf
          linarith
      · rw [hGn]
        apply ih (A + c.2.2.1) (Bp + c.2.2.2.1) (Bn + c.2.2.2.2) hgr
        intro c' hc' k hk h1 h2
        exact hcell c' (List.mem_cons.mpr (Or.inr hc')) k hk h1 h2
noncomputable def jsum (m s κ : ℝ) : ℝ := ((1 - κ) + 1 / m) * (2 * (Ytf m s κ * ef m s κ) + ef m s κ * ef m s κ)
noncomputable def Jf (m : ℕ) (s : ℝ) : ℝ :=
  ((m : ℝ) + 1) * (((m : ℝ) / 2) ^ 2 - ((m : ℝ) * (1 / 2) * g0f m s) ^ 2) -
    2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (2 * Ytf m s ((k : ℝ) / m) * ef m s ((k : ℝ) / m) + ef m s ((k : ℝ) / m) ^ 2)
lemma mem_C2 : Mem 2 C2 := by have := mem_cq 2 1 (by norm_num); unfold C2; simpa using this
lemma Ytf_nonneg (m s κ : ℝ) (hm : 0 < m) (hs : 0 ≤ s) (hκ : κ ^ 2 ≤ 1) : 0 ≤ Ytf m s κ := by
  unfold Ytf isk2f
  exact mul_nonneg (nf_nonneg s κ hs hκ) (add_nonneg (mul_nonneg hm.le (by norm_num)) (mul_nonneg (by positivity) (by norm_num)))
lemma ef_nonneg (m s κ : ℝ) (hm : 0 < m) (hs : 0 ≤ s) : 0 ≤ ef m s κ := by
  unfold ef iRf
  exact mul_nonneg (by norm_num) (mul_nonneg (div_nonneg hs (skf_pos s κ).le) (div_pos one_pos hm).le)
lemma cellU_eq1 (S M iM g0 Y0 s1 iM2 : I) (H : I × I × I) (ka kb : ℕ) :
    (cellU S M iM g0 Y0 s1 iM2 H ka kb).1 =
      (imul (iadd (isub ONE (ka, kb)) iM)
        (iadd (imul C2 (imul (prof2 S (ka, kb) M iM H).2.2.2.1 (prof2 S (ka, kb) M iM H).2.2.2.2.1))
          (imul (prof2 S (ka, kb) M iM H).2.2.2.2.1 (prof2 S (ka, kb) M iM H).2.2.2.2.1))).2 := rfl
lemma cellU_jf {S M iM g0 Y0 s1 iM2 : I} {H : I × I × I} {ka kb : ℕ} {s κ m : ℝ} (hs : 0 ≤ s) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hm : 0 < m) (hS : Mem s S) (hK : Mem κ (ka, kb)) (hM : Mem m M) (hiM : Mem (1 / m) iM) (hH : HOK s H) :
    jsum m s κ * D ≤ (cellU S M iM g0 Y0 s1 iM2 H ka kb).1 := by
  rw [cellU_eq1]
  obtain ⟨_, _, _, hY, he⟩ := prof2_mem hs hκ0 hκ1 hm hS hK hM hiM hH
  have hκ2 : κ ^ 2 ≤ 1 := by nlinarith
  have hY0 := Ytf_nonneg m s κ hm hs hκ2
  have he0 := ef_nonneg m s κ hm hs
  have hW : Mem ((1 - κ) + 1 / m) (iadd (isub ONE (ka, kb)) iM) := mem_add (mem_sub' hκ1 mem_ONE hK) hiM
  have hW0 : 0 ≤ (1 - κ) + 1 / m := by have := (div_pos one_pos hm).le; linarith
  have hYe := mem_mul hY0 he0 hY he
  have h2 := mem_mul (by norm_num) (mul_nonneg hY0 he0) mem_C2 hYe
  have hee := mem_mul he0 he0 he he
  have hsum := mem_add h2 hee
  have h := mem_mul hW0 (by positivity) hW hsum
  exact h.2
lemma le_cdiv (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ (cdiv a b : ℝ) := by
  have := le_ceil_div a b hb
  unfold cdiv; simp only [Nat.add_eq, Nat.sub_eq]; exact this
lemma corrUp_ge (P Qp Qn mlo m2 m : ℕ) (h1 : 1 ≤ mlo) (hlo : mlo ≤ m) (hhi : m ≤ m2) :
    2 * ((P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) ≤ (corrUp (P, Qp, Qn) mlo m2 : ℝ) := by
  have hmlo : (0 : ℝ) < mlo := by exact_mod_cast h1
  have hm : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le h1 hlo)
  have hm2 : (0 : ℝ) < m2 := by exact_mod_cast (lt_of_lt_of_le (lt_of_lt_of_le h1 hlo) hhi)
  have hlo' : (mlo : ℝ) ≤ m := by exact_mod_cast hlo
  have hhi' : (m : ℝ) ≤ m2 := by exact_mod_cast hhi
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hPm : 2 * (P : ℝ) / m ≤ 2 * P / mlo := div_le_div_of_nonneg_left (by positivity) hmlo hlo'
  have hc1 := le_cdiv (2 * P) mlo (by omega)
  unfold corrUp
  split
  · rename_i h
    have hq : Qn ≤ Qp := Nat.le_of_ble_eq_true h
    simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.cast_add]
    have hc2 := le_cdiv (2 * (Qp - Qn)) (mlo * mlo) (by positivity)
    have hQ : ((Qp - Qn : ℕ) : ℝ) = (Qp : ℝ) - Qn := by rw [Nat.cast_sub hq]
    have hQ0 : (0 : ℝ) ≤ (Qp : ℝ) - Qn := by rw [← hQ]; exact Nat.cast_nonneg _
    have hQm : 2 * ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2 ≤ 2 * ((Qp - Qn : ℕ) : ℝ) / ((mlo * mlo : ℕ) : ℝ) := by
      rw [hQ]; push_cast
      apply div_le_div_of_nonneg_left (by linarith [hQ0]) (mul_pos hmlo hmlo)
      nlinarith
    push_cast at hc1 hc2 ⊢
    have e : 2 * ((P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) = 2 * P / m + 2 * ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2 := by ring
    rw [e]
    push_cast at hQm
    linarith
  · rename_i h
    have hq : Qp < Qn := by
      have : ¬ Qn ≤ Qp := fun h' => h (by rw [Nat.ble_eq]; exact h')
      omega
    simp only [Nat.mul_eq, Nat.sub_eq]
    show 2 * ((P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) ≤ ((cdiv (2 * P) mlo - (2 * (Qn - Qp)) / (m2 * m2) : ℕ) : ℝ)
    have hfl : (((2 * (Qn - Qp)) / (m2 * m2) : ℕ) : ℝ) ≤ ((2 * (Qn - Qp) : ℕ) : ℝ) / ((m2 * m2 : ℕ) : ℝ) := Nat.cast_div_le
    have hQ : ((Qn - Qp : ℕ) : ℝ) = (Qn : ℝ) - Qp := by rw [Nat.cast_sub hq.le]
    have hQm : 2 * ((Qn : ℝ) - Qp) / ((m2 : ℝ) * m2) ≤ 2 * ((Qn : ℝ) - Qp) / (m : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_left (by linarith [(show (Qp : ℝ) < Qn by exact_mod_cast hq)]) (pow_pos hm 2)
      nlinarith
    have hsub : (cdiv (2 * P) mlo : ℝ) - (((2 * (Qn - Qp)) / (m2 * m2) : ℕ) : ℝ) ≤
        ((cdiv (2 * P) mlo - (2 * (Qn - Qp)) / (m2 * m2) : ℕ) : ℝ) := by
      rcases le_total ((2 * (Qn - Qp)) / (m2 * m2)) (cdiv (2 * P) mlo) with h' | h'
      · rw [Nat.cast_sub h']
      · rw [Nat.sub_eq_zero_of_le h', Nat.cast_zero]
        have : (cdiv (2 * P) mlo : ℝ) ≤ (((2 * (Qn - Qp)) / (m2 * m2) : ℕ) : ℝ) := by exact_mod_cast h'
        linarith
    push_cast at hfl hc1
    have e : 2 * ((P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) = 2 * P / m - 2 * ((Qn : ℝ) - Qp) / (m : ℝ) ^ 2 := by ring
    rw [e]
    rw [hQ] at hfl
    linarith
lemma abel_fst_ge (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (U : List ℕ) :
    ((abelRev false cells U).2.1 : ℝ) / D ≤ ((abel false cells U).1 : ℝ) := by
  have h := le_ceil_divD (abelRev false cells U).2.1
  have e : (abel false cells U).1 = Nat.div (Nat.add 18446744073709551615 (abelRev false cells U).2.1) D := rfl
  rw [e]
  simp only [Nat.add_eq]
  exact h
lemma abel_snd (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (U : List ℕ) : (abel false cells U).2.1 = (abelRev false cells U).2.2.1 := rfl
lemma abel_thd (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (U : List ℕ) : (abel false cells U).2.2 = (abelRev false cells U).2.2.2 := rfl
lemma Jf_div (m : ℕ) (hm : 0 < m) (s : ℝ) :
    Jf m s / (m : ℝ) ^ 3 = (1 + 1 / (m : ℝ)) * ((1 - g0f m s) * (1 + g0f m s)) * (1 / 4) -
      2 * (∑ k ∈ Finset.Ico 1 m, jsum m s ((k : ℝ) / m)) / (m : ℝ) ^ 2 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := hmR.ne'
  have hsum : ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (2 * Ytf m s ((k : ℝ) / m) * ef m s ((k : ℝ) / m) + ef m s ((k : ℝ) / m) ^ 2) =
      (m : ℝ) * ∑ k ∈ Finset.Ico 1 m, jsum m s ((k : ℝ) / m) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    unfold jsum
    first | (field_simp; ring) | field_simp | ring
  unfold Jf
  rw [hsum]
  first | (field_simp; ring) | field_simp | ring
theorem blockJ_sound (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc m2 m : ℕ) (hmc : 1 ≤ mc) (hlo : mc ≤ m) (hhi : m ≤ m2)
    (s : ℝ) (hs : 0 ≤ s) (hS : Mem s (S1, S2)) (hg : gridOK1 m2 cells = true)
    (hJ : 0 < (blockVal false cells S1 S2 mc m2).1) :
    ((blockVal false cells S1 S2 mc m2).1 : ℝ) / D ≤ Jf m s / (m : ℝ) ^ 3 := by
  have hD := D_pos
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hM : Mem (m : ℝ) (Nat.mul mc D, Nat.mul m2 D) := by
    refine ⟨?_, ?_⟩
    · show ((Nat.mul mc D : ℕ) : ℝ) ≤ (m : ℝ) * D
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hD.le
    · show (m : ℝ) * D ≤ ((Nat.mul m2 D : ℕ) : ℝ)
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) hD.le
  have hMlo : 0 < (Nat.mul mc D, Nat.mul m2 D).1 := by
    show 0 < Nat.mul mc D
    rw [Nat.mul_eq]; exact Nat.mul_pos (by omega) D_posN
  have hiM : Mem (1 / (m : ℝ)) (iinv (Nat.mul mc D, Nat.mul m2 D)) := mem_inv hmR hMlo hM
  obtain ⟨hg0, hom, _⟩ := n0parts_mem hs hmR hS hM hiM
  have hH := hoist_ok hs hS
  let Fc : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun c =>
    (cellU (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))
      (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1
      (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
      (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.2
      (imul (iinv (Nat.mul mc D, Nat.mul m2 D)) (iinv (Nat.mul mc D, Nat.mul m2 D))) (hoist (S1, S2)) c.1 c.2.1).1
  let mainI : I := imul (imul (iadd ONE (iinv (Nat.mul mc D, Nat.mul m2 D)))
      (imul (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.1
        (iadd ONE (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1))) QUARTER
  have e : (blockVal false cells S1 S2 mc m2).1 = Nat.sub mainI.1 (corrUp (abel false cells (cells.map Fc)) mc m2) := by
    show Nat.sub mainI.1 (corrUp (abel false cells ((cells.map (fun c =>
      cellU (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))
        (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1
        (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
        (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.2
        (imul (iinv (Nat.mul mc D, Nat.mul m2 D)) (iinv (Nat.mul mc D, Nat.mul m2 D))) (hoist (S1, S2)) c.1 c.2.1)).map (fun u => u.1))) mc m2) = _
    rw [List.map_map]
    rfl
  rw [e] at hJ ⊢
  rw [Jf_div m hm s]
  have hcell : ∀ c ∈ cells, ∀ k ∈ Finset.Ico 1 m, (c.1 : ℝ) ≤ (k : ℝ) / m * D → (k : ℝ) / m * D ≤ c.2.1 →
      jsum m s ((k : ℝ) / m) ≤ ((Fc c : ℕ) : ℝ) / D := by
    intro c _ k hk h1 h2
    rw [Finset.mem_Ico] at hk
    have hκ0 : (0 : ℝ) ≤ (k : ℝ) / m := by positivity
    have hκ1 : (k : ℝ) / m ≤ 1 := by
      rw [div_le_one hmR]; exact_mod_cast hk.2.le
    have hK : Mem ((k : ℝ) / m) (c.1, c.2.1) := ⟨h1, h2⟩
    have h := cellU_jf (g0 := (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
      (Y0 := imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
      (s1 := (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.2)
      (iM2 := imul (iinv (Nat.mul mc D, Nat.mul m2 D)) (iinv (Nat.mul mc D, Nat.mul m2 D)))
      hs hκ0 hκ1 hmR hS hK hM hiM hH
    rw [le_div_iff₀ hD]
    exact h
  have hgs : gstep m2 cells 0 0 0 = true := by
    unfold gridOK1 at hg; simp only [Bool.and_eq_true] at hg; exact hg.2
  have hhead0 : (cells.headD zD).1 = 0 := by
    unfold gridOK1 at hg; simp only [Bool.and_eq_true, Nat.beq_eq] at hg; exact hg.1
  have hOK := gstep_sound m m2 hm hhi (jsum m s) Fc cells 0 0 0 hgs hcell
  have hG0 : ((0 : ℕ) : ℝ) * m / D + ((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = 0 := by simp
  rw [hG0] at hOK
  have hab := abel_sound m hm (jsum m s) cells (cells.map Fc) 0 hOK
  rw [hhead0] at hab
  have hall : (Finset.Ico 1 m).filter (fun k : ℕ => ((0 : ℕ) : ℝ) ≤ (k : ℝ) / m * D) = Finset.Ico 1 m := by
    apply Finset.filter_true_of_mem; intro k _; push_cast; positivity
  have hc0 : cntF m ((0 : ℕ) : ℝ) = 0 := by
    unfold cntF
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_false_of_mem
    intro k _; push_cast; push_neg; positivity
  rw [hall, hc0] at hab
  simp only [Nat.cast_zero, sub_zero, zero_mul, zero_div, add_zero] at hab
  have hP := abel_fst_ge cells (cells.map Fc)
  have hcorr : 2 * (((abel false cells (cells.map Fc)).1 : ℝ) / m + (((abel false cells (cells.map Fc)).2.1 : ℝ) -
      (abel false cells (cells.map Fc)).2.2) / (m : ℝ) ^ 2) ≤ (corrUp (abel false cells (cells.map Fc)) mc m2 : ℝ) :=
    corrUp_ge _ _ _ mc m2 m hmc hlo hhi
  rw [abel_snd, abel_thd] at hcorr
  set A : ℕ := (abelRev false cells (cells.map Fc)).2.1 with hA
  set Qp : ℕ := (abelRev false cells (cells.map Fc)).2.2.1 with hQp
  set Qn : ℕ := (abelRev false cells (cells.map Fc)).2.2.2 with hQn
  set S : ℝ := ∑ k ∈ Finset.Ico 1 m, jsum m s ((k : ℝ) / m) with hS'
  set P : ℕ := (abel false cells (cells.map Fc)).1 with hPdef
  set corr : ℕ := corrUp (abel false cells (cells.map Fc)) mc m2 with hcorrdef
  have hS2 : 2 * S / (m : ℝ) ^ 2 ≤ (corr : ℝ) / D := by
    have h1 : 2 * S / (m : ℝ) ^ 2 ≤ 2 * (((m : ℝ) * A / D + Qp - Qn) / D) / (m : ℝ) ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (by positivity); linarith
    have h2 : 2 * (((m : ℝ) * A / D + Qp - Qn) / D) / (m : ℝ) ^ 2 = 2 * (((A : ℝ) / D) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D := by
      have hm0 : (m : ℝ) ≠ 0 := hmR.ne'
      have hD0 : (D : ℝ) ≠ 0 := hD.ne'
      first | (field_simp; ring) | field_simp | ring
    have h3 : ((A : ℝ) / D) / m ≤ (P : ℝ) / m := div_le_div_of_nonneg_right hP hmR.le
    have h4 : 2 * (((A : ℝ) / D) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D ≤ 2 * ((P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D := by
      refine div_le_div_of_nonneg_right ?_ hD.le; linarith
    have h5 : 2 * ((P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D ≤ (corr : ℝ) / D :=
      div_le_div_of_nonneg_right hcorr hD.le
    linarith
  have hiM0 : (0 : ℝ) ≤ 1 / m := (div_pos one_pos hmR).le
  have hg00 : 0 ≤ g0f m s := by
    unfold g0f; exact mul_nonneg (n0f_nonneg s hs) (by linarith)
  have hmain : (mainI.1 : ℝ) ≤ ((1 + 1 / (m : ℝ)) * (max (1 - g0f m s) 0 * (1 + g0f m s)) * (1 / 4)) * D := by
    have h1 := mem_add mem_ONE hiM
    have h2 := mem_add mem_ONE hg0
    have h3 := mem_mul (le_max_right _ _) (by linarith) hom h2
    have h4 := mem_mul (by linarith) (mul_nonneg (le_max_right _ _) (by linarith)) h1 h3
    have h5 := mem_mul (mul_nonneg (by linarith) (mul_nonneg (le_max_right _ _) (by linarith))) (by norm_num) h4 mem_QUARTER
    exact h5.1
  have hlt : corr < mainI.1 := by
    have := hJ; rw [Nat.sub_eq] at this; omega
  have hmax : max (1 - g0f m s) 0 = 1 - g0f m s := by
    rcases le_total (1 - g0f m s) 0 with h | h
    · exfalso
      rw [max_eq_right h] at hmain
      have h0 : (mainI.1 : ℝ) ≤ 0 := by simpa using hmain
      have h1 : (0 : ℝ) < mainI.1 := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hlt)
      linarith
    · exact max_eq_left h
  rw [hmax] at hmain
  rw [Nat.sub_eq, Nat.cast_sub hlt.le]
  have hmain' : (mainI.1 : ℝ) / D ≤ (1 + 1 / (m : ℝ)) * ((1 - g0f m s) * (1 + g0f m s)) * (1 / 4) := by
    rw [div_le_iff₀ hD]; linarith
  have e2 : ((mainI.1 : ℝ) - corr) / D = (mainI.1 : ℝ) / D - (corr : ℝ) / D := by ring
  rw [e2]
  linarith
lemma mem_C016 : Mem (4 / 25) C016 := by have := mem_cq 4 25 (by norm_num); unfold C016; simpa using this
noncomputable def eoBf (m s κ : ℝ) : ℝ := ef m s κ / (m * (1 / 2) * g0f m s)
noncomputable def dsum (m s κ : ℝ) : ℝ := ((1 - κ) + 1 / m) * ((2 / 25 * iRf s κ) * (1 + eoBf m s κ))
noncomputable def Dbf (m : ℕ) (s : ℝ) : ℝ :=
  ((m : ℝ) + 1) * ((m : ℝ) / 2 - (m : ℝ) * (1 / 2) * g0f m s) -
    2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ef m s ((k : ℝ) / m) * (1 + eoBf m s ((k : ℝ) / m))
lemma imul_lo_ge (a b : I) (ha : D ≤ a.1) (hb : D ≤ b.1) : D ≤ (imul a b).1 := by
  show D ≤ Nat.div (Nat.mul a.1 b.1) D
  rw [Nat.mul_eq]
  show D ≤ a.1 * b.1 / D
  exact (Nat.le_div_iff_mul_le D_posN).2 (Nat.mul_le_mul ha hb)
lemma g0f_pos (m s : ℝ) (hm : 0 < m) (hs : 0 < s) : 0 < g0f m s := by
  unfold g0f n0f
  have := s1f_pos s
  exact mul_pos (div_pos hs (by linarith)) (by positivity)
lemma eoBf_eqA (m s κ : ℝ) (hm : 0 < m) (hs : 0 < s) :
    eoBf m s κ = 4 / 25 * (iRf s κ * (1 / m) ^ 2) / g0f m s := by
  unfold eoBf ef
  have hg := g0f_pos m s hm hs
  have hm0 : m ≠ 0 := hm.ne'
  have hg0 : g0f m s ≠ 0 := hg.ne'
  first | (field_simp; ring) | field_simp | ring
lemma eoBf_eqS (m s κ : ℝ) (hm : 0 < m) (hs : 0 < s) :
    eoBf m s κ = 4 / 25 * (s1f s + 1) / (m * m * (skf s κ * (1 + 1 / 2 * (1 / m)))) := by
  unfold eoBf ef iRf g0f n0f
  have h1 := s1f_pos s; have h2 := skf_pos s κ
  have hm0 : m ≠ 0 := hm.ne'
  have hs0 : s ≠ 0 := hs.ne'
  have hp : s1f s + 1 ≠ 0 := by linarith
  have hk : skf s κ ≠ 0 := h2.ne'
  have hq : 1 + 1 / 2 * (1 / m) ≠ 0 := by positivity
  first | (field_simp; ring) | field_simp | ring
lemma eoBf_nonneg (m s κ : ℝ) (hm : 0 < m) (hs : 0 < s) : 0 ≤ eoBf m s κ := by
  rw [eoBf_eqA m s κ hm hs]
  have := g0f_pos m s hm hs
  have : 0 ≤ iRf s κ := div_nonneg hs.le (skf_pos s κ).le
  positivity
lemma cellU_eq2 (S M iM g0 Y0 s1 iM2 : I) (H : I × I × I) (ka kb : ℕ) :
    (cellU S M iM g0 Y0 s1 iM2 H ka kb).2.1 =
      (imul (iadd (isub ONE (ka, kb)) iM)
        (imul (imul C008 (prof2 S (ka, kb) M iM H).2.1)
          (iadd ONE (if Nat.blt 0 g0.1 then idiv (imul C016 (imul (prof2 S (ka, kb) M iM H).2.1 iM2)) g0
            else idiv (imul C016 (iadd s1 ONE))
              (imul (imul M M) (imul (isq (iadd ONE (imul H.2.2 (imul (ka, kb) (ka, kb))))) (iadd ONE (imul HALF iM)))))))).2 := rfl
lemma cellU_df {S M iM g0 Y0 s1 iM2 : I} {H : I × I × I} {ka kb : ℕ} {s κ m : ℝ} (hs : 0 < s) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hm : 0 < m) (hS : Mem s S) (hK : Mem κ (ka, kb)) (hM : Mem m M) (hM1 : D ≤ M.1) (hiM : Mem (1 / m) iM) (hH : HOK s H)
    (hg0 : Mem (g0f m s) g0) (hs1 : Mem (s1f s) s1) (hiM2 : Mem ((1 / m) ^ 2) iM2) :
    dsum m s κ * D ≤ (cellU S M iM g0 Y0 s1 iM2 H ka kb).2.1 := by
  have hD := D_pos
  rw [cellU_eq2]
  obtain ⟨_, hiR, _, _, _⟩ := prof2_mem hs.le hκ0 hκ1 hm hS hK hM hiM hH
  have hiR0 : 0 ≤ iRf s κ := div_nonneg hs.le (skf_pos s κ).le
  have hm1 : 0 ≤ 1 / m := (div_pos one_pos hm).le
  have hE : Mem (eoBf m s κ) (if Nat.blt 0 g0.1 then idiv (imul C016 (imul (prof2 S (ka, kb) M iM H).2.1 iM2)) g0
      else idiv (imul C016 (iadd s1 ONE))
        (imul (imul M M) (imul (isq (iadd ONE (imul H.2.2 (imul (ka, kb) (ka, kb))))) (iadd ONE (imul HALF iM))))) := by
    split
    · rename_i h
      have hg1 : 0 < g0.1 := lt_of_blt h
      have hgp : 0 < g0f m s := g0f_pos m s hm hs
      rw [eoBf_eqA m s κ hm hs]
      have hnum := mem_mul (by norm_num) (mul_nonneg hiR0 (by positivity)) mem_C016 (mem_mul hiR0 (by positivity) hiR hiM2)
      exact mem_div (by positivity) hgp hg1 hnum hg0
    · rw [eoBf_eqS m s κ hm hs]
      have hk2 : Mem (κ ^ 2) (imul (ka, kb) (ka, kb)) := mem_sq hκ0 hK
      have hsk : Mem (skf s κ) (isq (iadd ONE (imul H.2.2 (imul (ka, kb) (ka, kb))))) := by
        unfold skf; exact mem_sqrt (by positivity) (mem_one_add (mem_mul (by positivity) (by positivity) hH.1 hk2))
      have hh : Mem (1 + 1 / 2 * (1 / m)) (iadd ONE (imul HALF iM)) :=
        mem_one_add (mem_mul (by norm_num) hm1 mem_HALF hiM)
      have hden := mem_mul (mul_nonneg hm.le hm.le) (mul_nonneg (skf_pos s κ).le (by positivity)) (mem_mul hm.le hm.le hM hM)
        (mem_mul (skf_pos s κ).le (by positivity) hsk hh)
      have hnum := mem_mul (by norm_num) (by linarith [s1f_pos s]) mem_C016 (mem_add hs1 mem_ONE)
      have hlo : 0 < (imul (imul M M) (imul (isq (iadd ONE (imul H.2.2 (imul (ka, kb) (ka, kb))))) (iadd ONE (imul HALF iM)))).1 := by
        have h1 : D ≤ (imul M M).1 := imul_lo_ge M M hM1 hM1
        have h2 : D ≤ (imul (isq (iadd ONE (imul H.2.2 (imul (ka, kb) (ka, kb))))) (iadd ONE (imul HALF iM))).1 :=
          imul_lo_ge _ _ (D_le_isq_one_add _) (Nat.le_add_right D _)
        exact lt_of_lt_of_le D_posN (imul_lo_ge _ _ h1 h2)
      exact mem_div (by linarith [s1f_pos s]) (by have := skf_pos s κ; positivity) hlo hnum hden
  have hE0 := eoBf_nonneg m s κ hm hs
  have hW : Mem ((1 - κ) + 1 / m) (iadd (isub ONE (ka, kb)) iM) := mem_add (mem_sub' hκ1 mem_ONE hK) hiM
  have hW0 : 0 ≤ (1 - κ) + 1 / m := by linarith
  have h08 := mem_mul (by norm_num) hiR0 mem_C008 hiR
  have h1E := mem_one_add hE
  have hprod := mem_mul (mul_nonneg (by norm_num) hiR0) (by linarith) h08 h1E
  have h := mem_mul hW0 (mul_nonneg (mul_nonneg (by norm_num) hiR0) (by linarith)) hW hprod
  exact h.2
noncomputable def ysum (m s κ : ℝ) : ℝ := ((1 - κ) + 1 / m) * ((m * (1 / 2) * g0f m s + ef m s κ) * ef m s κ)
noncomputable def J2f (m : ℕ) (s : ℝ) : ℝ :=
  (((m : ℝ) + 1) * ((m : ℝ) * (1 / 2) * g0f m s) ^ 2 / 4 +
    ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (((m : ℝ) * (1 / 2) * g0f m s + ef m s ((k : ℝ) / m)) * ef m s ((k : ℝ) / m))) / (m : ℝ) ^ 3
lemma mem_C116 : Mem (1 / 16) C116 := by have := mem_cq 1 16 (by norm_num); unfold C116; simpa using this
lemma cellU_eq3 (S M iM g0 Y0 s1 iM2 : I) (H : I × I × I) (ka kb : ℕ) :
    (cellU S M iM g0 Y0 s1 iM2 H ka kb).2.2 =
      (imul (iadd (isub ONE (ka, kb)) iM) (imul (iadd Y0 (prof2 S (ka, kb) M iM H).2.2.2.2.1) (prof2 S (ka, kb) M iM H).2.2.2.2.1)).2 := rfl
lemma cellU_yf {S M iM g0 Y0 s1 iM2 : I} {H : I × I × I} {ka kb : ℕ} {s κ m : ℝ} (hs : 0 ≤ s) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hm : 0 < m) (hS : Mem s S) (hK : Mem κ (ka, kb)) (hM : Mem m M) (hiM : Mem (1 / m) iM) (hH : HOK s H)
    (hY0 : Mem (m * (1 / 2) * g0f m s) Y0) (hg00 : 0 ≤ g0f m s) :
    ysum m s κ * D ≤ (cellU S M iM g0 Y0 s1 iM2 H ka kb).2.2 := by
  rw [cellU_eq3]
  obtain ⟨_, _, _, _, he⟩ := prof2_mem hs hκ0 hκ1 hm hS hK hM hiM hH
  have he0 := ef_nonneg m s κ hm hs
  have hY00 : 0 ≤ m * (1 / 2) * g0f m s := by positivity
  have hW : Mem ((1 - κ) + 1 / m) (iadd (isub ONE (ka, kb)) iM) := mem_add (mem_sub' hκ1 mem_ONE hK) hiM
  have hW0 : 0 ≤ (1 - κ) + 1 / m := by have := (div_pos one_pos hm).le; linarith
  have hsum := mem_add hY0 he
  have hp := mem_mul (by linarith) he0 hsum he
  have h := mem_mul hW0 (mul_nonneg (by linarith) he0) hW hp
  exact h.2
lemma halfCorrUp_ge (P Qp Qn mlo m2 m : ℕ) (h1 : 1 ≤ mlo) (hlo : mlo ≤ m) (hhi : m ≤ m2) :
    (P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2 ≤ (halfCorrUp (P, Qp, Qn) mlo m2 : ℝ) := by
  have hmlo : (0 : ℝ) < mlo := by exact_mod_cast h1
  have hm : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le h1 hlo)
  have hlo' : (mlo : ℝ) ≤ m := by exact_mod_cast hlo
  have hhi' : (m : ℝ) ≤ m2 := by exact_mod_cast hhi
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hPm : (P : ℝ) / m ≤ P / mlo := div_le_div_of_nonneg_left hP0 hmlo hlo'
  have hc1 := le_cdiv P mlo (by omega)
  unfold halfCorrUp
  split
  · rename_i h
    have hq : Qn ≤ Qp := Nat.le_of_ble_eq_true h
    simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.cast_add]
    have hc2 := le_cdiv (Qp - Qn) (mlo * mlo) (by positivity)
    have hQ : ((Qp - Qn : ℕ) : ℝ) = (Qp : ℝ) - Qn := by rw [Nat.cast_sub hq]
    have hQ0 : (0 : ℝ) ≤ (Qp : ℝ) - Qn := by rw [← hQ]; exact Nat.cast_nonneg _
    have hQm : ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2 ≤ ((Qp - Qn : ℕ) : ℝ) / ((mlo * mlo : ℕ) : ℝ) := by
      rw [hQ]; push_cast
      apply div_le_div_of_nonneg_left hQ0 (mul_pos hmlo hmlo)
      nlinarith
    push_cast at hc1 hc2 hQm ⊢
    linarith
  · rename_i h
    have hq : Qp < Qn := by
      have : ¬ Qn ≤ Qp := fun h' => h (by rw [Nat.ble_eq]; exact h')
      omega
    simp only [Nat.mul_eq, Nat.sub_eq]
    show (P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2 ≤ ((cdiv P mlo - (Qn - Qp) / (m2 * m2) : ℕ) : ℝ)
    have hfl : (((Qn - Qp) / (m2 * m2) : ℕ) : ℝ) ≤ ((Qn - Qp : ℕ) : ℝ) / ((m2 * m2 : ℕ) : ℝ) := Nat.cast_div_le
    have hQ : ((Qn - Qp : ℕ) : ℝ) = (Qn : ℝ) - Qp := by rw [Nat.cast_sub hq.le]
    have hQm : ((Qn : ℝ) - Qp) / ((m2 : ℝ) * m2) ≤ ((Qn : ℝ) - Qp) / (m : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_left (by linarith [(show (Qp : ℝ) < Qn by exact_mod_cast hq)]) (pow_pos hm 2)
      nlinarith
    have hsub : (cdiv P mlo : ℝ) - (((Qn - Qp) / (m2 * m2) : ℕ) : ℝ) ≤ ((cdiv P mlo - (Qn - Qp) / (m2 * m2) : ℕ) : ℝ) := by
      rcases le_total ((Qn - Qp) / (m2 * m2)) (cdiv P mlo) with h' | h'
      · rw [Nat.cast_sub h']
      · rw [Nat.sub_eq_zero_of_le h', Nat.cast_zero]
        have : (cdiv P mlo : ℝ) ≤ (((Qn - Qp) / (m2 * m2) : ℕ) : ℝ) := by exact_mod_cast h'
        linarith
    push_cast at hfl hc1
    rw [hQ] at hfl
    have e : (P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2 = P / m - ((Qn : ℝ) - Qp) / (m : ℝ) ^ 2 := by ring
    rw [e]
    linarith
theorem blockB_sound (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc m2 m : ℕ) (hmc : 1 ≤ mc) (hlo : mc ≤ m) (hhi : m ≤ m2)
    (s : ℝ) (hs : 0 ≤ s) (hS : Mem s (S1, S2)) :
    ((blockVal false cells S1 S2 mc m2).2.2.1 : ℝ) ≤ ((m : ℝ) * (1 / 2) * g0f m s) * D := by
  have hD := D_pos
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hM : Mem (m : ℝ) (Nat.mul mc D, Nat.mul m2 D) := by
    refine ⟨?_, ?_⟩
    · show ((Nat.mul mc D : ℕ) : ℝ) ≤ (m : ℝ) * D
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hD.le
    · show (m : ℝ) * D ≤ ((Nat.mul m2 D : ℕ) : ℝ)
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) hD.le
  have hMlo : 0 < (Nat.mul mc D, Nat.mul m2 D).1 := by
    show 0 < Nat.mul mc D
    rw [Nat.mul_eq]; exact Nat.mul_pos (by omega) D_posN
  have hiM : Mem (1 / (m : ℝ)) (iinv (Nat.mul mc D, Nat.mul m2 D)) := mem_inv hmR hMlo hM
  obtain ⟨hg0, _, _⟩ := n0parts_mem hs hmR hS hM hiM
  have hg00 : 0 ≤ g0f m s := by unfold g0f; exact mul_nonneg (n0f_nonneg s hs) (by positivity)
  have hY := mem_mul (mul_nonneg hmR.le (by norm_num)) hg00 (mem_mul hmR.le (by norm_num) hM mem_HALF) hg0
  have e : (blockVal false cells S1 S2 mc m2).2.2.1 =
      (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1).1 := rfl
  rw [e]
  exact hY.1
noncomputable def fJ (x : ℝ) : ℝ := (x - 1 + Real.exp (-x)) / x ^ 2
lemma exp_mul_exp_neg (x : ℝ) : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
lemma gJ_nonpos (x : ℝ) (hx : 0 ≤ x) : 2 - x - (x + 2) * Real.exp (-x) ≤ 0 := by
  have hd : ∀ y : ℝ, HasDerivAt (fun x : ℝ => (2 - x) * Real.exp x - x - 2) ((-1) * Real.exp y + (2 - y) * Real.exp y - 1) y := by
    intro y
    have h1 : HasDerivAt (fun x : ℝ => 2 - x) (-1) y := (hasDerivAt_id' y).const_sub 2
    exact ((h1.mul (Real.hasDerivAt_exp y)).sub (hasDerivAt_id' y)).sub_const 2
  have hmono : AntitoneOn (fun x : ℝ => (2 - x) * Real.exp x - x - 2) (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun y _ => (hd y).continuousAt.continuousWithinAt
    · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
    · intro y _
      rw [(hd y).deriv]
      have he : 1 - y ≤ Real.exp (-y) := by have := Real.add_one_le_exp (-y); linarith
      have hpos := Real.exp_pos y
      have h2 : (1 - y) * Real.exp y ≤ Real.exp (-y) * Real.exp y := mul_le_mul_of_nonneg_right he hpos.le
      rw [mul_comm (Real.exp (-y)), exp_mul_exp_neg] at h2
      linarith
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [sub_zero, Real.exp_zero, mul_one] at h0
  have hE := Real.exp_pos (-x)
  have h3 : ((2 - x) * Real.exp x - x - 2) * Real.exp (-x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hE.le
  have e1 : ((2 - x) * Real.exp x - x - 2) * Real.exp (-x) = (2 - x) * (Real.exp x * Real.exp (-x)) - (x + 2) * Real.exp (-x) := by ring
  rw [e1, exp_mul_exp_neg] at h3
  linarith
lemma hasDerivAt_fJ (x : ℝ) (hx0 : x ≠ 0) :
    HasDerivAt fJ (((1 - Real.exp (-x)) * x ^ 2 - (x - 1 + Real.exp (-x)) * (2 * x)) / (x ^ 2) ^ 2) x := by
  have hN : HasDerivAt (fun x : ℝ => x - 1 + Real.exp (-x)) (1 + Real.exp (-x) * (-1)) x :=
    ((hasDerivAt_id' x).sub_const 1).add ((hasDerivAt_neg x).exp)
  have hN' : HasDerivAt (fun x : ℝ => x - 1 + Real.exp (-x)) (1 - Real.exp (-x)) x := hN.congr_deriv (by ring)
  have hD : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := (hasDerivAt_pow 2 x).congr_deriv (by norm_num)
  exact hN'.div hD (pow_ne_zero 2 hx0)
lemma fJ_antitone : AntitoneOn fJ (Set.Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · exact fun x hx => (hasDerivAt_fJ x (ne_of_gt hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact (hasDerivAt_fJ x (ne_of_gt hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hasDerivAt_fJ x (ne_of_gt hx)).deriv]
    have hg := gJ_nonpos x (le_of_lt hx)
    rw [div_nonpos_iff]; right
    refine ⟨?_, by positivity⟩
    have e : (1 - Real.exp (-x)) * x ^ 2 - (x - 1 + Real.exp (-x)) * (2 * x) = x * (2 - x - (x + 2) * Real.exp (-x)) := by ring
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hx) hg
lemma fJ_ge1 (x : ℝ) (hx : 0 < x) : (x - 1) / x ^ 2 ≤ fJ x := by
  unfold fJ
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [Real.exp_pos (-x)]
lemma Tn4_eq (x : ℝ) : Tn 4 x = 1 - x + x ^ 2 / 2 - x ^ 3 / 6 := by
  first
    | (simp only [Tn, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring)
    | (simp [Tn, Finset.sum_range_succ, Nat.factorial]; ring)
    | (norm_num [Tn, Finset.sum_range_succ, Nat.factorial]; ring)
lemma Tn3_eq (x : ℝ) : Tn 3 x = 1 - x + x ^ 2 / 2 := by
  first
    | (simp only [Tn, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring)
    | (simp [Tn, Finset.sum_range_succ, Nat.factorial]; ring)
    | (norm_num [Tn, Finset.sum_range_succ, Nat.factorial]; ring)
lemma exp_neg_ge3 (x : ℝ) (hx : 0 ≤ x) : 1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
  have h := alt_exp 4 x hx
  rw [Tn4_eq, show ((-1 : ℝ)) ^ 4 = 1 by norm_num, one_mul] at h
  linarith
lemma exp_neg_le2 (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h := alt_exp 3 x hx
  rw [Tn3_eq, show ((-1 : ℝ)) ^ 3 = -1 by norm_num] at h
  linarith
lemma fJ_ge2 (x : ℝ) (hx : 0 < x) : 1 / 2 - x / 6 ≤ fJ x := by
  have h := exp_neg_ge3 x hx.le
  unfold fJ
  rw [le_div_iff₀ (by positivity)]
  nlinarith [pow_pos hx 3]
lemma chi_le (τ y : ℝ) (hτ : 0 ≤ τ) (hy : 0 ≤ y) : (τ * y - 1 + Real.exp (-(τ * y))) / 2 ≤ τ ^ 2 * y ^ 2 / 4 := by
  have h := exp_neg_le2 (τ * y) (mul_nonneg hτ hy)
  nlinarith
lemma chid_le (τ y : ℝ) (hτ : 0 ≤ τ) (hy : 0 ≤ y) : (τ - τ * Real.exp (-(τ * y))) / 2 ≤ τ ^ 2 * y / 2 := by
  have h : 1 - τ * y ≤ Real.exp (-(τ * y)) := by have := Real.add_one_le_exp (-(τ * y)); linarith
  have : τ * (1 - τ * y) ≤ τ * Real.exp (-(τ * y)) := mul_le_mul_of_nonneg_left h hτ
  nlinarith
lemma chi_half (τ m : ℝ) (h : 0 < τ * m) :
    (τ * (m / 2) - 1 + Real.exp (-(τ * (m / 2)))) / 2 = τ ^ 2 * m ^ 2 / 8 * fJ (τ * m / 2) := by
  unfold fJ
  have hτ0 : τ ≠ 0 := left_ne_zero_of_mul h.ne'
  have hm0 : m ≠ 0 := right_ne_zero_of_mul h.ne'
  have e : τ * (m / 2) = τ * m / 2 := by ring
  rw [e]
  field_simp
  ring
lemma omexp_div_antitone (B : ℝ) (hB : 0 ≤ B) : AntitoneOn (fun τ : ℝ => (1 - Real.exp (-(τ * B))) / τ) (Set.Ioi 0) := by
  have hq : ∀ τ : ℝ, τ ≠ 0 → HasDerivAt (fun t : ℝ => (1 - Real.exp (-(t * B))) / t)
      ((-(Real.exp (-(τ * B)) * -(1 * B)) * τ - (1 - Real.exp (-(τ * B))) * 1) / τ ^ 2) τ := by
    intro τ hτ0
    have h1 : HasDerivAt (fun t : ℝ => -(t * B)) (-(1 * B)) τ := ((hasDerivAt_id' τ).mul_const B).neg
    have h3 : HasDerivAt (fun t : ℝ => 1 - Real.exp (-(t * B))) (-(Real.exp (-(τ * B)) * -(1 * B))) τ := h1.exp.const_sub 1
    exact h3.div (hasDerivAt_id' τ) hτ0
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · exact fun x hx => (hq x (ne_of_gt hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact (hq x (ne_of_gt hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hq x (ne_of_gt hx)).deriv]
    rw [div_nonpos_iff]; right
    refine ⟨?_, by positivity⟩
    have hxB : 0 ≤ x * B := mul_nonneg (le_of_lt hx) hB
    have he : 1 + x * B ≤ Real.exp (x * B) := by have := Real.add_one_le_exp (x * B); linarith
    have hE := Real.exp_pos (-(x * B))
    have h2 : (1 + x * B) * Real.exp (-(x * B)) ≤ Real.exp (x * B) * Real.exp (-(x * B)) := mul_le_mul_of_nonneg_right he hE.le
    rw [exp_mul_exp_neg] at h2
    nlinarith
noncomputable def Ah (u : ℝ) : ℝ := 1 / Real.sinh (u / 2)
noncomputable def Rh (m : ℕ) (k : ℕ) (u : ℝ) : ℝ := Real.sqrt (Ah u ^ 2 + ((k : ℝ) / m) ^ 2)
noncomputable def Yh (m : ℕ) (k : ℕ) (u : ℝ) : ℝ := (m : ℝ) / 2 *
  ((Real.sqrt (1 + Ah u ^ 2) - Rh m k u) * (1 + Ah u ^ 2 / (2 * (m : ℝ) * (Ah u ^ 2 + ((k : ℝ) / m) ^ 2))))
noncomputable def eh (m : ℕ) (k : ℕ) (u : ℝ) : ℝ := 2 / 25 / ((m : ℝ) * Rh m k u)
noncomputable def Jh (m : ℕ) (u : ℝ) : ℝ := ((m : ℝ) + 1) * (((m : ℝ) / 2) ^ 2 - Yh m 0 u ^ 2) -
  2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (2 * Yh m k u * eh m k u + eh m k u ^ 2)
lemma sinh_half_pos (u : ℝ) (hu : 0 < u) : 0 < Real.sinh (u / 2) := Real.sinh_pos_iff.mpr (by linarith)
lemma Yh_eq (m k : ℕ) (hm : 0 < m) (u : ℝ) (hu : 0 < u) : Yh m k u = Ytf m (Real.sinh (u / 2)) ((k : ℝ) / m) := by
  have hs := sinh_half_pos u hu
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← Y_eq (m : ℝ) (Real.sinh (u / 2)) ((k : ℝ) / m) hs hmR]
  rfl
lemma Yh0_eq (m : ℕ) (hm : 0 < m) (u : ℝ) (hu : 0 < u) : Yh m 0 u = (m : ℝ) * (1 / 2) * g0f m (Real.sinh (u / 2)) := by
  have hs := sinh_half_pos u hu
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← Y0_eq (m : ℝ) (Real.sinh (u / 2)) hs hmR]
  unfold Yh Rh Ah
  simp only [Nat.cast_zero, zero_div]
lemma eh_eq (m k : ℕ) (hm : 0 < m) (u : ℝ) (hu : 0 < u) : eh m k u = ef m (Real.sinh (u / 2)) ((k : ℝ) / m) := by
  have hs := sinh_half_pos u hu
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← e_eq (m : ℝ) (Real.sinh (u / 2)) ((k : ℝ) / m) hs hmR]
  rfl
lemma Jh_eq (m : ℕ) (hm : 0 < m) (u : ℝ) (hu : 0 < u) : Jh m u = Jf m (Real.sinh (u / 2)) := by
  unfold Jh Jf
  rw [Yh0_eq m hm u hu]
  have hs : ∀ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (2 * Yh m k u * eh m k u + eh m k u ^ 2) =
      ((m : ℝ) + 1 - k) * (2 * Ytf m (Real.sinh (u / 2)) ((k : ℝ) / m) * ef m (Real.sinh (u / 2)) ((k : ℝ) / m) +
        ef m (Real.sinh (u / 2)) ((k : ℝ) / m) ^ 2) := by
    intro k _; rw [Yh_eq m k hm u hu, eh_eq m k hm u hu]
  rw [Finset.sum_congr rfl hs]
def exAll (m : Nat) : Nat → List (Nat × Nat × Nat × Nat × Nat) → Bool
  | _, [] => true
  | j, c :: r => Nat.ble (Nat.mul c.1 m) (Nat.mul (Nat.add j 1) D) && Nat.ble (Nat.mul (Nat.add j 1) D) (Nat.mul c.2.1 m) &&
      Nat.beq c.2.2.1 0 && Nat.beq c.2.2.2.1 1 && Nat.beq c.2.2.2.2 0 && exAll m (Nat.add j 1) r
def gridEx (m : Nat) (cells : List (Nat × Nat × Nat × Nat × Nat)) : Bool := Nat.beq cells.length (Nat.sub m 1) && exAll m 0 cells
theorem abel_exact_sound (m : ℕ) (hm : 0 < m) (f : ℝ → ℝ) (F : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) :
    ∀ (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (j : ℕ), exAll m j cells = true → j + cells.length + 1 ≤ m →
      (∀ c ∈ cells, ∀ k ∈ Finset.Ico 1 m, (c.1 : ℝ) ≤ (k : ℝ) / m * D → (k : ℝ) / m * D ≤ c.2.1 → f ((k : ℝ) / m) ≤ ((F c : ℕ) : ℝ) / D) →
      ∑ k ∈ Finset.Ico (j + 1) (j + 1 + cells.length), f ((k : ℝ) / m) ≤ ((abelRev true cells (cells.map F)).2.2.1 : ℝ) / D := by
  have hD := D_pos
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  intro cells
  induction cells with
  | nil => intro j _ _ _; simp [abelRev]
  | cons c rest ih =>
    intro j hex hlen hcell
    have e : exAll m j (c :: rest) = (Nat.ble (Nat.mul c.1 m) (Nat.mul (Nat.add j 1) D) && Nat.ble (Nat.mul (Nat.add j 1) D) (Nat.mul c.2.1 m) &&
        Nat.beq c.2.2.1 0 && Nat.beq c.2.2.2.1 1 && Nat.beq c.2.2.2.2 0 && exAll m (Nat.add j 1) rest) := rfl
    rw [e] at hex
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.add_eq, Nat.mul_eq] at hex
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, _⟩, hp⟩, _⟩, hr⟩ := hex
    have ea : abelRev true (c :: rest) (F c :: rest.map F) =
        (F c, Nat.add (abelRev true rest (rest.map F)).2.1 (Nat.mul c.2.2.1 (F c)),
          Nat.add (abelRev true rest (rest.map F)).2.2.1 (Nat.mul c.2.2.2.1 (F c)),
          Nat.add (abelRev true rest (rest.map F)).2.2.2 (Nat.mul c.2.2.2.2 (F c))) := rfl
    rw [List.map_cons, ea]
    simp only [Nat.add_eq, Nat.mul_eq, hp, one_mul, Nat.cast_add]
    have hlen' : (j + 1) + rest.length + 1 ≤ m := by simp only [List.length_cons] at hlen; omega
    have IH := ih (j + 1) hr hlen' (fun c' hc' => hcell c' (List.mem_cons.mpr (Or.inr hc')))
    have hsplit : ∑ k ∈ Finset.Ico (j + 1) (j + 1 + (c :: rest).length), f ((k : ℝ) / m) =
        f (((j + 1 : ℕ) : ℝ) / m) + ∑ k ∈ Finset.Ico (j + 1 + 1) (j + 1 + 1 + rest.length), f ((k : ℝ) / m) := by
      rw [List.length_cons, show j + 1 + (rest.length + 1) = j + 1 + 1 + rest.length by omega,
        Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    rw [hsplit]
    have hk : j + 1 ∈ Finset.Ico 1 m := by simp only [List.length_cons] at hlen; rw [Finset.mem_Ico]; omega
    have hc1 : (c.1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / m * D := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hmR]
      have : ((c.1 * m : ℕ) : ℝ) ≤ (((j + 1) * D : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at this ⊢; linarith
    have hc2 : ((j + 1 : ℕ) : ℝ) / m * D ≤ c.2.1 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hmR]
      have : ((((j + 1) * D : ℕ)) : ℝ) ≤ ((c.2.1 * m : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at this ⊢; linarith
    have hf := hcell c (List.mem_cons.mpr (Or.inl rfl)) (j + 1) hk hc1 hc2
    have e2 : ((((abelRev true rest (List.map F rest)).2.2.1 : ℕ) : ℝ) + ((F c : ℕ) : ℝ)) / D =
        (((abelRev true rest (List.map F rest)).2.2.1 : ℕ) : ℝ) / D + ((F c : ℕ) : ℝ) / D := by ring
    rw [e2]
    linarith
theorem abel_exact_full (m : ℕ) (hm : 0 < m) (f : ℝ → ℝ) (F : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ))
    (hg : gridEx m cells = true)
    (hcell : ∀ c ∈ cells, ∀ k ∈ Finset.Ico 1 m, (c.1 : ℝ) ≤ (k : ℝ) / m * D → (k : ℝ) / m * D ≤ c.2.1 → f ((k : ℝ) / m) ≤ ((F c : ℕ) : ℝ) / D) :
    ∑ k ∈ Finset.Ico 1 m, f ((k : ℝ) / m) ≤ ((abelRev true cells (cells.map F)).2.2.1 : ℝ) / D := by
  unfold gridEx at hg
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.sub_eq] at hg
  obtain ⟨hl, hex⟩ := hg
  have h := abel_exact_sound m hm f F cells 0 hex (by omega) hcell
  have e : 0 + 1 + cells.length = m := by omega
  rw [e] at h
  simpa using h
theorem okII_real {p q m2 Sb J2c Fn Fd : ℕ} (hq : 0 < q) (hFd : 0 < Fd)
    (hok : 8 * m2 * Fd * (p * p * (m2 * Sb) + 24 * (q * q) * J2c) < 24 * (q * q) * D * (m2 + 1) * Fn)
    {τ m F : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ (p : ℝ) / q) (hm0 : 0 < m) (hm : m ≤ m2) (hF : (Fn : ℝ) / Fd ≤ F) :
    τ ^ 2 * m * Sb / (24 * D) + J2c / D < (1 + 1 / m) * F / 8 := by
  have hD := D_pos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hFdR : (0 : ℝ) < Fd := by exact_mod_cast hFd
  have hm2 : (0 : ℝ) < m2 := lt_of_lt_of_le hm0 hm
  have hokR : (8 : ℝ) * m2 * Fd * (p * p * (m2 * Sb) + 24 * (q * q) * J2c) < 24 * (q * q) * D * (m2 + 1) * Fn := by
    exact_mod_cast hok
  have hpq0 : (0 : ℝ) ≤ (p : ℝ) / q := le_trans hτ0 hτ
  have h1 : τ ^ 2 * m ≤ ((p : ℝ) / q) ^ 2 * m2 :=
    mul_le_mul (pow_le_pow_left₀ hτ0 hτ 2) hm hm0.le (sq_nonneg _)
  have h2 : τ ^ 2 * m * Sb / (24 * D) ≤ ((p : ℝ) / q) ^ 2 * m2 * Sb / (24 * D) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)) (by positivity)
  have eL : ((p : ℝ) / q) ^ 2 * m2 * Sb / (24 * D) + J2c / D =
      ((p : ℝ) * p * (m2 * Sb) + 24 * ((q : ℝ) * q) * J2c) / (24 * ((q : ℝ) * q) * D) := by
    first | (field_simp; ring) | field_simp
  have eR : (1 + 1 / (m2 : ℝ)) * ((Fn : ℝ) / Fd) / 8 = ((m2 : ℝ) + 1) * Fn / (8 * m2 * Fd) := by
    field_simp
  have key : ((p : ℝ) * p * (m2 * Sb) + 24 * ((q : ℝ) * q) * J2c) / (24 * ((q : ℝ) * q) * D) < ((m2 : ℝ) + 1) * Fn / (8 * m2 * Fd) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h3 : (1 + 1 / (m2 : ℝ)) * ((Fn : ℝ) / Fd) / 8 ≤ (1 + 1 / m) * F / 8 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply mul_le_mul _ hF (by positivity) (by positivity)
    have := one_div_le_one_div_of_le hm0 hm
    linarith
  linarith
theorem okI_real {p q m2 Sb Dn eb : ℕ} (hq : 0 < q) (hp : 0 < p) (hDn : 0 < Dn)
    (hok : 2 * p ^ 3 * (m2 * m2) * (Sb * D) < 24 * q ^ 3 * ((D - eb) * Dn)) (heb : eb < D)
    {τ m E : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ (p : ℝ) / q) (hm0 : 0 ≤ m) (hm : m ≤ m2) (hE : (D : ℝ) * E ≤ eb) :
    τ ^ 2 * m ^ 2 * Sb / (24 * D) < (1 - E) / (2 * ((p : ℝ) / q)) * Dn / D := by
  have hD := D_pos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hDnR : (0 : ℝ) < Dn := by exact_mod_cast hDn
  have hebR : (eb : ℝ) < D := by exact_mod_cast heb
  have hsub : ((D - eb : ℕ) : ℝ) = (D : ℝ) - eb := by rw [Nat.cast_sub heb.le]
  have hokR : (2 : ℝ) * p ^ 3 * (m2 * m2) * (Sb * D) < 24 * q ^ 3 * (((D : ℝ) - eb) * Dn) := by
    have := (show ((2 * p ^ 3 * (m2 * m2) * (Sb * D) : ℕ) : ℝ) < ((24 * q ^ 3 * ((D - eb) * Dn) : ℕ) : ℝ) by exact_mod_cast hok)
    push_cast [hsub] at this
    linarith
  have h1 : τ ^ 2 * m ^ 2 ≤ ((p : ℝ) / q) ^ 2 * (m2 : ℝ) ^ 2 :=
    mul_le_mul (pow_le_pow_left₀ hτ0 hτ 2) (pow_le_pow_left₀ hm0 hm 2) (sq_nonneg _) (sq_nonneg _)
  have h2 : τ ^ 2 * m ^ 2 * Sb / (24 * D) ≤ ((p : ℝ) / q) ^ 2 * (m2 : ℝ) ^ 2 * Sb / (24 * D) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)) (by positivity)
  have hE' : ((D : ℝ) - eb) / D ≤ 1 - E := by
    rw [div_le_iff₀ hD]; nlinarith
  have h3 : ((D : ℝ) - eb) / D / (2 * ((p : ℝ) / q)) * Dn / D ≤ (1 - E) / (2 * ((p : ℝ) / q)) * Dn / D := by
    apply div_le_div_of_nonneg_right _ hD.le
    apply mul_le_mul_of_nonneg_right _ hDnR.le
    exact div_le_div_of_nonneg_right hE' (by positivity)
  have key : ((p : ℝ) / q) ^ 2 * (m2 : ℝ) ^ 2 * Sb / (24 * D) < ((D : ℝ) - eb) / D / (2 * ((p : ℝ) / q)) * Dn / D := by
    have e1 : ((p : ℝ) / q) ^ 2 * (m2 : ℝ) ^ 2 * Sb / (24 * D) = (p : ℝ) ^ 2 * (m2 : ℝ) ^ 2 * Sb / (24 * q ^ 2 * D) := by
      field_simp
    have e2 : ((D : ℝ) - eb) / D / (2 * ((p : ℝ) / q)) * Dn / D = q * (((D : ℝ) - eb) * Dn) / (2 * p * D * D) := by
      field_simp
    rw [e1, e2, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith
noncomputable def Vnf (m s κ : ℝ) : ℝ := (1 - κ ^ 2) / (4 * ((s1f s + skf s κ) * skf s κ)) + 2 / 25 * (1 / m)
noncomputable def vsum (m s κ : ℝ) : ℝ := ((1 - κ) + 1 / m) * (Vnf m s κ * Vnf m s κ)
lemma mem_C4 : Mem 4 C4 := by have := mem_cq 4 1 (by norm_num); unfold C4; simpa using this
lemma Vnf_nonneg (m s κ : ℝ) (hm : 0 < m) (hκ : κ ^ 2 ≤ 1) : 0 ≤ Vnf m s κ := by
  unfold Vnf
  have h1 := s1f_pos s; have h2 := skf_pos s κ
  have : 0 ≤ (1 - κ ^ 2) / (4 * ((s1f s + skf s κ) * skf s κ)) := div_nonneg (by linarith) (by positivity)
  have : 0 ≤ 2 / 25 * (1 / m) := by positivity
  linarith
def ptVv (S1 S2 mc m2 : ℕ) (c : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  (imul (iadd (isub ONE (c.1, c.2.1)) (iinv (Nat.mul mc D, Nat.mul m2 D)))
    (imul (iadd (idiv (isub ONE (imul (c.1, c.2.1) (c.1, c.2.1)))
        (imul C4 (imul (iadd (isq (iadd ONE (imul (S1, S2) (S1, S2)))) (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1))))))
          (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1))))))))
        (imul C008 (iinv (Nat.mul mc D, Nat.mul m2 D))))
      (iadd (idiv (isub ONE (imul (c.1, c.2.1) (c.1, c.2.1)))
        (imul C4 (imul (iadd (isq (iadd ONE (imul (S1, S2) (S1, S2)))) (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1))))))
          (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1))))))))
        (imul C008 (iinv (Nat.mul mc D, Nat.mul m2 D)))))).2
lemma ptLists_Vv (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc m1 m2 : ℕ) :
    (ptLists cells S1 S2 mc m1 m2).map (fun y => y.1) = cells.map (ptVv S1 S2 mc m2) := by
  unfold ptLists
  simp only [List.map_map]
  rfl
lemma ptVv_ge {S1 S2 mc m2 : ℕ} {c : ℕ × ℕ × ℕ × ℕ × ℕ} {s κ m : ℝ} (hs : 0 ≤ s) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hm : 0 < m)
    (hS : Mem s (S1, S2)) (hK : Mem κ (c.1, c.2.1)) (hM : Mem m (Nat.mul mc D, Nat.mul m2 D)) (hMlo : 0 < (Nat.mul mc D, Nat.mul m2 D).1) :
    vsum m s κ * D ≤ (ptVv S1 S2 mc m2 c : ℝ) := by
  have hiM : Mem (1 / m) (iinv (Nat.mul mc D, Nat.mul m2 D)) := mem_inv hm hMlo hM
  have hκ2 : κ ^ 2 ≤ 1 := by nlinarith
  have hs2 : Mem (s ^ 2) (imul (S1, S2) (S1, S2)) := mem_sq hs hS
  have hk2 : Mem (κ ^ 2) (imul (c.1, c.2.1) (c.1, c.2.1)) := mem_sq hκ0 hK
  have hs1 : Mem (s1f s) (isq (iadd ONE (imul (S1, S2) (S1, S2)))) := by
    unfold s1f; exact mem_sqrt (by positivity) (mem_one_add hs2)
  have hsk : Mem (skf s κ) (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1))))) := by
    unfold skf; exact mem_sqrt (by positivity) (mem_one_add (mem_mul (by positivity) (by positivity) hs2 hk2))
  have hom : Mem (1 - κ ^ 2) (isub ONE (imul (c.1, c.2.1) (c.1, c.2.1))) := mem_sub' hκ2 mem_ONE hk2
  have h1 := s1f_pos s; have h2 := skf_pos s κ
  have hden : Mem (4 * ((s1f s + skf s κ) * skf s κ))
      (imul C4 (imul (iadd (isq (iadd ONE (imul (S1, S2) (S1, S2)))) (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1))))))
        (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1))))))) :=
    mem_mul (by norm_num) (by positivity) mem_C4 (mem_mul (by positivity) h2.le (mem_add hs1 hsk) hsk)
  have hdlo : 0 < (imul C4 (imul (iadd (isq (iadd ONE (imul (S1, S2) (S1, S2)))) (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1))))))
        (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1))))))).1 := by
    have hC4 : D ≤ C4.1 := by decide
    have ha : D ≤ (iadd (isq (iadd ONE (imul (S1, S2) (S1, S2)))) (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1)))))).1 :=
      le_trans (D_le_isq_one_add _) (Nat.le_add_right _ _)
    exact lt_of_lt_of_le D_posN (imul_lo_ge _ _ hC4 (imul_lo_ge _ _ ha (D_le_isq_one_add _)))
  have hq := mem_div (by linarith) (by positivity) hdlo hom hden
  have hVn : Mem (Vnf m s κ) (iadd (idiv (isub ONE (imul (c.1, c.2.1) (c.1, c.2.1)))
        (imul C4 (imul (iadd (isq (iadd ONE (imul (S1, S2) (S1, S2)))) (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1))))))
          (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1))))))))
        (imul C008 (iinv (Nat.mul mc D, Nat.mul m2 D)))) :=
    mem_add hq (mem_mul (by norm_num) (div_pos one_pos hm).le mem_C008 hiM)
  have hV0 := Vnf_nonneg m s κ hm hκ2
  have hW : Mem ((1 - κ) + 1 / m) (iadd (isub ONE (c.1, c.2.1)) (iinv (Nat.mul mc D, Nat.mul m2 D))) := mem_add (mem_sub' hκ1 mem_ONE hK) hiM
  have hW0 : 0 ≤ (1 - κ) + 1 / m := by have := (div_pos one_pos hm).le; linarith
  have h := mem_mul hW0 (mul_nonneg hV0 hV0) hW (mem_mul hV0 hV0 hVn hVn)
  exact h.2
theorem pointSa_sound (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc m1 m2 m : ℕ) (hmc : 1 ≤ mc) (hlo : mc ≤ m) (hhi : m ≤ m2)
    (s : ℝ) (hs : 0 ≤ s) (hS : Mem s (S1, S2)) (hg : gridOK1 m2 cells = true) :
    ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ((m : ℝ) * Vnf m s ((k : ℝ) / m)) ^ 2 ≤
      (m : ℝ) ^ 4 * (saOf false cells ((ptLists cells S1 S2 mc m1 m2).map (fun y => y.1)) mc : ℝ) / D := by
  have hD := D_pos
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hM : Mem (m : ℝ) (Nat.mul mc D, Nat.mul m2 D) := by
    refine ⟨?_, ?_⟩
    · show ((Nat.mul mc D : ℕ) : ℝ) ≤ (m : ℝ) * D
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hD.le
    · show (m : ℝ) * D ≤ ((Nat.mul m2 D : ℕ) : ℝ)
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) hD.le
  have hMlo : 0 < (Nat.mul mc D, Nat.mul m2 D).1 := by
    show 0 < Nat.mul mc D
    rw [Nat.mul_eq]; exact Nat.mul_pos (by omega) D_posN
  rw [ptLists_Vv]
  have hcell : ∀ c ∈ cells, ∀ k ∈ Finset.Ico 1 m, (c.1 : ℝ) ≤ (k : ℝ) / m * D → (k : ℝ) / m * D ≤ c.2.1 →
      vsum m s ((k : ℝ) / m) ≤ ((ptVv S1 S2 mc m2 c : ℕ) : ℝ) / D := by
    intro c _ k hk h1 h2
    rw [Finset.mem_Ico] at hk
    have hκ0 : (0 : ℝ) ≤ (k : ℝ) / m := by positivity
    have hκ1 : (k : ℝ) / m ≤ 1 := by rw [div_le_one hmR]; exact_mod_cast hk.2.le
    have h := ptVv_ge (c := c) hs hκ0 hκ1 hmR hS ⟨h1, h2⟩ hM hMlo
    rw [le_div_iff₀ hD]; exact h
  have hgs : gstep m2 cells 0 0 0 = true := by
    unfold gridOK1 at hg; simp only [Bool.and_eq_true] at hg; exact hg.2
  have hhead0 : (cells.headD zD).1 = 0 := by
    unfold gridOK1 at hg; simp only [Bool.and_eq_true, Nat.beq_eq] at hg; exact hg.1
  have hOK := gstep_sound m m2 hm hhi (vsum m s) (ptVv S1 S2 mc m2) cells 0 0 0 hgs hcell
  have hG0 : ((0 : ℕ) : ℝ) * m / D + ((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = 0 := by simp
  rw [hG0] at hOK
  have hab := abel_sound m hm (vsum m s) cells (cells.map (ptVv S1 S2 mc m2)) 0 hOK
  rw [hhead0] at hab
  have hall : (Finset.Ico 1 m).filter (fun k : ℕ => ((0 : ℕ) : ℝ) ≤ (k : ℝ) / m * D) = Finset.Ico 1 m := by
    apply Finset.filter_true_of_mem; intro k _; push_cast; positivity
  have hc0 : cntF m ((0 : ℕ) : ℝ) = 0 := by
    unfold cntF
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_false_of_mem
    intro k _; push_cast; push_neg; positivity
  rw [hall, hc0] at hab
  simp only [Nat.cast_zero, sub_zero, zero_mul, zero_div, add_zero] at hab
  have hP := abel_fst_ge cells (cells.map (ptVv S1 S2 mc m2))
  set A : ℕ := (abelRev false cells (cells.map (ptVv S1 S2 mc m2))).2.1 with hA
  set Qp : ℕ := (abelRev false cells (cells.map (ptVv S1 S2 mc m2))).2.2.1 with hQp
  set Qn : ℕ := (abelRev false cells (cells.map (ptVv S1 S2 mc m2))).2.2.2 with hQn
  set P : ℕ := (abel false cells (cells.map (ptVv S1 S2 mc m2))).1 with hPdef
  have hsum : ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ((m : ℝ) * Vnf m s ((k : ℝ) / m)) ^ 2 =
      (m : ℝ) ^ 3 * ∑ k ∈ Finset.Ico 1 m, vsum m s ((k : ℝ) / m) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    unfold vsum
    have hm0 : (m : ℝ) ≠ 0 := hmR.ne'
    first | (field_simp; ring) | field_simp | ring
  rw [hsum]
  have esa : saOf false cells (cells.map (ptVv S1 S2 mc m2)) mc = Nat.add P (cdiv (Nat.sub Qp Qn) mc) := rfl
  rw [esa, Nat.add_eq, Nat.sub_eq, Nat.cast_add]
  have hc : ((Qp : ℝ) - Qn) / m ≤ (cdiv (Qp - Qn) mc : ℝ) := by
    rcases le_total Qn Qp with hq | hq
    · have h1 := le_cdiv (Qp - Qn) mc (by omega)
      have hQ : ((Qp - Qn : ℕ) : ℝ) = (Qp : ℝ) - Qn := by rw [Nat.cast_sub hq]
      rw [hQ] at h1
      have hQ0 : (0 : ℝ) ≤ (Qp : ℝ) - Qn := by rw [← hQ]; exact Nat.cast_nonneg _
      have h2 : ((Qp : ℝ) - Qn) / m ≤ ((Qp : ℝ) - Qn) / mc :=
        div_le_div_of_nonneg_left hQ0 (by exact_mod_cast (show 0 < mc by omega)) (by exact_mod_cast hlo)
      linarith
    · have : ((Qp : ℝ) - Qn) / m ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by have : (Qp : ℝ) ≤ Qn := (by exact_mod_cast hq); linarith) hmR.le
      linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (cdiv (Qp - Qn) mc : ℝ))]
  have key : (m : ℝ) * A / D + Qp - Qn ≤ (m : ℝ) * ((P : ℝ) + (cdiv (Qp - Qn) mc : ℝ)) := by
    have h1 : (m : ℝ) * A / D ≤ (m : ℝ) * P := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hP hmR.le
    have h2 : ((Qp : ℝ) - Qn) ≤ (m : ℝ) * (cdiv (Qp - Qn) mc : ℝ) := by
      rw [div_le_iff₀ hmR] at hc; linarith
    nlinarith
  have hm3 : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
  calc (m : ℝ) ^ 3 * ∑ k ∈ Finset.Ico 1 m, vsum m s ((k : ℝ) / m) ≤ (m : ℝ) ^ 3 * (((m : ℝ) * A / D + Qp - Qn) / D) :=
        mul_le_mul_of_nonneg_left hab hm3
    _ ≤ (m : ℝ) ^ 3 * ((m : ℝ) * ((P : ℝ) + (cdiv (Qp - Qn) mc : ℝ)) / D) := by
        apply mul_le_mul_of_nonneg_left _ hm3
        exact div_le_div_of_nonneg_right key hD.le
    _ = (m : ℝ) ^ 4 * ((P : ℝ) + (cdiv (Qp - Qn) mc : ℝ)) / D := by ring
lemma chi_tangent (τ x y : ℝ) :
    (τ - τ * Real.exp (-(τ * y))) / 2 * (x - y) ≤ (τ * x - 1 + Real.exp (-(τ * x))) / 2 - (τ * y - 1 + Real.exp (-(τ * y))) / 2 := by
  have h1 : 1 + (-(τ * (x - y))) ≤ Real.exp (-(τ * (x - y))) := by
    have := Real.add_one_le_exp (-(τ * (x - y))); linarith
  have hA := Real.exp_pos (-(τ * y))
  have h2 : Real.exp (-(τ * x)) = Real.exp (-(τ * y)) * Real.exp (-(τ * (x - y))) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (-(τ * y)) * (1 + (-(τ * (x - y)))) ≤ Real.exp (-(τ * y)) * Real.exp (-(τ * (x - y))) :=
    mul_le_mul_of_nonneg_left h1 hA.le
  rw [h2]
  nlinarith
lemma chid_ratio (τ Y e : ℝ) (hτ : 0 ≤ τ) (hY : 0 < Y) (he : 0 ≤ e) :
    Y * (1 - Real.exp (-(τ * (Y + e)))) ≤ (Y + e) * (1 - Real.exp (-(τ * Y))) := by
  set A := Real.exp (-(τ * Y)) with hAdef
  set B := Real.exp (-(τ * e)) with hBdef
  have hA := Real.exp_pos (-(τ * Y))
  have hAB : Real.exp (-(τ * (Y + e))) = A * B := by rw [hAdef, hBdef, ← Real.exp_add]; ring_nf
  have hB1 : 1 - B ≤ τ * e := by have := Real.add_one_le_exp (-(τ * e)); rw [hBdef]; linarith
  have hEA : A * Real.exp (τ * Y) = 1 := by rw [hAdef, ← Real.exp_add]; simp
  have hA1 : A * (τ * Y) ≤ 1 - A := by
    have := Real.add_one_le_exp (τ * Y)
    have := mul_le_mul_of_nonneg_left this hA.le
    nlinarith
  rw [hAB]
  have k1 : e * (A * (τ * Y)) ≤ e * (1 - A) := mul_le_mul_of_nonneg_left hA1 he
  have k2 : Y * A * (1 - B) ≤ Y * A * (τ * e) := mul_le_mul_of_nonneg_left hB1 (by positivity)
  nlinarith
lemma cosh_le_ratio (τ X M : ℝ) :
    Real.cosh (τ * X) ≤ Real.cosh (τ * M) * (Real.exp (-(τ * (M - X))) * (1 + Real.exp (-(2 * τ * X)))) := by
  have hcM : Real.cosh (τ * M) * Real.exp (-(τ * M)) = (1 + Real.exp (-(2 * τ * M))) / 2 := by
    rw [Real.cosh_eq]
    have e1 : Real.exp (τ * M) * Real.exp (-(τ * M)) = 1 := by rw [← Real.exp_add]; simp
    have e2 : Real.exp (-(τ * M)) * Real.exp (-(τ * M)) = Real.exp (-(2 * τ * M)) := by rw [← Real.exp_add]; ring_nf
    linear_combination (1 / 2 : ℝ) * e1 + (1 / 2 : ℝ) * e2
  have hR : Real.cosh (τ * M) * (Real.exp (-(τ * (M - X))) * (1 + Real.exp (-(2 * τ * X)))) =
      (Real.cosh (τ * M) * Real.exp (-(τ * M))) * (2 * Real.cosh (τ * X)) := by
    rw [Real.cosh_eq (τ * X)]
    have e3 : Real.exp (-(τ * (M - X))) = Real.exp (-(τ * M)) * Real.exp (τ * X) := by rw [← Real.exp_add]; ring_nf
    have e4 : Real.exp (τ * X) * Real.exp (-(2 * τ * X)) = Real.exp (-(τ * X)) := by rw [← Real.exp_add]; ring_nf
    rw [e3]
    linear_combination (Real.cosh (τ * M) * Real.exp (-(τ * M))) * e4
  rw [hR, hcM]
  have h0 : 0 ≤ Real.exp (-(2 * τ * M)) := (Real.exp_pos _).le
  have hc : 0 ≤ Real.cosh (τ * X) := (Real.cosh_pos _).le
  nlinarith
lemma two_le_cosh_mul (x : ℝ) : 2 ≤ Real.cosh x * (4 * Real.exp (-x)) := by
  rw [Real.cosh_eq]
  have e1 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have h2 : 0 ≤ Real.exp (-x) * Real.exp (-x) := by positivity
  nlinarith
lemma nf_le (s κ : ℝ) (hs : 0 ≤ s) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) : nf s κ ≤ 1 - κ := by
  unfold nf
  have h1 := s1f_pos s; have h2 := skf_pos s κ
  rw [div_le_iff₀ (by positivity)]
  have hs1 : s ≤ s1f s := by
    unfold s1f; calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs).symm
      _ ≤ Real.sqrt (1 + s ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hsk : s * κ ≤ skf s κ := by
    unfold skf; calc s * κ = Real.sqrt ((s * κ) ^ 2) := (Real.sqrt_sq (mul_nonneg hs hκ0)).symm
      _ ≤ Real.sqrt (1 + s ^ 2 * κ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have hk : 0 ≤ 1 - κ := by linarith
  have : s * (1 + κ) ≤ s1f s + skf s κ := by nlinarith
  nlinarith
lemma isk2f_le_one (s κ : ℝ) : isk2f s κ ≤ 1 := by
  unfold isk2f
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg s, sq_nonneg κ, mul_nonneg (sq_nonneg s) (sq_nonneg κ)]
lemma X_le_half (m k : ℕ) (hk1 : 1 ≤ k) (hkm : k < m) (s : ℝ) (hs : 0 ≤ s) :
    Ytf m s ((k : ℝ) / m) + ef m s ((k : ℝ) / m) ≤ (m : ℝ) / 2 - 1 / 8 := by
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkm' : (k : ℝ) + 1 ≤ m := by exact_mod_cast hkm
  set κ : ℝ := (k : ℝ) / m with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hκ1 : κ ≤ 1 := by rw [hκ, div_le_one hmR]; linarith
  have hn := nf_le s κ hs hκ0 hκ1
  have hn0 : 0 ≤ nf s κ := nf_nonneg s κ hs (by nlinarith)
  have hi := isk2f_le_one s κ
  have hi0 : 0 ≤ isk2f s κ := by unfold isk2f; positivity
  have hY : Ytf m s κ ≤ (1 - κ) * ((m : ℝ) / 2 + 1 / 4) := by
    unfold Ytf
    have h1 : (m : ℝ) * (1 / 2) + isk2f s κ * (1 / 4) ≤ (m : ℝ) / 2 + 1 / 4 := by linarith
    have h2 : 0 ≤ (m : ℝ) * (1 / 2) + isk2f s κ * (1 / 4) := by positivity
    calc nf s κ * ((m : ℝ) * (1 / 2) + isk2f s κ * (1 / 4)) ≤ (1 - κ) * ((m : ℝ) * (1 / 2) + isk2f s κ * (1 / 4)) :=
          mul_le_mul_of_nonneg_right hn h2
      _ ≤ (1 - κ) * ((m : ℝ) / 2 + 1 / 4) := mul_le_mul_of_nonneg_left h1 (by linarith)
  have hYk : (1 - κ) * ((m : ℝ) / 2 + 1 / 4) ≤ (m : ℝ) / 2 - 1 / 4 := by
    rw [hκ]
    have e : (1 - (k : ℝ) / m) * ((m : ℝ) / 2 + 1 / 4) = ((m : ℝ) - k) / 2 + ((m : ℝ) - k) / (4 * m) := by
      first | (field_simp; ring) | field_simp
    rw [e]
    have h3 : ((m : ℝ) - k) / (4 * m) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have he : ef m s κ ≤ 1 / 8 := by
    unfold ef iRf
    have h2 := skf_pos s κ
    have hsk : s * κ ≤ skf s κ := by
      unfold skf; calc s * κ = Real.sqrt ((s * κ) ^ 2) := (Real.sqrt_sq (mul_nonneg hs hκ0)).symm
        _ ≤ Real.sqrt (1 + s ^ 2 * κ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    have h4 : s / skf s κ * (1 / (m : ℝ)) ≤ 1 / k := by
      rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have : s * k = s * κ * m := by rw [hκ]; field_simp
      rw [this]
      nlinarith
    have h5 : (1 : ℝ) / k ≤ 1 := by rw [div_le_one (by positivity)]; exact hkR
    nlinarith
  linarith
def Up (x : ℝ) (a : I) : Prop := x * D ≤ a.2
lemma up_of_mem {x : ℝ} {a : I} (h : Mem x a) : Up x a := h.2
lemma lo_of_mem {x : ℝ} {a : I} (h : Mem x a) : Lo x a := h.1
lemma up_add {x y : ℝ} {a b : I} (hx : Up x a) (hy : Up y b) : Up (x + y) (iadd a b) := by
  unfold Up at *; simp only [iadd, Nat.add_eq, Nat.cast_add]; linarith
lemma up_mul {x y : ℝ} {a b : I} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : Up x a) (hy : Up y b) : Up (x * y) (imul a b) := by
  unfold Up at *
  have hD := D_pos
  have hxD : 0 ≤ x * D := mul_nonneg hx0 hD.le
  have hyD : 0 ≤ y * D := mul_nonneg hy0 hD.le
  have e : x * D * (y * D) / D = x * y * D := by rw [div_eq_iff hD.ne']; ring
  simp only [imul, Nat.mul_eq, Nat.add_eq]
  calc x * y * D = x * D * (y * D) / D := e.symm
    _ ≤ (a.2 : ℝ) * b.2 / D := by
        rw [div_le_div_iff_of_pos_right hD]
        exact mul_le_mul hx hy hyD (le_trans hxD hx)
    _ = ((a.2 * b.2 : ℕ) : ℝ) / D := by push_cast; ring
    _ ≤ _ := le_ceil_divD _
lemma up_sub {x y : ℝ} {a b : I} (hx : Up x a) (hy : Lo y b) : Up (x - y) (isub a b) := by
  unfold Up Lo at *
  have hD := D_pos
  simp only [isub, Nat.sub_eq]
  rcases le_total b.1 a.2 with h | h
  · rw [Nat.cast_sub h, sub_mul]; linarith
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    have : (a.2 : ℝ) ≤ b.1 := by exact_mod_cast h
    nlinarith
lemma lo_sub {x y : ℝ} {a b : I} (hxy : y ≤ x) (hx : Lo x a) (hy : Up y b) : Lo (x - y) (isub a b) := by
  unfold Up Lo at *
  have hD := D_pos
  simp only [isub, Nat.sub_eq]
  rcases le_total b.2 a.1 with h | h
  · rw [Nat.cast_sub h, sub_mul]; linarith
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    exact mul_nonneg (by linarith) hD.le
lemma lo_div {x y : ℝ} {a b : I} (hx0 : 0 ≤ x) (hy0 : 0 < y) (hx : Lo x a) (hy : Up y b) : Lo (x / y) (idiv a b) := by
  unfold Up Lo at *
  have hD := D_pos
  simp only [idiv, Nat.mul_eq]
  have hb2 : (0 : ℝ) < b.2 := lt_of_lt_of_le (mul_pos hy0 hD) hy
  calc ((a.1 * D / b.2 : ℕ) : ℝ) ≤ ((a.1 * D : ℕ) : ℝ) / b.2 := Nat.cast_div_le
    _ = (a.1 : ℝ) * D / b.2 := by push_cast; ring
    _ ≤ x / y * D := by
        rw [div_le_iff₀ hb2]
        have hq : 0 ≤ x / y * D := mul_nonneg (div_nonneg hx0 hy0.le) hD.le
        have hy0' : y ≠ 0 := hy0.ne'
        calc (a.1 : ℝ) * D ≤ x * D * D := mul_le_mul_of_nonneg_right hx hD.le
          _ = x / y * D * (y * D) := by field_simp
          _ ≤ x / y * D * b.2 := mul_le_mul_of_nonneg_left hy hq
lemma expnegUp_ub (z : ℕ) (x : ℝ) (hz : (z : ℝ) ≤ x * D) : Up (Real.exp (-x)) (expnegUp z, expnegUp z) := by
  have hD := D_pos
  have h := expnegUp_ge z
  have h1 : (z : ℝ) / D ≤ x := by rw [div_le_iff₀ hD]; exact hz
  have h2 : Real.exp (-x) ≤ Real.exp (-((z : ℝ) / D)) := Real.exp_le_exp.mpr (by linarith)
  show Real.exp (-x) * D ≤ (expnegUp z : ℝ)
  nlinarith [Real.exp_pos (-x)]
noncomputable def ddsum (m s κ τ : ℝ) : ℝ :=
  2 * (1 - κ * (m / (m + 1))) * (Real.exp (-(τ * (m * (1 / 2) * (1 - nf s κ) - nf s κ * (isk2f s κ * (1 / 4)) - ef m s κ))) *
    (1 + Real.exp (-(2 * τ * (Ytf m s κ + ef m s κ)))))
lemma up_ONE : Up 1 ONE := by unfold Up ONE; simp
lemma lo_ONE : Lo 1 ONE := by unfold Lo ONE; simp
def ddU (S1 S2 mc m2 tp tq : ℕ) (c : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  (imul (imul C2 (isub ONE (imul (c.1, c.2.1) (idiv (Nat.mul mc D, Nat.mul m2 D) (iadd (Nat.mul mc D, Nat.mul m2 D) ONE)))))
    (imul (expnegUp (imul (cq tp tq) (isub (isub (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF)
        (isub ONE (prof2 (S1, S2) (c.1, c.2.1) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D)) (hoist (S1, S2))).1))
          (imul (prof2 (S1, S2) (c.1, c.2.1) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D)) (hoist (S1, S2))).1
            (imul (prof2 (S1, S2) (c.1, c.2.1) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D)) (hoist (S1, S2))).2.2.1 QUARTER)))
          (prof2 (S1, S2) (c.1, c.2.1) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D)) (hoist (S1, S2))).2.2.2.2.1)).1,
      expnegUp (imul (cq tp tq) (isub (isub (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF)
        (isub ONE (prof2 (S1, S2) (c.1, c.2.1) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D)) (hoist (S1, S2))).1))
          (imul (prof2 (S1, S2) (c.1, c.2.1) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D)) (hoist (S1, S2))).1
            (imul (prof2 (S1, S2) (c.1, c.2.1) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D)) (hoist (S1, S2))).2.2.1 QUARTER)))
          (prof2 (S1, S2) (c.1, c.2.1) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D)) (hoist (S1, S2))).2.2.2.2.1)).1)
      (iadd ONE (expnegUp (imul (imul C2 (cq tp tq)) (iadd (prof2 (S1, S2) (c.1, c.2.1) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D)) (hoist (S1, S2))).2.2.2.1
          (prof2 (S1, S2) (c.1, c.2.1) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D)) (hoist (S1, S2))).2.2.2.2.1)).1,
        expnegUp (imul (imul C2 (cq tp tq)) (iadd (prof2 (S1, S2) (c.1, c.2.1) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D)) (hoist (S1, S2))).2.2.2.1
          (prof2 (S1, S2) (c.1, c.2.1) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D)) (hoist (S1, S2))).2.2.2.2.1)).1)))).2
lemma ddU_ge {S1 S2 mc m2 tp tq : ℕ} {c : ℕ × ℕ × ℕ × ℕ × ℕ} (m k : ℕ) (hk1 : 1 ≤ k) (hkm : k < m) (htq : 0 < tq)
    {s : ℝ} (hs : 0 ≤ s) (hS : Mem s (S1, S2)) (hK : Mem ((k : ℝ) / m) (c.1, c.2.1))
    (hM : Mem (m : ℝ) (Nat.mul mc D, Nat.mul m2 D)) (hMlo : 0 < (Nat.mul mc D, Nat.mul m2 D).1) :
    ddsum m s ((k : ℝ) / m) ((tp : ℝ) / tq) * D ≤ (ddU S1 S2 mc m2 tp tq c : ℝ) := by
  have hD := D_pos
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set κ : ℝ := (k : ℝ) / m with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hκ1 : κ ≤ 1 := by rw [hκ, div_le_one hmR]; exact_mod_cast hkm.le
  have hκ2 : κ ^ 2 ≤ 1 := by nlinarith
  have hiM : Mem (1 / (m : ℝ)) (iinv (Nat.mul mc D, Nat.mul m2 D)) := mem_inv hmR hMlo hM
  have hH := hoist_ok hs hS
  obtain ⟨hn, _, hisk, hY, he⟩ := prof2_mem hs hκ0 hκ1 hmR hS hK hM hiM hH
  set τ : ℝ := (tp : ℝ) / tq with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hT : Mem τ (cq tp tq) := mem_cq tp tq htq
  have hn0 := nf_nonneg s κ hs hκ2
  have hn1 : nf s κ ≤ 1 := le_trans (nf_le s κ hs hκ0 hκ1) (by linarith)
  have hi0 : 0 ≤ isk2f s κ := by unfold isk2f; positivity
  have he0 := ef_nonneg m s κ hmR hs
  have hY0 := Ytf_nonneg m s κ hmR hs hκ2
  have hX := X_le_half m k hk1 hkm s hs
  have eG : (m : ℝ) * (1 / 2) * (1 - nf s κ) - nf s κ * (isk2f s κ * (1 / 4)) - ef m s κ = (m : ℝ) / 2 - (Ytf m s κ + ef m s κ) := by
    unfold Ytf; ring
  have hG : 1 / 8 ≤ (m : ℝ) * (1 / 2) * (1 - nf s κ) - nf s κ * (isk2f s κ * (1 / 4)) - ef m s κ := by rw [eG]; linarith
  have hA : Lo ((m : ℝ) * (1 / 2) * (1 - nf s κ)) (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF)
      (isub ONE (prof2 (S1, S2) (c.1, c.2.1) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D)) (hoist (S1, S2))).1)) :=
    lo_mul (by positivity) (by linarith) (lo_mul hmR.le (by norm_num) (lo_of_mem hM) (lo_of_mem mem_HALF))
      (lo_sub hn1 lo_ONE (up_of_mem hn))
  have hB : Up (nf s κ * (isk2f s κ * (1 / 4))) (imul (prof2 (S1, S2) (c.1, c.2.1) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D)) (hoist (S1, S2))).1
      (imul (prof2 (S1, S2) (c.1, c.2.1) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D)) (hoist (S1, S2))).2.2.1 QUARTER)) :=
    up_mul hn0 (by positivity) (up_of_mem hn) (up_mul hi0 (by norm_num) (up_of_mem hisk) (up_of_mem mem_QUARTER))
  have hAB := lo_sub (by linarith) hA hB
  have hGp := lo_sub (by linarith) hAB (up_of_mem he)
  have hE1 := expnegUp_ub _ (τ * ((m : ℝ) * (1 / 2) * (1 - nf s κ) - nf s κ * (isk2f s κ * (1 / 4)) - ef m s κ))
    (lo_mul hτ0 (by linarith) (lo_of_mem hT) hGp)
  have hXlo : Lo (Ytf m s κ + ef m s κ) (iadd (prof2 (S1, S2) (c.1, c.2.1) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D)) (hoist (S1, S2))).2.2.2.1
      (prof2 (S1, S2) (c.1, c.2.1) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D)) (hoist (S1, S2))).2.2.2.2.1) :=
    lo_add (lo_of_mem hY) (lo_of_mem he)
  have hE2 := expnegUp_ub _ (2 * τ * (Ytf m s κ + ef m s κ))
    (lo_mul (by positivity) (by linarith) (lo_mul (by norm_num) hτ0 (lo_of_mem mem_C2) (lo_of_mem hT)) hXlo)
  have hmm : Lo ((m : ℝ) / ((m : ℝ) + 1)) (idiv (Nat.mul mc D, Nat.mul m2 D) (iadd (Nat.mul mc D, Nat.mul m2 D) ONE)) :=
    lo_div hmR.le (by positivity) (lo_of_mem hM) (up_add (up_of_mem hM) up_ONE)
  have hW2 : Up (1 - κ * ((m : ℝ) / ((m : ℝ) + 1)))
      (isub ONE (imul (c.1, c.2.1) (idiv (Nat.mul mc D, Nat.mul m2 D) (iadd (Nat.mul mc D, Nat.mul m2 D) ONE)))) :=
    up_sub up_ONE (lo_mul hκ0 (by positivity) (lo_of_mem hK) hmm)
  have hW20 : 0 ≤ 1 - κ * ((m : ℝ) / ((m : ℝ) + 1)) := by
    have : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith
  have hE10 := (Real.exp_pos (-(τ * ((m : ℝ) * (1 / 2) * (1 - nf s κ) - nf s κ * (isk2f s κ * (1 / 4)) - ef m s κ)))).le
  have hE20 := (Real.exp_pos (-(2 * τ * (Ytf m s κ + ef m s κ)))).le
  have h1 := up_mul (by norm_num) hW20 (up_of_mem mem_C2) hW2
  have h2 := up_mul hE10 (by linarith) hE1 (up_add up_ONE hE2)
  have h := up_mul (mul_nonneg (by norm_num) hW20) (by positivity) h1 h2
  exact h
lemma ddOK_eq (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc m2 tp tq : ℕ) :
    ddOK false cells S1 S2 mc m2 tp tq =
      Nat.blt (Nat.add (Nat.add (Nat.mul (abel false cells (cells.map (ddU S1 S2 mc m2 tp tq))).1 m2)
          (abel false cells (cells.map (ddU S1 S2 mc m2 tp tq))).2.1)
        (cdiv (Nat.mul 4 (expnegUp (imul (cq tp tq) (imul (Nat.mul mc D, Nat.mul mc D) HALF)).1)) (Nat.add mc 1)))
        (Nat.add D (abel false cells (cells.map (ddU S1 S2 mc m2 tp tq))).2.2) := rfl
lemma ddsum_anti (m k : ℕ) (hk1 : 1 ≤ k) (hkm : k < m) (s : ℝ) (hs : 0 ≤ s) {τ τ' : ℝ} (hτ : τ' ≤ τ) :
    ddsum m s ((k : ℝ) / m) τ ≤ ddsum m s ((k : ℝ) / m) τ' := by
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set κ : ℝ := (k : ℝ) / m with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hκ1 : κ ≤ 1 := by rw [hκ, div_le_one hmR]; exact_mod_cast hkm.le
  have hκ2 : κ ^ 2 ≤ 1 := by nlinarith
  have hX := X_le_half m k hk1 hkm s hs
  have eG : (m : ℝ) * (1 / 2) * (1 - nf s κ) - nf s κ * (isk2f s κ * (1 / 4)) - ef m s κ = (m : ℝ) / 2 - (Ytf m s κ + ef m s κ) := by
    unfold Ytf; ring
  have hG : 0 ≤ (m : ℝ) * (1 / 2) * (1 - nf s κ) - nf s κ * (isk2f s κ * (1 / 4)) - ef m s κ := by rw [eG]; linarith
  have hX0 : 0 ≤ Ytf m s κ + ef m s κ := add_nonneg (Ytf_nonneg m s κ hmR hs hκ2) (ef_nonneg m s κ hmR hs)
  have hW : 0 ≤ 1 - κ * ((m : ℝ) / ((m : ℝ) + 1)) := by
    have : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith
  unfold ddsum
  have h1 : Real.exp (-(τ * ((m : ℝ) * (1 / 2) * (1 - nf s κ) - nf s κ * (isk2f s κ * (1 / 4)) - ef m s κ))) ≤
      Real.exp (-(τ' * ((m : ℝ) * (1 / 2) * (1 - nf s κ) - nf s κ * (isk2f s κ * (1 / 4)) - ef m s κ))) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h2 : Real.exp (-(2 * τ * (Ytf m s κ + ef m s κ))) ≤ Real.exp (-(2 * τ' * (Ytf m s κ + ef m s κ))) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hp := Real.exp_pos (-(τ' * ((m : ℝ) * (1 / 2) * (1 - nf s κ) - nf s κ * (isk2f s κ * (1 / 4)) - ef m s κ)))
  have hq := Real.exp_pos (-(2 * τ * (Ytf m s κ + ef m s κ)))
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  apply mul_le_mul h1 (by linarith) (by linarith) hp.le
set_option maxHeartbeats 2000000 in
theorem dd_sound (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc m2 tp tq m : ℕ) (hmc : 1 ≤ mc) (hlo : mc ≤ m) (hhi : m ≤ m2)
    (htq : 0 < tq) (hg : gridOK1 m2 cells = true) (hdd : ddOK false cells S1 S2 mc m2 tp tq = true)
    (s : ℝ) (hs : 0 ≤ s) (hS : Mem s (S1, S2)) (τ : ℝ) (hτ : (tp : ℝ) / tq ≤ τ) :
    2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.cosh (τ * (Ytf m s ((k : ℝ) / m) + ef m s ((k : ℝ) / m))) + 2 <
      ((m : ℝ) + 1) * Real.cosh (τ * ((m : ℝ) / 2)) := by
  have hD := D_pos
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hτD0 : (0 : ℝ) ≤ (tp : ℝ) / tq := by positivity
  have hτ0 : 0 ≤ τ := le_trans hτD0 hτ
  have hM : Mem (m : ℝ) (Nat.mul mc D, Nat.mul m2 D) := by
    refine ⟨?_, ?_⟩
    · show ((Nat.mul mc D : ℕ) : ℝ) ≤ (m : ℝ) * D
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hD.le
    · show (m : ℝ) * D ≤ ((Nat.mul m2 D : ℕ) : ℝ)
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) hD.le
  have hMlo : 0 < (Nat.mul mc D, Nat.mul m2 D).1 := by
    show 0 < Nat.mul mc D
    rw [Nat.mul_eq]; exact Nat.mul_pos (by omega) D_posN
  have hcell : ∀ c ∈ cells, ∀ k ∈ Finset.Ico 1 m, (c.1 : ℝ) ≤ (k : ℝ) / m * D → (k : ℝ) / m * D ≤ c.2.1 →
      ddsum m s ((k : ℝ) / m) ((tp : ℝ) / tq) ≤ ((ddU S1 S2 mc m2 tp tq c : ℕ) : ℝ) / D := by
    intro c _ k hk h1 h2
    rw [Finset.mem_Ico] at hk
    have h := ddU_ge (tp := tp) (c := c) m k hk.1 hk.2 htq hs hS ⟨h1, h2⟩ hM hMlo
    rw [le_div_iff₀ hD]; exact h
  have hgs : gstep m2 cells 0 0 0 = true := by
    unfold gridOK1 at hg; simp only [Bool.and_eq_true] at hg; exact hg.2
  have hhead0 : (cells.headD zD).1 = 0 := by
    unfold gridOK1 at hg; simp only [Bool.and_eq_true, Nat.beq_eq] at hg; exact hg.1
  have hOK := gstep_sound m m2 hm hhi (fun κ => ddsum m s κ ((tp : ℝ) / tq)) (ddU S1 S2 mc m2 tp tq) cells 0 0 0 hgs hcell
  have hG0 : ((0 : ℕ) : ℝ) * m / D + ((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = 0 := by simp
  rw [hG0] at hOK
  have hab := abel_sound m hm (fun κ => ddsum m s κ ((tp : ℝ) / tq)) cells (cells.map (ddU S1 S2 mc m2 tp tq)) 0 hOK
  rw [hhead0] at hab
  have hall : (Finset.Ico 1 m).filter (fun k : ℕ => ((0 : ℕ) : ℝ) ≤ (k : ℝ) / m * D) = Finset.Ico 1 m := by
    apply Finset.filter_true_of_mem; intro k _; push_cast; positivity
  have hc0 : cntF m ((0 : ℕ) : ℝ) = 0 := by
    unfold cntF
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_false_of_mem
    intro k _; push_cast; push_neg; positivity
  rw [hall, hc0] at hab
  simp only [Nat.cast_zero, sub_zero, zero_mul, zero_div, add_zero] at hab
  have hP := abel_fst_ge cells (cells.map (ddU S1 S2 mc m2 tp tq))
  rw [ddOK_eq] at hdd
  simp only [Nat.blt_eq, Nat.add_eq, Nat.mul_eq] at hdd
  set A : ℕ := (abelRev false cells (cells.map (ddU S1 S2 mc m2 tp tq))).2.1 with hA
  set P : ℕ := (abel false cells (cells.map (ddU S1 S2 mc m2 tp tq))).1 with hPdef
  set Qp : ℕ := (abel false cells (cells.map (ddU S1 S2 mc m2 tp tq))).2.1 with hQp
  set Qn : ℕ := (abel false cells (cells.map (ddU S1 S2 mc m2 tp tq))).2.2 with hQn
  have eQp : (abelRev false cells (cells.map (ddU S1 S2 mc m2 tp tq))).2.2.1 = Qp := (abel_snd _ _).symm
  have eQn : (abelRev false cells (cells.map (ddU S1 S2 mc m2 tp tq))).2.2.2 = Qn := (abel_thd _ _).symm
  rw [eQp, eQn] at hab
  set tl : ℕ := expnegUp (imul (cq tp tq) (imul (Nat.mul mc D, Nat.mul mc D) HALF)).1 with htl
  have hddR : (P : ℝ) * m2 + Qp + (cdiv (4 * tl) (mc + 1) : ℝ) < D + Qn := by exact_mod_cast hdd
  have hmc0 : (0 : ℝ) < mc := by exact_mod_cast (show 0 < mc by omega)
  have hTl : Up (Real.exp (-((tp : ℝ) / tq * ((mc : ℝ) * (1 / 2))))) (tl, tl) := by
    rw [htl]
    apply expnegUp_ub
    have hmcI : Lo (mc : ℝ) (Nat.mul mc D, Nat.mul mc D) := by
      show ((Nat.mul mc D : ℕ) : ℝ) ≤ (mc : ℝ) * D
      exact le_of_eq (by rw [Nat.mul_eq, Nat.cast_mul])
    exact lo_mul hτD0 (by positivity) (lo_of_mem (mem_cq tp tq htq)) (lo_mul hmc0.le (by norm_num) hmcI (lo_of_mem mem_HALF))
  have hcd := le_cdiv (4 * tl) (mc + 1) (by omega)
  have hlo' : (mc : ℝ) ≤ m := by exact_mod_cast hlo
  have htail : 4 * Real.exp (-((tp : ℝ) / tq * ((m : ℝ) * (1 / 2)))) / ((m : ℝ) + 1) ≤ (cdiv (4 * tl) (mc + 1) : ℝ) / D := by
    have h1 : Real.exp (-((tp : ℝ) / tq * ((mc : ℝ) * (1 / 2)))) * D ≤ tl := hTl
    have hE := Real.exp_pos (-((tp : ℝ) / tq * ((m : ℝ) * (1 / 2))))
    have hE' : Real.exp (-((tp : ℝ) / tq * ((m : ℝ) * (1 / 2)))) ≤ Real.exp (-((tp : ℝ) / tq * ((mc : ℝ) * (1 / 2)))) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have s1 : 4 * Real.exp (-((tp : ℝ) / tq * ((m : ℝ) * (1 / 2)))) / ((m : ℝ) + 1) ≤
        4 * Real.exp (-((tp : ℝ) / tq * ((m : ℝ) * (1 / 2)))) / ((mc : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have s2 : 4 * Real.exp (-((tp : ℝ) / tq * ((m : ℝ) * (1 / 2)))) / ((mc : ℝ) + 1) ≤ 4 * (tl : ℝ) / (((mc : ℝ) + 1) * D) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 4 * Real.exp (-((tp : ℝ) / tq * ((m : ℝ) * (1 / 2)))) * D ≤ 4 * (tl : ℝ) := by nlinarith
      nlinarith
    have s3 : 4 * (tl : ℝ) / (((mc : ℝ) + 1) * D) = ((4 * tl : ℕ) : ℝ) / ((mc + 1 : ℕ) : ℝ) / D := by
      have hD0 : (D : ℝ) ≠ 0 := hD.ne'
      have hmc1 : (mc : ℝ) + 1 ≠ 0 := by positivity
      push_cast; rw [div_div]
    have s4 : ((4 * tl : ℕ) : ℝ) / ((mc + 1 : ℕ) : ℝ) / D ≤ (cdiv (4 * tl) (mc + 1) : ℝ) / D :=
      div_le_div_of_nonneg_right hcd hD.le
    linarith
  have hsumD : ∑ k ∈ Finset.Ico 1 m, ddsum m s ((k : ℝ) / m) ((tp : ℝ) / tq) ≤ ((m2 : ℝ) * P + Qp - Qn) / D := by
    have h1 : (m : ℝ) * A / D ≤ (m2 : ℝ) * P := by
      have hm2 : (m : ℝ) ≤ m2 := by exact_mod_cast hhi
      have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
      calc (m : ℝ) * A / D = (m : ℝ) * ((A : ℝ) / D) := by ring
        _ ≤ (m : ℝ) * P := mul_le_mul_of_nonneg_left hP hmR.le
        _ ≤ (m2 : ℝ) * P := mul_le_mul_of_nonneg_right hm2 hP0
    calc _ ≤ ((m : ℝ) * A / D + Qp - Qn) / D := hab
      _ ≤ ((m2 : ℝ) * P + Qp - Qn) / D := by apply div_le_div_of_nonneg_right _ hD.le; linarith
  have hlt1 : ∑ k ∈ Finset.Ico 1 m, ddsum m s ((k : ℝ) / m) ((tp : ℝ) / tq) +
      4 * Real.exp (-((tp : ℝ) / tq * ((m : ℝ) * (1 / 2)))) / ((m : ℝ) + 1) < 1 := by
    have : ((m2 : ℝ) * P + Qp - Qn) / D + (cdiv (4 * tl) (mc + 1) : ℝ) / D < 1 := by
      rw [← add_div, div_lt_one hD]; linarith
    linarith
  have hmono : ∑ k ∈ Finset.Ico 1 m, ddsum m s ((k : ℝ) / m) τ ≤ ∑ k ∈ Finset.Ico 1 m, ddsum m s ((k : ℝ) / m) ((tp : ℝ) / tq) := by
    apply Finset.sum_le_sum; intro k hk; rw [Finset.mem_Ico] at hk
    exact ddsum_anti m k hk.1 hk.2 s hs hτ
  have htail2 : 4 * Real.exp (-(τ * ((m : ℝ) * (1 / 2)))) / ((m : ℝ) + 1) ≤ 4 * Real.exp (-((tp : ℝ) / tq * ((m : ℝ) * (1 / 2)))) / ((m : ℝ) + 1) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have := Real.exp_le_exp.mpr (show -(τ * ((m : ℝ) * (1 / 2))) ≤ -((tp : ℝ) / tq * ((m : ℝ) * (1 / 2))) by nlinarith)
    linarith
  have hfin : ∑ k ∈ Finset.Ico 1 m, ddsum m s ((k : ℝ) / m) τ + 4 * Real.exp (-(τ * ((m : ℝ) * (1 / 2)))) / ((m : ℝ) + 1) < 1 := by
    linarith
  have eM : (m : ℝ) * (1 / 2) = (m : ℝ) / 2 := by ring
  rw [eM] at hfin
  set M : ℝ := (m : ℝ) / 2 with hMdef
  have hcM := Real.cosh_pos (τ * M)
  have hN : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have key : ∀ k ∈ Finset.Ico 1 m, 2 * (((m : ℝ) + 1 - k) * Real.cosh (τ * (Ytf m s ((k : ℝ) / m) + ef m s ((k : ℝ) / m)))) ≤
      ((m : ℝ) + 1) * Real.cosh (τ * M) * ddsum m s ((k : ℝ) / m) τ := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hX := cosh_le_ratio τ (Ytf m s ((k : ℝ) / m) + ef m s ((k : ℝ) / m)) M
    have eG : (m : ℝ) * (1 / 2) * (1 - nf s ((k : ℝ) / m)) - nf s ((k : ℝ) / m) * (isk2f s ((k : ℝ) / m) * (1 / 4)) - ef m s ((k : ℝ) / m) =
        M - (Ytf m s ((k : ℝ) / m) + ef m s ((k : ℝ) / m)) := by rw [hMdef]; unfold Ytf; ring
    have eW : ((m : ℝ) + 1) * (1 - (k : ℝ) / m * ((m : ℝ) / ((m : ℝ) + 1))) = (m : ℝ) + 1 - k := by
      first | (field_simp; ring) | field_simp
    have hk0 : (0 : ℝ) ≤ (m : ℝ) + 1 - k := by have : (k : ℝ) < m := (by exact_mod_cast hk.2); linarith
    unfold ddsum
    rw [eG]
    have e2 : ((m : ℝ) + 1) * Real.cosh (τ * M) * (2 * (1 - (k : ℝ) / m * ((m : ℝ) / ((m : ℝ) + 1))) *
        (Real.exp (-(τ * (M - (Ytf m s ((k : ℝ) / m) + ef m s ((k : ℝ) / m))))) *
          (1 + Real.exp (-(2 * τ * (Ytf m s ((k : ℝ) / m) + ef m s ((k : ℝ) / m))))))) =
        2 * (((m : ℝ) + 1) * (1 - (k : ℝ) / m * ((m : ℝ) / ((m : ℝ) + 1)))) *
          (Real.cosh (τ * M) * (Real.exp (-(τ * (M - (Ytf m s ((k : ℝ) / m) + ef m s ((k : ℝ) / m))))) *
            (1 + Real.exp (-(2 * τ * (Ytf m s ((k : ℝ) / m) + ef m s ((k : ℝ) / m))))))) := by ring
    rw [e2, eW]
    have := mul_le_mul_of_nonneg_left hX hk0
    nlinarith
  have hsum : 2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.cosh (τ * (Ytf m s ((k : ℝ) / m) + ef m s ((k : ℝ) / m))) ≤
      ((m : ℝ) + 1) * Real.cosh (τ * M) * ∑ k ∈ Finset.Ico 1 m, ddsum m s ((k : ℝ) / m) τ := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum key
  have h2 := two_le_cosh_mul (τ * M)
  have hN' : (m : ℝ) + 1 ≠ 0 := hN.ne'
  have e3 : ((m : ℝ) + 1) * Real.cosh (τ * M) * (4 * Real.exp (-(τ * M)) / ((m : ℝ) + 1)) = Real.cosh (τ * M) * (4 * Real.exp (-(τ * M))) := by
    field_simp
  have hpos : 0 < ((m : ℝ) + 1) * Real.cosh (τ * M) := mul_pos hN hcM
  have h3 := mul_lt_mul_of_pos_left hfin hpos
  rw [mul_add, e3, mul_one] at h3
  linarith
lemma cont_s1f : Continuous s1f := by
  unfold s1f; exact Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))
lemma cont_skf (κ : ℝ) : Continuous (fun s => skf s κ) := by
  unfold skf; exact Real.continuous_sqrt.comp (continuous_const.add ((continuous_id.pow 2).mul continuous_const))
lemma cont_nf (κ : ℝ) : Continuous (fun s => nf s κ) := by
  unfold nf
  exact (continuous_id.mul continuous_const).div (cont_s1f.add (cont_skf κ)) (fun s => (add_pos (s1f_pos s) (skf_pos s κ)).ne')
lemma cont_iRf (κ : ℝ) : Continuous (fun s => iRf s κ) := by
  unfold iRf; exact continuous_id.div (cont_skf κ) (fun s => (skf_pos s κ).ne')
lemma cont_isk2f (κ : ℝ) : Continuous (fun s => isk2f s κ) := by
  unfold isk2f
  exact continuous_const.div (continuous_const.add ((continuous_id.pow 2).mul continuous_const)) (fun s => by positivity)
lemma cont_Ytf (m κ : ℝ) : Continuous (fun s => Ytf m s κ) := by
  unfold Ytf; exact (cont_nf κ).mul (continuous_const.add ((cont_isk2f κ).mul continuous_const))
lemma cont_ef (m κ : ℝ) : Continuous (fun s => ef m s κ) := by
  unfold ef; exact continuous_const.mul ((cont_iRf κ).mul continuous_const)
lemma cont_g0f (m : ℝ) : Continuous (fun s => g0f m s) := by
  unfold g0f n0f
  exact (continuous_id.div (cont_s1f.add continuous_const) (fun s => (add_pos (s1f_pos s) one_pos).ne')).mul continuous_const
lemma cont_Jf (m : ℕ) : Continuous (fun s => Jf m s) := by
  unfold Jf
  apply Continuous.sub
  · exact continuous_const.mul (continuous_const.sub ((continuous_const.mul (cont_g0f m)).pow 2))
  · apply continuous_const.mul
    apply continuous_finset_sum
    intro k _
    exact continuous_const.mul (((continuous_const.mul (cont_Ytf m _)).mul (cont_ef m _)).add ((cont_ef m _).pow 2))
lemma Jh_intervalIntegrable (m : ℕ) (hm : 0 < m) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun u => Jh m u) MeasureTheory.volume a b := by
  have hc : Continuous (fun u => Jf m (Real.sinh (u / 2))) :=
    (cont_Jf m).comp (Real.continuous_sinh.comp (continuous_id.div_const 2))
  have hI : IntervalIntegrable (fun u => Jf m (Real.sinh (u / 2))) MeasureTheory.volume a b := hc.intervalIntegrable a b
  apply hI.congr
  rw [Set.uIoc_of_le hab]
  intro u hu
  exact (Jh_eq m hm u (lt_of_le_of_lt ha hu.1)).symm
lemma integral_ge_of_ge (f : ℝ → ℝ) (a b c : ℝ) (hab : a ≤ b) (hf : IntervalIntegrable f MeasureTheory.volume a b)
    (h : ∀ u, a < u → u < b → c ≤ f u) : (b - a) * c ≤ ∫ u in a..b, f u := by
  have hc : IntervalIntegrable (fun _ => c) MeasureTheory.volume a b := intervalIntegrable_const
  have := intervalIntegral.integral_mono_on_of_le_Ioo hab hc hf (fun u hu => h u hu.1 hu.2)
  simpa [intervalIntegral.integral_const, smul_eq_mul] using this
lemma gridEx_cells (m : ℕ) : ∀ (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (j : ℕ), exAll m j cells = true →
    ∀ c ∈ cells, c.2.2.1 = 0 ∧ c.2.2.2.2 = 0 := by
  intro cells
  induction cells with
  | nil => intro j _ c hc; simp at hc
  | cons c rest ih =>
    intro j hex c' hc'
    have e : exAll m j (c :: rest) = (Nat.ble (Nat.mul c.1 m) (Nat.mul (Nat.add j 1) D) && Nat.ble (Nat.mul (Nat.add j 1) D) (Nat.mul c.2.1 m) &&
        Nat.beq c.2.2.1 0 && Nat.beq c.2.2.2.1 1 && Nat.beq c.2.2.2.2 0 && exAll m (Nat.add j 1) rest) := rfl
    rw [e] at hex
    simp only [Bool.and_eq_true, Nat.beq_eq] at hex
    obtain ⟨⟨⟨⟨⟨_, _⟩, h0⟩, _⟩, h2⟩, hr⟩ := hex
    rcases List.mem_cons.mp hc' with h | h
    · rw [h]; exact ⟨h0, h2⟩
    · exact ih (Nat.add j 1) hr c' h
lemma abelRev_true_zero : ∀ (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (U : List ℕ), (∀ c ∈ cells, c.2.2.1 = 0 ∧ c.2.2.2.2 = 0) →
    (abelRev true cells U).2.1 = 0 ∧ (abelRev true cells U).2.2.2 = 0 := by
  intro cells
  induction cells with
  | nil => intro U _; exact ⟨rfl, rfl⟩
  | cons c rest ih =>
    intro U h
    cases U with
    | nil => exact ⟨rfl, rfl⟩
    | cons u us =>
      have hr := ih us (fun c' hc' => h c' (List.mem_cons.mpr (Or.inr hc')))
      have hc := h c (List.mem_cons.mpr (Or.inl rfl))
      show Nat.add (abelRev true rest us).2.1 (Nat.mul c.2.2.1 (if true then u else max u (abelRev true rest us).1)) = 0 ∧
        Nat.add (abelRev true rest us).2.2.2 (Nat.mul c.2.2.2.2 (if true then u else max u (abelRev true rest us).1)) = 0
      rw [hc.1, hc.2, hr.1, hr.2]
      simp
theorem abel_exact_generic (m : ℕ) (hm : 0 < m) (f : ℝ → ℝ) (F : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ))
    (hg : gridEx m cells = true)
    (hcell : ∀ c ∈ cells, ∀ k ∈ Finset.Ico 1 m, (c.1 : ℝ) ≤ (k : ℝ) / m * D → (k : ℝ) / m * D ≤ c.2.1 → f ((k : ℝ) / m) ≤ ((F c : ℕ) : ℝ) / D) :
    ∑ k ∈ Finset.Ico 1 m, f ((k : ℝ) / m) ≤
      ((m : ℝ) * (abelRev true cells (cells.map F)).2.1 / D + (abelRev true cells (cells.map F)).2.2.1 - (abelRev true cells (cells.map F)).2.2.2) / D := by
  have h := abel_exact_full m hm f F cells hg hcell
  have hex : exAll m 0 cells = true := by
    unfold gridEx at hg; simp only [Bool.and_eq_true] at hg; exact hg.2
  have hz := abelRev_true_zero cells (cells.map F) (gridEx_cells m cells 0 hex)
  rw [hz.1, hz.2]
  simpa using h
lemma abel_fst_ge_any (ex : Bool) (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (U : List ℕ) :
    ((abelRev ex cells U).2.1 : ℝ) / D ≤ ((abel ex cells U).1 : ℝ) := by
  have h := le_ceil_divD (abelRev ex cells U).2.1
  have e : (abel ex cells U).1 = Nat.div (Nat.add 18446744073709551615 (abelRev ex cells U).2.1) D := rfl
  rw [e]
  simp only [Nat.add_eq]
  exact h
lemma abel_snd_any (ex : Bool) (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (U : List ℕ) : (abel ex cells U).2.1 = (abelRev ex cells U).2.2.1 := rfl
lemma abel_thd_any (ex : Bool) (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (U : List ℕ) : (abel ex cells U).2.2 = (abelRev ex cells U).2.2.2 := rfl
theorem blockJ_sound_ex (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc m2 m : ℕ) (hmc : 1 ≤ mc) (hlo : mc ≤ m) (hhi : m ≤ m2)
    (s : ℝ) (hs : 0 ≤ s) (hS : Mem s (S1, S2)) (hg : gridEx m cells = true)
    (hJ : 0 < (blockVal true cells S1 S2 mc m2).1) :
    ((blockVal true cells S1 S2 mc m2).1 : ℝ) / D ≤ Jf m s / (m : ℝ) ^ 3 := by
  have hD := D_pos
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hM : Mem (m : ℝ) (Nat.mul mc D, Nat.mul m2 D) := by
    refine ⟨?_, ?_⟩
    · show ((Nat.mul mc D : ℕ) : ℝ) ≤ (m : ℝ) * D
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hD.le
    · show (m : ℝ) * D ≤ ((Nat.mul m2 D : ℕ) : ℝ)
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) hD.le
  have hMlo : 0 < (Nat.mul mc D, Nat.mul m2 D).1 := by
    show 0 < Nat.mul mc D
    rw [Nat.mul_eq]; exact Nat.mul_pos (by omega) D_posN
  have hiM : Mem (1 / (m : ℝ)) (iinv (Nat.mul mc D, Nat.mul m2 D)) := mem_inv hmR hMlo hM
  obtain ⟨hg0, hom, _⟩ := n0parts_mem hs hmR hS hM hiM
  have hH := hoist_ok hs hS
  let Fc : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun c =>
    (cellU (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))
      (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1
      (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
      (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.2
      (imul (iinv (Nat.mul mc D, Nat.mul m2 D)) (iinv (Nat.mul mc D, Nat.mul m2 D))) (hoist (S1, S2)) c.1 c.2.1).1
  let mainI : I := imul (imul (iadd ONE (iinv (Nat.mul mc D, Nat.mul m2 D)))
      (imul (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.1
        (iadd ONE (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1))) QUARTER
  have e : (blockVal true cells S1 S2 mc m2).1 = Nat.sub mainI.1 (corrUp (abel true cells (cells.map Fc)) mc m2) := by
    show Nat.sub mainI.1 (corrUp (abel true cells ((cells.map (fun c =>
      cellU (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))
        (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1
        (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
        (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.2
        (imul (iinv (Nat.mul mc D, Nat.mul m2 D)) (iinv (Nat.mul mc D, Nat.mul m2 D))) (hoist (S1, S2)) c.1 c.2.1)).map (fun u => u.1))) mc m2) = _
    rw [List.map_map]
    rfl
  rw [e] at hJ ⊢
  rw [Jf_div m hm s]
  have hcell : ∀ c ∈ cells, ∀ k ∈ Finset.Ico 1 m, (c.1 : ℝ) ≤ (k : ℝ) / m * D → (k : ℝ) / m * D ≤ c.2.1 →
      jsum m s ((k : ℝ) / m) ≤ ((Fc c : ℕ) : ℝ) / D := by
    intro c _ k hk h1 h2
    rw [Finset.mem_Ico] at hk
    have hκ0 : (0 : ℝ) ≤ (k : ℝ) / m := by positivity
    have hκ1 : (k : ℝ) / m ≤ 1 := by
      rw [div_le_one hmR]; exact_mod_cast hk.2.le
    have hK : Mem ((k : ℝ) / m) (c.1, c.2.1) := ⟨h1, h2⟩
    have h := cellU_jf (g0 := (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
      (Y0 := imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
      (s1 := (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.2)
      (iM2 := imul (iinv (Nat.mul mc D, Nat.mul m2 D)) (iinv (Nat.mul mc D, Nat.mul m2 D)))
      hs hκ0 hκ1 hmR hS hK hM hiM hH
    rw [le_div_iff₀ hD]
    exact h
  have hab := abel_exact_generic m hm (jsum m s) Fc cells hg hcell
  have hP := abel_fst_ge_any true cells (cells.map Fc)
  have hcorr : 2 * (((abel true cells (cells.map Fc)).1 : ℝ) / m + (((abel true cells (cells.map Fc)).2.1 : ℝ) -
      (abel true cells (cells.map Fc)).2.2) / (m : ℝ) ^ 2) ≤ (corrUp (abel true cells (cells.map Fc)) mc m2 : ℝ) :=
    corrUp_ge _ _ _ mc m2 m hmc hlo hhi
  rw [abel_snd_any, abel_thd_any] at hcorr
  set A : ℕ := (abelRev true cells (cells.map Fc)).2.1 with hA
  set Qp : ℕ := (abelRev true cells (cells.map Fc)).2.2.1 with hQp
  set Qn : ℕ := (abelRev true cells (cells.map Fc)).2.2.2 with hQn
  set S : ℝ := ∑ k ∈ Finset.Ico 1 m, jsum m s ((k : ℝ) / m) with hS'
  set P : ℕ := (abel true cells (cells.map Fc)).1 with hPdef
  set corr : ℕ := corrUp (abel true cells (cells.map Fc)) mc m2 with hcorrdef
  have hS2 : 2 * S / (m : ℝ) ^ 2 ≤ (corr : ℝ) / D := by
    have h1 : 2 * S / (m : ℝ) ^ 2 ≤ 2 * (((m : ℝ) * A / D + Qp - Qn) / D) / (m : ℝ) ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (by positivity); linarith
    have h2 : 2 * (((m : ℝ) * A / D + Qp - Qn) / D) / (m : ℝ) ^ 2 = 2 * (((A : ℝ) / D) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D := by
      have hm0 : (m : ℝ) ≠ 0 := hmR.ne'
      have hD0 : (D : ℝ) ≠ 0 := hD.ne'
      first | (field_simp; ring) | field_simp | ring
    have h3 : ((A : ℝ) / D) / m ≤ (P : ℝ) / m := div_le_div_of_nonneg_right hP hmR.le
    have h4 : 2 * (((A : ℝ) / D) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D ≤ 2 * ((P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D := by
      refine div_le_div_of_nonneg_right ?_ hD.le; linarith
    have h5 : 2 * ((P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D ≤ (corr : ℝ) / D :=
      div_le_div_of_nonneg_right hcorr hD.le
    linarith
  have hiM0 : (0 : ℝ) ≤ 1 / m := (div_pos one_pos hmR).le
  have hg00 : 0 ≤ g0f m s := by
    unfold g0f; exact mul_nonneg (n0f_nonneg s hs) (by linarith)
  have hmain : (mainI.1 : ℝ) ≤ ((1 + 1 / (m : ℝ)) * (max (1 - g0f m s) 0 * (1 + g0f m s)) * (1 / 4)) * D := by
    have h1 := mem_add mem_ONE hiM
    have h2 := mem_add mem_ONE hg0
    have h3 := mem_mul (le_max_right _ _) (by linarith) hom h2
    have h4 := mem_mul (by linarith) (mul_nonneg (le_max_right _ _) (by linarith)) h1 h3
    have h5 := mem_mul (mul_nonneg (by linarith) (mul_nonneg (le_max_right _ _) (by linarith))) (by norm_num) h4 mem_QUARTER
    exact h5.1
  have hlt : corr < mainI.1 := by
    have := hJ; rw [Nat.sub_eq] at this; omega
  have hmax : max (1 - g0f m s) 0 = 1 - g0f m s := by
    rcases le_total (1 - g0f m s) 0 with h | h
    · exfalso
      rw [max_eq_right h] at hmain
      have h0 : (mainI.1 : ℝ) ≤ 0 := by simpa using hmain
      have h1 : (0 : ℝ) < mainI.1 := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hlt)
      linarith
    · exact max_eq_left h
  rw [hmax] at hmain
  rw [Nat.sub_eq, Nat.cast_sub hlt.le]
  have hmain' : (mainI.1 : ℝ) / D ≤ (1 + 1 / (m : ℝ)) * ((1 - g0f m s) * (1 + g0f m s)) * (1 / 4) := by
    rw [div_le_iff₀ hD]; linarith
  have e2 : ((mainI.1 : ℝ) - corr) / D = (mainI.1 : ℝ) / D - (corr : ℝ) / D := by ring
  rw [e2]
  linarith
lemma Dbf_div (m : ℕ) (hm : 0 < m) (s : ℝ) (hs : 0 < s) :
    Dbf m s / (m : ℝ) ^ 2 = (1 + 1 / (m : ℝ)) * (1 - g0f m s) * (1 / 2) -
      2 * (∑ k ∈ Finset.Ico 1 m, dsum m s ((k : ℝ) / m)) / (m : ℝ) ^ 2 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := hmR.ne'
  have hsum : ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ef m s ((k : ℝ) / m) * (1 + eoBf m s ((k : ℝ) / m)) =
      ∑ k ∈ Finset.Ico 1 m, dsum m s ((k : ℝ) / m) := by
    apply Finset.sum_congr rfl
    intro k _
    unfold dsum ef
    first | (field_simp; ring) | field_simp | ring
  unfold Dbf
  rw [hsum]
  first | (field_simp; ring) | field_simp | ring
theorem blockD_sound (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc m2 m : ℕ) (hmc : 1 ≤ mc) (hlo : mc ≤ m) (hhi : m ≤ m2)
    (s : ℝ) (hsp : 0 < s) (hS : Mem s (S1, S2)) (hg : gridOK1 m2 cells = true)
    (hJ : 0 < (blockVal false cells S1 S2 mc m2).2.1) :
    ((blockVal false cells S1 S2 mc m2).2.1 : ℝ) / D ≤ Dbf m s / (m : ℝ) ^ 2 := by
  have hs : 0 ≤ s := hsp.le
  have hD := D_pos
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hM : Mem (m : ℝ) (Nat.mul mc D, Nat.mul m2 D) := by
    refine ⟨?_, ?_⟩
    · show ((Nat.mul mc D : ℕ) : ℝ) ≤ (m : ℝ) * D
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hD.le
    · show (m : ℝ) * D ≤ ((Nat.mul m2 D : ℕ) : ℝ)
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) hD.le
  have hMlo : 0 < (Nat.mul mc D, Nat.mul m2 D).1 := by
    show 0 < Nat.mul mc D
    rw [Nat.mul_eq]; exact Nat.mul_pos (by omega) D_posN
  have hiM : Mem (1 / (m : ℝ)) (iinv (Nat.mul mc D, Nat.mul m2 D)) := mem_inv hmR hMlo hM
  obtain ⟨hg0, hom, hs1⟩ := n0parts_mem hs hmR hS hM hiM
  have hH := hoist_ok hs hS
  let Fc : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun c =>
    (cellU (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))
      (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1
      (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
      (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.2
      (imul (iinv (Nat.mul mc D, Nat.mul m2 D)) (iinv (Nat.mul mc D, Nat.mul m2 D))) (hoist (S1, S2)) c.1 c.2.1).2.1
  let mainI : I := imul (imul (iadd ONE (iinv (Nat.mul mc D, Nat.mul m2 D)))
      (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.1) HALF
  have e : (blockVal false cells S1 S2 mc m2).2.1 = Nat.sub mainI.1 (corrUp (abel false cells (cells.map Fc)) mc m2) := by
    show Nat.sub mainI.1 (corrUp (abel false cells ((cells.map (fun c =>
      cellU (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))
        (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1
        (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
        (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.2
        (imul (iinv (Nat.mul mc D, Nat.mul m2 D)) (iinv (Nat.mul mc D, Nat.mul m2 D))) (hoist (S1, S2)) c.1 c.2.1)).map (fun u => u.2.1))) mc m2) = _
    rw [List.map_map]
    rfl
  rw [e] at hJ ⊢
  rw [Dbf_div m hm s hsp]
  have hcell : ∀ c ∈ cells, ∀ k ∈ Finset.Ico 1 m, (c.1 : ℝ) ≤ (k : ℝ) / m * D → (k : ℝ) / m * D ≤ c.2.1 →
      dsum m s ((k : ℝ) / m) ≤ ((Fc c : ℕ) : ℝ) / D := by
    intro c _ k hk h1 h2
    rw [Finset.mem_Ico] at hk
    have hκ0 : (0 : ℝ) ≤ (k : ℝ) / m := by positivity
    have hκ1 : (k : ℝ) / m ≤ 1 := by
      rw [div_le_one hmR]; exact_mod_cast hk.2.le
    have hK : Mem ((k : ℝ) / m) (c.1, c.2.1) := ⟨h1, h2⟩
    have hM1 : D ≤ (Nat.mul mc D, Nat.mul m2 D).1 := by
      show D ≤ Nat.mul mc D
      rw [Nat.mul_eq]; exact Nat.le_mul_of_pos_left D (by omega)
    have hiM2 : Mem ((1 / (m : ℝ)) ^ 2) (imul (iinv (Nat.mul mc D, Nat.mul m2 D)) (iinv (Nat.mul mc D, Nat.mul m2 D))) :=
      mem_sq (div_pos one_pos hmR).le hiM
    have h := cellU_df (Y0 := imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
      hsp hκ0 hκ1 hmR hS hK hM hM1 hiM hH hg0 hs1 hiM2
    rw [le_div_iff₀ hD]
    exact h
  have hgs : gstep m2 cells 0 0 0 = true := by
    unfold gridOK1 at hg; simp only [Bool.and_eq_true] at hg; exact hg.2
  have hhead0 : (cells.headD zD).1 = 0 := by
    unfold gridOK1 at hg; simp only [Bool.and_eq_true, Nat.beq_eq] at hg; exact hg.1
  have hOK := gstep_sound m m2 hm hhi (dsum m s) Fc cells 0 0 0 hgs hcell
  have hG0 : ((0 : ℕ) : ℝ) * m / D + ((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = 0 := by simp
  rw [hG0] at hOK
  have hab := abel_sound m hm (dsum m s) cells (cells.map Fc) 0 hOK
  rw [hhead0] at hab
  have hall : (Finset.Ico 1 m).filter (fun k : ℕ => ((0 : ℕ) : ℝ) ≤ (k : ℝ) / m * D) = Finset.Ico 1 m := by
    apply Finset.filter_true_of_mem; intro k _; push_cast; positivity
  have hc0 : cntF m ((0 : ℕ) : ℝ) = 0 := by
    unfold cntF
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_false_of_mem
    intro k _; push_cast; push_neg; positivity
  rw [hall, hc0] at hab
  simp only [Nat.cast_zero, sub_zero, zero_mul, zero_div, add_zero] at hab
  have hP := abel_fst_ge cells (cells.map Fc)
  have hcorr : 2 * (((abel false cells (cells.map Fc)).1 : ℝ) / m + (((abel false cells (cells.map Fc)).2.1 : ℝ) -
      (abel false cells (cells.map Fc)).2.2) / (m : ℝ) ^ 2) ≤ (corrUp (abel false cells (cells.map Fc)) mc m2 : ℝ) :=
    corrUp_ge _ _ _ mc m2 m hmc hlo hhi
  rw [abel_snd, abel_thd] at hcorr
  set A : ℕ := (abelRev false cells (cells.map Fc)).2.1 with hA
  set Qp : ℕ := (abelRev false cells (cells.map Fc)).2.2.1 with hQp
  set Qn : ℕ := (abelRev false cells (cells.map Fc)).2.2.2 with hQn
  set S : ℝ := ∑ k ∈ Finset.Ico 1 m, dsum m s ((k : ℝ) / m) with hS'
  set P : ℕ := (abel false cells (cells.map Fc)).1 with hPdef
  set corr : ℕ := corrUp (abel false cells (cells.map Fc)) mc m2 with hcorrdef
  have hS2 : 2 * S / (m : ℝ) ^ 2 ≤ (corr : ℝ) / D := by
    have h1 : 2 * S / (m : ℝ) ^ 2 ≤ 2 * (((m : ℝ) * A / D + Qp - Qn) / D) / (m : ℝ) ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (by positivity); linarith
    have h2 : 2 * (((m : ℝ) * A / D + Qp - Qn) / D) / (m : ℝ) ^ 2 = 2 * (((A : ℝ) / D) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D := by
      have hm0 : (m : ℝ) ≠ 0 := hmR.ne'
      have hD0 : (D : ℝ) ≠ 0 := hD.ne'
      first | (field_simp; ring) | field_simp | ring
    have h3 : ((A : ℝ) / D) / m ≤ (P : ℝ) / m := div_le_div_of_nonneg_right hP hmR.le
    have h4 : 2 * (((A : ℝ) / D) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D ≤ 2 * ((P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D := by
      refine div_le_div_of_nonneg_right ?_ hD.le; linarith
    have h5 : 2 * ((P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D ≤ (corr : ℝ) / D :=
      div_le_div_of_nonneg_right hcorr hD.le
    linarith
  have hiM0 : (0 : ℝ) ≤ 1 / m := (div_pos one_pos hmR).le
  have hg00 : 0 ≤ g0f m s := by
    unfold g0f; exact mul_nonneg (n0f_nonneg s hs) (by linarith)
  have hmain : (mainI.1 : ℝ) ≤ ((1 + 1 / (m : ℝ)) * max (1 - g0f m s) 0 * (1 / 2)) * D := by
    have h1 := mem_add mem_ONE hiM
    have h4 := mem_mul (by linarith) (le_max_right _ _) h1 hom
    have h5 := mem_mul (mul_nonneg (by linarith) (le_max_right _ _)) (by norm_num) h4 mem_HALF
    exact h5.1
  have hlt : corr < mainI.1 := by
    have := hJ; rw [Nat.sub_eq] at this; omega
  have hmax : max (1 - g0f m s) 0 = 1 - g0f m s := by
    rcases le_total (1 - g0f m s) 0 with h | h
    · exfalso
      rw [max_eq_right h] at hmain
      have h0 : (mainI.1 : ℝ) ≤ 0 := by simpa using hmain
      have h1 : (0 : ℝ) < mainI.1 := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hlt)
      linarith
    · exact max_eq_left h
  rw [hmax] at hmain
  rw [Nat.sub_eq, Nat.cast_sub hlt.le]
  have hmain' : (mainI.1 : ℝ) / D ≤ (1 + 1 / (m : ℝ)) * (1 - g0f m s) * (1 / 2) := by
    rw [div_le_iff₀ hD]; linarith
  have e2 : ((mainI.1 : ℝ) - corr) / D = (mainI.1 : ℝ) / D - (corr : ℝ) / D := by ring
  rw [e2]
  linarith
noncomputable def Ksf (m : ℕ) (s τ : ℝ) : ℝ :=
  ((m : ℝ) + 1) * ((τ * ((m : ℝ) / 2) - 1 + Real.exp (-(τ * ((m : ℝ) / 2)))) / 2 -
      (τ * ((m : ℝ) * (1 / 2) * g0f m s) - 1 + Real.exp (-(τ * ((m : ℝ) * (1 / 2) * g0f m s)))) / 2) -
    2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) *
      ((τ - τ * Real.exp (-(τ * ((m : ℝ) * (1 / 2) * g0f m s + ef m s ((k : ℝ) / m))))) / 2 * ef m s ((k : ℝ) / m))
theorem Ksf_ge_JII (m : ℕ) (hm : 0 < m) (s τ : ℝ) (hs : 0 ≤ s) (hτ : 0 < τ) :
    τ ^ 2 * (m : ℝ) ^ 3 * ((1 + 1 / (m : ℝ)) * fJ (τ * m / 2) / 8 - J2f m s) ≤ Ksf m s τ := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hg00 : 0 ≤ g0f m s := by unfold g0f; exact mul_nonneg (n0f_nonneg s hs) (by positivity)
  set Y0 : ℝ := (m : ℝ) * (1 / 2) * g0f m s with hY0
  have hY00 : 0 ≤ Y0 := by rw [hY0]; positivity
  have hhalf := chi_half τ m (mul_pos hτ hmR)
  have hY := chi_le τ Y0 hτ.le hY00
  have hterm : ∀ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) *
      ((τ - τ * Real.exp (-(τ * (Y0 + ef m s ((k : ℝ) / m))))) / 2 * ef m s ((k : ℝ) / m)) ≤
      τ ^ 2 * (((m : ℝ) + 1 - k) * ((Y0 + ef m s ((k : ℝ) / m)) * ef m s ((k : ℝ) / m))) / 2 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk0 : (0 : ℝ) ≤ (m : ℝ) + 1 - k := by have : (k : ℝ) < m := (by exact_mod_cast hk.2); linarith
    have he0 := ef_nonneg m s ((k : ℝ) / m) hmR hs
    have hd := chid_le τ (Y0 + ef m s ((k : ℝ) / m)) hτ.le (by linarith)
    have h1 : (τ - τ * Real.exp (-(τ * (Y0 + ef m s ((k : ℝ) / m))))) / 2 * ef m s ((k : ℝ) / m) ≤
        τ ^ 2 * (Y0 + ef m s ((k : ℝ) / m)) / 2 * ef m s ((k : ℝ) / m) := mul_le_mul_of_nonneg_right hd he0
    have h2 := mul_le_mul_of_nonneg_left h1 hk0
    have e : ((m : ℝ) + 1 - k) * (τ ^ 2 * (Y0 + ef m s ((k : ℝ) / m)) / 2 * ef m s ((k : ℝ) / m)) =
        τ ^ 2 * (((m : ℝ) + 1 - k) * ((Y0 + ef m s ((k : ℝ) / m)) * ef m s ((k : ℝ) / m))) / 2 := by ring
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.sum_div, ← Finset.mul_sum] at hsum
  unfold Ksf J2f
  rw [← hY0]
  rw [hhalf]
  have hm3 : (m : ℝ) ^ 3 ≠ 0 := by positivity
  have hm0 : (m : ℝ) ≠ 0 := hmR.ne'
  set SS : ℝ := ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ((Y0 + ef m s ((k : ℝ) / m)) * ef m s ((k : ℝ) / m)) with hSS
  set F : ℝ := fJ (τ * m / 2) with hF
  have hJ : τ ^ 2 * (m : ℝ) ^ 3 * ((1 + 1 / (m : ℝ)) * F / 8 - (((m : ℝ) + 1) * Y0 ^ 2 / 4 + SS) / (m : ℝ) ^ 3) =
      ((m : ℝ) + 1) * (τ ^ 2 * (m : ℝ) ^ 2 / 8 * F - τ ^ 2 * Y0 ^ 2 / 4) - 2 * (τ ^ 2 * SS / 2) := by
    first | (field_simp; ring) | field_simp | ring
  rw [hJ]
  have hN : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hY hN]
theorem blockJ2_sound (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc m2 m : ℕ) (hmc : 1 ≤ mc) (hlo : mc ≤ m) (hhi : m ≤ m2)
    (s : ℝ) (hs : 0 ≤ s) (hS : Mem s (S1, S2)) (hg : gridOK1 m2 cells = true)
    :
    J2f m s ≤ ((blockVal false cells S1 S2 mc m2).2.2.2 : ℝ) / D := by
  have hD := D_pos
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hM : Mem (m : ℝ) (Nat.mul mc D, Nat.mul m2 D) := by
    refine ⟨?_, ?_⟩
    · show ((Nat.mul mc D : ℕ) : ℝ) ≤ (m : ℝ) * D
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hD.le
    · show (m : ℝ) * D ≤ ((Nat.mul m2 D : ℕ) : ℝ)
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) hD.le
  have hMlo : 0 < (Nat.mul mc D, Nat.mul m2 D).1 := by
    show 0 < Nat.mul mc D
    rw [Nat.mul_eq]; exact Nat.mul_pos (by omega) D_posN
  have hiM : Mem (1 / (m : ℝ)) (iinv (Nat.mul mc D, Nat.mul m2 D)) := mem_inv hmR hMlo hM
  obtain ⟨hg0, hom, _⟩ := n0parts_mem hs hmR hS hM hiM
  have hH := hoist_ok hs hS
  let Fc : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun c =>
    (cellU (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))
      (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1
      (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
      (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.2
      (imul (iinv (Nat.mul mc D, Nat.mul m2 D)) (iinv (Nat.mul mc D, Nat.mul m2 D))) (hoist (S1, S2)) c.1 c.2.1).2.2
  let mainI : I := imul (imul (iadd ONE (iinv (Nat.mul mc D, Nat.mul m2 D)))
      (imul (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1
        (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)) C116
  have e : (blockVal false cells S1 S2 mc m2).2.2.2 = Nat.add mainI.2 (halfCorrUp (abel false cells (cells.map Fc)) mc m2) := by
    show Nat.add mainI.2 (halfCorrUp (abel false cells ((cells.map (fun c =>
      cellU (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))
        (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1
        (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
        (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.2
        (imul (iinv (Nat.mul mc D, Nat.mul m2 D)) (iinv (Nat.mul mc D, Nat.mul m2 D))) (hoist (S1, S2)) c.1 c.2.1)).map (fun u => u.2.2))) mc m2) = _
    rw [List.map_map]
    rfl
  rw [e]
  have hY0m : Mem ((m : ℝ) * (1 / 2) * g0f m s)
      (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1) := by
    have hg00 : 0 ≤ g0f m s := by unfold g0f; exact mul_nonneg (n0f_nonneg s hs) (by positivity)
    exact mem_mul (mul_nonneg hmR.le (by norm_num)) hg00 (mem_mul hmR.le (by norm_num) hM mem_HALF) hg0
  have hg00 : 0 ≤ g0f m s := by unfold g0f; exact mul_nonneg (n0f_nonneg s hs) (by positivity)
  have hJ2 : J2f m s = (1 + 1 / (m : ℝ)) * (g0f m s * g0f m s) * (1 / 16) + (∑ k ∈ Finset.Ico 1 m, ysum m s ((k : ℝ) / m)) / (m : ℝ) ^ 2 := by
    unfold J2f ysum
    have hm0 : (m : ℝ) ≠ 0 := hmR.ne'
    rw [add_div, Finset.sum_div, Finset.sum_div]
    congr 1
    · first | (field_simp; ring) | field_simp | ring
    · apply Finset.sum_congr rfl; intro k _; first | (field_simp; ring) | field_simp | ring
  rw [hJ2]
  have hcell : ∀ c ∈ cells, ∀ k ∈ Finset.Ico 1 m, (c.1 : ℝ) ≤ (k : ℝ) / m * D → (k : ℝ) / m * D ≤ c.2.1 →
      ysum m s ((k : ℝ) / m) ≤ ((Fc c : ℕ) : ℝ) / D := by
    intro c _ k hk h1 h2
    rw [Finset.mem_Ico] at hk
    have hκ0 : (0 : ℝ) ≤ (k : ℝ) / m := by positivity
    have hκ1 : (k : ℝ) / m ≤ 1 := by rw [div_le_one hmR]; exact_mod_cast hk.2.le
    have hK : Mem ((k : ℝ) / m) (c.1, c.2.1) := ⟨h1, h2⟩
    have h := cellU_yf (g0 := (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
      (s1 := (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.2)
      (iM2 := imul (iinv (Nat.mul mc D, Nat.mul m2 D)) (iinv (Nat.mul mc D, Nat.mul m2 D)))
      hs hκ0 hκ1 hmR hS hK hM hiM hH hY0m hg00
    rw [le_div_iff₀ hD]
    exact h
  have hgs : gstep m2 cells 0 0 0 = true := by
    unfold gridOK1 at hg; simp only [Bool.and_eq_true] at hg; exact hg.2
  have hhead0 : (cells.headD zD).1 = 0 := by
    unfold gridOK1 at hg; simp only [Bool.and_eq_true, Nat.beq_eq] at hg; exact hg.1
  have hOK := gstep_sound m m2 hm hhi (ysum m s) Fc cells 0 0 0 hgs hcell
  have hG0 : ((0 : ℕ) : ℝ) * m / D + ((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = 0 := by simp
  rw [hG0] at hOK
  have hab := abel_sound m hm (ysum m s) cells (cells.map Fc) 0 hOK
  rw [hhead0] at hab
  have hall : (Finset.Ico 1 m).filter (fun k : ℕ => ((0 : ℕ) : ℝ) ≤ (k : ℝ) / m * D) = Finset.Ico 1 m := by
    apply Finset.filter_true_of_mem; intro k _; push_cast; positivity
  have hc0 : cntF m ((0 : ℕ) : ℝ) = 0 := by
    unfold cntF
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_false_of_mem
    intro k _; push_cast; push_neg; positivity
  rw [hall, hc0] at hab
  simp only [Nat.cast_zero, sub_zero, zero_mul, zero_div, add_zero] at hab
  have hP := abel_fst_ge cells (cells.map Fc)
  have hcorr := halfCorrUp_ge (abel false cells (cells.map Fc)).1 (abel false cells (cells.map Fc)).2.1 (abel false cells (cells.map Fc)).2.2
    mc m2 m hmc hlo hhi
  rw [abel_snd, abel_thd] at hcorr
  set A : ℕ := (abelRev false cells (cells.map Fc)).2.1 with hA
  set Qp : ℕ := (abelRev false cells (cells.map Fc)).2.2.1 with hQp
  set Qn : ℕ := (abelRev false cells (cells.map Fc)).2.2.2 with hQn
  set S : ℝ := ∑ k ∈ Finset.Ico 1 m, ysum m s ((k : ℝ) / m) with hS'
  set P : ℕ := (abel false cells (cells.map Fc)).1 with hPdef
  set corr : ℕ := halfCorrUp (abel false cells (cells.map Fc)) mc m2 with hcorrdef
  have hS2 : S / (m : ℝ) ^ 2 ≤ (corr : ℝ) / D := by
    have h1 : S / (m : ℝ) ^ 2 ≤ (((m : ℝ) * A / D + Qp - Qn) / D) / (m : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hab (by positivity)
    have h2 : (((m : ℝ) * A / D + Qp - Qn) / D) / (m : ℝ) ^ 2 = (((A : ℝ) / D) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D := by
      have hm0 : (m : ℝ) ≠ 0 := hmR.ne'
      have hD0 : (D : ℝ) ≠ 0 := hD.ne'
      first | (field_simp; ring) | field_simp | ring
    have h3 : ((A : ℝ) / D) / m ≤ (P : ℝ) / m := div_le_div_of_nonneg_right hP hmR.le
    have h4 : (((A : ℝ) / D) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D ≤ ((P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D := by
      refine div_le_div_of_nonneg_right ?_ hD.le; linarith
    have h5 : ((P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D ≤ (corr : ℝ) / D :=
      div_le_div_of_nonneg_right hcorr hD.le
    linarith
  have hmain : (1 + 1 / (m : ℝ)) * (g0f m s * g0f m s) * (1 / 16) * D ≤ (mainI.2 : ℝ) := by
    have h1 := mem_add mem_ONE hiM
    have h3 := mem_mul hg00 hg00 hg0 hg0
    have h4 := mem_mul (by have := (div_pos one_pos hmR).le; linarith) (mul_nonneg hg00 hg00) h1 h3
    have h5 := mem_mul (mul_nonneg (by have := (div_pos one_pos hmR).le; linarith) (mul_nonneg hg00 hg00)) (by norm_num) h4 mem_C116
    exact h5.2
  rw [Nat.add_eq, Nat.cast_add, add_div]
  have hmain' : (1 + 1 / (m : ℝ)) * (g0f m s * g0f m s) * (1 / 16) ≤ (mainI.2 : ℝ) / D := by
    rw [le_div_iff₀ hD]; exact hmain
  linarith
theorem blockD_sound_ex (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc m2 m : ℕ) (hmc : 1 ≤ mc) (hlo : mc ≤ m) (hhi : m ≤ m2)
    (s : ℝ) (hsp : 0 < s) (hS : Mem s (S1, S2)) (hg : gridEx m cells = true)
    (hJ : 0 < (blockVal true cells S1 S2 mc m2).2.1) :
    ((blockVal true cells S1 S2 mc m2).2.1 : ℝ) / D ≤ Dbf m s / (m : ℝ) ^ 2 := by
  have hs : 0 ≤ s := hsp.le
  have hD := D_pos
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hM : Mem (m : ℝ) (Nat.mul mc D, Nat.mul m2 D) := by
    refine ⟨?_, ?_⟩
    · show ((Nat.mul mc D : ℕ) : ℝ) ≤ (m : ℝ) * D
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hD.le
    · show (m : ℝ) * D ≤ ((Nat.mul m2 D : ℕ) : ℝ)
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) hD.le
  have hMlo : 0 < (Nat.mul mc D, Nat.mul m2 D).1 := by
    show 0 < Nat.mul mc D
    rw [Nat.mul_eq]; exact Nat.mul_pos (by omega) D_posN
  have hiM : Mem (1 / (m : ℝ)) (iinv (Nat.mul mc D, Nat.mul m2 D)) := mem_inv hmR hMlo hM
  obtain ⟨hg0, hom, hs1⟩ := n0parts_mem hs hmR hS hM hiM
  have hH := hoist_ok hs hS
  let Fc : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun c =>
    (cellU (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))
      (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1
      (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
      (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.2
      (imul (iinv (Nat.mul mc D, Nat.mul m2 D)) (iinv (Nat.mul mc D, Nat.mul m2 D))) (hoist (S1, S2)) c.1 c.2.1).2.1
  let mainI : I := imul (imul (iadd ONE (iinv (Nat.mul mc D, Nat.mul m2 D)))
      (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.1) HALF
  have e : (blockVal true cells S1 S2 mc m2).2.1 = Nat.sub mainI.1 (corrUp (abel true cells (cells.map Fc)) mc m2) := by
    show Nat.sub mainI.1 (corrUp (abel true cells ((cells.map (fun c =>
      cellU (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))
        (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1
        (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
        (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.2
        (imul (iinv (Nat.mul mc D, Nat.mul m2 D)) (iinv (Nat.mul mc D, Nat.mul m2 D))) (hoist (S1, S2)) c.1 c.2.1)).map (fun u => u.2.1))) mc m2) = _
    rw [List.map_map]
    rfl
  rw [e] at hJ ⊢
  rw [Dbf_div m hm s hsp]
  have hcell : ∀ c ∈ cells, ∀ k ∈ Finset.Ico 1 m, (c.1 : ℝ) ≤ (k : ℝ) / m * D → (k : ℝ) / m * D ≤ c.2.1 →
      dsum m s ((k : ℝ) / m) ≤ ((Fc c : ℕ) : ℝ) / D := by
    intro c _ k hk h1 h2
    rw [Finset.mem_Ico] at hk
    have hκ0 : (0 : ℝ) ≤ (k : ℝ) / m := by positivity
    have hκ1 : (k : ℝ) / m ≤ 1 := by
      rw [div_le_one hmR]; exact_mod_cast hk.2.le
    have hK : Mem ((k : ℝ) / m) (c.1, c.2.1) := ⟨h1, h2⟩
    have hM1 : D ≤ (Nat.mul mc D, Nat.mul m2 D).1 := by
      show D ≤ Nat.mul mc D
      rw [Nat.mul_eq]; exact Nat.le_mul_of_pos_left D (by omega)
    have hiM2 : Mem ((1 / (m : ℝ)) ^ 2) (imul (iinv (Nat.mul mc D, Nat.mul m2 D)) (iinv (Nat.mul mc D, Nat.mul m2 D))) :=
      mem_sq (div_pos one_pos hmR).le hiM
    have h := cellU_df (Y0 := imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
      hsp hκ0 hκ1 hmR hS hK hM hM1 hiM hH hg0 hs1 hiM2
    rw [le_div_iff₀ hD]
    exact h
  have hab := abel_exact_generic m hm (dsum m s) Fc cells hg hcell
  have hP := abel_fst_ge_any true cells (cells.map Fc)
  have hcorr : 2 * (((abel true cells (cells.map Fc)).1 : ℝ) / m + (((abel true cells (cells.map Fc)).2.1 : ℝ) -
      (abel true cells (cells.map Fc)).2.2) / (m : ℝ) ^ 2) ≤ (corrUp (abel true cells (cells.map Fc)) mc m2 : ℝ) :=
    corrUp_ge _ _ _ mc m2 m hmc hlo hhi
  rw [abel_snd_any, abel_thd_any] at hcorr
  set A : ℕ := (abelRev true cells (cells.map Fc)).2.1 with hA
  set Qp : ℕ := (abelRev true cells (cells.map Fc)).2.2.1 with hQp
  set Qn : ℕ := (abelRev true cells (cells.map Fc)).2.2.2 with hQn
  set S : ℝ := ∑ k ∈ Finset.Ico 1 m, dsum m s ((k : ℝ) / m) with hS'
  set P : ℕ := (abel true cells (cells.map Fc)).1 with hPdef
  set corr : ℕ := corrUp (abel true cells (cells.map Fc)) mc m2 with hcorrdef
  have hS2 : 2 * S / (m : ℝ) ^ 2 ≤ (corr : ℝ) / D := by
    have h1 : 2 * S / (m : ℝ) ^ 2 ≤ 2 * (((m : ℝ) * A / D + Qp - Qn) / D) / (m : ℝ) ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (by positivity); linarith
    have h2 : 2 * (((m : ℝ) * A / D + Qp - Qn) / D) / (m : ℝ) ^ 2 = 2 * (((A : ℝ) / D) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D := by
      have hm0 : (m : ℝ) ≠ 0 := hmR.ne'
      have hD0 : (D : ℝ) ≠ 0 := hD.ne'
      first | (field_simp; ring) | field_simp | ring
    have h3 : ((A : ℝ) / D) / m ≤ (P : ℝ) / m := div_le_div_of_nonneg_right hP hmR.le
    have h4 : 2 * (((A : ℝ) / D) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D ≤ 2 * ((P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D := by
      refine div_le_div_of_nonneg_right ?_ hD.le; linarith
    have h5 : 2 * ((P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D ≤ (corr : ℝ) / D :=
      div_le_div_of_nonneg_right hcorr hD.le
    linarith
  have hiM0 : (0 : ℝ) ≤ 1 / m := (div_pos one_pos hmR).le
  have hg00 : 0 ≤ g0f m s := by
    unfold g0f; exact mul_nonneg (n0f_nonneg s hs) (by linarith)
  have hmain : (mainI.1 : ℝ) ≤ ((1 + 1 / (m : ℝ)) * max (1 - g0f m s) 0 * (1 / 2)) * D := by
    have h1 := mem_add mem_ONE hiM
    have h4 := mem_mul (by linarith) (le_max_right _ _) h1 hom
    have h5 := mem_mul (mul_nonneg (by linarith) (le_max_right _ _)) (by norm_num) h4 mem_HALF
    exact h5.1
  have hlt : corr < mainI.1 := by
    have := hJ; rw [Nat.sub_eq] at this; omega
  have hmax : max (1 - g0f m s) 0 = 1 - g0f m s := by
    rcases le_total (1 - g0f m s) 0 with h | h
    · exfalso
      rw [max_eq_right h] at hmain
      have h0 : (mainI.1 : ℝ) ≤ 0 := by simpa using hmain
      have h1 : (0 : ℝ) < mainI.1 := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hlt)
      linarith
    · exact max_eq_left h
  rw [hmax] at hmain
  rw [Nat.sub_eq, Nat.cast_sub hlt.le]
  have hmain' : (mainI.1 : ℝ) / D ≤ (1 + 1 / (m : ℝ)) * (1 - g0f m s) * (1 / 2) := by
    rw [div_le_iff₀ hD]; linarith
  have e2 : ((mainI.1 : ℝ) - corr) / D = (mainI.1 : ℝ) / D - (corr : ℝ) / D := by ring
  rw [e2]
  linarith
theorem blockJ2_sound_ex (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc m2 m : ℕ) (hmc : 1 ≤ mc) (hlo : mc ≤ m) (hhi : m ≤ m2)
    (s : ℝ) (hs : 0 ≤ s) (hS : Mem s (S1, S2)) (hg : gridEx m cells = true)
    :
    J2f m s ≤ ((blockVal true cells S1 S2 mc m2).2.2.2 : ℝ) / D := by
  have hD := D_pos
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hM : Mem (m : ℝ) (Nat.mul mc D, Nat.mul m2 D) := by
    refine ⟨?_, ?_⟩
    · show ((Nat.mul mc D : ℕ) : ℝ) ≤ (m : ℝ) * D
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hD.le
    · show (m : ℝ) * D ≤ ((Nat.mul m2 D : ℕ) : ℝ)
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) hD.le
  have hMlo : 0 < (Nat.mul mc D, Nat.mul m2 D).1 := by
    show 0 < Nat.mul mc D
    rw [Nat.mul_eq]; exact Nat.mul_pos (by omega) D_posN
  have hiM : Mem (1 / (m : ℝ)) (iinv (Nat.mul mc D, Nat.mul m2 D)) := mem_inv hmR hMlo hM
  obtain ⟨hg0, hom, _⟩ := n0parts_mem hs hmR hS hM hiM
  have hH := hoist_ok hs hS
  let Fc : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun c =>
    (cellU (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))
      (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1
      (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
      (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.2
      (imul (iinv (Nat.mul mc D, Nat.mul m2 D)) (iinv (Nat.mul mc D, Nat.mul m2 D))) (hoist (S1, S2)) c.1 c.2.1).2.2
  let mainI : I := imul (imul (iadd ONE (iinv (Nat.mul mc D, Nat.mul m2 D)))
      (imul (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1
        (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)) C116
  have e : (blockVal true cells S1 S2 mc m2).2.2.2 = Nat.add mainI.2 (halfCorrUp (abel true cells (cells.map Fc)) mc m2) := by
    show Nat.add mainI.2 (halfCorrUp (abel true cells ((cells.map (fun c =>
      cellU (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))
        (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1
        (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
        (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.2
        (imul (iinv (Nat.mul mc D, Nat.mul m2 D)) (iinv (Nat.mul mc D, Nat.mul m2 D))) (hoist (S1, S2)) c.1 c.2.1)).map (fun u => u.2.2))) mc m2) = _
    rw [List.map_map]
    rfl
  rw [e]
  have hY0m : Mem ((m : ℝ) * (1 / 2) * g0f m s)
      (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1) := by
    have hg00 : 0 ≤ g0f m s := by unfold g0f; exact mul_nonneg (n0f_nonneg s hs) (by positivity)
    exact mem_mul (mul_nonneg hmR.le (by norm_num)) hg00 (mem_mul hmR.le (by norm_num) hM mem_HALF) hg0
  have hg00 : 0 ≤ g0f m s := by unfold g0f; exact mul_nonneg (n0f_nonneg s hs) (by positivity)
  have hJ2 : J2f m s = (1 + 1 / (m : ℝ)) * (g0f m s * g0f m s) * (1 / 16) + (∑ k ∈ Finset.Ico 1 m, ysum m s ((k : ℝ) / m)) / (m : ℝ) ^ 2 := by
    unfold J2f ysum
    have hm0 : (m : ℝ) ≠ 0 := hmR.ne'
    rw [add_div, Finset.sum_div, Finset.sum_div]
    congr 1
    · first | (field_simp; ring) | field_simp | ring
    · apply Finset.sum_congr rfl; intro k _; first | (field_simp; ring) | field_simp | ring
  rw [hJ2]
  have hcell : ∀ c ∈ cells, ∀ k ∈ Finset.Ico 1 m, (c.1 : ℝ) ≤ (k : ℝ) / m * D → (k : ℝ) / m * D ≤ c.2.1 →
      ysum m s ((k : ℝ) / m) ≤ ((Fc c : ℕ) : ℝ) / D := by
    intro c _ k hk h1 h2
    rw [Finset.mem_Ico] at hk
    have hκ0 : (0 : ℝ) ≤ (k : ℝ) / m := by positivity
    have hκ1 : (k : ℝ) / m ≤ 1 := by rw [div_le_one hmR]; exact_mod_cast hk.2.le
    have hK : Mem ((k : ℝ) / m) (c.1, c.2.1) := ⟨h1, h2⟩
    have h := cellU_yf (g0 := (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1)
      (s1 := (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).2.2)
      (iM2 := imul (iinv (Nat.mul mc D, Nat.mul m2 D)) (iinv (Nat.mul mc D, Nat.mul m2 D)))
      hs hκ0 hκ1 hmR hS hK hM hiM hH hY0m hg00
    rw [le_div_iff₀ hD]
    exact h
  have hab := abel_exact_generic m hm (ysum m s) Fc cells hg hcell
  have hP := abel_fst_ge_any true cells (cells.map Fc)
  have hcorr := halfCorrUp_ge (abel true cells (cells.map Fc)).1 (abel true cells (cells.map Fc)).2.1 (abel true cells (cells.map Fc)).2.2
    mc m2 m hmc hlo hhi
  rw [abel_snd_any, abel_thd_any] at hcorr
  set A : ℕ := (abelRev true cells (cells.map Fc)).2.1 with hA
  set Qp : ℕ := (abelRev true cells (cells.map Fc)).2.2.1 with hQp
  set Qn : ℕ := (abelRev true cells (cells.map Fc)).2.2.2 with hQn
  set S : ℝ := ∑ k ∈ Finset.Ico 1 m, ysum m s ((k : ℝ) / m) with hS'
  set P : ℕ := (abel true cells (cells.map Fc)).1 with hPdef
  set corr : ℕ := halfCorrUp (abel true cells (cells.map Fc)) mc m2 with hcorrdef
  have hS2 : S / (m : ℝ) ^ 2 ≤ (corr : ℝ) / D := by
    have h1 : S / (m : ℝ) ^ 2 ≤ (((m : ℝ) * A / D + Qp - Qn) / D) / (m : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hab (by positivity)
    have h2 : (((m : ℝ) * A / D + Qp - Qn) / D) / (m : ℝ) ^ 2 = (((A : ℝ) / D) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D := by
      have hm0 : (m : ℝ) ≠ 0 := hmR.ne'
      have hD0 : (D : ℝ) ≠ 0 := hD.ne'
      first | (field_simp; ring) | field_simp | ring
    have h3 : ((A : ℝ) / D) / m ≤ (P : ℝ) / m := div_le_div_of_nonneg_right hP hmR.le
    have h4 : (((A : ℝ) / D) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D ≤ ((P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D := by
      refine div_le_div_of_nonneg_right ?_ hD.le; linarith
    have h5 : ((P : ℝ) / m + ((Qp : ℝ) - Qn) / (m : ℝ) ^ 2) / D ≤ (corr : ℝ) / D :=
      div_le_div_of_nonneg_right hcorr hD.le
    linarith
  have hmain : (1 + 1 / (m : ℝ)) * (g0f m s * g0f m s) * (1 / 16) * D ≤ (mainI.2 : ℝ) := by
    have h1 := mem_add mem_ONE hiM
    have h3 := mem_mul hg00 hg00 hg0 hg0
    have h4 := mem_mul (by have := (div_pos one_pos hmR).le; linarith) (mul_nonneg hg00 hg00) h1 h3
    have h5 := mem_mul (mul_nonneg (by have := (div_pos one_pos hmR).le; linarith) (mul_nonneg hg00 hg00)) (by norm_num) h4 mem_C116
    exact h5.2
  rw [Nat.add_eq, Nat.cast_add, add_div]
  have hmain' : (1 + 1 / (m : ℝ)) * (g0f m s * g0f m s) * (1 / 16) ≤ (mainI.2 : ℝ) / D := by
    rw [le_div_iff₀ hD]; exact hmain
  linarith
lemma s1f_mono {s s' : ℝ} (hs : 0 ≤ s) (h : s ≤ s') : s1f s ≤ s1f s' := by
  unfold s1f; exact Real.sqrt_le_sqrt (by nlinarith)
lemma skf_mono {s s' : ℝ} (κ : ℝ) (hs : 0 ≤ s) (h : s ≤ s') : skf s κ ≤ skf s' κ := by
  unfold skf; apply Real.sqrt_le_sqrt
  have : s ^ 2 ≤ s' ^ 2 := by nlinarith
  nlinarith [sq_nonneg κ]
lemma cross_sk {s s' : ℝ} (κ : ℝ) (hs : 0 ≤ s) (h : s ≤ s') : s * skf s' κ ≤ s' * skf s κ := by
  have hs' : 0 ≤ s' := le_trans hs h
  have hsk := skf_pos s κ; have hsk' := skf_pos s' κ
  have e1 : skf s κ ^ 2 = 1 + s ^ 2 * κ ^ 2 := by unfold skf; rw [Real.sq_sqrt (by positivity)]
  have e2 : skf s' κ ^ 2 = 1 + s' ^ 2 * κ ^ 2 := by unfold skf; rw [Real.sq_sqrt (by positivity)]
  have hss : s ^ 2 ≤ s' ^ 2 := by nlinarith
  have hsq : (s * skf s' κ) ^ 2 ≤ (s' * skf s κ) ^ 2 := by
    rw [mul_pow, mul_pow, e1, e2]
    nlinarith [sq_nonneg κ, mul_nonneg (sq_nonneg s) (sq_nonneg κ)]
  nlinarith [hsq, mul_nonneg hs hsk'.le, mul_nonneg hs' hsk.le]
lemma iRf_mono {s s' : ℝ} (κ : ℝ) (hs : 0 ≤ s) (h : s ≤ s') : iRf s κ ≤ iRf s' κ := by
  unfold iRf
  rw [div_le_div_iff₀ (skf_pos s κ) (skf_pos s' κ)]
  exact cross_sk κ hs h
lemma nf_mono {s s' : ℝ} (κ : ℝ) (hs : 0 ≤ s) (h : s ≤ s') (hκ : κ ^ 2 ≤ 1) : nf s κ ≤ nf s' κ := by
  unfold nf
  have h1 := s1f_pos s; have h2 := skf_pos s κ; have h3 := s1f_pos s'; have h4 := skf_pos s' κ
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have c1 : s * s1f s' ≤ s' * s1f s := by
    have := cross_sk 1 hs h
    unfold skf at this; unfold s1f; simpa using this
  have c2 := cross_sk κ hs h
  have hk : 0 ≤ 1 - κ ^ 2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left c1 hk, mul_le_mul_of_nonneg_left c2 hk]
lemma ef_mono (m : ℝ) (hm : 0 < m) {s s' : ℝ} (κ : ℝ) (hs : 0 ≤ s) (h : s ≤ s') : ef m s κ ≤ ef m s' κ := by
  unfold ef
  have := iRf_mono κ hs h
  have hm1 : 0 ≤ 1 / m := (div_pos one_pos hm).le
  nlinarith
lemma Vnf_anti (m : ℝ) {s s' : ℝ} (κ : ℝ) (hs : 0 ≤ s) (h : s ≤ s') (hκ : κ ^ 2 ≤ 1) : Vnf m s' κ ≤ Vnf m s κ := by
  unfold Vnf
  have h1 := s1f_mono hs h; have h2 := skf_mono κ hs h
  have p1 := s1f_pos s; have p2 := skf_pos s κ
  have hk : 0 ≤ 1 - κ ^ 2 := by linarith
  have hden : 4 * ((s1f s + skf s κ) * skf s κ) ≤ 4 * ((s1f s' + skf s' κ) * skf s' κ) := by
    have := mul_le_mul (add_le_add h1 h2) h2 p2.le (by linarith [s1f_pos s', skf_pos s' κ])
    linarith
  have := div_le_div_of_nonneg_left hk (by positivity) hden
  linarith
lemma Ytf_ge (m s κ : ℝ) (hm : 0 < m) (hs : 0 ≤ s) (hκ : κ ^ 2 ≤ 1) : m / 2 * nf s κ ≤ Ytf m s κ := by
  unfold Ytf
  have hn := nf_nonneg s κ hs hκ
  have hi : 0 ≤ isk2f s κ := by unfold isk2f; positivity
  nlinarith
def ptNl (S1 S2 : ℕ) (c : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  (idiv (imul (S1, S2) (isub ONE (imul (c.1, c.2.1) (c.1, c.2.1))))
    (iadd (isq (iadd ONE (imul (S1, S2) (S1, S2)))) (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1))))))).1
def ptEh (S1 S2 m1 m2 : ℕ) (c : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  (imul C008 (imul (idiv (S1, S2) (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1))))))
    (iinv (Nat.mul m1 D, Nat.mul m2 D)))).2
lemma ptLists_eq (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc m1 m2 : ℕ) :
    ptLists cells S1 S2 mc m1 m2 = cells.map (fun c => (ptVv S1 S2 mc m2 c, ptNl S1 S2 c, ptEh S1 S2 m1 m2 c)) := rfl
lemma lo_sub_max {x y : ℝ} {a b : I} (hx : Lo x a) (hy : Up y b) : Lo (max 0 (x - y)) (isub a b) := by
  unfold Up Lo at *
  have hD := D_pos
  simp only [isub, Nat.sub_eq]
  rcases le_total b.2 a.1 with h | h
  · rw [Nat.cast_sub h]
    have : ((a.1 : ℝ) - b.2) ≤ (x - y) * D := by rw [sub_mul]; linarith
    exact le_trans this (mul_le_mul_of_nonneg_right (le_max_right _ _) hD.le)
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    exact mul_nonneg (le_max_left _ _) hD.le
lemma ptNl_lo {S1 S2 : ℕ} {c : ℕ × ℕ × ℕ × ℕ × ℕ} {s κ : ℝ} (hs : 0 ≤ s) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hS : Mem s (S1, S2)) (hK : Mem κ (c.1, c.2.1)) : Lo (nf s κ) (idiv (imul (S1, S2) (isub ONE (imul (c.1, c.2.1) (c.1, c.2.1))))
      (iadd (isq (iadd ONE (imul (S1, S2) (S1, S2)))) (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1))))))) := by
  have hκ2 : κ ^ 2 ≤ 1 := by nlinarith
  have hs2 : Mem (s ^ 2) (imul (S1, S2) (S1, S2)) := mem_sq hs hS
  have hk2 : Mem (κ ^ 2) (imul (c.1, c.2.1) (c.1, c.2.1)) := mem_sq hκ0 hK
  have hom : Mem (1 - κ ^ 2) (isub ONE (imul (c.1, c.2.1) (c.1, c.2.1))) := mem_sub' hκ2 mem_ONE hk2
  have hs1 : Mem (s1f s) (isq (iadd ONE (imul (S1, S2) (S1, S2)))) := by
    unfold s1f; exact mem_sqrt (by positivity) (mem_one_add hs2)
  have hsk : Mem (skf s κ) (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1))))) := by
    unfold skf; exact mem_sqrt (by positivity) (mem_one_add (mem_mul (by positivity) (by positivity) hs2 hk2))
  have hlo : 0 < (iadd (isq (iadd ONE (imul (S1, S2) (S1, S2)))) (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1)))))).1 :=
    lt_of_lt_of_le D_posN (le_trans (D_le_isq_one_add _) (Nat.le_add_right _ _))
  have h := mem_div (mul_nonneg hs (by linarith)) (add_pos (s1f_pos s) (skf_pos s κ)) hlo (mem_mul hs (by linarith) hS hom) (mem_add hs1 hsk)
  exact lo_of_mem h
lemma ptEh_up {S1 S2 m1 m2 : ℕ} {c : ℕ × ℕ × ℕ × ℕ × ℕ} {s κ m : ℝ} (hs : 0 ≤ s) (hκ0 : 0 ≤ κ) (hm : 0 < m)
    (hS : Mem s (S1, S2)) (hK : Mem κ (c.1, c.2.1)) (hM : Mem m (Nat.mul m1 D, Nat.mul m2 D)) (hMlo : 0 < (Nat.mul m1 D, Nat.mul m2 D).1) :
    Up (ef m s κ) (imul C008 (imul (idiv (S1, S2) (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1))))))
      (iinv (Nat.mul m1 D, Nat.mul m2 D)))) := by
  have hs2 : Mem (s ^ 2) (imul (S1, S2) (S1, S2)) := mem_sq hs hS
  have hk2 : Mem (κ ^ 2) (imul (c.1, c.2.1) (c.1, c.2.1)) := mem_sq hκ0 hK
  have hsk : Mem (skf s κ) (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1))))) := by
    unfold skf; exact mem_sqrt (by positivity) (mem_one_add (mem_mul (by positivity) (by positivity) hs2 hk2))
  have hsklo : 0 < (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1))))).1 :=
    lt_of_lt_of_le D_posN (D_le_isq_one_add _)
  have hiR : Mem (iRf s κ) (idiv (S1, S2) (isq (iadd ONE (imul (imul (S1, S2) (S1, S2)) (imul (c.1, c.2.1) (c.1, c.2.1)))))) :=
    mem_div hs (skf_pos s κ) hsklo hS hsk
  have hiM : Mem (1 / m) (iinv (Nat.mul m1 D, Nat.mul m2 D)) := mem_inv hm hMlo hM
  have hiR0 : 0 ≤ iRf s κ := div_nonneg hs (skf_pos s κ).le
  unfold ef
  exact up_of_mem (mem_mul (by norm_num) (mul_nonneg hiR0 (div_pos one_pos hm).le) mem_C008 (mem_mul hiR0 (div_pos one_pos hm).le hiR hiM))
def sbU (tap taq mcr : ℕ) (x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : ℕ :=
  (imul (x.1.1, x.1.1) (expnegUp (imul (cq tap taq) (isub (imul (Nat.div (Nat.mul mcr D) 2, Nat.div (Nat.mul mcr D) 2) (x.1.2.1, x.1.2.1))
      (x.2.2.2, x.2.2.2))).1, expnegUp (imul (cq tap taq) (isub (imul (Nat.div (Nat.mul mcr D) 2, Nat.div (Nat.mul mcr D) 2) (x.1.2.1, x.1.2.1))
      (x.2.2.2, x.2.2.2))).1)).2
lemma sbExp_eq (ex : Bool) (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (L0 Lb : List (ℕ × ℕ × ℕ)) (tap taq mcr : ℕ) :
    sbExp ex cells L0 Lb tap taq mcr = Nat.add (abel ex cells ((L0.zip Lb).map (sbU tap taq mcr))).1
      (cdiv (Nat.sub (abel ex cells ((L0.zip Lb).map (sbU tap taq mcr))).2.1 (abel ex cells ((L0.zip Lb).map (sbU tap taq mcr))).2.2) mcr) := rfl
lemma lo_half (mcr : ℕ) : Lo ((mcr : ℝ) / 2) (Nat.div (Nat.mul mcr D) 2, Nat.div (Nat.mul mcr D) 2) := by
  show ((Nat.div (Nat.mul mcr D) 2 : ℕ) : ℝ) ≤ (mcr : ℝ) / 2 * D
  rw [Nat.mul_eq]
  calc ((Nat.div (mcr * D) 2 : ℕ) : ℝ) ≤ ((mcr * D : ℕ) : ℝ) / 2 := by
        have := (Nat.cast_div_le : (((mcr * D) / 2 : ℕ) : ℝ) ≤ ((mcr * D : ℕ) : ℝ) / ((2 : ℕ) : ℝ)); push_cast at this ⊢; exact this
    _ = (mcr : ℝ) / 2 * D := by push_cast; ring
lemma sbU_ge {tap taq mcr : ℕ} {x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)} {v n e : ℝ} (htaq : 0 < taq) (hv0 : 0 ≤ v) (hn0 : 0 ≤ n)
    (hv0' : v * D ≤ (x.1.1 : ℝ)) (hn0' : (x.1.2.1 : ℝ) ≤ n * D) (he0' : e * D ≤ (x.2.2.2 : ℝ)) :
    v * Real.exp (-((tap : ℝ) / taq * max 0 ((mcr : ℝ) / 2 * n - e))) * D ≤ (sbU tap taq mcr x : ℝ) := by
  have hv : Up v (x.1.1, x.1.1) := hv0'
  have hn : Lo n (x.1.2.1, x.1.2.1) := hn0'
  have he : Up e (x.2.2.2, x.2.2.2) := he0'
  have hlo : Lo (max 0 ((mcr : ℝ) / 2 * n - e)) (isub (imul (Nat.div (Nat.mul mcr D) 2, Nat.div (Nat.mul mcr D) 2) (x.1.2.1, x.1.2.1)) (x.2.2.2, x.2.2.2)) :=
    lo_sub_max (lo_mul (by positivity) hn0 (lo_half mcr) hn) he
  have hT : Lo ((tap : ℝ) / taq) (cq tap taq) := lo_of_mem (mem_cq tap taq htaq)
  have hE := expnegUp_ub _ ((tap : ℝ) / taq * max 0 ((mcr : ℝ) / 2 * n - e)) (lo_mul (by positivity) (le_max_left _ _) hT hlo)
  have h := up_mul hv0 (Real.exp_pos _).le hv hE
  exact h
theorem Ksf_ge_JI (m : ℕ) (hm : 0 < m) (s τ : ℝ) (hs : 0 < s) (hτ : 0 ≤ τ) :
    (τ - τ * Real.exp (-(τ * ((m : ℝ) * (1 / 2) * g0f m s)))) / 2 * Dbf m s ≤ Ksf m s τ := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hg := g0f_pos m s hmR hs
  set Y0 : ℝ := (m : ℝ) * (1 / 2) * g0f m s with hY0
  have hY0p : 0 < Y0 := by rw [hY0]; positivity
  have h1 := chi_tangent τ ((m : ℝ) / 2) Y0
  set c' : ℝ := (τ - τ * Real.exp (-(τ * Y0))) / 2 with hc'
  have hc'0 : 0 ≤ c' := by
    rw [hc']
    have : Real.exp (-(τ * Y0)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith
  have hterm : ∀ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) *
      ((τ - τ * Real.exp (-(τ * (Y0 + ef m s ((k : ℝ) / m))))) / 2 * ef m s ((k : ℝ) / m)) ≤
      ((m : ℝ) + 1 - k) * (c' * (ef m s ((k : ℝ) / m) * (1 + ef m s ((k : ℝ) / m) / Y0))) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk0 : (0 : ℝ) ≤ (m : ℝ) + 1 - k := by have : (k : ℝ) < m := (by exact_mod_cast hk.2); linarith
    have he0 := ef_nonneg m s ((k : ℝ) / m) hmR hs.le
    apply mul_le_mul_of_nonneg_left _ hk0
    have hr := chid_ratio τ Y0 (ef m s ((k : ℝ) / m)) hτ hY0p he0
    have hr' : 1 - Real.exp (-(τ * (Y0 + ef m s ((k : ℝ) / m)))) ≤
        (1 + ef m s ((k : ℝ) / m) / Y0) * (1 - Real.exp (-(τ * Y0))) := by
      have e : (1 + ef m s ((k : ℝ) / m) / Y0) = (Y0 + ef m s ((k : ℝ) / m)) / Y0 := by field_simp
      rw [e, div_mul_eq_mul_div, le_div_iff₀ hY0p]
      linarith
    have := mul_le_mul_of_nonneg_left hr' (mul_nonneg (mul_nonneg hτ (by norm_num : (0 : ℝ) ≤ 1 / 2)) he0)
    rw [hc']
    nlinarith
  have hsum := Finset.sum_le_sum hterm
  unfold Ksf Dbf
  rw [← hY0]
  have eb : ∀ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ef m s ((k : ℝ) / m) * (1 + eoBf m s ((k : ℝ) / m)) =
      ((m : ℝ) + 1 - k) * (ef m s ((k : ℝ) / m) * (1 + ef m s ((k : ℝ) / m) / Y0)) := by
    intro k _
    unfold eoBf
    rw [← hY0]; ring
  rw [Finset.sum_congr rfl eb]
  set SR : ℝ := ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (ef m s ((k : ℝ) / m) * (1 + ef m s ((k : ℝ) / m) / Y0)) with hSR
  have hSR' : ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (c' * (ef m s ((k : ℝ) / m) * (1 + ef m s ((k : ℝ) / m) / Y0))) = c' * SR := by
    rw [hSR, Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
  rw [hSR'] at hsum
  have hN : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 hN
  have e3 : (m : ℝ) * (1 / 2) * g0f m s = Y0 := hY0.symm
  nlinarith [h2, hsum]
theorem Pa_real {p q m2 sa Jl : ℕ} (hq : 0 < q) (hok : p * p * m2 * sa < 6 * (q * q) * Jl)
    {τ m S I : ℝ} (hτ0 : 0 < τ) (hτ : τ ≤ (p : ℝ) / q) (hm0 : 0 < m) (hm : m ≤ m2)
    (hS : S ≤ m ^ 4 * sa / D) (hI : τ * (m ^ 3 * Jl / D) ≤ I) :
    τ ^ 2 / 6 * S < I / τ := by
  have hD := D_pos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hokR : (p : ℝ) * p * m2 * sa < 6 * ((q : ℝ) * q) * Jl := by exact_mod_cast hok
  have hsa : (0 : ℝ) ≤ sa := Nat.cast_nonneg _
  have h1 : τ ^ 2 * m * sa ≤ ((p : ℝ) / q) ^ 2 * m2 * sa := by
    apply mul_le_mul_of_nonneg_right _ hsa
    exact mul_le_mul (pow_le_pow_left₀ hτ0.le hτ 2) hm hm0.le (sq_nonneg _)
  have h2 : ((p : ℝ) / q) ^ 2 * m2 * sa < 6 * Jl := by
    have e : ((p : ℝ) / q) ^ 2 * m2 * sa = (p : ℝ) * p * m2 * sa / ((q : ℝ) * q) := by field_simp
    rw [e, div_lt_iff₀ (by positivity)]
    linarith
  have hIt : m ^ 3 * Jl / D ≤ I / τ := by rw [le_div_iff₀ hτ0]; linarith
  have h3 : τ ^ 2 / 6 * S ≤ τ ^ 2 / 6 * (m ^ 4 * sa / D) := mul_le_mul_of_nonneg_left hS (by positivity)
  have h4 : τ ^ 2 / 6 * (m ^ 4 * sa / D) < m ^ 3 * Jl / D := by
    have e : τ ^ 2 / 6 * (m ^ 4 * sa / D) = m ^ 3 * (τ ^ 2 * m * sa) / (6 * D) := by ring
    rw [e, div_lt_div_iff₀ (by positivity) hD]
    have hm3 : 0 < m ^ 3 := by positivity
    have := mul_lt_mul_of_pos_left (lt_of_le_of_lt h1 h2) hm3
    nlinarith
  linarith
lemma F_le_fJ (p q m2 : ℕ) (hq : 0 < q) (hp : 0 < p) (hm2 : 0 < m2) (x : ℝ) (hx0 : 0 < x) (hx : x ≤ (p : ℝ) * m2 / (2 * q)) :
    (if Nat.blt (Nat.mul 2 q) (Nat.mul p m2) then
        ((Nat.mul (Nat.mul 2 q) (Nat.sub (Nat.mul p m2) (Nat.mul 2 q)) : ℕ) : ℝ) / ((Nat.mul (Nat.mul p m2) (Nat.mul p m2) : ℕ) : ℝ)
      else ((Nat.sub (Nat.mul 6 q) (Nat.mul p m2) : ℕ) : ℝ) / ((Nat.mul 12 q : ℕ) : ℝ)) ≤ fJ x := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hmR : (0 : ℝ) < m2 := by exact_mod_cast hm2
  set x0 : ℝ := (p : ℝ) * m2 / (2 * q) with hx0def
  have hx0p : 0 < x0 := by rw [hx0def]; positivity
  have hmono : fJ x0 ≤ fJ x := fJ_antitone (Set.mem_Ioi.mpr hx0) (Set.mem_Ioi.mpr hx0p) hx
  split
  · rename_i h
    have hlt : 2 * q < p * m2 := by simpa [Nat.blt_eq, Nat.mul_eq] using h
    have hsub : ((Nat.sub (Nat.mul p m2) (Nat.mul 2 q) : ℕ) : ℝ) = (p : ℝ) * m2 - 2 * q := by
      rw [Nat.sub_eq, Nat.mul_eq, Nat.mul_eq, Nat.cast_sub hlt.le]; push_cast; ring
    have e : ((Nat.mul (Nat.mul 2 q) (Nat.sub (Nat.mul p m2) (Nat.mul 2 q)) : ℕ) : ℝ) / ((Nat.mul (Nat.mul p m2) (Nat.mul p m2) : ℕ) : ℝ) =
        (x0 - 1) / x0 ^ 2 := by
      rw [show ((Nat.mul (Nat.mul 2 q) (Nat.sub (Nat.mul p m2) (Nat.mul 2 q)) : ℕ) : ℝ) = (2 * q) * ((p : ℝ) * m2 - 2 * q) by
            rw [Nat.mul_eq, Nat.cast_mul, hsub, Nat.mul_eq]; push_cast; ring,
          show ((Nat.mul (Nat.mul p m2) (Nat.mul p m2) : ℕ) : ℝ) = ((p : ℝ) * m2) * ((p : ℝ) * m2) by
            simp only [Nat.mul_eq]; push_cast; ring, hx0def]
      first | (field_simp; ring) | field_simp
    rw [e]
    exact le_trans (fJ_ge1 x0 hx0p) hmono
  · rename_i h
    have hle : p * m2 ≤ 2 * q := by
      have : ¬ (2 * q < p * m2) := by simpa [Nat.blt_eq, Nat.mul_eq] using h
      omega
    have hsub : ((Nat.sub (Nat.mul 6 q) (Nat.mul p m2) : ℕ) : ℝ) = 6 * q - (p : ℝ) * m2 := by
      rw [Nat.sub_eq, Nat.mul_eq, Nat.mul_eq, Nat.cast_sub (by omega)]; push_cast; ring
    have e : ((Nat.sub (Nat.mul 6 q) (Nat.mul p m2) : ℕ) : ℝ) / ((Nat.mul 12 q : ℕ) : ℝ) = 1 / 2 - x0 / 6 := by
      rw [hsub, show ((Nat.mul 12 q : ℕ) : ℝ) = 12 * q by rw [Nat.mul_eq]; push_cast; ring, hx0def]
      first | (field_simp; ring) | field_simp
    rw [e]
    exact le_trans (fJ_ge2 x0 hx0p) hmono
theorem Pb_of_okII {p q m2 Sb J2c Fn Fd : ℕ} (hq : 0 < q) (hFd : 0 < Fd)
    (hok : 8 * m2 * Fd * (p * p * (m2 * Sb) + 24 * (q * q) * J2c) < 24 * (q * q) * D * (m2 + 1) * Fn)
    (m : ℕ) (hm : 0 < m) (hmm : m ≤ m2) (s τ : ℝ) (hs : 0 ≤ s) (hτ0 : 0 < τ) (hτ : τ ≤ (p : ℝ) / q)
    (hJ2 : J2f m s ≤ (J2c : ℝ) / D) (hF : (Fn : ℝ) / Fd ≤ fJ (τ * m / 2)) {S : ℝ} (hS : S ≤ (m : ℝ) ^ 4 * Sb / D) :
    τ ^ 4 / 24 * S < Ksf m s τ := by
  have hD := D_pos
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmm' : (m : ℝ) ≤ m2 := by exact_mod_cast hmm
  have h1 := okII_real hq hFd hok hτ0.le hτ hmR hmm' hF
  have hK := Ksf_ge_JII m hm s τ hs hτ0
  have hτm : 0 < τ ^ 2 * (m : ℝ) ^ 3 := by positivity
  have h2 : τ ^ 2 * (m : ℝ) ^ 3 * (τ ^ 2 * m * Sb / (24 * D)) < τ ^ 2 * (m : ℝ) ^ 3 * ((1 + 1 / (m : ℝ)) * fJ (τ * m / 2) / 8 - J2f m s) := by
    apply mul_lt_mul_of_pos_left _ hτm
    linarith
  have h3 : τ ^ 4 / 24 * S ≤ τ ^ 4 / 24 * ((m : ℝ) ^ 4 * Sb / D) := mul_le_mul_of_nonneg_left hS (by positivity)
  have e : τ ^ 4 / 24 * ((m : ℝ) ^ 4 * Sb / D) = τ ^ 2 * (m : ℝ) ^ 3 * (τ ^ 2 * m * Sb / (24 * D)) := by ring
  linarith
theorem Pb_of_okI {p q m2 Sb Dn eb B : ℕ} (hq : 0 < q) (hp : 0 < p) (hDn : 0 < Dn)
    (hok : 2 * p ^ 3 * (m2 * m2) * (Sb * D) < 24 * q ^ 3 * ((D - eb) * Dn)) (heb : eb < D)
    (hebE : (D : ℝ) * Real.exp (-((p : ℝ) / q * ((B : ℝ) / D))) ≤ eb)
    (m : ℕ) (hm : 0 < m) (hmm : m ≤ m2) (s τ : ℝ) (hs : 0 < s) (hτ0 : 0 < τ) (hτ : τ ≤ (p : ℝ) / q)
    (hB : (B : ℝ) / D ≤ (m : ℝ) * (1 / 2) * g0f m s) (hDb : (Dn : ℝ) / D ≤ Dbf m s / (m : ℝ) ^ 2)
    {S : ℝ} (hS : S ≤ (m : ℝ) ^ 4 * Sb / D) :
    τ ^ 4 / 24 * S < Ksf m s τ := by
  have hD := D_pos
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmm' : (m : ℝ) ≤ m2 := by exact_mod_cast hmm
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have htb : (0 : ℝ) < (p : ℝ) / q := by positivity
  have hp0 : (p : ℝ) ≠ 0 := hpR.ne'
  have hq0 : (q : ℝ) ≠ 0 := hqR.ne'
  set B' : ℝ := (B : ℝ) / D with hB'
  have hB'0 : 0 ≤ B' := by rw [hB']; positivity
  set E : ℝ := Real.exp (-((p : ℝ) / q * B')) with hE
  have h1 := okI_real hq hp hDn hok heb hτ0.le hτ hmR.le hmm' hebE
  have hE1 : E < 1 := by
    have : (D : ℝ) * E < D := lt_of_le_of_lt hebE (by exact_mod_cast heb)
    nlinarith
  set Y0 : ℝ := (m : ℝ) * (1 / 2) * g0f m s with hY0
  have hK := Ksf_ge_JI m hm s τ hs hτ0.le
  rw [← hY0] at hK
  have hexpY : Real.exp (-(τ * Y0)) ≤ Real.exp (-(τ * B')) := Real.exp_le_exp.mpr (by nlinarith)
  have hanti := omexp_div_antitone B' hB'0 (Set.mem_Ioi.mpr hτ0) (Set.mem_Ioi.mpr htb) hτ
  simp only at hanti
  have hc : τ ^ 2 * ((1 - E) / (2 * ((p : ℝ) / q))) ≤ (τ - τ * Real.exp (-(τ * Y0))) / 2 := by
    have a1 : (1 - E) / ((p : ℝ) / q) ≤ (1 - Real.exp (-(τ * B'))) / τ := by rw [hE]; exact hanti
    have a2 : τ * ((1 - E) / ((p : ℝ) / q)) ≤ 1 - Real.exp (-(τ * B')) := by
      have := (le_div_iff₀ hτ0).mp a1
      linarith
    have e1 : τ ^ 2 * ((1 - E) / (2 * ((p : ℝ) / q))) = τ * (τ * ((1 - E) / ((p : ℝ) / q))) / 2 := by
      first | (field_simp; ring) | field_simp | ring
    rw [e1]
    have a3 : τ * (τ * ((1 - E) / ((p : ℝ) / q))) ≤ τ * (1 - Real.exp (-(τ * Y0))) :=
      mul_le_mul_of_nonneg_left (by linarith) hτ0.le
    linarith
  have hDb' : (m : ℝ) ^ 2 * ((Dn : ℝ) / D) ≤ Dbf m s := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) ^ 2)).mp hDb
    linarith
  have hDn0 : (0 : ℝ) < (Dn : ℝ) / D := by have : (0 : ℝ) < Dn := (by exact_mod_cast hDn); positivity
  have hcoef : 0 ≤ τ ^ 2 * ((1 - E) / (2 * ((p : ℝ) / q))) := by
    have : 0 < 1 - E := by linarith
    positivity
  have hK2 : τ ^ 2 * ((1 - E) / (2 * ((p : ℝ) / q))) * ((m : ℝ) ^ 2 * ((Dn : ℝ) / D)) ≤ Ksf m s τ := by
    have c1 := mul_le_mul hc hDb' (by positivity) (le_trans hcoef hc)
    linarith
  have h3 : τ ^ 4 / 24 * S ≤ τ ^ 4 / 24 * ((m : ℝ) ^ 4 * Sb / D) := mul_le_mul_of_nonneg_left hS (by positivity)
  have e2 : τ ^ 4 / 24 * ((m : ℝ) ^ 4 * Sb / D) = τ ^ 2 * (m : ℝ) ^ 2 * (τ ^ 2 * (m : ℝ) ^ 2 * Sb / (24 * D)) := by ring
  have e3 : τ ^ 2 * ((1 - E) / (2 * ((p : ℝ) / q))) * ((m : ℝ) ^ 2 * ((Dn : ℝ) / D)) =
      τ ^ 2 * (m : ℝ) ^ 2 * ((1 - E) / (2 * ((p : ℝ) / q)) * Dn / D) := by ring
  have h4 : τ ^ 2 * (m : ℝ) ^ 2 * (τ ^ 2 * (m : ℝ) ^ 2 * Sb / (24 * D)) < τ ^ 2 * (m : ℝ) ^ 2 * ((1 - E) / (2 * ((p : ℝ) / q)) * Dn / D) :=
    mul_lt_mul_of_pos_left h1 (by positivity)
  linarith
theorem dd_H4 (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc m2 tp tq m : ℕ) (hmc : 1 ≤ mc) (hlo : mc ≤ m) (hhi : m ≤ m2)
    (htq : 0 < tq) (hg : gridOK1 m2 cells = true) (hdd : ddOK false cells S1 S2 mc m2 tp tq = true)
    (b : ℝ) (hb : 0 < b) (hS : Mem (Real.sinh (b / 2)) (S1, S2)) (τ : ℝ) (hτ : (tp : ℝ) / tq ≤ τ) :
    2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.cosh (τ * (Yh m k b + eh m k b)) + 2 <
      ((m : ℝ) + 1) * Real.cosh (τ * ((m : ℝ) / 2)) := by
  have hm : 0 < m := by omega
  have hs : 0 ≤ Real.sinh (b / 2) := (sinh_half_pos b hb).le
  have e : ∀ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.cosh (τ * (Yh m k b + eh m k b)) =
      ((m : ℝ) + 1 - k) * Real.cosh (τ * (Ytf m (Real.sinh (b / 2)) ((k : ℝ) / m) + ef m (Real.sinh (b / 2)) ((k : ℝ) / m))) := by
    intro k _
    rw [Yh_eq m k hm b hb, eh_eq m k hm b hb]
  rw [Finset.sum_congr rfl e]
  exact dd_sound cells S1 S2 mc m2 tp tq m hmc hlo hhi htq hg hdd (Real.sinh (b / 2)) hs hS τ hτ
theorem abel_col (ex : Bool) (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (U : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) (f : ℝ → ℝ) (m2 mcr m : ℕ)
    (hm : 0 < m) (hhi : m ≤ m2) (hmcr : 1 ≤ mcr) (hmcrm : mcr ≤ m)
    (hg : (ex = false ∧ gridOK1 m2 cells = true) ∨ (ex = true ∧ gridEx m cells = true))
    (hcell : ∀ c ∈ cells, ∀ k ∈ Finset.Ico 1 m, (c.1 : ℝ) ≤ (k : ℝ) / m * D → (k : ℝ) / m * D ≤ c.2.1 → f ((k : ℝ) / m) ≤ ((U c : ℕ) : ℝ) / D) :
    ∑ k ∈ Finset.Ico 1 m, f ((k : ℝ) / m) ≤
      (m : ℝ) * ((Nat.add (abel ex cells (cells.map U)).1
        (cdiv (Nat.sub (abel ex cells (cells.map U)).2.1 (abel ex cells (cells.map U)).2.2) mcr) : ℕ) : ℝ) / D := by
  have hD := D_pos
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hab : ∑ k ∈ Finset.Ico 1 m, f ((k : ℝ) / m) ≤
      ((m : ℝ) * (abelRev ex cells (cells.map U)).2.1 / D + (abelRev ex cells (cells.map U)).2.2.1 -
        (abelRev ex cells (cells.map U)).2.2.2) / D := by
    rcases hg with ⟨hex, hg⟩ | ⟨hex, hg⟩
    · subst hex
      have hgs : gstep m2 cells 0 0 0 = true := by
        unfold gridOK1 at hg; simp only [Bool.and_eq_true] at hg; exact hg.2
      have hhead0 : (cells.headD zD).1 = 0 := by
        unfold gridOK1 at hg; simp only [Bool.and_eq_true, Nat.beq_eq] at hg; exact hg.1
      have hOK := gstep_sound m m2 hm hhi f U cells 0 0 0 hgs hcell
      have hG0 : ((0 : ℕ) : ℝ) * m / D + ((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = 0 := by simp
      rw [hG0] at hOK
      have h := abel_sound m hm f cells (cells.map U) 0 hOK
      rw [hhead0] at h
      have hall : (Finset.Ico 1 m).filter (fun k : ℕ => ((0 : ℕ) : ℝ) ≤ (k : ℝ) / m * D) = Finset.Ico 1 m := by
        apply Finset.filter_true_of_mem; intro k _; push_cast; positivity
      have hc0 : cntF m ((0 : ℕ) : ℝ) = 0 := by
        unfold cntF
        apply Finset.card_eq_zero.mpr
        apply Finset.filter_false_of_mem
        intro k _; push_cast; push_neg; positivity
      rw [hall, hc0] at h
      simp only [Nat.cast_zero, sub_zero, zero_mul, zero_div, add_zero] at h
      exact h
    · subst hex
      exact abel_exact_generic m hm f U cells hg hcell
  have hP := abel_fst_ge_any ex cells (cells.map U)
  rw [abel_snd_any, abel_thd_any]
  set A : ℕ := (abelRev ex cells (cells.map U)).2.1 with hA
  set Qp : ℕ := (abelRev ex cells (cells.map U)).2.2.1 with hQp
  set Qn : ℕ := (abelRev ex cells (cells.map U)).2.2.2 with hQn
  set P : ℕ := (abel ex cells (cells.map U)).1 with hPdef
  rw [Nat.add_eq, Nat.sub_eq, Nat.cast_add]
  have hc : ((Qp : ℝ) - Qn) / m ≤ (cdiv (Qp - Qn) mcr : ℝ) := by
    rcases le_total Qn Qp with hq | hq
    · have h1 := le_cdiv (Qp - Qn) mcr (by omega)
      have hQ : ((Qp - Qn : ℕ) : ℝ) = (Qp : ℝ) - Qn := by rw [Nat.cast_sub hq]
      rw [hQ] at h1
      have hQ0 : (0 : ℝ) ≤ (Qp : ℝ) - Qn := by rw [← hQ]; exact Nat.cast_nonneg _
      have h2 : ((Qp : ℝ) - Qn) / m ≤ ((Qp : ℝ) - Qn) / mcr :=
        div_le_div_of_nonneg_left hQ0 (by exact_mod_cast (show 0 < mcr by omega)) (by exact_mod_cast hmcrm)
      linarith
    · have : ((Qp : ℝ) - Qn) / m ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by have : (Qp : ℝ) ≤ Qn := (by exact_mod_cast hq); linarith) hmR.le
      linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (cdiv (Qp - Qn) mcr : ℝ))]
  have key : (m : ℝ) * A / D + Qp - Qn ≤ (m : ℝ) * ((P : ℝ) + (cdiv (Qp - Qn) mcr : ℝ)) := by
    have h1 : (m : ℝ) * A / D ≤ (m : ℝ) * P := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hP hmR.le
    have h2 : ((Qp : ℝ) - Qn) ≤ (m : ℝ) * (cdiv (Qp - Qn) mcr : ℝ) := by
      rw [div_le_iff₀ hmR] at hc; linarith
    nlinarith
  calc ∑ k ∈ Finset.Ico 1 m, f ((k : ℝ) / m) ≤ ((m : ℝ) * A / D + Qp - Qn) / D := hab
    _ ≤ (m : ℝ) * ((P : ℝ) + (cdiv (Qp - Qn) mcr : ℝ)) / D := div_le_div_of_nonneg_right key hD.le
noncomputable def sbfR (m s sb : ℝ) (tap taq mcr : ℕ) (κ : ℝ) : ℝ :=
  vsum m s κ * Real.exp (-((tap : ℝ) / taq * max 0 ((mcr : ℝ) / 2 * nf s κ - ef m sb κ)))
def sbF (S1 S2 mc Sb1 Sb2 mcb m1 m2 tap taq mcr : ℕ) (c : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  sbU tap taq mcr ((ptVv S1 S2 mc m2 c, ptNl S1 S2 c, ptEh S1 S2 m1 m2 c), (ptVv Sb1 Sb2 mcb m2 c, ptNl Sb1 Sb2 c, ptEh Sb1 Sb2 m1 m2 c))
lemma zip_map_map {α β γ : Type} (f g : α → β) (h : β × β → γ) (l : List α) :
    ((l.map f).zip (l.map g)).map h = l.map (fun a => h (f a, g a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.zip_cons_cons, ih]
lemma sbExp_eq2 (ex : Bool) (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc Sb1 Sb2 mcb m1 m2 tap taq mcr : ℕ) :
    sbExp ex cells (ptLists cells S1 S2 mc m1 m2) (ptLists cells Sb1 Sb2 mcb m1 m2) tap taq mcr =
      Nat.add (abel ex cells (cells.map (sbF S1 S2 mc Sb1 Sb2 mcb m1 m2 tap taq mcr))).1
        (cdiv (Nat.sub (abel ex cells (cells.map (sbF S1 S2 mc Sb1 Sb2 mcb m1 m2 tap taq mcr))).2.1
          (abel ex cells (cells.map (sbF S1 S2 mc Sb1 Sb2 mcb m1 m2 tap taq mcr))).2.2) mcr) := by
  have h : ((ptLists cells S1 S2 mc m1 m2).zip (ptLists cells Sb1 Sb2 mcb m1 m2)).map (sbU tap taq mcr) =
      cells.map (sbF S1 S2 mc Sb1 Sb2 mcb m1 m2 tap taq mcr) := by
    rw [ptLists_eq, ptLists_eq, zip_map_map]
    rfl
  rw [sbExp_eq, h]
lemma sbU_ge3 {tap taq mcr V0 N0 X1 X2 X3 Eb : ℕ} {v n e : ℝ} (htaq : 0 < taq) (hv0 : 0 ≤ v) (hn0 : 0 ≤ n)
    (hv : v * D ≤ (V0 : ℝ)) (hn : (N0 : ℝ) ≤ n * D) (he : e * D ≤ (Eb : ℝ)) :
    v * Real.exp (-((tap : ℝ) / taq * max 0 ((mcr : ℝ) / 2 * n - e))) * D ≤ (sbU tap taq mcr ((V0, N0, X1), (X2, X3, Eb)) : ℝ) :=
  sbU_ge (x := ((V0, N0, X1), (X2, X3, Eb))) htaq hv0 hn0 hv hn he
lemma ptNl_le {S1 S2 : ℕ} {c : ℕ × ℕ × ℕ × ℕ × ℕ} {s κ : ℝ} (hs : 0 ≤ s) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hS : Mem s (S1, S2)) (hK : Mem κ (c.1, c.2.1)) : ((ptNl S1 S2 c : ℕ) : ℝ) ≤ nf s κ * D := by
  unfold ptNl
  exact ptNl_lo hs hκ0 hκ1 hS hK
lemma ptEh_le {S1 S2 m1 m2 : ℕ} {c : ℕ × ℕ × ℕ × ℕ × ℕ} {s κ m : ℝ} (hs : 0 ≤ s) (hκ0 : 0 ≤ κ) (hm : 0 < m)
    (hS : Mem s (S1, S2)) (hK : Mem κ (c.1, c.2.1)) (hM : Mem m (Nat.mul m1 D, Nat.mul m2 D)) (hMlo : 0 < (Nat.mul m1 D, Nat.mul m2 D).1) :
    ef m s κ * D ≤ ((ptEh S1 S2 m1 m2 c : ℕ) : ℝ) := by
  unfold ptEh
  exact ptEh_up hs hκ0 hm hS hK hM hMlo
lemma sbF_cell {S1 S2 mc Sb1 Sb2 mcb m1 m2 tap taq mcr : ℕ} {c : ℕ × ℕ × ℕ × ℕ × ℕ} {s sb κ m : ℝ} (htaq : 0 < taq)
    (hs : 0 ≤ s) (hsb : 0 ≤ sb) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hm : 0 < m)
    (hS : Mem s (S1, S2)) (hSb : Mem sb (Sb1, Sb2)) (hK : Mem κ (c.1, c.2.1))
    (hM : Mem m (Nat.mul mc D, Nat.mul m2 D)) (hMlo : 0 < (Nat.mul mc D, Nat.mul m2 D).1)
    (hMa : Mem m (Nat.mul m1 D, Nat.mul m2 D)) (hMalo : 0 < (Nat.mul m1 D, Nat.mul m2 D).1) :
    sbfR m s sb tap taq mcr κ * D ≤ ((sbF S1 S2 mc Sb1 Sb2 mcb m1 m2 tap taq mcr c : ℕ) : ℝ) := by
  have hκ2 : κ ^ 2 ≤ 1 := by nlinarith
  have hv := ptVv_ge (c := c) hs hκ0 hκ1 hm hS hK hM hMlo
  have hn := ptNl_le (c := c) hs hκ0 hκ1 hS hK
  have he := ptEh_le (c := c) (m1 := m1) (m2 := m2) hsb hκ0 hm hSb hK hMa hMalo
  have hv0 : 0 ≤ vsum m s κ := by
    unfold vsum
    have h1 := Vnf_nonneg m s κ hm hκ2
    have h2 : 0 ≤ (1 - κ) + 1 / m := by have := (div_pos one_pos hm).le; linarith
    positivity
  unfold sbF sbfR
  exact sbU_ge3 htaq hv0 (nf_nonneg s κ hs hκ2) hv hn he
theorem sbExp_sound (ex : Bool) (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc Sb1 Sb2 mcb m1 m2 tap taq mcr m : ℕ) (hmc : 1 ≤ mc)
    (hlo : mc ≤ m) (hhi : m ≤ m2) (hm1 : 1 ≤ m1) (hm1m : m1 ≤ m) (hmcr : 1 ≤ mcr) (hmcrm : mcr ≤ m) (htaq : 0 < taq)
    (s sb : ℝ) (hs : 0 ≤ s) (hsb : 0 ≤ sb) (hS : Mem s (S1, S2)) (hSb : Mem sb (Sb1, Sb2))
    (hg : (ex = false ∧ gridOK1 m2 cells = true) ∨ (ex = true ∧ gridEx m cells = true)) :
    ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ((m : ℝ) * Vnf m s ((k : ℝ) / m)) ^ 2 *
        Real.exp (-((tap : ℝ) / taq * max 0 ((mcr : ℝ) / 2 * nf s ((k : ℝ) / m) - ef m sb ((k : ℝ) / m)))) ≤
      (m : ℝ) ^ 4 * (sbExp ex cells (ptLists cells S1 S2 mc m1 m2) (ptLists cells Sb1 Sb2 mcb m1 m2) tap taq mcr : ℝ) / D := by
  have hD := D_pos
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hM : Mem (m : ℝ) (Nat.mul mc D, Nat.mul m2 D) := by
    refine ⟨?_, ?_⟩
    · show ((Nat.mul mc D : ℕ) : ℝ) ≤ (m : ℝ) * D
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hD.le
    · show (m : ℝ) * D ≤ ((Nat.mul m2 D : ℕ) : ℝ)
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) hD.le
  have hMlo : 0 < (Nat.mul mc D, Nat.mul m2 D).1 := by
    show 0 < Nat.mul mc D
    rw [Nat.mul_eq]; exact Nat.mul_pos (by omega) D_posN
  have hMa : Mem (m : ℝ) (Nat.mul m1 D, Nat.mul m2 D) := by
    refine ⟨?_, ?_⟩
    · show ((Nat.mul m1 D : ℕ) : ℝ) ≤ (m : ℝ) * D
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm1m) hD.le
    · show (m : ℝ) * D ≤ ((Nat.mul m2 D : ℕ) : ℝ)
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) hD.le
  have hMalo : 0 < (Nat.mul m1 D, Nat.mul m2 D).1 := by
    show 0 < Nat.mul m1 D
    rw [Nat.mul_eq]; exact Nat.mul_pos (by omega) D_posN
  have hcell : ∀ c ∈ cells, ∀ k ∈ Finset.Ico 1 m, (c.1 : ℝ) ≤ (k : ℝ) / m * D → (k : ℝ) / m * D ≤ c.2.1 →
      sbfR m s sb tap taq mcr ((k : ℝ) / m) ≤ ((sbF S1 S2 mc Sb1 Sb2 mcb m1 m2 tap taq mcr c : ℕ) : ℝ) / D := by
    intro c _ k hk h1 h2
    rw [Finset.mem_Ico] at hk
    have hκ0 : (0 : ℝ) ≤ (k : ℝ) / m := by positivity
    have hκ1 : (k : ℝ) / m ≤ 1 := by rw [div_le_one hmR]; exact_mod_cast hk.2.le
    rw [le_div_iff₀ hD]
    exact sbF_cell htaq hs hsb hκ0 hκ1 hmR hS hSb ⟨h1, h2⟩ hM hMlo hMa hMalo
  have hab := abel_col ex cells (sbF S1 S2 mc Sb1 Sb2 mcb m1 m2 tap taq mcr) (sbfR m s sb tap taq mcr) m2 mcr m hm hhi hmcr hmcrm hg hcell
  have hsum : ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ((m : ℝ) * Vnf m s ((k : ℝ) / m)) ^ 2 *
        Real.exp (-((tap : ℝ) / taq * max 0 ((mcr : ℝ) / 2 * nf s ((k : ℝ) / m) - ef m sb ((k : ℝ) / m)))) =
      (m : ℝ) ^ 3 * ∑ k ∈ Finset.Ico 1 m, sbfR m s sb tap taq mcr ((k : ℝ) / m) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    unfold sbfR vsum
    have hm0 : (m : ℝ) ≠ 0 := hmR.ne'
    first | (field_simp; ring) | field_simp | ring
  rw [hsum, sbExp_eq2]
  have e : ∀ X : ℝ, (m : ℝ) ^ 3 * ((m : ℝ) * X / D) = (m : ℝ) ^ 4 * X / D := fun X => by ring
  rw [← e]
  exact mul_le_mul_of_nonneg_left hab (by positivity)
lemma allR_true {f : ℕ → Bool} : ∀ {n : ℕ}, allR f n = true → ∀ k, k < n → f k = true
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, h, k, hk => by
    have h' : (allR f n && f n) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | hk'
    · exact allR_true h'.1 k hk'
    · rw [hk']; exact h'.2
lemma getD_mem {α : Type} (d : α) : ∀ (l : List α) (i : ℕ), i < l.length → l.getD i d ∈ l
  | [], i, h => absurd h (Nat.not_lt_zero i)
  | x :: r, 0, _ => by simp
  | x :: r, i + 1, h => by
    rw [List.getD_cons_succ]
    exact List.mem_cons_of_mem x (getD_mem d r i (by simp at h; omega))
lemma headD_eq_getD {α : Type} (d : α) : ∀ (l : List α), l.headD d = l.getD 0 d
  | [] => by simp
  | _ :: _ => by simp
lemma getLastD_eq_getD {α : Type} (d : α) (l : List α) : l.getLastD d = l.getD (l.length - 1) d := by
  simp [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]
lemma zip_tail_getD {α : Type} (d : α) (P : α → α → Bool) : ∀ (l : List α), (l.zip l.tail).all (fun p => P p.1 p.2) = true →
    ∀ i, i + 1 < l.length → P (l.getD i d) (l.getD (i + 1) d) = true
  | [], _, i, h => absurd h (by simp)
  | [_], _, i, h => absurd h (by simp)
  | x :: y :: r, h, 0, _ => by
    simp only [List.tail_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    simpa using h.1
  | x :: y :: r, h, i + 1, hi => by
    have h' : ((y :: r).zip (y :: r).tail).all (fun p => P p.1 p.2) = true := by
      simp only [List.tail_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h ⊢
      exact h.2
    have := zip_tail_getD d P (y :: r) h' i (by simp at hi ⊢; omega)
    simpa only [List.getD_cons_succ] using this
noncomputable def uv (x : ℕ × ℕ × ℕ × ℕ × ℕ) : ℝ := (x.1 : ℝ) / x.2.1
lemma ug_step {x y : ℕ × ℕ × ℕ × ℕ × ℕ} (h : ugOK x y = true) (hx : 0 < x.2.1) (hy : 0 < y.2.1) :
    uv x < uv y ∧ x.2.2.2.2 ≤ y.2.2.2.2 := by
  unfold ugOK at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.mul_eq] at h
  refine ⟨?_, h.2⟩
  unfold uv
  have hx' : (0 : ℝ) < x.2.1 := by exact_mod_cast hx
  have hy' : (0 : ℝ) < y.2.1 := by exact_mod_cast hy
  rw [div_lt_div_iff₀ hx' hy']
  exact_mod_cast h.1
lemma ug_mono (UG : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (hpos : ∀ i, i < UG.length → 0 < (UG.getD i z5).2.1)
    (h : (UG.zip UG.tail).all (fun p => ugOK p.1 p.2) = true) (i : ℕ) :
    ∀ j, i ≤ j → j < UG.length → uv (UG.getD i z5) ≤ uv (UG.getD j z5) ∧ (UG.getD i z5).2.2.2.2 ≤ (UG.getD j z5).2.2.2.2 ∧
      (i < j → uv (UG.getD i z5) < uv (UG.getD j z5)) := by
  intro j hij hj
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this
    exact ⟨le_refl _, le_refl _, fun h => absurd h (Nat.lt_irrefl 0)⟩
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with e | hlt
    · rw [← e]; exact ⟨le_refl _, le_refl _, fun h => absurd h (Nat.lt_irrefl _)⟩
    · have hij' : i ≤ j := by omega
      have ih' := ih hij' (by omega)
      have hs := ug_step (zip_tail_getD z5 ugOK UG h j hj) (hpos j (by omega)) (hpos (j + 1) hj)
      exact ⟨le_trans ih'.1 hs.1.le, le_trans ih'.2.1 hs.2, fun _ => lt_of_le_of_lt ih'.1 hs.1⟩
lemma ptOK_spec {m1 : ℕ} {x : ℕ × ℕ × ℕ × ℕ × ℕ} (h : ptOK m1 x = true) :
    0 < x.2.1 ∧ m1 ≤ x.2.2.2.2 ∧ sinhK x.1 x.2.1 = (x.2.2.1, x.2.2.2.1) ∧
      (x.2.2.2.2 = m1 ∨ 2025 * (x.2.2.2.2 - 1) ^ 3 * D ^ 4 < 208 * x.2.2.1 ^ 4) := by
  unfold ptOK at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, beq_iff_eq, Nat.mul_eq, Nat.pow_eq,
    Nat.sub_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
lemma pt_mem {m1 : ℕ} {x : ℕ × ℕ × ℕ × ℕ × ℕ} (h : ptOK m1 x = true) (hub : x.1 * D ≤ 2 ^ 141 * x.2.1) :
    Mem (Real.sinh (uv x / 2)) (x.2.2.1, x.2.2.2.1) := by
  have hs := ptOK_spec h
  have := sinhK_mem x.1 x.2.1 hs.1 hub
  rw [hs.2.2.1] at this
  unfold uv; exact this
lemma sinh_half_mono {u v : ℝ} (h : u ≤ v) : Real.sinh (u / 2) ≤ Real.sinh (v / 2) :=
  Real.sinh_le_sinh.mpr (by linarith)
lemma outer_quartic (m : ℕ) (hm : 0 < m) (σ : ℝ) (hσ : 0 < σ)
    (h : (2 / 3 : ℝ) * ((13 / 25 : ℝ) * (m : ℝ)) ^ (1 / 4 : ℝ) ≤ (m : ℝ) / σ) : 208 * σ ^ 4 ≤ 2025 * (m : ℝ) ^ 3 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set x : ℝ := ((13 / 25 : ℝ) * (m : ℝ)) ^ (1 / 4 : ℝ) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos (mul_pos (by norm_num) hmR) _
  have hx4 : x ^ 4 = (13 / 25 : ℝ) * m := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have h0 := (le_div_iff₀ hσ).mp h
  have h1 : σ * x ≤ 3 / 2 * m := by
    have e : σ * x = 3 / 2 * (2 / 3 * x * σ) := by ring
    rw [e]; linarith
  have h2 : (σ * x) ^ 4 ≤ (3 / 2 * (m : ℝ)) ^ 4 := pow_le_pow_left₀ (mul_pos hσ hx0).le h1 4
  have e1 : (σ * x) ^ 4 = (σ ^ 4 * (13 / 25)) * m := by rw [mul_pow, hx4]; ring
  have e2 : (3 / 2 * (m : ℝ)) ^ 4 = (81 / 16 * (m : ℝ) ^ 3) * m := by ring
  rw [e1, e2] at h2
  have h5 : σ ^ 4 * (13 / 25) ≤ 81 / 16 * (m : ℝ) ^ 3 := le_of_mul_le_mul_right h2 hmR
  linarith
lemma rel_core {M S1 : ℕ} {σ σb : ℝ} (m : ℕ) (hS : (S1 : ℝ) ≤ σ * D) (hσb : σ ≤ σb)
    (hq : 208 * σb ^ 4 ≤ 2025 * (m : ℝ) ^ 3) (hc : 2025 * M ^ 3 * D ^ 4 < 208 * S1 ^ 4) : M < m := by
  have hD := D_pos
  by_contra hcon
  push_neg at hcon
  have hcR : (2025 : ℝ) * (M : ℝ) ^ 3 * (D : ℝ) ^ 4 < 208 * (S1 : ℝ) ^ 4 := by exact_mod_cast hc
  have hS0 : (0 : ℝ) ≤ S1 := Nat.cast_nonneg _
  have hσ0 : 0 ≤ σ := by
    by_contra hneg; push_neg at hneg
    have : σ * D < 0 := mul_neg_of_neg_of_pos hneg hD
    linarith
  have h1 : (S1 : ℝ) ^ 4 ≤ (σ * D) ^ 4 := pow_le_pow_left₀ hS0 hS 4
  have h2 : σ ^ 4 ≤ σb ^ 4 := pow_le_pow_left₀ hσ0 hσb 4
  have hD4 : (0 : ℝ) < (D : ℝ) ^ 4 := pow_pos hD 4
  have h3 : (m : ℝ) ^ 3 ≤ (M : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hcon) 3
  have h4 : 208 * (S1 : ℝ) ^ 4 ≤ 208 * σb ^ 4 * (D : ℝ) ^ 4 := by
    have e : (σ * D) ^ 4 = σ ^ 4 * (D : ℝ) ^ 4 := by ring
    have h4a : (σ * D) ^ 4 ≤ σb ^ 4 * (D : ℝ) ^ 4 := by rw [e]; exact mul_le_mul_of_nonneg_right h2 hD4.le
    linarith
  have h5 : 208 * σb ^ 4 * (D : ℝ) ^ 4 ≤ 2025 * (M : ℝ) ^ 3 * (D : ℝ) ^ 4 := by
    have : 208 * σb ^ 4 ≤ 2025 * (M : ℝ) ^ 3 := by linarith
    exact mul_le_mul_of_nonneg_right this hD4.le
  linarith
lemma pt_rel {m1 : ℕ} {x : ℕ × ℕ × ℕ × ℕ × ℕ} (h : ptOK m1 x = true) (hub : x.1 * D ≤ 2 ^ 141 * x.2.1) (m : ℕ) (hm1 : m1 ≤ m)
    {b : ℝ} (hxb : uv x ≤ b) (hq : 208 * Real.sinh (b / 2) ^ 4 ≤ 2025 * (m : ℝ) ^ 3) : x.2.2.2.2 ≤ m := by
  have hs := ptOK_spec h
  rcases hs.2.2.2 with e | hc
  · rw [e]; exact hm1
  · have hM := pt_mem h hub
    have := rel_core m hM.1 (sinh_half_mono hxb) hq hc
    omega
lemma chainP_find (τ : ℝ) : ∀ (L : List (ℕ × ℕ × ℕ × ℕ)) (pp pq tp tq : ℕ), 0 < pq → chainP L pp pq tp tq = true →
    (pp : ℝ) / pq < τ → τ ≤ (tp : ℝ) / tq →
    ∃ c ∈ L, 0 < c.2.1 ∧ 0 < c.2.2.2 ∧ (c.1 : ℝ) / c.2.1 ≤ τ ∧ τ ≤ (c.2.2.1 : ℝ) / c.2.2.2 := by
  intro L
  induction L with
  | nil =>
    intro pp pq tp tq hpq h h1 h2
    have e : pp * tq = tp * pq := by
      have h' : Nat.beq (Nat.mul pp tq) (Nat.mul tp pq) = true := h
      simpa [Nat.beq_eq, Nat.mul_eq] using h'
    exfalso
    by_cases htq : tq = 0
    · subst htq
      simp at h2
      have : (0 : ℝ) ≤ (pp : ℝ) / pq := by positivity
      linarith
    · have hpq' : (0 : ℝ) < pq := by exact_mod_cast hpq
      have htq' : (0 : ℝ) < tq := by exact_mod_cast (Nat.pos_of_ne_zero htq)
      have eR : (pp : ℝ) * tq = tp * pq := by exact_mod_cast e
      have : (pp : ℝ) / pq = (tp : ℝ) / tq := by rw [div_eq_div_iff hpq'.ne' htq'.ne']; linarith
      linarith
  | cons c r ih =>
    intro pp pq tp tq hpq h h1 h2
    have h' : (Nat.blt 0 c.2.1 && Nat.blt 0 c.2.2.2 && Nat.beq (Nat.mul c.1 pq) (Nat.mul pp c.2.1) && chainP r c.2.2.1 c.2.2.2 tp tq) = true := h
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.mul_eq] at h'
    obtain ⟨⟨⟨ha, hb⟩, he⟩, hr⟩ := h'
    by_cases hc : τ ≤ (c.2.2.1 : ℝ) / c.2.2.2
    · refine ⟨c, List.mem_cons_self .., ha, hb, ?_, hc⟩
      have hpq' : (0 : ℝ) < pq := by exact_mod_cast hpq
      have ha' : (0 : ℝ) < c.2.1 := by exact_mod_cast ha
      have eR : (c.1 : ℝ) * pq = pp * c.2.1 := by exact_mod_cast he
      have : (c.1 : ℝ) / c.2.1 = (pp : ℝ) / pq := by rw [div_eq_div_iff ha'.ne' hpq'.ne']; linarith
      rw [this]; exact h1.le
    · push_neg at hc
      obtain ⟨c', hc', rest⟩ := ih c.2.2.1 c.2.2.2 tp tq hb hr hc h2
      exact ⟨c', List.mem_cons_of_mem c hc', rest⟩
lemma lookSA_mem : ∀ (L : List (ℕ × ℕ)) (i : ℕ), hasSA L i = true → ∃ x ∈ L, x.1 = i ∧ lookSA L i = x.2
  | [], i, h => absurd h (by simp [hasSA])
  | x :: r, i, h => by
    by_cases hx : x.1 = i
    · refine ⟨x, List.mem_cons_self .., hx, ?_⟩
      have hb : Nat.beq x.1 i = true := by rw [Nat.beq_eq]; exact hx
      show (if Nat.beq x.1 i = true then x.2 else lookSA r i) = x.2
      rw [if_pos hb]
    · have hb : Nat.beq x.1 i = false := by
        cases hc : Nat.beq x.1 i
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hc) hx
      have h' : (Nat.beq x.1 i || hasSA r i) = true := h
      rw [hb, Bool.false_or] at h'
      obtain ⟨y, hy, e1, e2⟩ := lookSA_mem r i h'
      refine ⟨y, List.mem_cons_of_mem x hy, e1, ?_⟩
      show (if Nat.beq x.1 i = true then x.2 else lookSA r i) = y.2
      rw [if_neg (by rw [hb]; exact Bool.false_ne_true)]
      exact e2
lemma sa_entry (G : GD) (hp : Nat.ble G.SA.length (Nat.mul 8 G.np) = true) (hpts : allR (ptsOK G) G.np = true)
    (x : ℕ × ℕ) (hx : x ∈ G.SA) :
    saOf false G.gm ((ptLists G.gm (G.UG.getD x.1 z5).2.2.1 (G.UG.getD x.1 z5).2.2.2.1 (G.UG.getD x.1 z5).2.2.2.2 G.m1 G.m2).map
      (fun y => y.1)) (G.UG.getD x.1 z5).2.2.2.2 = x.2 := by
  obtain ⟨t, ht, hxt⟩ := List.getElem_of_mem hx
  have hlen : G.SA.length ≤ 8 * G.np := by simpa [Nat.ble_eq, Nat.mul_eq] using hp
  have hj : t / 8 < G.np := by omega
  have hb := allR_true hpts (t / 8) hj
  unfold ptsOK at hb
  rw [List.all_eq_true] at hb
  have hmem : x ∈ (G.SA.drop (Nat.mul 8 (t / 8))).take 8 := by
    rw [Nat.mul_eq]
    have h1 : t - 8 * (t / 8) < 8 := by omega
    have h2 : 8 * (t / 8) + (t - 8 * (t / 8)) = t := by omega
    have h3 : t - 8 * (t / 8) < ((G.SA.drop (8 * (t / 8))).take 8).length := by
      simp only [List.length_take, List.length_drop]; omega
    have e : ((G.SA.drop (8 * (t / 8))).take 8)[t - 8 * (t / 8)] = x := by
      rw [List.getElem_take, List.getElem_drop]
      simp only [h2]; exact hxt
    rw [← e]; exact List.getElem_mem h3
  have := hb x hmem
  simpa [beq_iff_eq] using this
lemma bcOK_spec (G : GD) (hbc : bcOK G = true) :
    0 < G.BC.length ∧ (G.BC.getD 0 z7).1 = 0 ∧ (G.BC.getD (G.BC.length - 1) z7).2.1 = G.UG.length - 1 ∧
      (∀ r, r + 1 < G.BC.length → (G.BC.getD r z7).2.1 = (G.BC.getD (r + 1) z7).1) ∧
      (∀ r, r < G.BC.length → (G.BC.getD r z7).1 < (G.BC.getD r z7).2.1) := by
  unfold bcOK at hbc
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.sub_eq] at hbc
  obtain ⟨⟨⟨⟨hlen, hhead⟩, hlast⟩, hcons⟩, hall⟩ := hbc
  rw [headD_eq_getD] at hhead
  rw [getLastD_eq_getD] at hlast
  refine ⟨hlen, hhead, hlast, ?_, ?_⟩
  · intro r hr
    have hstep := zip_tail_getD z7 (fun p q => Nat.beq p.2.1 q.1) G.BC hcons r hr
    simpa only [Nat.beq_eq] using hstep
  · intro r hr
    rw [List.all_eq_true] at hall
    have := hall _ (getD_mem z7 G.BC r hr)
    simpa only [Nat.blt_eq] using this
lemma block_find (G : GD) (hbc : bcOK G = true) (b : ℝ) (hb0 : uv (G.UG.getD 0 z5) < b)
    (hbL : b ≤ uv (G.UG.getD (G.UG.length - 1) z5)) :
    ∃ r, r < G.BC.length ∧ uv (G.UG.getD (G.BC.getD r z7).1 z5) < b ∧ b ≤ uv (G.UG.getD (G.BC.getD r z7).2.1 z5) := by
  obtain ⟨hlen, hhead, hlast, hcons, _⟩ := bcOK_spec G hbc
  have key : ∀ r, r < G.BC.length → b ≤ uv (G.UG.getD (G.BC.getD r z7).2.1 z5) →
      ∃ r', r' < G.BC.length ∧ uv (G.UG.getD (G.BC.getD r' z7).1 z5) < b ∧ b ≤ uv (G.UG.getD (G.BC.getD r' z7).2.1 z5) := by
    intro r
    induction r with
    | zero => intro h0 hb; exact ⟨0, h0, by rw [hhead]; exact hb0, hb⟩
    | succ r ih =>
      intro hr hb
      by_cases hc : b ≤ uv (G.UG.getD (G.BC.getD r z7).2.1 z5)
      · exact ih (by omega) hc
      · push_neg at hc
        refine ⟨r + 1, hr, ?_, hb⟩
        rw [← hcons r hr]; exact hc
  exact key (G.BC.length - 1) (by omega) (by rw [hlast]; exact hbL)
lemma block_end_le (G : GD) (hbc : bcOK G = true) : ∀ r, r < G.BC.length → (G.BC.getD r z7).2.1 ≤ G.UG.length - 1 := by
  obtain ⟨hlen, _, hlast, hcons, hlt⟩ := bcOK_spec G hbc
  have key : ∀ d r, r + d = G.BC.length - 1 → (G.BC.getD r z7).2.1 ≤ (G.BC.getD (G.BC.length - 1) z7).2.1 := by
    intro d
    induction d with
    | zero => intro r hr; rw [show r = G.BC.length - 1 by omega]
    | succ d ih =>
      intro r hr
      have h1 := ih (r + 1) (by omega)
      have h2 := hcons r (by omega)
      have h3 := hlt (r + 1) (by omega)
      omega
  intro r hr
  have := key (G.BC.length - 1 - r) r (by omega)
  omega
noncomputable def Vh (m k : ℕ) (u : ℝ) : ℝ := (m : ℝ) * Ah u ^ 2 * (Real.sqrt (1 + Ah u ^ 2) - Rh m k u) / (4 * Rh m k u) + 2 / 25
noncomputable def chh (τ y : ℝ) : ℝ := (τ * y - 1 + Real.exp (-(τ * y))) / 2
noncomputable def Kh (m : ℕ) (τ u : ℝ) : ℝ := ((m : ℝ) + 1) * (chh τ ((m : ℝ) / 2) - chh τ (Yh m 0 u)) - 2 * ∑ k ∈ Finset.Ico 1 m,
      ((m : ℝ) + 1 - k) * ((τ - τ * Real.exp (-(τ * (Yh m 0 u + eh m k u)))) / 2 * eh m k u)
lemma Vh_eq (m k : ℕ) (hm : 0 < m) (u : ℝ) (hu : 0 < u) : Vh m k u = (m : ℝ) * Vnf m (Real.sinh (u / 2)) ((k : ℝ) / m) := by
  have hs := sinh_half_pos u hu
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have e := V_eq (m : ℝ) (Real.sinh (u / 2)) ((k : ℝ) / m) hs
  have e2 : Vh m k u = (m : ℝ) * (1 / Real.sinh (u / 2)) ^ 2 * (Real.sqrt (1 + (1 / Real.sinh (u / 2)) ^ 2) -
      Real.sqrt ((1 / Real.sinh (u / 2)) ^ 2 + ((k : ℝ) / m) ^ 2)) / (4 * Real.sqrt ((1 / Real.sinh (u / 2)) ^ 2 + ((k : ℝ) / m) ^ 2)) + 2 / 25 := rfl
  rw [e2, e]
  unfold Vnf
  have h1 := s1f_pos (Real.sinh (u / 2)); have h2 := skf_pos (Real.sinh (u / 2)) ((k : ℝ) / m)
  have hm0 : (m : ℝ) ≠ 0 := hmR.ne'
  first | (field_simp; ring) | field_simp
lemma Kh_eq (m : ℕ) (hm : 0 < m) (τ u : ℝ) (hu : 0 < u) : Kh m τ u = Ksf m (Real.sinh (u / 2)) τ := by
  unfold Kh chh Ksf
  rw [Yh0_eq m hm u hu]
  have hs : ∀ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) *
      ((τ - τ * Real.exp (-(τ * ((m : ℝ) * (1 / 2) * g0f m (Real.sinh (u / 2)) + eh m k u)))) / 2 * eh m k u) =
      ((m : ℝ) + 1 - k) * ((τ - τ * Real.exp (-(τ * ((m : ℝ) * (1 / 2) * g0f m (Real.sinh (u / 2)) +
        ef m (Real.sinh (u / 2)) ((k : ℝ) / m))))) / 2 * ef m (Real.sinh (u / 2)) ((k : ℝ) / m)) := by
    intro k _; rw [eh_eq m k hm u hu]
  rw [Finset.sum_congr rfl hs]
theorem jensen_cell (m m2 p q sa Jl Sb mcr : ℕ) (hm : 0 < m) (hmm : m ≤ m2) (hq : 0 < q) (hmcrm : mcr ≤ m)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hτ : b - a ≤ (p : ℝ) / q)
    (s0 sB : ℝ) (hs0 : 0 ≤ s0) (hs0a : s0 ≤ Real.sinh (a / 2)) (hsB : Real.sinh (b / 2) ≤ sB)
    (hSa : ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ((m : ℝ) * Vnf m s0 ((k : ℝ) / m)) ^ 2 ≤ (m : ℝ) ^ 4 * sa / D)
    (hPa : p * p * m2 * sa < 6 * (q * q) * Jl)
    (hJ : ∀ u, a < u → u < b → (m : ℝ) ^ 3 * Jl / D ≤ Jh m u)
    (hSb : ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.exp (-((b - a) * max 0 ((mcr : ℝ) / 2 * nf s0 ((k : ℝ) / m) -
        ef m sB ((k : ℝ) / m)))) * ((m : ℝ) * Vnf m s0 ((k : ℝ) / m)) ^ 2 ≤ (m : ℝ) ^ 4 * Sb / D)
    (hPb : ∀ u, a < u → u ≤ b → ∀ S : ℝ, S ≤ (m : ℝ) ^ 4 * Sb / D → (b - a) ^ 4 / 24 * S < Ksf m (Real.sinh (u / 2)) (b - a)) :
    ∃ Vm lo : ℕ → ℝ, (∀ k u, 1 ≤ k → k < m → a < u → u ≤ b → Vh m k u ≤ Vm k ∧ lo k ≤ max 0 (Yh m k u - eh m k u)) ∧
      IntervalIntegrable (fun u => Jh m u) MeasureTheory.volume a b ∧
      (b - a) ^ 2 / 6 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Vm k ^ 2 < (∫ u in a..b, Jh m u) / (b - a) ∧
      ∀ u, a < u → u ≤ b →
        (b - a) ^ 4 / 24 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.exp (-((b - a) * lo k)) * Vm k ^ 2 < Kh m (b - a) u := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hτ0 : 0 < b - a := by linarith
  refine ⟨fun k => (m : ℝ) * Vnf m s0 ((k : ℝ) / m), fun k => max 0 ((mcr : ℝ) / 2 * nf s0 ((k : ℝ) / m) - ef m sB ((k : ℝ) / m)),
    ?_, ?_, ?_, ?_⟩
  · intro k u hk1 hkm hau hub
    beta_reduce
    have hu : 0 < u := by linarith
    have hsu : Real.sinh (a / 2) ≤ Real.sinh (u / 2) := sinh_half_mono hau.le
    have hsub : Real.sinh (u / 2) ≤ sB := le_trans (sinh_half_mono hub) hsB
    have hsu0 : 0 < Real.sinh (u / 2) := sinh_half_pos u hu
    have hκ0 : (0 : ℝ) ≤ (k : ℝ) / m := by positivity
    have hκ1 : (k : ℝ) / m ≤ 1 := by rw [div_le_one hmR]; exact_mod_cast hkm.le
    have hκ2 : ((k : ℝ) / m) ^ 2 ≤ 1 := by nlinarith
    refine ⟨?_, ?_⟩
    · rw [Vh_eq m k hm u hu]
      exact mul_le_mul_of_nonneg_left (Vnf_anti (m : ℝ) ((k : ℝ) / m) hs0 (le_trans hs0a hsu) hκ2) hmR.le
    · rw [Yh_eq m k hm u hu, eh_eq m k hm u hu]
      apply max_le_max (le_refl 0)
      have hn0 := nf_nonneg s0 ((k : ℝ) / m) hs0 hκ2
      have hnm := nf_mono ((k : ℝ) / m) hs0 (le_trans hs0a hsu) hκ2
      have hmc : (mcr : ℝ) ≤ m := by exact_mod_cast hmcrm
      have h1 : (mcr : ℝ) / 2 * nf s0 ((k : ℝ) / m) ≤ (m : ℝ) / 2 * nf (Real.sinh (u / 2)) ((k : ℝ) / m) := by
        have := mul_le_mul hmc hnm hn0 hmR.le
        linarith
      have h2 := Ytf_ge (m : ℝ) (Real.sinh (u / 2)) ((k : ℝ) / m) hmR hsu0.le hκ2
      have h3 := ef_mono (m : ℝ) hmR ((k : ℝ) / m) hsu0.le hsub
      linarith
  · exact Jh_intervalIntegrable m hm a b ha hab.le
  · beta_reduce
    have hI := integral_ge_of_ge (fun u => Jh m u) a b ((m : ℝ) ^ 3 * Jl / D) hab.le (Jh_intervalIntegrable m hm a b ha hab.le) hJ
    exact Pa_real hq hPa hτ0 hτ hmR (by exact_mod_cast hmm) hSa hI
  · intro u hau hub
    beta_reduce
    have hu : 0 < u := by linarith
    rw [Kh_eq m hm (b - a) u hu]
    exact hPb u hau hub _ hSb
lemma sb_of_sbExp (m : ℕ) (s0 sB τ ta : ℝ) (mcr Sb : ℕ) (hta : ta ≤ τ)
    (h : ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ((m : ℝ) * Vnf m s0 ((k : ℝ) / m)) ^ 2 *
        Real.exp (-(ta * max 0 ((mcr : ℝ) / 2 * nf s0 ((k : ℝ) / m) - ef m sB ((k : ℝ) / m)))) ≤ (m : ℝ) ^ 4 * Sb / D) :
    ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.exp (-(τ * max 0 ((mcr : ℝ) / 2 * nf s0 ((k : ℝ) / m) - ef m sB ((k : ℝ) / m)))) *
        ((m : ℝ) * Vnf m s0 ((k : ℝ) / m)) ^ 2 ≤ (m : ℝ) ^ 4 * Sb / D := by
  refine le_trans (Finset.sum_le_sum fun k hk => ?_) h
  rw [Finset.mem_Ico] at hk
  have hk' : (k : ℝ) ≤ m := by exact_mod_cast hk.2.le
  have hN : (0 : ℝ) ≤ (m : ℝ) + 1 - k := by linarith
  have hl := le_max_left 0 ((mcr : ℝ) / 2 * nf s0 ((k : ℝ) / m) - ef m sB ((k : ℝ) / m))
  have hE : Real.exp (-(τ * max 0 ((mcr : ℝ) / 2 * nf s0 ((k : ℝ) / m) - ef m sB ((k : ℝ) / m)))) ≤
      Real.exp (-(ta * max 0 ((mcr : ℝ) / 2 * nf s0 ((k : ℝ) / m) - ef m sB ((k : ℝ) / m)))) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have e : ((m : ℝ) + 1 - k) * Real.exp (-(τ * max 0 ((mcr : ℝ) / 2 * nf s0 ((k : ℝ) / m) - ef m sB ((k : ℝ) / m)))) *
      ((m : ℝ) * Vnf m s0 ((k : ℝ) / m)) ^ 2 = ((m : ℝ) + 1 - k) * ((m : ℝ) * Vnf m s0 ((k : ℝ) / m)) ^ 2 *
      Real.exp (-(τ * max 0 ((mcr : ℝ) / 2 * nf s0 ((k : ℝ) / m) - ef m sB ((k : ℝ) / m)))) := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left hE (mul_nonneg hN (sq_nonneg _))
lemma sb_of_sa (m : ℕ) (s0 sB τ : ℝ) (mcr sa : ℕ) (hτ : 0 ≤ τ)
    (h : ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * ((m : ℝ) * Vnf m s0 ((k : ℝ) / m)) ^ 2 ≤ (m : ℝ) ^ 4 * sa / D) :
    ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.exp (-(τ * max 0 ((mcr : ℝ) / 2 * nf s0 ((k : ℝ) / m) - ef m sB ((k : ℝ) / m)))) *
        ((m : ℝ) * Vnf m s0 ((k : ℝ) / m)) ^ 2 ≤ (m : ℝ) ^ 4 * sa / D := by
  refine le_trans (Finset.sum_le_sum fun k hk => ?_) h
  rw [Finset.mem_Ico] at hk
  have hk' : (k : ℝ) ≤ m := by exact_mod_cast hk.2.le
  have hN : (0 : ℝ) ≤ (m : ℝ) + 1 - k := by linarith
  have hl := le_max_left 0 ((mcr : ℝ) / 2 * nf s0 ((k : ℝ) / m) - ef m sB ((k : ℝ) / m))
  have hE : Real.exp (-(τ * max 0 ((mcr : ℝ) / 2 * nf s0 ((k : ℝ) / m) - ef m sB ((k : ℝ) / m)))) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith
  have hV : (0 : ℝ) ≤ ((m : ℝ) + 1 - k) * ((m : ℝ) * Vnf m s0 ((k : ℝ) / m)) ^ 2 := mul_nonneg hN (sq_nonneg _)
  have e : ((m : ℝ) + 1 - k) * Real.exp (-(τ * max 0 ((mcr : ℝ) / 2 * nf s0 ((k : ℝ) / m) - ef m sB ((k : ℝ) / m)))) *
      ((m : ℝ) * Vnf m s0 ((k : ℝ) / m)) ^ 2 = ((m : ℝ) + 1 - k) * ((m : ℝ) * Vnf m s0 ((k : ℝ) / m)) ^ 2 *
      Real.exp (-(τ * max 0 ((mcr : ℝ) / 2 * nf s0 ((k : ℝ) / m) - ef m sB ((k : ℝ) / m)))) := by ring
  rw [e]
  calc _ ≤ ((m : ℝ) + 1 - k) * ((m : ℝ) * Vnf m s0 ((k : ℝ) / m)) ^ 2 * 1 := mul_le_mul_of_nonneg_left hE hV
    _ = _ := by ring
theorem blockB_any (ex : Bool) (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc m2 m : ℕ) (hmc : 1 ≤ mc) (hlo : mc ≤ m) (hhi : m ≤ m2)
    (s : ℝ) (hs : 0 ≤ s) (hS : Mem s (S1, S2)) :
    ((blockVal ex cells S1 S2 mc m2).2.2.1 : ℝ) ≤ ((m : ℝ) * (1 / 2) * g0f m s) * D := by
  have hD := D_pos
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hM : Mem (m : ℝ) (Nat.mul mc D, Nat.mul m2 D) := by
    refine ⟨?_, ?_⟩
    · show ((Nat.mul mc D : ℕ) : ℝ) ≤ (m : ℝ) * D
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hD.le
    · show (m : ℝ) * D ≤ ((Nat.mul m2 D : ℕ) : ℝ)
      rw [Nat.mul_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) hD.le
  have hMlo : 0 < (Nat.mul mc D, Nat.mul m2 D).1 := by
    show 0 < Nat.mul mc D
    rw [Nat.mul_eq]; exact Nat.mul_pos (by omega) D_posN
  have hiM : Mem (1 / (m : ℝ)) (iinv (Nat.mul mc D, Nat.mul m2 D)) := mem_inv hmR hMlo hM
  obtain ⟨hg0, _, _⟩ := n0parts_mem hs hmR hS hM hiM
  have hg00 : 0 ≤ g0f m s := by unfold g0f; exact mul_nonneg (n0f_nonneg s hs) (by positivity)
  have hY := mem_mul (mul_nonneg hmR.le (by norm_num)) hg00 (mem_mul hmR.le (by norm_num) hM mem_HALF) hg0
  have e : (blockVal ex cells S1 S2 mc m2).2.2.1 =
      (imul (imul (Nat.mul mc D, Nat.mul m2 D) HALF) (n0parts (S1, S2) (Nat.mul mc D, Nat.mul m2 D) (iinv (Nat.mul mc D, Nat.mul m2 D))).1).1 := rfl
  rw [e]
  exact hY.1
def GridOK (ex : Bool) (m2 m : ℕ) (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : Prop :=
  (ex = false ∧ gridOK1 m2 cells = true) ∨ (ex = true ∧ gridEx m cells = true)
theorem blockJ_any (ex : Bool) (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc m2 m : ℕ) (hmc : 1 ≤ mc) (hlo : mc ≤ m) (hhi : m ≤ m2)
    (s : ℝ) (hs : 0 ≤ s) (hS : Mem s (S1, S2)) (hg : GridOK ex m2 m cells) (hJ : 0 < (blockVal ex cells S1 S2 mc m2).1) :
    ((blockVal ex cells S1 S2 mc m2).1 : ℝ) / D ≤ Jf m s / (m : ℝ) ^ 3 := by
  rcases hg with ⟨hex, hg⟩ | ⟨hex, hg⟩
  · subst hex; exact blockJ_sound cells S1 S2 mc m2 m hmc hlo hhi s hs hS hg hJ
  · subst hex; exact blockJ_sound_ex cells S1 S2 mc m2 m hmc hlo hhi s hs hS hg hJ
theorem blockD_any (ex : Bool) (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc m2 m : ℕ) (hmc : 1 ≤ mc) (hlo : mc ≤ m) (hhi : m ≤ m2)
    (s : ℝ) (hsp : 0 < s) (hS : Mem s (S1, S2)) (hg : GridOK ex m2 m cells) (hJ : 0 < (blockVal ex cells S1 S2 mc m2).2.1) :
    ((blockVal ex cells S1 S2 mc m2).2.1 : ℝ) / D ≤ Dbf m s / (m : ℝ) ^ 2 := by
  rcases hg with ⟨hex, hg⟩ | ⟨hex, hg⟩
  · subst hex; exact blockD_sound cells S1 S2 mc m2 m hmc hlo hhi s hsp hS hg hJ
  · subst hex; exact blockD_sound_ex cells S1 S2 mc m2 m hmc hlo hhi s hsp hS hg hJ
theorem blockJ2_any (ex : Bool) (cells : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (S1 S2 mc m2 m : ℕ) (hmc : 1 ≤ mc) (hlo : mc ≤ m) (hhi : m ≤ m2)
    (s : ℝ) (hs : 0 ≤ s) (hS : Mem s (S1, S2)) (hg : GridOK ex m2 m cells) :
    J2f m s ≤ ((blockVal ex cells S1 S2 mc m2).2.2.2 : ℝ) / D := by
  rcases hg with ⟨hex, hg⟩ | ⟨hex, hg⟩
  · subst hex; exact blockJ2_sound cells S1 S2 mc m2 m hmc hlo hhi s hs hS hg
  · subst hex; exact blockJ2_sound_ex cells S1 S2 mc m2 m hmc hlo hhi s hs hS hg
lemma grid_code (G : GD) (hgc : gridOK1 G.m2 G.gc = true) (hgm : gridOK1 G.m2 G.gm = true) (hgd : gridOK1 G.m2 G.gd = true)
    (hgf : (G.xf = false ∧ gridOK1 G.m2 G.gf = true) ∨ (G.xf = true ∧ G.m1 = G.m2 ∧ gridEx G.m2 G.gf = true))
    (m : ℕ) (hm1 : G.m1 ≤ m) (hm2 : m ≤ G.m2) (c : ℕ) : GridOK (G.ex c) G.m2 m (G.grid c) := by
  by_cases h0 : c = 0
  · subst h0
    have e1 : G.grid 0 = G.gc := rfl
    have e2 : G.ex 0 = false := rfl
    rw [e1, e2]; exact Or.inl ⟨rfl, hgc⟩
  by_cases h1 : c = 1
  · subst h1
    have e1 : G.grid 1 = G.gm := rfl
    have e2 : G.ex 1 = false := rfl
    rw [e1, e2]; exact Or.inl ⟨rfl, hgm⟩
  by_cases h2 : c = 2
  · subst h2
    have e1 : G.grid 2 = G.gf := rfl
    have e2 : G.ex 2 = G.xf := rfl
    rw [e1, e2]
    rcases hgf with ⟨hx, hg⟩ | ⟨hx, he, hg⟩
    · rw [hx]; exact Or.inl ⟨rfl, hg⟩
    · have hm : m = G.m2 := by omega
      rw [hx, hm]; exact Or.inr ⟨rfl, hg⟩
  · have b0 : Nat.beq c 0 = false := by
      cases h : Nat.beq c 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h) h0
    have b1 : Nat.beq c 1 = false := by
      cases h : Nat.beq c 1
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h) h1
    have b2 : Nat.beq c 2 = false := by
      cases h : Nat.beq c 2
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h) h2
    have e1 : G.grid c = G.gd := by unfold GD.grid; rw [b0, b1, b2]; rfl
    have e2 : G.ex c = false := by unfold GD.ex; rw [b2]; rfl
    rw [e1, e2]; exact Or.inl ⟨rfl, hgd⟩
def H4C (m : ℕ) (a b : ℝ) : Prop :=
  (2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.cosh ((b - a) * (Yh m k b + eh m k b)) + 2 <
      ((m : ℝ) + 1) * Real.cosh ((b - a) * ((m : ℝ) / 2))) ∨
  ∃ Vm lo : ℕ → ℝ, (∀ k u, 1 ≤ k → k < m → a < u → u ≤ b → Vh m k u ≤ Vm k ∧ lo k ≤ max 0 (Yh m k u - eh m k u)) ∧
      IntervalIntegrable (fun u => Jh m u) MeasureTheory.volume a b ∧
      (b - a) ^ 2 / 6 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Vm k ^ 2 < (∫ u in a..b, Jh m u) / (b - a) ∧
      ∀ u, a < u → u ≤ b →
        (b - a) ^ 4 / 24 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.exp (-((b - a) * lo k)) * Vm k ^ 2 < Kh m (b - a) u
lemma getD_take {α : Type} (d : α) : ∀ (l : List α) (n k : ℕ), k < n → (l.take n).getD k d = l.getD k d
  | [], n, k, _ => by simp
  | _ :: _, 0, k, h => absurd h (Nat.not_lt_zero k)
  | _ :: _, _ + 1, 0, _ => by simp
  | x :: r, n + 1, k + 1, h => by
    simp only [List.take_succ_cons, List.getD_cons_succ]
    exact getD_take d r n k (by omega)
lemma minJn_le_init : ∀ (L : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (init : ℕ), minJn L init ≤ init
  | [], _ => le_refl _
  | b :: r, init => le_trans (minJn_le_init r _) (min_le_left _ _)
lemma minJn_le : ∀ (L : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (init : ℕ) (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ), x ∈ L → minJn L init ≤ x.2.2.2.1
  | [], _, x, h => by simp at h
  | b :: r, init, x, h => by
    rcases List.mem_cons.mp h with e | h'
    · subst e; exact le_trans (minJn_le_init r _) (min_le_right _ _)
    · exact minJn_le r _ x h'
lemma taumax_ok (h : Nat.ble (Nat.mul 3 (expnegUp (Nat.div (Nat.mul 21973 D) 20000))) D = true) :
    2 * Real.log 3 ≤ 21973 / 10000 := by
  have hD := D_pos
  have h1 : 3 * expnegUp (Nat.div (Nat.mul 21973 D) 20000) ≤ D := by
    have := h; simp only [Nat.ble_eq] at this; rw [Nat.mul_eq] at this; exact this
  have h1R : (3 : ℝ) * (expnegUp (Nat.div (Nat.mul 21973 D) 20000) : ℝ) ≤ D := by exact_mod_cast h1
  have hz : ((Nat.div (Nat.mul 21973 D) 20000 : ℕ) : ℝ) ≤ 21973 / 20000 * D := by
    have := (Nat.cast_div_le : (((Nat.mul 21973 D) / 20000 : ℕ) : ℝ) ≤ ((Nat.mul 21973 D : ℕ) : ℝ) / ((20000 : ℕ) : ℝ))
    rw [Nat.mul_eq] at this ⊢
    push_cast at this ⊢
    have e : (21973 : ℝ) * D / 20000 = 21973 / 20000 * D := by ring
    rw [e] at this; exact this
  have h2 := expnegUp_ge (Nat.div (Nat.mul 21973 D) 20000)
  have h3 : Real.exp (-(21973 / 20000 : ℝ)) ≤ Real.exp (-(((Nat.div (Nat.mul 21973 D) 20000 : ℕ) : ℝ) / D)) := by
    apply Real.exp_le_exp.mpr
    have : ((Nat.div (Nat.mul 21973 D) 20000 : ℕ) : ℝ) / D ≤ 21973 / 20000 := by rw [div_le_iff₀ hD]; exact hz
    linarith
  have h4 : 3 * Real.exp (-(21973 / 20000 : ℝ)) ≤ 1 := by
    have : (D : ℝ) * (3 * Real.exp (-(21973 / 20000 : ℝ))) ≤ D * 1 := by nlinarith
    exact le_of_mul_le_mul_left this hD
  have h5 : (3 : ℝ) ≤ Real.exp (21973 / 20000) := by
    have e : Real.exp (21973 / 20000 : ℝ) * Real.exp (-(21973 / 20000 : ℝ)) = 1 := by rw [← Real.exp_add]; simp
    have hp := Real.exp_pos (-(21973 / 20000 : ℝ))
    nlinarith
  have h6 : Real.log 3 ≤ 21973 / 20000 := (Real.log_le_iff_le_exp (by norm_num)).mpr h5
  linarith
lemma planOK_spec (G : GD) (h : planOK G = true) :
    1 ≤ G.m1 ∧ G.m1 ≤ G.m2 ∧ (G.UG.getD 0 z5).1 = 0 ∧ (∀ i, i < G.UG.length → ptOK G.m1 (G.UG.getD i z5) = true) ∧
      (G.UG.zip G.UG.tail).all (fun p => ugOK p.1 p.2) = true ∧ bcOK G = true ∧ Nat.ble G.SA.length (Nat.mul 8 G.np) = true ∧
      2025 * G.m2 ^ 3 * D ^ 4 < 208 * (G.UG.getD (G.UG.length - 1) z5).2.2.1 ^ 4 ∧
      Nat.ble (Nat.mul 3 (expnegUp (Nat.div (Nat.mul 21973 D) 20000))) D = true := by
  unfold planOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, _⟩, h9⟩, h10⟩ := h
  refine ⟨?_, ?_, ?_, ?_, h5, h6, h7, ?_, h10⟩
  · simp only [Nat.ble_eq] at h1; exact h1
  · simp only [Nat.ble_eq] at h2; exact h2
  · rw [← headD_eq_getD]; simp only [Nat.beq_eq] at h3; exact h3
  · intro i hi; rw [List.all_eq_true] at h4; exact h4 _ (getD_mem z5 G.UG i hi)
  · rw [← getLastD_eq_getD]; simp only [Nat.blt_eq, Nat.mul_eq, Nat.pow_eq] at h9; exact h9
lemma rowOK_spec {G : GD} {r ia ib : ℕ} {dd : Bool} {tp tq : ℕ} {cells : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}
    (h : rowOK G r ia ib dd tp tq cells = true) :
    0 < tq ∧ (dd = true → ddOK false G.gd (G.UG.getD ia z5).2.2.1 (G.UG.getD ib z5).2.2.2.1 (G.UG.getD ia z5).2.2.2.2 G.m2 tp tq = true) ∧
      chainP (cells.map (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1))) 0 1 tp tq = true ∧
      (dd = true ∨ (G.UG.getD ib z5).1 * tq ≤ tp * (G.UG.getD ib z5).2.1 ∨ 21973 * tq ≤ tp * 10000) ∧
      ∀ c ∈ cells, cellOK G r ia ib (minJn (G.BC.take (Nat.add r 1)) (Nat.pow D 3)) c = true := by
  have h' : (Nat.blt 0 tq && (!dd || ddOK false G.gd (G.UG.getD ia z5).2.2.1 (G.UG.getD ib z5).2.2.2.1 (G.UG.getD ia z5).2.2.2.2 G.m2 tp tq) &&
      chainP (cells.map (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1))) 0 1 tp tq &&
      (dd || Nat.ble (Nat.mul (G.UG.getD ib z5).1 tq) (Nat.mul tp (G.UG.getD ib z5).2.1) || Nat.ble (Nat.mul 21973 tq) (Nat.mul tp 10000)) &&
      cells.all (cellOK G r ia ib (minJn (G.BC.take (Nat.add r 1)) (Nat.pow D 3)))) = true := h
  simp only [Bool.and_eq_true] at h'
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h'
  refine ⟨?_, ?_, h3, ?_, ?_⟩
  · simp only [Nat.blt_eq] at h1; exact h1
  · intro hd; rw [hd] at h2; simpa using h2
  · simp only [Bool.or_eq_true, Nat.ble_eq, Nat.mul_eq] at h4
    rcases h4 with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rw [List.all_eq_true] at h5; exact h5
def pbF (p q m2 : ℕ) : ℕ × ℕ :=
  if Nat.blt (Nat.mul 2 q) (Nat.mul p m2) then (Nat.mul (Nat.mul 2 q) (Nat.sub (Nat.mul p m2) (Nat.mul 2 q)), Nat.mul (Nat.mul p m2) (Nat.mul p m2))
  else (Nat.sub (Nat.mul 6 q) (Nat.mul p m2), Nat.mul 12 q)
lemma pbF_le_fJ (p q m2 : ℕ) (hq : 0 < q) (hp : 0 < p) (hm2 : 0 < m2) (x : ℝ) (hx0 : 0 < x) (hx : x ≤ (p : ℝ) * m2 / (2 * q)) :
    ((pbF p q m2).1 : ℝ) / (pbF p q m2).2 ≤ fJ x ∧ 0 < (pbF p q m2).2 := by
  have h := F_le_fJ p q m2 hq hp hm2 x hx0 hx
  unfold pbF
  split
  · rename_i hc
    rw [if_pos hc] at h
    exact ⟨h, Nat.mul_pos (Nat.mul_pos hp hm2) (Nat.mul_pos hp hm2)⟩
  · rename_i hc
    rw [if_neg hc] at h
    exact ⟨h, Nat.mul_pos (by norm_num) hq⟩
lemma pbOK_spec {p q m2 Sb : ℕ} {blks : List (ℕ × ℕ × ℕ)} (h : pbOK p q m2 Sb blks = true) (bb : ℕ × ℕ × ℕ) (hb : bb ∈ blks) :
    (0 < bb.1 ∧ expnegUp (Nat.div (Nat.mul p bb.2.1) q) < D ∧
      2 * p ^ 3 * (m2 * m2) * (Sb * D) < 24 * q ^ 3 * ((D - expnegUp (Nat.div (Nat.mul p bb.2.1) q)) * bb.1)) ∨
    8 * m2 * (pbF p q m2).2 * (p * p * (m2 * Sb) + 24 * (q * q) * bb.2.2) < 24 * (q * q) * D * (m2 + 1) * (pbF p q m2).1 := by
  have h' : blks.all (fun b =>
      (Nat.blt 0 b.1 && Nat.blt (expnegUp (Nat.div (Nat.mul p b.2.1) q)) D &&
        Nat.blt (Nat.mul (Nat.mul (Nat.mul 2 (Nat.pow p 3)) (Nat.mul m2 m2)) (Nat.mul Sb D))
          (Nat.mul (Nat.mul 24 (Nat.pow q 3)) (Nat.mul (Nat.sub D (expnegUp (Nat.div (Nat.mul p b.2.1) q))) b.1)))
      || Nat.blt (Nat.mul (Nat.mul (Nat.mul 8 m2) (pbF p q m2).2) (Nat.add (Nat.mul (Nat.mul p p) (Nat.mul m2 Sb)) (Nat.mul (Nat.mul 24 (Nat.mul q q)) b.2.2)))
           (Nat.mul (Nat.mul (Nat.mul 24 (Nat.mul q q)) D) (Nat.mul (Nat.add m2 1) (pbF p q m2).1))) = true := h
  rw [List.all_eq_true] at h'
  have hx := h' bb hb
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.mul_eq, Nat.pow_eq, Nat.sub_eq, Nat.add_eq] at hx
  rcases hx with ⟨⟨h1, h2⟩, h3⟩ | h4
  · exact Or.inl ⟨h1, by rw [Nat.mul_eq]; exact h2, by rw [Nat.mul_eq]; exact h3⟩
  · right
    rw [Nat.mul_assoc (24 * (q * q) * D)]
    exact h4
lemma i0OK_real {un0 ud0 una uda p q i0 : ℕ} (h : i0OK un0 ud0 una uda p q i0 = true) (hud0 : 0 < ud0) (huda : 0 < uda) (hq : 0 < q) :
    i0 = 0 ∨ (un0 : ℝ) / ud0 + (p : ℝ) / q ≤ (una : ℝ) / uda := by
  unfold i0OK at h
  simp only [Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.mul_eq, Nat.add_eq] at h
  rcases h with h | h
  · exact Or.inl h
  · right
    have h0 : (0 : ℝ) < ud0 := by exact_mod_cast hud0
    have ha : (0 : ℝ) < uda := by exact_mod_cast huda
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have hR : (un0 : ℝ) * uda * q + p * ud0 * uda ≤ una * ud0 * q := by exact_mod_cast h
    have e : (un0 : ℝ) / ud0 + (p : ℝ) / q = ((un0 : ℝ) * uda * q + p * ud0 * uda) / (ud0 * uda * q) := by
      first | (field_simp; ring) | field_simp
    have e2 : (una : ℝ) / uda = (una * ud0 * q) / (ud0 * uda * q) := by
      first | (field_simp; ring) | field_simp
    rw [e, e2]
    exact div_le_div_of_nonneg_right hR (by positivity)
lemma block_find_le (G : GD) (hbc : bcOK G = true) (u : ℝ) (hu0 : uv (G.UG.getD 0 z5) < u) :
    ∀ r, r < G.BC.length → u ≤ uv (G.UG.getD (G.BC.getD r z7).2.1 z5) →
      ∃ k, k ≤ r ∧ uv (G.UG.getD (G.BC.getD k z7).1 z5) < u ∧ u ≤ uv (G.UG.getD (G.BC.getD k z7).2.1 z5) := by
  obtain ⟨hlen, hhead, hlast, hcons, _⟩ := bcOK_spec G hbc
  intro r
  induction r with
  | zero => intro h0 hb; exact ⟨0, le_refl 0, by rw [hhead]; exact hu0, hb⟩
  | succ r ih =>
    intro hr hb
    by_cases hc : u ≤ uv (G.UG.getD (G.BC.getD r z7).2.1 z5)
    · obtain ⟨k, hk, h1, h2⟩ := ih (by omega) hc
      exact ⟨k, by omega, h1, h2⟩
    · push_neg at hc
      refine ⟨r + 1, le_refl _, ?_, hb⟩
      rw [← hcons r hr]; exact hc
lemma block_start_mono (G : GD) (hbc : bcOK G = true) : ∀ k r, k < r → r < G.BC.length →
    (G.BC.getD k z7).2.1 ≤ (G.BC.getD r z7).1 := by
  obtain ⟨_, _, _, hcons, hlt⟩ := bcOK_spec G hbc
  intro k r hkr hr
  induction r with
  | zero => omega
  | succ r ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkr with h | h
    · have h1 := ih h (by omega)
      have h2 := hcons r hr
      have h3 := hlt r (by omega)
      omega
    · subst h; rw [hcons k hr]
set_option maxHeartbeats 2000000 in
theorem block_claims (G : GD) (hG : groupOK G) (hgc : gridOK1 G.m2 G.gc = true) (hgm : gridOK1 G.m2 G.gm = true)
    (hgd : gridOK1 G.m2 G.gd = true)
    (hgf : (G.xf = false ∧ gridOK1 G.m2 G.gf = true) ∨ (G.xf = true ∧ G.m1 = G.m2 ∧ gridEx G.m2 G.gf = true))
    (hub : ∀ x ∈ G.UG, x.1 * D ≤ 2 ^ 141 * x.2.1)
    (m : ℕ) (hm1 : G.m1 ≤ m) (hm2 : m ≤ G.m2) (b : ℝ) (hq : 208 * Real.sinh (b / 2) ^ 4 ≤ 2025 * (m : ℝ) ^ 3)
    (k : ℕ) (hk : k < G.BC.length) (u : ℝ) (hu1 : uv (G.UG.getD (G.BC.getD k z7).1 z5) < u)
    (hu2 : u ≤ uv (G.UG.getD (G.BC.getD k z7).2.1 z5)) (hub2 : u ≤ b) :
    0 < u ∧
    (0 < (G.BC.getD k z7).2.2.2.1 → (m : ℝ) ^ 3 * ((G.BC.getD k z7).2.2.2.1 : ℝ) / D ≤ Jh m u) ∧
    (0 < (G.BC.getD k z7).2.2.2.2.1 → ((G.BC.getD k z7).2.2.2.2.1 : ℝ) / D ≤ Dbf m (Real.sinh (u / 2)) / (m : ℝ) ^ 2) ∧
    ((G.BC.getD k z7).2.2.2.2.2.1 : ℝ) / D ≤ (m : ℝ) * (1 / 2) * g0f m (Real.sinh (u / 2)) ∧
    J2f m (Real.sinh (u / 2)) ≤ ((G.BC.getD k z7).2.2.2.2.2.2 : ℝ) / D := by
  obtain ⟨hplan, hblk, _, hrow⟩ := hG
  obtain ⟨h1m1, _, _, hpt, _, hbc, _, _, _⟩ := planOK_spec G hplan
  obtain ⟨_, _, _, _, hlt⟩ := bcOK_spec G hbc
  have hD := D_pos
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hend := block_end_le G hbc k hk
  have hst := hlt k hk
  have hbk := allR_true hblk k hk
  have hrk := allR_true hrow k hk
  have hb' : (Nat.beq (G.BC.getD k z7).2.2.1 4 || blockVal (G.ex (G.BC.getD k z7).2.2.1) (G.grid (G.BC.getD k z7).2.2.1)
      (G.UG.getD (G.BC.getD k z7).1 z5).2.2.1 (G.UG.getD (G.BC.getD k z7).2.1 z5).2.2.2.1 (G.UG.getD (G.BC.getD k z7).1 z5).2.2.2.2 G.m2 ==
      (G.BC.getD k z7).2.2.2) = true := hbk
  have hr' : (if Nat.beq (G.BC.getD k z7).2.2.1 4 = true then Nat.blt G.m2 (G.UG.getD (G.BC.getD k z7).1 z5).2.2.2.2
      else rowOK G k (G.BC.getD k z7).1 (G.BC.getD k z7).2.1 (G.RW.getD k zr).1 (G.RW.getD k zr).2.1 (G.RW.getD k zr).2.2.1
        (G.RW.getD k zr).2.2.2) = true := hrk
  generalize G.BC.getD k z7 = bk at hb' hr' hu1 hu2 hend hst ⊢
  obtain ⟨i, i2, code, Jn, Dn, B, J2c⟩ := bk
  dsimp only at hb' hr' hu1 hu2 hend hst ⊢
  have hi2 : i2 < G.UG.length := by omega
  have hi : i < G.UG.length := by omega
  have hpi := hpt i hi
  have hpi2 := hpt i2 hi2
  have hubi := hub _ (getD_mem z5 G.UG i hi)
  have hubi2 := hub _ (getD_mem z5 G.UG i2 hi2)
  have hMi := pt_mem hpi hubi
  have hMi2 := pt_mem hpi2 hubi2
  have hsi := ptOK_spec hpi
  have hu0 : 0 ≤ uv (G.UG.getD i z5) := by unfold uv; positivity
  have hu : 0 < u := lt_of_le_of_lt hu0 hu1
  have hrel : (G.UG.getD i z5).2.2.2.2 ≤ m := pt_rel hpi hubi m hm1 (le_trans hu1.le hub2) hq
  have hmc1 : 1 ≤ (G.UG.getD i z5).2.2.2.2 := le_trans h1m1 hsi.2.1
  have hc4 : Nat.beq code 4 = false := by
    cases hc : Nat.beq code 4
    · rfl
    · exfalso
      rw [hc, if_pos rfl] at hr'
      simp only [Nat.blt_eq] at hr'
      omega
  rw [hc4, Bool.false_or, beq_iff_eq] at hb'
  have hs0 : 0 < Real.sinh (u / 2) := sinh_half_pos u hu
  have hS : Mem (Real.sinh (u / 2)) ((G.UG.getD i z5).2.2.1, (G.UG.getD i2 z5).2.2.2.1) := by
    refine ⟨?_, ?_⟩
    · exact le_trans hMi.1 (mul_le_mul_of_nonneg_right (sinh_half_mono hu1.le) hD.le)
    · exact le_trans (mul_le_mul_of_nonneg_right (sinh_half_mono hu2) hD.le) hMi2.2
  have hgr := grid_code G hgc hgm hgd hgf m hm1 hm2 code
  have e1 : (blockVal (G.ex code) (G.grid code) (G.UG.getD i z5).2.2.1 (G.UG.getD i2 z5).2.2.2.1 (G.UG.getD i z5).2.2.2.2 G.m2).1 = Jn := by
    rw [hb']
  have e2 : (blockVal (G.ex code) (G.grid code) (G.UG.getD i z5).2.2.1 (G.UG.getD i2 z5).2.2.2.1 (G.UG.getD i z5).2.2.2.2 G.m2).2.1 = Dn := by
    rw [hb']
  have e3 : (blockVal (G.ex code) (G.grid code) (G.UG.getD i z5).2.2.1 (G.UG.getD i2 z5).2.2.2.1 (G.UG.getD i z5).2.2.2.2 G.m2).2.2.1 = B := by
    rw [hb']
  have e4 : (blockVal (G.ex code) (G.grid code) (G.UG.getD i z5).2.2.1 (G.UG.getD i2 z5).2.2.2.1 (G.UG.getD i z5).2.2.2.2 G.m2).2.2.2 = J2c := by
    rw [hb']
  refine ⟨hu, ?_, ?_, ?_, ?_⟩
  · intro hJ
    have h := blockJ_any (G.ex code) (G.grid code) _ _ _ G.m2 m hmc1 hrel hm2 (Real.sinh (u / 2)) hs0.le hS hgr (by rw [e1]; exact hJ)
    rw [e1] at h
    rw [Jh_eq m hm u hu]
    have hm3 : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos hmR 3
    have h' := (div_le_div_iff₀ hD hm3).mp h
    rw [div_le_iff₀ hD]
    linarith
  · intro hDn
    have h := blockD_any (G.ex code) (G.grid code) _ _ _ G.m2 m hmc1 hrel hm2 (Real.sinh (u / 2)) hs0 hS hgr (by rw [e2]; exact hDn)
    rw [e2] at h
    exact h
  · have h := blockB_any (G.ex code) (G.grid code) _ _ _ G.m2 m hmc1 hrel hm2 (Real.sinh (u / 2)) hs0.le hS
    rw [e3] at h
    rw [div_le_iff₀ hD]
    exact h
  · have h := blockJ2_any (G.ex code) (G.grid code) _ _ _ G.m2 m hmc1 hrel hm2 (Real.sinh (u / 2)) hs0.le hS hgr
    rw [e4] at h
    exact h
lemma blk_mem_take (G : GD) (r k : ℕ) (hkr : k ≤ r) (hk : k < G.BC.length) : G.BC.getD k z7 ∈ G.BC.take (Nat.add r 1) := by
  rw [← getD_take z7 G.BC (Nat.add r 1) k (by rw [Nat.add_eq]; omega)]
  exact getD_mem z7 _ k (by rw [List.length_take, Nat.add_eq]; omega)
set_option maxHeartbeats 2000000 in
theorem group_H4 (G : GD) (hG : groupOK G) (hgc : gridOK1 G.m2 G.gc = true) (hgm : gridOK1 G.m2 G.gm = true)
    (hgd : gridOK1 G.m2 G.gd = true)
    (hgf : (G.xf = false ∧ gridOK1 G.m2 G.gf = true) ∨ (G.xf = true ∧ G.m1 = G.m2 ∧ gridEx G.m2 G.gf = true))
    (hub : ∀ x ∈ G.UG, x.1 * D ≤ 2 ^ 141 * x.2.1) (hsa : ∀ x ∈ G.SA, x.1 < G.UG.length)
    (m : ℕ) (hm1 : G.m1 ≤ m) (hm2 : m ≤ G.m2) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hτ : b - a < 2 * Real.log 3)
    (hout : (2 / 3 : ℝ) * ((13 / 25 : ℝ) * (m : ℝ)) ^ (1 / 4 : ℝ) ≤ (m : ℝ) / Real.sinh (b / 2)) : H4C m a b := by
  have hG' := hG
  obtain ⟨hplan, _, hpts, hrow⟩ := hG
  obtain ⟨h1m1, h1m2, hU0, hpt, hug, hbc, hnp, hlast, htm⟩ := planOK_spec G hplan
  obtain ⟨hlen, _, _, _, hlt⟩ := bcOK_spec G hbc
  have hD := D_pos
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hb0 : 0 < b := by linarith
  have hσb := sinh_half_pos b hb0
  have hq := outer_quartic m hm _ hσb hout
  have hτ0 : 0 < b - a := by linarith
  have hTM := taumax_ok htm
  have hUlen : 1 ≤ G.UG.length := by
    have := block_end_le G hbc 0 hlen; have := hlt 0 hlen; omega
  have hpos : ∀ i, i < G.UG.length → 0 < (G.UG.getD i z5).2.1 := fun i hi => (ptOK_spec (hpt i hi)).1
  have hptm : ∀ i, i < G.UG.length → Mem (Real.sinh (uv (G.UG.getD i z5) / 2)) ((G.UG.getD i z5).2.2.1, (G.UG.getD i z5).2.2.2.1) :=
    fun i hi => pt_mem (hpt i hi) (hub _ (getD_mem z5 G.UG i hi))
  have huv0 : uv (G.UG.getD 0 z5) = 0 := by unfold uv; rw [hU0]; simp
  have hmono := ug_mono G.UG hpos hug
  have hbL : b ≤ uv (G.UG.getD (G.UG.length - 1) z5) := by
    by_contra hc; push_neg at hc
    have hM := hptm (G.UG.length - 1) (by omega)
    have := rel_core m hM.1 (sinh_half_mono hc.le) hq hlast
    omega
  obtain ⟨r, hr, hra, hrb⟩ := block_find G hbc b (by rw [huv0]; exact hb0) hbL
  have hendr := block_end_le G hbc r hr
  have hstr := hlt r hr
  have hrr := allR_true hrow r hr
  have hr' : (if Nat.beq (G.BC.getD r z7).2.2.1 4 = true then Nat.blt G.m2 (G.UG.getD (G.BC.getD r z7).1 z5).2.2.2.2
      else rowOK G r (G.BC.getD r z7).1 (G.BC.getD r z7).2.1 (G.RW.getD r zr).1 (G.RW.getD r zr).2.1 (G.RW.getD r zr).2.2.1
        (G.RW.getD r zr).2.2.2) = true := hrr
  generalize G.RW.getD r zr = w at hr'
  obtain ⟨dd, tp, tq, cells⟩ := w
  dsimp only at hr'
  have hrb' : b ≤ uv (G.UG.getD (G.BC.getD r z7).2.1 z5) := hrb
  generalize hBr : G.BC.getD r z7 = br at hr' hra hrb hendr hstr
  obtain ⟨ia, ib, code, Jn0, Dn0, B0, J2c0⟩ := br
  dsimp only at hr' hra hrb hendr hstr
  have hib : ib < G.UG.length := by omega
  have hia : ia < G.UG.length := by omega
  have hpa := ptOK_spec (hpt ia hia)
  have hrel_a : (G.UG.getD ia z5).2.2.2.2 ≤ m := pt_rel (hpt ia hia) (hub _ (getD_mem z5 G.UG ia hia)) m hm1 hra.le hq
  have hmc1_a : 1 ≤ (G.UG.getD ia z5).2.2.2.2 := le_trans h1m1 hpa.2.1
  have hc4 : Nat.beq code 4 = false := by
    cases hc : Nat.beq code 4
    · rfl
    · exfalso
      rw [hc, if_pos rfl] at hr'
      simp only [Nat.blt_eq] at hr'
      omega
  rw [hc4, if_neg Bool.false_ne_true] at hr'
  obtain ⟨htq, hddimp, hchain, hthird, hcells⟩ := rowOK_spec hr'
  have htqR : (0 : ℝ) < tq := by exact_mod_cast htq
  have hMa := hptm ia hia
  have hMb := hptm ib hib
  by_cases hDD : dd = true ∧ (tp : ℝ) / tq ≤ b - a
  · -- diagonal dominance at τ ≥ τ_D
    left
    have hSb : Mem (Real.sinh (b / 2)) ((G.UG.getD ia z5).2.2.1, (G.UG.getD ib z5).2.2.2.1) := by
      refine ⟨?_, ?_⟩
      · exact le_trans hMa.1 (mul_le_mul_of_nonneg_right (sinh_half_mono hra.le) hD.le)
      · exact le_trans (mul_le_mul_of_nonneg_right (sinh_half_mono hrb) hD.le) hMb.2
    exact dd_H4 G.gd _ _ _ G.m2 tp tq m hmc1_a hrel_a hm2 htq hgd (hddimp hDD.1) b hb0 hSb (b - a) hDD.2
  · -- Jensen cells
    right
    have hτD : b - a ≤ (tp : ℝ) / tq := by
      rcases hthird with hd | h3 | h3
      · have : ¬ ((tp : ℝ) / tq ≤ b - a) := fun h => hDD ⟨hd, h⟩
        push_neg at this; exact this.le
      · have hR : ((G.UG.getD ib z5).1 : ℝ) * tq ≤ tp * (G.UG.getD ib z5).2.1 := by exact_mod_cast h3
        have hpib : (0 : ℝ) < (G.UG.getD ib z5).2.1 := by exact_mod_cast hpos ib hib
        have : uv (G.UG.getD ib z5) ≤ (tp : ℝ) / tq := by
          unfold uv; rw [div_le_div_iff₀ hpib htqR]; linarith
        linarith
      · have hR : (21973 : ℝ) * tq ≤ tp * 10000 := by exact_mod_cast h3
        have : (21973 : ℝ) / 10000 ≤ tp / tq := by rw [div_le_div_iff₀ (by norm_num) htqR]; linarith
        linarith
    obtain ⟨c4, hc4mem, hta_pos, htb_pos, hta, htb⟩ :=
      chainP_find (b - a) _ 0 1 tp tq one_pos hchain (by rw [Nat.cast_zero, zero_div]; exact hτ0) hτD
    rw [List.mem_map] at hc4mem
    obtain ⟨c, hcmem, hceq⟩ := hc4mem
    subst hceq
    have hcell := hcells c hcmem
    obtain ⟨tap, taq, tbp, tbq, i0, e⟩ := c
    dsimp only at hta_pos htb_pos hta htb hcell
    have hc' : (hasSA G.SA i0 && i0OK (G.UG.getD i0 z5).1 (G.UG.getD i0 z5).2.1 (G.UG.getD ia z5).1 (G.UG.getD ia z5).2.1 tbp tbq i0 &&
        Nat.blt (Nat.mul (Nat.mul (Nat.mul tbp tbp) G.m2) (lookSA G.SA i0)) (Nat.mul (Nat.mul 6 (Nat.mul tbq tbq)) (minJn (G.BC.take (Nat.add r 1)) (Nat.pow D 3))) &&
        (if Nat.beq e 0 = true then pbOK tbp tbq G.m2 (lookSA G.SA i0)
            (((G.BC.take (Nat.add r 1)).filter (fun b => Nat.blt i0 b.2.1)).map (fun b => (b.2.2.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2)))
          else pbOK tbp tbq G.m2 (sbExp (G.ex e) (G.grid e) (ptLists (G.grid e) (G.UG.getD i0 z5).2.2.1 (G.UG.getD i0 z5).2.2.2.1 (G.UG.getD i0 z5).2.2.2.2 G.m1 G.m2)
              (ptLists (G.grid e) (G.UG.getD ib z5).2.2.1 (G.UG.getD ib z5).2.2.2.1 (G.UG.getD ib z5).2.2.2.2 G.m1 G.m2) tap taq (G.UG.getD ia z5).2.2.2.2)
            (((G.BC.take (Nat.add r 1)).filter (fun b => Nat.blt i0 b.2.1)).map (fun b => (b.2.2.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2))))) = true := hcell
    simp only [Bool.and_eq_true] at hc'
    obtain ⟨⟨⟨hhas, hi0ok⟩, hPaB⟩, hpb⟩ := hc'
    obtain ⟨x, hxmem, hx1, hx2⟩ := lookSA_mem G.SA i0 hhas
    have hi0 : i0 < G.UG.length := by rw [← hx1]; exact hsa x hxmem
    have hsaE := sa_entry G hnp hpts x hxmem
    rw [hx1] at hsaE
    have hp0 := ptOK_spec (hpt i0 hi0)
    have hM0 := hptm i0 hi0
    have hu0a : uv (G.UG.getD i0 z5) ≤ a := by
      rcases i0OK_real hi0ok hp0.1 hpa.1 htb_pos with h0 | h0
      · subst h0; rw [huv0]; exact ha
      · have : uv (G.UG.getD i0 z5) + (tbp : ℝ) / tbq ≤ uv (G.UG.getD ia z5) := h0
        linarith
    have hu00 : 0 ≤ uv (G.UG.getD i0 z5) := by unfold uv; positivity
    have hrel0 : (G.UG.getD i0 z5).2.2.2.2 ≤ m := pt_rel (hpt i0 hi0) (hub _ (getD_mem z5 G.UG i0 hi0)) m hm1 (by linarith) hq
    have hmc10 : 1 ≤ (G.UG.getD i0 z5).2.2.2.2 := le_trans h1m1 hp0.2.1
    have hs0 : 0 ≤ Real.sinh (uv (G.UG.getD i0 z5) / 2) := Real.sinh_nonneg_iff.mpr (by linarith)
    have hs0a : Real.sinh (uv (G.UG.getD i0 z5) / 2) ≤ Real.sinh (a / 2) := sinh_half_mono hu0a
    have hsB : Real.sinh (b / 2) ≤ Real.sinh (uv (G.UG.getD ib z5) / 2) := sinh_half_mono hrb
    have hsB0 : 0 ≤ Real.sinh (uv (G.UG.getD ib z5) / 2) := le_trans hσb.le hsB
    have hSa := pointSa_sound G.gm _ _ _ G.m1 G.m2 m hmc10 hrel0 hm2 _ hs0 hM0 hgm
    rw [hsaE, ← hx2] at hSa
    have hPa : tbp * tbp * G.m2 * lookSA G.SA i0 < 6 * (tbq * tbq) * minJn (G.BC.take (Nat.add r 1)) (Nat.pow D 3) := by
      simpa only [Nat.blt_eq, Nat.mul_eq] using hPaB
    have hJl0 : 0 < minJn (G.BC.take (Nat.add r 1)) (Nat.pow D 3) := by
      rcases Nat.eq_zero_or_pos (minJn (G.BC.take (Nat.add r 1)) (Nat.pow D 3)) with h | h
      · rw [h] at hPa; simp at hPa
      · exact h
    have hτq : b - a ≤ (tbp : ℝ) / tbq := htb
    have htbp : 0 < tbp := by
      rcases Nat.eq_zero_or_pos tbp with h | h
      · rw [h] at hτq; simp at hτq; linarith
      · exact h
    have hfind : ∀ u, 0 < u → u ≤ b → ∃ k, k ≤ r ∧ uv (G.UG.getD (G.BC.getD k z7).1 z5) < u ∧
        u ≤ uv (G.UG.getD (G.BC.getD k z7).2.1 z5) :=
      fun u hu hub' => block_find_le G hbc u (by rw [huv0]; exact hu) r hr (le_trans hub' hrb')
    have hJ : ∀ u, a < u → u < b → (m : ℝ) ^ 3 * (minJn (G.BC.take (Nat.add r 1)) (Nat.pow D 3) : ℝ) / D ≤ Jh m u := by
      intro u hau hub'
      obtain ⟨k, hkr, hk1, hk2⟩ := hfind u (by linarith) hub'.le
      have hk : k < G.BC.length := by omega
      have hcl := block_claims G hG' hgc hgm hgd hgf hub m hm1 hm2 b hq k hk u hk1 hk2 hub'.le
      have hle := minJn_le (G.BC.take (Nat.add r 1)) (Nat.pow D 3) (G.BC.getD k z7) (blk_mem_take G r k hkr hk)
      have h1 := hcl.2.1 (lt_of_lt_of_le hJl0 hle)
      have hleR : (minJn (G.BC.take (Nat.add r 1)) (Nat.pow D 3) : ℝ) ≤ ((G.BC.getD k z7).2.2.2.1 : ℝ) := by exact_mod_cast hle
      have : (m : ℝ) ^ 3 * (minJn (G.BC.take (Nat.add r 1)) (Nat.pow D 3) : ℝ) / D ≤ (m : ℝ) ^ 3 * ((G.BC.getD k z7).2.2.2.1 : ℝ) / D := by
        apply div_le_div_of_nonneg_right _ hD.le
        exact mul_le_mul_of_nonneg_left hleR (by positivity)
      linarith
    obtain ⟨Sb, hSbB, hpbB⟩ : ∃ Sb : ℕ,
        ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.exp (-((b - a) * max 0 (((G.UG.getD ia z5).2.2.2.2 : ℝ) / 2 *
          nf (Real.sinh (uv (G.UG.getD i0 z5) / 2)) ((k : ℝ) / m) - ef m (Real.sinh (uv (G.UG.getD ib z5) / 2)) ((k : ℝ) / m)))) *
          ((m : ℝ) * Vnf m (Real.sinh (uv (G.UG.getD i0 z5) / 2)) ((k : ℝ) / m)) ^ 2 ≤ (m : ℝ) ^ 4 * Sb / D ∧
        pbOK tbp tbq G.m2 Sb (((G.BC.take (Nat.add r 1)).filter (fun b => Nat.blt i0 b.2.1)).map
          (fun b => (b.2.2.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2))) = true := by
      by_cases he : Nat.beq e 0 = true
      · rw [if_pos he] at hpb
        exact ⟨_, sb_of_sa m _ _ (b - a) _ _ hτ0.le hSa, hpb⟩
      · rw [if_neg he] at hpb
        have hsb := sbExp_sound (G.ex e) (G.grid e) (G.UG.getD i0 z5).2.2.1 (G.UG.getD i0 z5).2.2.2.1 (G.UG.getD i0 z5).2.2.2.2
          (G.UG.getD ib z5).2.2.1 (G.UG.getD ib z5).2.2.2.1 (G.UG.getD ib z5).2.2.2.2 G.m1 G.m2 tap taq (G.UG.getD ia z5).2.2.2.2 m hmc10 hrel0 hm2 h1m1 hm1
          hmc1_a hrel_a hta_pos _ _ hs0 hsB0 hM0 hMb (grid_code G hgc hgm hgd hgf m hm1 hm2 e)
        exact ⟨_, sb_of_sbExp m _ _ (b - a) ((tap : ℝ) / taq) _ _ hta hsb, hpb⟩
    have hPb : ∀ u, a < u → u ≤ b → ∀ S : ℝ, S ≤ (m : ℝ) ^ 4 * Sb / D → (b - a) ^ 4 / 24 * S < Ksf m (Real.sinh (u / 2)) (b - a) := by
      intro u hau hub' S hS
      obtain ⟨k, hkr, hk1, hk2⟩ := hfind u (by linarith) hub'
      have hk : k < G.BC.length := by omega
      have hcl := block_claims G hG' hgc hgm hgd hgf hub m hm1 hm2 b hq k hk u hk1 hk2 hub'
      obtain ⟨hu, _, hDcl, hBcl, hJ2cl⟩ := hcl
      have hsu := sinh_half_pos u hu
      have hendk := block_end_le G hbc k hk
      have hi0k : i0 < (G.BC.getD k z7).2.1 := by
        by_contra hcon; push_neg at hcon
        have := (hmono _ _ hcon (by omega)).1
        linarith
      have hmemBL : ((G.BC.getD k z7).2.2.2.2.1, (G.BC.getD k z7).2.2.2.2.2.1, (G.BC.getD k z7).2.2.2.2.2.2) ∈
          ((G.BC.take (Nat.add r 1)).filter (fun b => Nat.blt i0 b.2.1)).map (fun b => (b.2.2.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2)) := by
        rw [List.mem_map]
        refine ⟨G.BC.getD k z7, ?_, rfl⟩
        rw [List.mem_filter]
        exact ⟨blk_mem_take G r k hkr hk, by simp only [Nat.blt_eq]; exact hi0k⟩
      rcases pbOK_spec hpbB _ hmemBL with ⟨hDn, heb, hokI⟩ | hokII
      · dsimp only at hDn heb hokI
        have hebE : (D : ℝ) * Real.exp (-((tbp : ℝ) / tbq * (((G.BC.getD k z7).2.2.2.2.2.1 : ℝ) / D))) ≤
            (expnegUp (Nat.div (Nat.mul tbp (G.BC.getD k z7).2.2.2.2.2.1) tbq) : ℝ) := by
          refine le_trans ?_ (expnegUp_ge _)
          apply mul_le_mul_of_nonneg_left _ hD.le
          apply Real.exp_le_exp.mpr
          have hz : ((Nat.div (Nat.mul tbp (G.BC.getD k z7).2.2.2.2.2.1) tbq : ℕ) : ℝ) ≤
              (tbp : ℝ) * ((G.BC.getD k z7).2.2.2.2.2.1 : ℝ) / tbq := by
            have := (Nat.cast_div_le : (((Nat.mul tbp (G.BC.getD k z7).2.2.2.2.2.1) / tbq : ℕ) : ℝ) ≤
              ((Nat.mul tbp (G.BC.getD k z7).2.2.2.2.2.1 : ℕ) : ℝ) / ((tbq : ℕ) : ℝ))
            rw [Nat.mul_eq] at this ⊢; push_cast at this ⊢; exact this
          have hz' : ((Nat.div (Nat.mul tbp (G.BC.getD k z7).2.2.2.2.2.1) tbq : ℕ) : ℝ) / D ≤
              (tbp : ℝ) / tbq * (((G.BC.getD k z7).2.2.2.2.2.1 : ℝ) / D) := by
            have e : (tbp : ℝ) / tbq * (((G.BC.getD k z7).2.2.2.2.2.1 : ℝ) / D) =
                (tbp : ℝ) * ((G.BC.getD k z7).2.2.2.2.2.1 : ℝ) / tbq / D := by ring
            rw [e]; exact div_le_div_of_nonneg_right hz hD.le
          linarith
        exact Pb_of_okI (by omega) htbp hDn hokI heb hebE m hm hm2 _ (b - a) hsu hτ0 hτq hBcl (hDcl hDn) hS
      · dsimp only at hokII
        have hm2p : 0 < G.m2 := by omega
        have hx0 : 0 < (b - a) * m / 2 := by have := mul_pos hτ0 hmR; linarith
        have hx : (b - a) * m / 2 ≤ (tbp : ℝ) * G.m2 / (2 * tbq) := by
          have hmm' : (m : ℝ) ≤ G.m2 := by exact_mod_cast hm2
          have h1 : (b - a) * m ≤ (tbp : ℝ) / tbq * G.m2 := mul_le_mul hτq hmm' hmR.le (by positivity)
          have e : (tbp : ℝ) * G.m2 / (2 * tbq) = (tbp : ℝ) / tbq * G.m2 / 2 := by ring
          rw [e]; linarith
        obtain ⟨hF, hFd⟩ := pbF_le_fJ tbp tbq G.m2 (by omega) htbp hm2p _ hx0 hx
        exact Pb_of_okII (by omega) hFd hokII m hm hm2 _ (b - a) hsu.le hτ0 hτq hJ2cl hF hS
    exact jensen_cell m G.m2 tbp tbq (lookSA G.SA i0) _ Sb _ hm hm2 (by omega) hrel_a a b ha hab hτq _ _ hs0 hs0a hsB hSa hPa hJ hSbB hPb
def leafOK (G : GD) : Bool :=
  gridOK1 G.m2 G.gc && gridOK1 G.m2 G.gm && gridOK1 G.m2 G.gd &&
  (if G.xf then Nat.beq G.m1 G.m2 && gridEx G.m2 G.gf else gridOK1 G.m2 G.gf) &&
  G.UG.all (fun x => Nat.ble (Nat.mul x.1 D) (Nat.mul (Nat.pow 2 141) x.2.1)) &&
  G.SA.all (fun x => Nat.blt x.1 G.UG.length)
set_option maxHeartbeats 2000000 in
theorem group_H4L (G : GD) (hG : groupOK G) (hL : leafOK G = true) (m : ℕ) (hm1 : G.m1 ≤ m) (hm2 : m ≤ G.m2) (a b : ℝ) (ha : 0 ≤ a)
    (hab : a < b) (hτ : b - a < 2 * Real.log 3)
    (hout : (2 / 3 : ℝ) * ((13 / 25 : ℝ) * (m : ℝ)) ^ (1 / 4 : ℝ) ≤ (m : ℝ) / Real.sinh (b / 2)) : H4C m a b := by
  unfold leafOK at hL
  simp only [Bool.and_eq_true] at hL
  obtain ⟨⟨⟨⟨⟨hgc, hgm⟩, hgd⟩, hgf⟩, hub⟩, hsa⟩ := hL
  refine group_H4 G hG hgc hgm hgd ?_ ?_ ?_ m hm1 hm2 a b ha hab hτ hout
  · cases hx : G.xf
    · rw [hx, if_neg Bool.false_ne_true] at hgf; exact Or.inl ⟨rfl, hgf⟩
    · rw [hx, if_pos rfl] at hgf
      simp only [Bool.and_eq_true, Nat.beq_eq] at hgf
      exact Or.inr ⟨rfl, hgf.1, hgf.2⟩
  · intro x hx
    rw [List.all_eq_true] at hub
    have h := hub x hx
    simp only [Nat.ble_eq, Nat.mul_eq, Nat.pow_eq] at h
    exact h
  · intro x hx
    rw [List.all_eq_true] at hsa
    have h := hsa x hx
    simp only [Nat.blt_eq] at h
    exact h
set_option maxHeartbeats 2000000 in
theorem H4_of_C (m : ℕ) (a b : ℝ) (h : H4C m a b) :
    let A : ℝ → ℝ := fun u => 1 / Real.sinh (u / 2)
    let R : ℕ → ℝ → ℝ := fun k u => Real.sqrt (A u ^ 2 + ((k : ℝ) / m) ^ 2)
    let Y : ℕ → ℝ → ℝ := fun k u => (m : ℝ) / 2 *
      ((Real.sqrt (1 + A u ^ 2) - R k u) * (1 + A u ^ 2 / (2 * (m : ℝ) * (A u ^ 2 + ((k : ℝ) / m) ^ 2))))
    let e : ℕ → ℝ → ℝ := fun k u => 2 / 25 / ((m : ℝ) * R k u)
    let V : ℕ → ℝ → ℝ := fun k u => (m : ℝ) * A u ^ 2 * (Real.sqrt (1 + A u ^ 2) - R k u) / (4 * R k u) + 2 / 25
    let c : ℝ → ℝ := fun y => ((b - a) * y - 1 + Real.exp (-((b - a) * y))) / 2
    let J : ℝ → ℝ := fun u => ((m : ℝ) + 1) * (((m : ℝ) / 2) ^ 2 - Y 0 u ^ 2) -
      2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (2 * Y k u * e k u + e k u ^ 2)
    let K : ℝ → ℝ := fun u => ((m : ℝ) + 1) * (c ((m : ℝ) / 2) - c (Y 0 u)) - 2 * ∑ k ∈ Finset.Ico 1 m,
      ((m : ℝ) + 1 - k) * (((b - a) - (b - a) * Real.exp (-((b - a) * (Y 0 u + e k u)))) / 2 * e k u)
    (2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.cosh ((b - a) * (Y k b + e k b)) + 2 <
        ((m : ℝ) + 1) * Real.cosh ((b - a) * ((m : ℝ) / 2))) ∨
    ∃ Vm lo : ℕ → ℝ, (∀ k u, 1 ≤ k → k < m → a < u → u ≤ b → V k u ≤ Vm k ∧ lo k ≤ max 0 (Y k u - e k u)) ∧
      IntervalIntegrable J MeasureTheory.volume a b ∧
      (b - a) ^ 2 / 6 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Vm k ^ 2 < (∫ u in a..b, J u) / (b - a) ∧
      ∀ u, a < u → u ≤ b →
        (b - a) ^ 4 / 24 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.exp (-((b - a) * lo k)) * Vm k ^ 2 < K u := h
theorem aS (f : Nat → Bool) (n : Nat) (h1 : allR f n = true) (h2 : f n = true) : allR f (n + 1) = true := allR_succ f n h1 h2
namespace M150_157
set_option maxRecDepth 100000 in
def G : GD := { m1 := 150,m2 := 157,gc := [(0,117495185182863386,0,0,0),(117495185182863386,234990370365726772,0,1,0),(234990370365726772,352485555548590158,0,1,0),(352485555548590158,469980740731453544,0,1,0),(469980740731453544,587475925914316930,587475925914316930,0,3),(587475925914316930,903870641643551757,316394715729234827,0,0),(903870641643551757,1390664877975574668,486794236332022911,0,0),(1390664877975574668,2139630068431828393,748965190456253725,0,0),(2139630068431828393,3291962644807275206,1152332576375446813,0,0),(3291962644807275206,5064902673922099749,1772940029114824543,0,0),(5064902673922099749,7792688394191963329,2727785720269863580,0,0),(7792688394191963329,11989567484018123898,4196879089826160569,0,0),(11989567484018123898,18446744073709551616,6457176589691427718,0,1)],gm := [(0,117495185182863386,0,0,0),(117495185182863386,234990370365726772,0,1,0),(234990370365726772,352485555548590158,0,1,0),(352485555548590158,469980740731453544,0,1,0),(469980740731453544,587475925914316930,587475925914316930,0,3),(587475925914316930,728699006521949617,141223080607632687,0,0),(728699006521949617,903870641643551757,175171635121602140,0,0),(903870641643551757,1121151709433935296,217281067790383539,0,0),(1121151709433935296,1390664877975574668,269513168541639372,0,0),(1390664877975574668,1724966199097370449,334301321121795781,0,0),(1724966199097370449,2139630068431828393,414663869334457944,0,0),(2139630068431828393,2653974803758685056,514344735326856663,0,0),(2653974803758685056,3291962644807275206,637987841048590150,0,0),(3291962644807275206,4083316103626602040,791353458819326834,0,0),(4083316103626602040,5064902673922099749,981586570295497709,0,0),(5064902673922099749,6282452410069122371,1217549736147022622,0,0),(6282452410069122371,7792688394191963329,1510235984122840958,0,0),(7792688394191963329,9665969345290202426,1873280951098239097,0,0),(9665969345290202426,11989567484018123898,2323598138727921472,0,0),(11989567484018123898,14871734361941567835,2882166877923443937,0,0),(14871734361941567835,18446744073709551616,3575009711767983781,0,1)],gf := [(0,117495185182863386,0,0,0),(117495185182863386,234990370365726772,0,1,0),(234990370365726772,352485555548590158,0,1,0),(352485555548590158,469980740731453544,0,1,0),(469980740731453544,587475925914316930,587475925914316930,0,3),(587475925914316930,640343957341555221,52868031427238291,0,0),(640343957341555221,697969679465097261,57625722123542040,0,0),(697969679465097261,760781245559357654,62811566094260393,0,0),(760781245559357654,829245339193460318,68464093634102664,0,0),(829245339193460318,903870641643551757,74625302450091439,0,0),(903870641643551757,985211611342447088,81340969698895331,0,0),(985211611342447088,1073872603450069738,88660992107622650,0,0),(1073872603450069738,1170512360151438519,96639756701368781,0,0),(1170512360151438519,1275848905042550159,105336544891111640,0,0),(1275848905042550159,1390664877975574668,114815972933024509,0,0),(1390664877975574668,1515813349990051395,125148472014476727,0,0),(1515813349990051395,1652224161548680050,136410811558628655,0,0),(1652224161548680050,1800910831154640120,148686669605960070,0,0),(1800910831154640120,1962978085691089407,162067254536449287,0,0),(1962978085691089407,2139630068431828393,176651982740738986,0,0),(2139630068431828393,2332179285703991398,192549217272163005,0,0),(2332179285703991398,2542056358673136954,209877072969145556,0,0),(2542056358673136954,2770820652718413487,228764294045276533,0,0),(2770820652718413487,3020171863356390770,249351210637977283,0,0),(3020171863356390770,3291962644807275206,271790781450884436,0,0),(3291962644807275206,3588212375028083976,296249730220808770,0,0),(3588212375028083976,3911122159485394897,322909784457310921,0,0),(3911122159485394897,4263091185147425023,351969025662030126,0,0),(4263091185147425023,4646734546197521825,383643361050096802,0,0),(4646734546197521825,5064902673922099749,418168127724577924,0,0),(5064902673922099749,5520702515123394946,455799841201295197,0,0),(5520702515123394946,6017520616420491484,496818101297096538,0,0),(6017520616420491484,6559048285947224182,541527669526732698,0,0),(6559048285947224182,7149309019398001064,590260733450776882,0,0),(7149309019398001064,7792688394191963329,643379374793962265,0,0),(7792688394191963329,8493966653869191367,701278259677228038,0,0),(8493966653869191367,9258354224816150591,764387570946959224,0,0),(9258354224816150591,10091530429204732134,833176204388581543,0,0),(10091530429204732134,10999685681780689800,908155252575957666,0,0),(10999685681780689800,11989567484018123898,989881802237434098,0,0),(11989567484018123898,13068530557370758624,1078963073352634726,0,0),(13068530557370758624,14244591488107906952,1176060930737148328,0,0),(14244591488107906952,15526488289734749306,1281896801626842354,0,0),(15526488289734749306,16923745325553589111,1397257035818839805,0,0),(16923745325553589111,18446744073709551616,1522998748155962505,0,1)],gd := [(0,117495185182863386,0,0,0),(117495185182863386,234990370365726772,0,1,0),(234990370365726772,352485555548590158,0,1,0),(352485555548590158,469980740731453544,0,1,0),(469980740731453544,587475925914316930,587475925914316930,0,3),(587475925914316930,782950330481057922,195474404566740992,0,0),(782950330481057922,1043466111475751920,260515780994693998,0,0),(1043466111475751920,1390664877975574668,347198766499822748,0,0),(1390664877975574668,1853389182039283923,462724304063709255,0,0),(1853389182039283923,2470078531861590436,616689349822306513,0,0),(2470078531861590436,3291962644807275206,821884112945684770,0,0),(3291962644807275206,4387317210777066761,1095354565969791555,0,0),(4387317210777066761,5847135701354053176,1459818490576986415,0,0),(5847135701354053176,7792688394191963329,1945552692837910153,0,0),(7792688394191963329,10385596557113981351,2592908162922018022,0,0),(10385596557113981351,13841258676214620163,3455662119100638812,0,0),(13841258676214620163,18446744073709551616,4605485397494931453,0,1)],xf := false,UG := [(0,1,0,0,150),(998,3949,2337159000879196278,2337159000913113155,150),(1439,2847,4711684554590803861,4711684554660260042,150),(1439,1898,7161542725155233174,7161542727119793926,150),(2878,2847,9725902362726848351,9725902362879001155,150),(4990,3949,12445765897820080243,12445765898817423857,150),(1439,949,15364612080507796273,15364612085274687605,150),(3876,2191,18529117042524966001,18529117060879778615,150),(5756,2847,21989870458110313998,21989870458529153897,150),(4317,1898,25802207327772730338,25802207328978352422,150),(7195,2847,30027079694725540596,30027079697884452891,150),(10839,3899,34732031995569330436,34732032003239841402,150),(2878,949,39992302152179273971,39992302169669050441,150),(1439,438,45891980006639891834,45891980044460559999,150),(10073,2847,52525396279098973622,52525396357261787928,150),(7195,1898,59998608549748289012,59998608705073586694,150),(11512,2847,68431101381351431393,68431101383419873077,150),(8193,1907,77957700356419062773,77957700360245197161,150),(4317,949,88730709237186272164,88730709244075910370,150),(13949,2905,100922385210816915826,100922385222927763751,150),(20703,4096,114727645366701744755,114727645387533865099,150),(21701,4089,130367216260229832537,130367216295366826662,150),(17825,3206,148091143811942980568,148091143870158480654,150),(23140,3981,168182812052872433284,168182812147763856468,150),(5756,949,190963436617429788112,190963436769806216186,150),(6754,1069,216797286253743521136,216797286495083962572,150),(1439,219,246097337267726614203,246097337645144870288,150),(26018,3813,279332123255777034911,279332123839095469781,150),(17825,2519,317032960543604858904,317032961435356297970,150),(21701,2961,359802648053984435584,359802649403461670202,150),(7195,949,408324954568878592171,408324956591741135477,150),(26018,3321,463375784481836976922,463375787487316849070,150),(20703,2560,525835204556501165889,525835204587212892693,150),(18823,2257,596701911378840997165,596701911423582028358,150),(16386,1907,677108873149712878842,677108873214415312442,150),(13949,1577,768341695647135401695,768341695740060238059,150),(8634,949,871859033300435049698,871859033433024150174,150),(24022,2569,989316061159922208321,989316061347941951123,150),(27898,2905,1122590649902025346278,1122590650167095574493,150),(1439,146,1273813541598005515774,1273813541969636243220,150),(30277,3033,1356899065162744067710,1356899065601904120921,150),(7253,722,1400452271441186007006,1400452271918351331565,151),(26987,2678,1422750035709272076583,1422750036206596834947,154),(20600,2041,1434031728906205207924,1434031729413911917725,156),(19404,1921,1439705986510570443043,1439705987023545272995,157),(1637,162,1442551874344148399315,1442551874859777127316,157),(10966,1085,1443976615645998847427,1443976616162959144239,157),(40563,4013,1444689368887373663825,1444689369405000837741,157),(20703,2048,1445402840164885577697,1445402840683180782126,158)],BC := [(0,2,0,4055383729592743900,8108404771945978972,0,19158733303058796),(2,6,0,3325422715373072385,5902046910233690081,174450541789397871225,153940658199742744),(6,10,0,2767648462255572441,4056255549478705837,502300649118659721975,367988395095045687),(10,14,0,2077292378829170513,2656226575612004047,776250961199733473925,591602640422542925),(14,18,0,1433712752022856508,1670259021412971854,983585748018667984425,780821312730290843),(18,22,0,923295629031610070,1010573496308642340,1129046770988664418500,922095964234155734),(22,26,1,561293242570937001,588987079062249785,1225754792151520198200,1018515410877379618),(26,30,1,313201897748470481,317910534858883538,1287771595101476753850,1083109036019030477),(30,34,1,150272808833948252,146768517228393131,1326626290124778184650,1124945053826024369),(34,36,1,92483794458143996,86620789442059748,1350615404713563253275,1139847719900785293),(36,37,1,67821171463341540,61361872097397677,1358857134649271638500,1146137843235950919),(37,38,2,49720673487868450,43460015472992716,1362274178625776710500,1150569420172026281),(38,39,2,29862393355898135,23446667747883036,1365292663091015720175,1155577792468690261),(39,40,2,20788466457805243,14270696662037540,1367958339441534334500,1157878236671135768),(40,41,2,16435307248446574,9876941815691131,1369171768227130603875,1158980693412191527),(41,42,2,15546352414927187,8527256850334122,1378882381341586511983,1159126436100613462),(42,43,2,18085676608796207,9802869363356465,1406567706118002717289,1158253012818043207),(43,44,2,19848521377576505,10782805475724763,1424980149793953267684,1157658838981027883),(44,45,2,20699776918500155,11258955486072023,1434187341428782189728,1157371052409439528),(45,46,2,20570999048737126,11128438722057543,1434223591431990573444,1157403611961949816),(46,47,2,20506665449931186,11063237971335795,1434241686002042645004,1157419877524719323),(47,48,2,20442029868656087,10998033237614751,1434250724839527540399,1157436144169555881)],SA := [(0,120172686233274522),(1,118953548119323438),(5,93400876382138593),(9,54236367538061182),(12,30384183912246867),(13,24352604159943508),(16,11671672314587616),(17,8945389208118205),(19,5119105737783760),(20,3828554439478678),(21,2844625993772255),(22,2101313658495986),(24,1130056455094135),(25,823854038009608),(26,598819202018555),(27,434247180223299),(28,314402400015069),(29,227444352020596),(30,164541271760922),(31,119154804123624),(32,86475888049263),(33,62986276545898),(34,46123800748546),(35,34029433250150),(36,25358593596996),(37,19141487348049),(38,14680500587843),(39,11475100450124),(40,10226911248611)],np := 4,RW := [(true,91,1024,[(0,1,1,16,0,0),(1,16,91,1024,0,0)]),(true,27,256,[(0,1,1,16,1,0),(1,16,27,256,1,0)]),(true,71,512,[(0,1,1,16,5,0),(1,16,1,8,5,0),(1,8,71,512,5,0)]),(true,99,512,[(0,1,1,16,9,0),(1,16,1,8,9,0),(1,8,99,512,9,0)]),(true,283,1024,[(0,1,1,16,13,0),(1,16,1,8,13,0),(1,8,1,4,13,0),(1,4,283,1024,12,0)]),(true,51,128,[(0,1,1,16,17,0),(1,16,1,8,17,0),(1,8,1,4,17,0),(1,4,51,128,16,1)]),(true,589,1024,[(0,1,1,16,21,0),(1,16,1,8,21,0),(1,8,1,4,21,0),(1,4,1,2,20,1),(1,2,589,1024,19,1)]),(true,211,256,[(0,1,1,16,25,0),(1,16,1,8,25,0),(1,8,1,4,25,0),(1,4,1,2,24,0),(1,2,211,256,22,1)]),(true,37,32,[(0,1,1,16,29,0),(1,16,1,8,29,0),(1,8,1,4,29,0),(1,4,1,2,28,0),(1,2,1,1,26,1),(1,1,37,32,25,1)]),(true,343,256,[(0,1,1,16,33,0),(1,16,1,8,33,0),(1,8,1,4,33,0),(1,4,1,2,32,0),(1,2,1,1,30,2),(1,1,343,256,28,2)]),(false,21973,10000,[(0,1,1,16,35,0),(1,16,1,8,35,0),(1,8,1,4,35,0),(1,4,1,2,34,0),(1,2,1,1,32,2),(1,1,2,1,28,2),(2,1,21973,10000,27,1)]),(false,21973,10000,[(0,1,1,16,36,0),(1,16,1,8,36,0),(1,8,1,4,36,0),(1,4,1,2,35,0),(1,2,1,1,33,2),(1,1,2,1,29,2),(2,1,21973,10000,28,2)]),(false,21973,10000,[(0,1,1,16,37,0),(1,16,1,8,37,0),(1,8,1,4,37,0),(1,4,1,2,36,0),(1,2,1,1,34,2),(1,1,2,1,30,2),(2,1,21973,10000,29,2)]),(false,21973,10000,[(0,1,1,16,38,0),(1,16,1,8,38,0),(1,8,1,4,38,0),(1,4,1,2,37,0),(1,2,1,1,35,2),(1,1,2,1,31,2),(2,1,21973,10000,30,2)]),(true,1759,1024,[(0,1,1,16,39,0),(1,16,1,8,39,0),(1,8,1,4,38,0),(1,4,1,2,37,0),(1,2,1,1,35,2),(1,1,1759,1024,32,2)]),(true,1757,1024,[(0,1,1,16,40,0),(1,16,1,8,39,0),(1,8,1,4,38,0),(1,4,1,2,37,0),(1,2,1,1,35,2),(1,1,1757,1024,32,2)]),(true,1723,1024,[(0,1,1,16,40,0),(1,16,1,8,39,0),(1,8,1,4,38,0),(1,4,1,2,37,0),(1,2,1,1,35,2),(1,1,1723,1024,33,2)]),(true,425,256,[(0,1,1,16,40,0),(1,16,1,8,39,0),(1,8,1,4,38,0),(1,4,1,2,37,0),(1,2,1,1,35,2),(1,1,425,256,33,2)]),(true,1689,1024,[(0,1,1,16,40,0),(1,16,1,8,39,0),(1,8,1,4,38,0),(1,4,1,2,37,0),(1,2,1,1,36,2),(1,1,1689,1024,33,2)]),(true,845,512,[(0,1,1,16,40,0),(1,16,1,8,39,0),(1,8,1,4,38,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,845,512,33,2)]),(true,845,512,[(0,1,1,16,40,0),(1,16,1,8,39,0),(1,8,1,4,39,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,845,512,33,2)]),(true,1691,1024,[(0,1,1,16,40,0),(1,16,1,8,40,0),(1,8,1,4,39,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,1691,1024,33,2)])] }
theorem plan : planOK G = true := by decide +kernel
theorem blk0 : blkOK G 0 = true := by decide +kernel
theorem blk1 : blkOK G 1 = true := by decide +kernel
theorem blk2 : blkOK G 2 = true := by decide +kernel
theorem blk3 : blkOK G 3 = true := by decide +kernel
theorem blk4 : blkOK G 4 = true := by decide +kernel
theorem blk5 : blkOK G 5 = true := by decide +kernel
theorem blk6 : blkOK G 6 = true := by decide +kernel
theorem blk7 : blkOK G 7 = true := by decide +kernel
theorem blk8 : blkOK G 8 = true := by decide +kernel
theorem blk9 : blkOK G 9 = true := by decide +kernel
theorem blk10 : blkOK G 10 = true := by decide +kernel
theorem blk11 : blkOK G 11 = true := by decide +kernel
theorem blk12 : blkOK G 12 = true := by decide +kernel
theorem blk13 : blkOK G 13 = true := by decide +kernel
theorem blk14 : blkOK G 14 = true := by decide +kernel
theorem blk15 : blkOK G 15 = true := by decide +kernel
theorem blk16 : blkOK G 16 = true := by decide +kernel
theorem blk17 : blkOK G 17 = true := by decide +kernel
theorem blk18 : blkOK G 18 = true := by decide +kernel
theorem blk19 : blkOK G 19 = true := by decide +kernel
theorem blk20 : blkOK G 20 = true := by decide +kernel
theorem blk21 : blkOK G 21 = true := by decide +kernel
theorem pts0 : ptsOK G 0 = true := by decide +kernel
theorem pts1 : ptsOK G 1 = true := by decide +kernel
theorem pts2 : ptsOK G 2 = true := by decide +kernel
theorem pts3 : ptsOK G 3 = true := by decide +kernel
theorem row0 : rowOK' G 0 = true := by decide +kernel
theorem row1 : rowOK' G 1 = true := by decide +kernel
theorem row2 : rowOK' G 2 = true := by decide +kernel
theorem row3 : rowOK' G 3 = true := by decide +kernel
theorem row4 : rowOK' G 4 = true := by decide +kernel
theorem row5 : rowOK' G 5 = true := by decide +kernel
theorem row6 : rowOK' G 6 = true := by decide +kernel
theorem row7 : rowOK' G 7 = true := by decide +kernel
theorem row8 : rowOK' G 8 = true := by decide +kernel
theorem row9 : rowOK' G 9 = true := by decide +kernel
theorem row10 : rowOK' G 10 = true := by decide +kernel
theorem row11 : rowOK' G 11 = true := by decide +kernel
theorem row12 : rowOK' G 12 = true := by decide +kernel
theorem row13 : rowOK' G 13 = true := by decide +kernel
theorem row14 : rowOK' G 14 = true := by decide +kernel
theorem row15 : rowOK' G 15 = true := by decide +kernel
theorem row16 : rowOK' G 16 = true := by decide +kernel
theorem row17 : rowOK' G 17 = true := by decide +kernel
theorem row18 : rowOK' G 18 = true := by decide +kernel
theorem row19 : rowOK' G 19 = true := by decide +kernel
theorem row20 : rowOK' G 20 = true := by decide +kernel
theorem row21 : rowOK' G 21 = true := by decide +kernel
theorem nb : G.BC.length = 22 := by decide +kernel
theorem npq : G.np = 4 := rfl
set_option maxRecDepth 100000 in
theorem ok : groupOK G := ⟨plan, by rw [nb]; exact (aS _ 21 (aS _ 20 (aS _ 19 (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (blkOK G)) blk0) blk1) blk2) blk3) blk4) blk5) blk6) blk7) blk8) blk9) blk10) blk11) blk12) blk13) blk14) blk15) blk16) blk17) blk18) blk19) blk20) blk21), by rw [npq]; exact (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (ptsOK G)) pts0) pts1) pts2) pts3), by rw [nb]; exact (aS _ 21 (aS _ 20 (aS _ 19 (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (rowOK' G)) row0) row1) row2) row3) row4) row5) row6) row7) row8) row9) row10) row11) row12) row13) row14) row15) row16) row17) row18) row19) row20) row21)⟩
theorem lf : leafOK G = true := by decide +kernel
theorem m1q : G.m1 = 150 := rfl
theorem m2q : G.m2 = 157 := rfl
end M150_157
namespace M158_169
set_option maxRecDepth 100000 in
def G : GD := { m1 := 158,m2 := 169,gc := [(0,109152331797097938,0,0,0),(109152331797097938,218304663594195877,0,1,0),(218304663594195877,327456995391293815,0,1,0),(327456995391293815,436609327188391754,0,1,0),(436609327188391754,545761658985489692,545761658985489692,0,3),(545761658985489692,847456879867646069,301695220882156377,0,0),(847456879867646069,1315928210438886566,468471330571240497,0,0),(1315928210438886566,2043368926687381095,727440716248494529,0,0),(2043368926687381095,3172936439411949354,1129567512724568259,0,0),(3172936439411949354,4926925097598030708,1753988658186081354,0,0),(4926925097598030708,7650512823335132114,2723587725737101406,0,0),(7650512823335132114,11879690740278590217,4229177916943458103,0,0),(11879690740278590217,18446744073709551616,6567053333430961399,0,1)],gm := [(0,109152331797097938,0,0,0),(109152331797097938,218304663594195877,0,1,0),(218304663594195877,327456995391293815,0,1,0),(327456995391293815,436609327188391754,0,1,0),(436609327188391754,545761658985489692,545761658985489692,0,3),(545761658985489692,680080489850419577,134318830864929885,0,0),(680080489850419577,847456879867646069,167376390017226492,0,0),(847456879867646069,1056026711474761139,208569831607115070,0,0),(1056026711474761139,1315928210438886566,259901498964125427,0,0),(1315928210438886566,1639794747815261315,323866537376374749,0,0),(1639794747815261315,2043368926687381095,403574178872119780,0,0),(2043368926687381095,2546267803403387919,502898876716006824,0,0),(2546267803403387919,3172936439411949354,626668636008561435,0,0),(3172936439411949354,3953836134240011456,780899694828062102,0,0),(3953836134240011456,4926925097598030708,973088963358019252,0,0),(4926925097598030708,6139503533574571966,1212578435976541258,0,0),(6139503533574571966,7650512823335132114,1511009289760560148,0,0),(7650512823335132114,9533400565681121315,1882887742345989201,0,0),(9533400565681121315,11879690740278590217,2346290174597468902,0,0),(11879690740278590217,14803432533055799784,2923741792777209567,0,0),(14803432533055799784,18446744073709551616,3643311540653751832,0,1)],gf := [(0,109152331797097938,0,0,0),(109152331797097938,218304663594195877,0,1,0),(218304663594195877,327456995391293815,0,1,0),(327456995391293815,436609327188391754,0,1,0),(436609327188391754,545761658985489692,545761658985489692,0,3),(545761658985489692,595972114667041279,50210455681551587,0,0),(595972114667041279,650801967512205151,54829852845163872,0,0),(650801967512205151,710676205302856549,59874237790651398,0,0),(710676205302856549,776058914994527378,65382709691670829,0,0),(776058914994527378,847456879867646069,71397964873118691,0,0),(847456879867646069,925423507621402212,77966627753756143,0,0),(925423507621402212,1010563119851202216,85139612229800004,0,0),(1010563119851202216,1103535636163244602,92972516312042386,0,0),(1103535636163244602,1205061689230858771,101526053067614169,0,0),(1205061689230858771,1315928210438886566,110866521208027795,0,0),(1315928210438886566,1436994529412286556,121066318973399990,0,0),(1436994529412286556,1569199034703919753,132204505291633197,0,0),(1569199034703919753,1713566447273242238,144367412569322485,0,0),(1713566447273242238,1871215763126376617,157649315853134379,0,0),(1871215763126376617,2043368926687381095,172153163561004478,0,0),(2043368926687381095,2231360302125604882,187991375438223787,0,0),(2231360302125604882,2436647016050020099,205286713924415217,0,0),(2436647016050020099,2660820251740390262,224173235690370163,0,0),(2660820251740390262,2905617582455208973,244797330714818711,0,0),(2905617582455208973,3172936439411949354,267318856956740381,0,0),(3172936439411949354,3464848818832405828,291912379420456474,0,0),(3464848818832405828,3783617342044735996,318768523212330168,0,0),(3783617342044735996,4131712793126864511,348095451082128515,0,0),(4131712793126864511,4511833270027211660,380120476900347149,0,0),(4511833270027211660,4926925097598030708,415091827570819048,0,0),(4926925097598030708,5380205664646710344,453280567048679636,0,0),(5380205664646710344,5875188362008635977,494982697361925633,0,0),(5875188362008635977,6415709814942370156,540521452933734179,0,0),(6415709814942370156,7005959620922658360,590249805980288204,0,0),(7005959620922658360,7650512823335132114,644553202412473754,0,0),(7650512823335132114,8354365372758484664,703852549423352550,0,0),(8354365372758484664,9122972850745602213,768607477987117549,0,0),(9122972850745602213,9962292756171120936,839319905425518723,0,0),(9962292756171120936,10878830681990872971,916537925819752035,0,0),(10878830681990872971,11879690740278590217,1000860058287717246,0,0),(11879690740278590217,12972630626403560982,1092939886124970765,0,0),(12972630626403560982,14166121749155832584,1193491122752271602,0,0),(14166121749155832584,15469414892879055402,1303293143723222818,0,0),(15469414892879055402,16892611920569336287,1423197027690280885,0,0),(16892611920569336287,18446744073709551616,1554132153140215329,0,1)],gd := [(0,109152331797097938,0,0,0),(109152331797097938,218304663594195877,0,1,0),(218304663594195877,327456995391293815,0,1,0),(327456995391293815,436609327188391754,0,1,0),(436609327188391754,545761658985489692,545761658985489692,0,3),(545761658985489692,731834277870105862,186072618884616170,0,0),(731834277870105862,981346713254598234,249512435384492372,0,0),(981346713254598234,1315928210438886566,334581497184288332,0,0),(1315928210438886566,1764582314935483681,448654104496597115,0,0),(1764582314935483681,2366201075014626308,601618760079142627,0,0),(2366201075014626308,3172936439411949354,806735364397323046,0,0),(3172936439411949354,4254721103313679636,1081784663901730282,0,0),(4254721103313679636,5705330696866619132,1450609593552939496,0,0),(5705330696866619132,7650512823335132114,1945182126468512982,0,0),(7650512823335132114,10258887621032340980,2608374797697208866,0,0),(10258887621032340980,13756564775632677276,3497677154600336296,0,0),(13756564775632677276,18446744073709551616,4690179298076874340,0,1)],xf := false,UG := [(0,1,0,0,158),(1036,4055,2362866296615588499,2362866296652645532,158),(2072,4055,4764343273436635858,4764343273512561619,158),(3108,4055,7243672532763321189,7243672534913989723,158),(4144,4055,9841367830922767602,9841367831089409705,158),(1036,811,12599877097501689933,12599877098595765630,158),(5471,3569,15564276894623293907,15564276899861741449,158),(7252,4055,18783004812402678287,18783004832610775921,158),(8288,4055,22308659349271984431,22308659349733427675,158),(8579,3731,26198852080493607162,26198852081824266380,158),(2072,811,30517147940413135886,30517147943905999477,158),(7543,2684,35334115549309824146,35334115557806588835,158),(11687,3812,40728461967372373504,40728461986780779803,158),(8579,2583,46788337675590233380,46788337717633948906,158),(14504,4055,53612760037927382029,53612760124968964394,158),(3108,811,61313250084197060441,61313250257462582575,158),(11687,2859,70015639257793074761,70015639260101443418,158),(17612,4055,79862120492778197288,79862120497054937257,158),(17158,3731,91013606873957761649,91013606881670904202,158),(12723,2621,103652303823726574592,103652303837306072763,158),(4144,811,117984738953731957660,117984738977126261903,158),(8579,1599,134245132269441229697,134245132308959977318,158),(7543,1342,152699166201315070822,152699166266889447404,158),(14050,2391,173648397850972937787,173648397958020134746,158),(11687,1906,197435141153271382255,197435141325424748881,158),(23211,3634,224448125746951387995,224448126020021604806,158),(17158,2583,255128690178820221040,255128690606492621001,158),(25737,3731,289978231193640899156,289978231855607414313,158),(18485,2584,329566207416580030540,329566208430058826035,158),(29881,4033,374539464924360797795,374539466460304964147,158),(27355,3569,425632977815308410593,425632980121070444768,158),(9615,1214,483681529003184636473,483681532434011705173,158),(23374,2859,549633754134231770080,549633754169297667075,158),(22629,2684,624567370486614097660,624567370537771283145,158),(18485,2128,709706796809910199234,709706796883996994416,158),(35643,3986,806443228230979483700,806443228337533813593,158),(34316,3731,916357428150863359148,916357428303116384462,158),(29881,3161,1041245471142085998561,1041245471358298106266,158),(25446,2621,1183148088630591555791,1183148088935841594942,158),(8579,861,1344384159323168971025,1344384159751741787915,158),(22111,2191,1433062076566621120088,1433062077073430692271,158),(16381,1613,1479570578287987099499,1479570578838852079628,162),(41066,4031,1503387721888005690260,1503387722462246005982,166),(24968,2447,1515439711672654803562,1515439712258934901978,168),(39253,3844,1521501834266043085203,1521501834858433004631,169),(29676,2905,1524542079974006688074,1524542080569474359215,169),(9349,915,1526064295198856706821,1526064295795868784508,169),(28857,2824,1526826108374102064444,1526826108971887915036,169),(41859,4096,1527588242323052256475,1527588242921612776362,170)],BC := [(0,2,0,4047330772410488657,8092409029990562118,0,19573472888821642),(2,6,0,3309325774354159562,5866805878157482454,185701467232464911476,156889706513335396),(6,10,0,2744128887468876340,4011853389820065190,534230642848621074955,373935718888269855),(10,14,0,2048641853586419789,2612473674885192958,824382491758067801347,599124030469721510),(14,18,0,1405005461512923257,1633173706922599986,1042802488118217411632,788183330280627680),(18,22,0,898533570968232132,982282987762825821,1195083594731510379310,928217925273727246),(22,26,1,542228008065491299,569093921494275046,1295662439788676473347,1023028523956451639),(26,30,1,299698704524262822,305068716481471866,1359740448066426265734,1086126233292269846),(30,34,1,141403588305022325,139342023348114503,1399631052443095058426,1126749102251844858),(34,36,1,85450549573848423,81328275352350951,1424107824629216356037,1141163902305828590),(36,37,1,61618660635724329,57007542000197950,1432477574702615973387,1147238409991462314),(37,38,2,44368797639552209,39924955766726707,1435939812095624729859,1151455702065978214),(38,39,2,25228112143789056,20696997112198271,1438993715160779068436,1156282668592826399),(39,40,2,16484737463474230,11887386462142591,1441686723472272236804,1158498445356741496),(40,41,2,12291595666790914,7670517877331774,1442911237275551561501,1159560015887502180),(41,42,2,14748308612695346,8468653605869579,1480039325578823889375,1158655619141084011),(42,43,2,17938168583411871,10171446760226610,1516883062930404520677,1157581728477242102),(43,44,2,19430675280270878,10977078950777555,1535308562157601406448,1157076304157058929),(44,45,2,20152752701288758,11368966353445740,1544522204126195020415,1156831042856116531),(45,46,2,20029628451246624,11244261402598647,1544559544964442058559,1156862154043852054),(46,47,2,19968096159535251,11181940719055289,1544578185528711554546,1156877701855837327),(47,48,2,19906326483559427,11119653415562391,1544587500580825366165,1156893241422953110)],SA := [(0,120349691826882832),(1,119101817142145929),(5,93022717473259167),(9,53399343794044383),(12,29568826693853566),(13,23597529060292156),(16,11155647135235308),(17,8509221027276282),(19,4822496676561735),(20,3589117830932839),(21,2653693271818974),(22,1950716596553831),(24,1038972222673803),(25,753863535426295),(26,545398936470336),(27,393712534260682),(28,283798619676735),(29,204433874937000),(30,147295661602970),(31,106258432020303),(32,76841962028075),(33,55787128699500),(34,40733545001995),(35,29977905124658),(36,22294752506661),(37,16804707336472),(38,12878223143167),(39,10065629811826),(40,8972924169635),(41,8255005332338)],np := 4,RW := [(true,11,128,[(0,1,1,16,0,0),(1,16,11,128,0,0)]),(true,105,1024,[(0,1,1,16,1,0),(1,16,105,1024,1,0)]),(true,69,512,[(0,1,1,16,5,0),(1,16,1,8,5,0),(1,8,69,512,5,0)]),(true,97,512,[(0,1,1,16,9,0),(1,16,1,8,9,0),(1,8,97,512,9,0)]),(true,139,512,[(0,1,1,16,13,0),(1,16,1,8,13,0),(1,8,1,4,13,0),(1,4,139,512,12,0)]),(true,101,256,[(0,1,1,16,17,0),(1,16,1,8,17,0),(1,8,1,4,17,0),(1,4,101,256,16,1)]),(true,293,512,[(0,1,1,16,21,0),(1,16,1,8,21,0),(1,8,1,4,21,0),(1,4,1,2,20,1),(1,2,293,512,19,1)]),(true,845,1024,[(0,1,1,16,25,0),(1,16,1,8,25,0),(1,8,1,4,25,0),(1,4,1,2,24,1),(1,2,845,1024,22,1)]),(true,1193,1024,[(0,1,1,16,29,0),(1,16,1,8,29,0),(1,8,1,4,29,0),(1,4,1,2,28,0),(1,2,1,1,26,1),(1,1,1193,1024,25,1)]),(true,347,256,[(0,1,1,16,33,0),(1,16,1,8,33,0),(1,8,1,4,33,0),(1,4,1,2,32,0),(1,2,1,1,30,2),(1,1,347,256,28,2)]),(false,21973,10000,[(0,1,1,16,35,0),(1,16,1,8,35,0),(1,8,1,4,35,0),(1,4,1,2,34,0),(1,2,1,1,32,2),(1,1,2,1,28,2),(2,1,21973,10000,27,1)]),(false,21973,10000,[(0,1,1,16,36,0),(1,16,1,8,36,0),(1,8,1,4,36,0),(1,4,1,2,35,0),(1,2,1,1,33,2),(1,1,2,1,29,2),(2,1,21973,10000,28,2)]),(true,1713,1024,[(0,1,1,16,37,0),(1,16,1,8,37,0),(1,8,1,4,37,0),(1,4,1,2,36,0),(1,2,1,1,34,2),(1,1,1713,1024,31,2)]),(true,1763,1024,[(0,1,1,16,38,0),(1,16,1,8,38,0),(1,8,1,4,38,0),(1,4,1,2,37,0),(1,2,1,1,35,2),(1,1,1763,1024,32,2)]),(true,447,256,[(0,1,1,16,39,0),(1,16,1,8,39,0),(1,8,1,4,38,0),(1,4,1,2,37,0),(1,2,1,1,35,2),(1,1,447,256,32,2)]),(true,1749,1024,[(0,1,1,16,40,0),(1,16,1,8,39,0),(1,8,1,4,38,0),(1,4,1,2,37,0),(1,2,1,1,35,2),(1,1,1749,1024,33,2)]),(true,853,512,[(0,1,1,16,40,0),(1,16,1,8,39,0),(1,8,1,4,38,0),(1,4,1,2,37,0),(1,2,1,1,35,2),(1,1,853,512,33,2)]),(true,1685,1024,[(0,1,1,16,40,0),(1,16,1,8,39,0),(1,8,1,4,38,0),(1,4,1,2,37,0),(1,2,1,1,36,2),(1,1,1685,1024,33,2)]),(true,1675,1024,[(0,1,1,16,40,0),(1,16,1,8,39,0),(1,8,1,4,38,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,1675,1024,33,2)]),(true,419,256,[(0,1,1,16,40,0),(1,16,1,8,39,0),(1,8,1,4,39,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,419,256,33,2)]),(true,419,256,[(0,1,1,16,40,0),(1,16,1,8,40,0),(1,8,1,4,39,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,419,256,33,2)]),(true,839,512,[(0,1,1,16,41,0),(1,16,1,8,40,0),(1,8,1,4,39,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,839,512,33,2)])] }
theorem plan : planOK G = true := by decide +kernel
theorem blk0 : blkOK G 0 = true := by decide +kernel
theorem blk1 : blkOK G 1 = true := by decide +kernel
theorem blk2 : blkOK G 2 = true := by decide +kernel
theorem blk3 : blkOK G 3 = true := by decide +kernel
theorem blk4 : blkOK G 4 = true := by decide +kernel
theorem blk5 : blkOK G 5 = true := by decide +kernel
theorem blk6 : blkOK G 6 = true := by decide +kernel
theorem blk7 : blkOK G 7 = true := by decide +kernel
theorem blk8 : blkOK G 8 = true := by decide +kernel
theorem blk9 : blkOK G 9 = true := by decide +kernel
theorem blk10 : blkOK G 10 = true := by decide +kernel
theorem blk11 : blkOK G 11 = true := by decide +kernel
theorem blk12 : blkOK G 12 = true := by decide +kernel
theorem blk13 : blkOK G 13 = true := by decide +kernel
theorem blk14 : blkOK G 14 = true := by decide +kernel
theorem blk15 : blkOK G 15 = true := by decide +kernel
theorem blk16 : blkOK G 16 = true := by decide +kernel
theorem blk17 : blkOK G 17 = true := by decide +kernel
theorem blk18 : blkOK G 18 = true := by decide +kernel
theorem blk19 : blkOK G 19 = true := by decide +kernel
theorem blk20 : blkOK G 20 = true := by decide +kernel
theorem blk21 : blkOK G 21 = true := by decide +kernel
theorem pts0 : ptsOK G 0 = true := by decide +kernel
theorem pts1 : ptsOK G 1 = true := by decide +kernel
theorem pts2 : ptsOK G 2 = true := by decide +kernel
theorem pts3 : ptsOK G 3 = true := by decide +kernel
theorem row0 : rowOK' G 0 = true := by decide +kernel
theorem row1 : rowOK' G 1 = true := by decide +kernel
theorem row2 : rowOK' G 2 = true := by decide +kernel
theorem row3 : rowOK' G 3 = true := by decide +kernel
theorem row4 : rowOK' G 4 = true := by decide +kernel
theorem row5 : rowOK' G 5 = true := by decide +kernel
theorem row6 : rowOK' G 6 = true := by decide +kernel
theorem row7 : rowOK' G 7 = true := by decide +kernel
theorem row8 : rowOK' G 8 = true := by decide +kernel
theorem row9 : rowOK' G 9 = true := by decide +kernel
theorem row10 : rowOK' G 10 = true := by decide +kernel
theorem row11 : rowOK' G 11 = true := by decide +kernel
theorem row12 : rowOK' G 12 = true := by decide +kernel
theorem row13 : rowOK' G 13 = true := by decide +kernel
theorem row14 : rowOK' G 14 = true := by decide +kernel
theorem row15 : rowOK' G 15 = true := by decide +kernel
theorem row16 : rowOK' G 16 = true := by decide +kernel
theorem row17 : rowOK' G 17 = true := by decide +kernel
theorem row18 : rowOK' G 18 = true := by decide +kernel
theorem row19 : rowOK' G 19 = true := by decide +kernel
theorem row20 : rowOK' G 20 = true := by decide +kernel
theorem row21 : rowOK' G 21 = true := by decide +kernel
theorem nb : G.BC.length = 22 := by decide +kernel
theorem npq : G.np = 4 := rfl
set_option maxRecDepth 100000 in
theorem ok : groupOK G := ⟨plan, by rw [nb]; exact (aS _ 21 (aS _ 20 (aS _ 19 (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (blkOK G)) blk0) blk1) blk2) blk3) blk4) blk5) blk6) blk7) blk8) blk9) blk10) blk11) blk12) blk13) blk14) blk15) blk16) blk17) blk18) blk19) blk20) blk21), by rw [npq]; exact (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (ptsOK G)) pts0) pts1) pts2) pts3), by rw [nb]; exact (aS _ 21 (aS _ 20 (aS _ 19 (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (rowOK' G)) row0) row1) row2) row3) row4) row5) row6) row7) row8) row9) row10) row11) row12) row13) row14) row15) row16) row17) row18) row19) row20) row21)⟩
theorem lf : leafOK G = true := by decide +kernel
theorem m1q : G.m1 = 158 := rfl
theorem m2q : G.m2 = 169 := rfl
end M158_169
namespace M170_178
set_option maxRecDepth 100000 in
def G : GD := { m1 := 170,m2 := 178,gc := [(0,103633393672525570,0,0,0),(103633393672525570,207266787345051141,0,1,0),(207266787345051141,310900181017576712,0,1,0),(310900181017576712,414533574690102283,0,1,0),(414533574690102283,518166968362627854,518166968362627854,0,3),(518166968362627854,809843264074510477,291676295711882623,0,0),(809843264074510477,1265704208122533968,455860944048023491,0,0),(1265704208122533968,1978169373662806498,712465165540272530,0,0),(1978169373662806498,3091681331062132905,1113511957399326407,0,0),(3091681331062132905,4831989403988558901,1740308072926425996,0,0),(4831989403988558901,7551917257992355389,2719927854003796488,0,0),(7551917257992355389,11802893074327682973,4250975816335327584,0,0),(11802893074327682973,18446744073709551616,6643850999381868643,0,1)],gm := [(0,103633393672525570,0,0,0),(103633393672525570,207266787345051141,0,1,0),(207266787345051141,310900181017576712,0,1,0),(310900181017576712,414533574690102283,0,1,0),(414533574690102283,518166968362627854,518166968362627854,0,3),(518166968362627854,647791655545362643,129624687182734789,0,0),(647791655545362643,809843264074510477,162051608529147834,0,0),(809843264074510477,1012433714995189143,202590450920678666,0,0),(1012433714995189143,1265704208122533968,253270493127344825,0,0),(1265704208122533968,1582332866569209693,316628658446675725,0,0),(1582332866569209693,1978169373662806498,395836507093596805,0,0),(1978169373662806498,2473028370687535270,494858997024728772,0,0),(2473028370687535270,3091681331062132905,618652960374597635,0,0),(3091681331062132905,3865096561820867543,773415230758734638,0,0),(3865096561820867543,4831989403988558901,966892842167691358,0,0),(4831989403988558901,6040760231165061135,1208770827176502234,0,0),(6040760231165061135,7551917257992355389,1511157026827294254,0,0),(7551917257992355389,9441105438572941750,1889188180580586361,0,0),(9441105438572941750,11802893074327682973,2361787635754741223,0,0),(11802893074327682973,14755505679965088724,2952612605637405751,0,0),(14755505679965088724,18446744073709551616,3691238393744462892,0,1)],gf := [(0,103633393672525570,0,0,0),(103633393672525570,207266787345051141,0,1,0),(207266787345051141,310900181017576712,0,1,0),(310900181017576712,414533574690102283,0,1,0),(414533574690102283,518166968362627854,518166968362627854,0,3),(518166968362627854,566573130548628830,48406162186000976,0,0),(566573130548628830,619501303362091948,52928172813463118,0,0),(619501303362091948,677373924343468785,57872620981376837,0,0),(677373924343468785,740652894336728657,63278969993259872,0,0),(740652894336728657,809843264074510477,69190369737781820,0,0),(809843264074510477,885497265158358396,75654001083847919,0,0),(885497265158358396,968218717604775672,82721452446417276,0,0),(968218717604775672,1058667849135078672,90449131530303000,0,0),(1058667849135078672,1157566564675361534,98898715540282862,0,0),(1157566564675361534,1265704208122533968,108137643447172434,0,0),(1265704208122533968,1383943862363398318,118239654240864350,0,0),(1383943862363398318,1513229237827890192,129285375464491874,0,0),(1513229237827890192,1654592204561653100,141362966733762908,0,0),(1654592204561653100,1809161027926016043,154568823364362943,0,0),(1809161027926016043,1978169373662806498,169008345736790455,0,0),(1978169373662806498,2162966154199453932,184796780536647434,0,0),(2162966154199453932,2365026294763508556,202060140564054624,0,0),(2365026294763508556,2585962505268485571,220936210504977015,0,0),(2585962505268485571,2827538151884889308,241575646616403737,0,0),(2827538151884889308,3091681331062132905,264143179177243597,0,0),(3091681331062132905,3380500258312562170,288818927250429265,0,0),(3380500258312562170,3696300094591757660,315799836279195490,0,0),(3696300094591757660,4041601344559684427,345301249967926767,0,0),(4041601344559684427,4419159973576230764,377558629016546337,0,0),(4419159973576230764,4831989403988558901,412829430412328137,0,0),(4831989403988558901,5283384566266822281,451395162278263380,0,0),(5283384566266822281,5776948196952909650,493563630686087369,0,0),(5776948196952909650,6316619593311068977,539671396358159327,0,0),(6316619593311068977,6906706054183691438,590086460872622461,0,0),(6906706054183691438,7551917257992047397,645211203808355959,0,0),(7551917257992047397,8257402852263421895,705485594271374498,0,0),(8257402852263421895,9028793554697178325,771390702433756430,0,0),(9028793554697178325,9872246093818304712,843452539121126387,0,0),(9872246093818304712,10794492347896030179,922246254077725467,0,0),(10794492347896030179,11802893074327682973,1008400726431652794,0,0),(11802893074327682973,12905496658317992197,1102603583990309224,0,0),(12905496658317992197,14111103349746752753,1205606691428760556,0,0),(14111103349746752753,15429335500924952689,1318232151178199936,0,0),(15429335500924952689,16870714365816480659,1441378864891527970,0,0),(16870714365816480659,18446744073709551616,1576029707893070957,0,1)],gd := [(0,103633393672525570,0,0,0),(103633393672525570,207266787345051141,0,1,0),(207266787345051141,310900181017576712,0,1,0),(310900181017576712,414533574690102283,0,1,0),(414533574690102283,518166968362627854,518166968362627854,0,3),(518166968362627854,697842193150171382,179675224787543528,0,0),(697842193150171382,939820089419071169,241977896268899787,0,0),(939820089419071169,1265704208122533968,325884118703462799,0,0),(1265704208122533968,1704589166049568722,438884957927034754,0,0),(1704589166049568722,2295658184879786510,591069018830217788,0,0),(2295658184879786510,3091681331062132905,796023146182346395,0,0),(3091681331062132905,4163726775959758052,1072045444897625147,0,0),(4163726775959758052,5607505692991656462,1443778917031898410,0,0),(5607505692991656462,7551917257992355389,1944411565000698927,0,0),(7551917257992355389,10170556642115955440,2618639384123600051,0,0),(10170556642115955440,13697213419679856782,3526656777563901342,0,0),(13697213419679856782,18446744073709551616,4749530654029694834,0,1)],xf := false,UG := [(0,1,0,0,170),(303,1177,2380972991011552802,2380972991050971977,170),(1541,2993,4801445936961470595,4801445937042265207,170),(3056,3957,7301582872331754370,7301582874622690887,170),(3359,3262,9922859039342864869,9922859039520433158,170),(3662,2845,12708765126377438185,12708765127544576090,170),(6112,3957,15705520817498946180,15705520823094163783,170),(3359,1864,18962847508044235605,18962847529657026936,170),(3359,1631,22534785675885081545,22534785676378837478,170),(3056,1319,26480596754044866045,26480596755470519855,170),(9471,3679,30865747636981615196,30865747640728619543,170),(303,107,35763006053606544841,35763006062733151345,170),(12224,3957,41253575703072343381,41253575723945625268,170),(9471,2830,47428598560456840961,47428598605729982277,170),(3359,932,54390508681309898370,54390508775151850626,170),(15280,3957,62254805324022426725,62254805511049603101,170),(14371,3489,71151969171123986327,71151969173616466974,170),(14674,3353,81229616086212822798,81229616090835836300,170),(6112,1319,92654942237422348024,92654942245769205687,170),(14977,3062,105617499679801677703,105617499694512920824,170),(21089,4096,120332355033680435615,120332355059051880634,170),(21392,3957,137043641269402022144,137043641312306585684,170),(23011,4063,156028555436138099413,156028555507406307518,170),(15886,2683,177602254393565946762,177602254510031306585,170),(24448,3957,202122477739249749623,202122477926746525955,170),(25383,3944,229996096297586468617,229996096595305897062,170),(9471,1415,261685614519500485835,261685614986264697507,170),(9168,1319,297716716488650135734,297716717211876357797,170),(3359,466,338687264400746870779,338687265509165033671,170),(23539,3153,385276883413093138171,385276885094659974908,170),(30560,3957,438258679351731978916,438258681878714482799,170),(31443,3940,498511663350133668592,498511667114010026764,170),(21089,2560,567035287615357372993,567035287653833268921,170),(32707,3850,644966641124281507383,644966641180469930871,170),(33313,3806,733598638538432454495,733598638619887341207,170),(32707,3630,834401711080201462099,834401711197470485850,170),(12224,1319,949048363266495581921,949048363434226795413,170),(35157,3691,1079440552519256342238,1079440552757687714431,170),(14977,1531,1227741792112879476724,1227741792449836520160,170),(39728,3957,1396412458734383730700,1396412459207947674895,170),(4281,421,1489246232645640376640,1489246233205934744699,170),(40492,3957,1537952304177455832016,1537952304786607623730,171),(12000,1169,1562899196938927512161,1562899197574007400427,175),(13561,1319,1575524131860405804002,1575524132508841750504,177),(31403,3052,1581874707464624008422,1581874708119838040987,178),(36634,3559,1585059549124561492952,1585059549783189843060,178),(38762,3765,1586654314954563388637,1586654315614905201178,178),(6219,604,1587452410900952640387,1587452411562152897886,178),(21089,2048,1588250888458983643854,1588250889121043383157,179)],BC := [(0,2,0,4041831644823895275,8081541028431475232,0,19852719001140790),(2,6,0,3298494574623223552,5842864308394984952,201281357450102557685,158846483941335316),(6,10,0,2728652804148512629,3982024460863047809,578693806427830767010,377787289169984537),(10,14,0,2030357198236698351,2583678561339193070,892066044800725795115,603791282331397457),(14,18,0,1387603859804276766,1609588790708882538,1127070607877844711060,792424473046813110),(18,22,0,884843573723614779,965324029488938991,1290191230756028881585,931288572335159808),(22,26,1,533071807070660805,558215731673172696,1397431479511759583535,1024799098666686769),(26,30,1,295230612732263356,299468862483181070,1465439436526364086390,1086618584943000985),(30,34,1,140962937780173653,137886897801353629,1507586960919763658770,1126173413671597766),(34,36,1,86692843543105951,81557720146437725,1533336385989712105240,1140139743431701635),(36,37,1,63639305059700357,57992783233601087,1542112204623955547710,1146010491390255304),(37,38,2,46872773677663256,41418637227589595,1545736616497210960625,1150112259614262695),(38,39,2,28422081193594610,22840708721537731,1548930259993597957655,1154762017537558838),(39,40,2,20003480184678115,14337962131809666,1551743593172732907310,1156893746678571621),(40,41,2,15968643605265448,10270092069545327,1553021822264311922130,1157914418124361967),(41,42,2,14983354433206392,8912901312466994,1562770118614667360026,1158101371731139127),(42,43,2,17807105573408917,10386569657190024,1599632348325873901550,1157147002437480497),(43,44,2,19131622107895295,11084715366805589,1618066877555875562383,1156696699444966839),(44,45,2,19773208696241656,11424538021544474,1627284980368069060969,1156477918154565599),(45,46,2,19653923050800489,11303774480212724,1627323107061183833941,1156508047066996981),(46,47,2,19594311864191635,11243426155607489,1627342141307994253998,1156523103319124262),(47,48,2,19534476975729285,11183107173474681,1627351652667583469063,1156538152329522149)],SA := [(0,120400878800676010),(1,119133145058457451),(5,92693886671019515),(9,52773000376329025),(12,28977735799937054),(13,23054087611481790),(16,10790470796279641),(17,8201921777744985),(19,4615054100148736),(20,3422143835132084),(21,2520854244552316),(22,1846120095791932),(24,975781447753035),(25,705268354341735),(26,508236959361349),(27,365422668405122),(28,262336796036082),(29,188189958813700),(30,135015027959169),(31,96972669133437),(32,69809786627153),(33,50444809939696),(34,36654967590535),(35,26842549366709),(36,19862477405009),(37,14896156955417),(38,11359731324121),(39,8837742003576),(40,7861294506921),(41,7382517645432)],np := 4,RW := [(true,41,512,[(0,1,1,16,0,0),(1,16,41,512,0,0)]),(true,99,1024,[(0,1,1,16,1,0),(1,16,99,1024,1,0)]),(true,131,1024,[(0,1,1,16,5,0),(1,16,1,8,5,0),(1,8,131,1024,5,0)]),(true,23,128,[(0,1,1,16,9,0),(1,16,1,8,9,0),(1,8,23,128,9,0)]),(true,265,1024,[(0,1,1,16,13,0),(1,16,1,8,13,0),(1,8,1,4,13,0),(1,4,265,1024,12,0)]),(true,193,512,[(0,1,1,16,17,0),(1,16,1,8,17,0),(1,8,1,4,17,0),(1,4,193,512,16,1)]),(true,281,512,[(0,1,1,16,21,0),(1,16,1,8,21,0),(1,8,1,4,21,0),(1,4,1,2,20,1),(1,2,281,512,19,1)]),(true,813,1024,[(0,1,1,16,25,0),(1,16,1,8,25,0),(1,8,1,4,25,0),(1,4,1,2,24,1),(1,2,813,1024,22,1)]),(true,9,8,[(0,1,1,16,29,0),(1,16,1,8,29,0),(1,8,1,4,29,0),(1,4,1,2,28,0),(1,2,1,1,26,1),(1,1,9,8,25,1)]),(true,671,512,[(0,1,1,16,33,0),(1,16,1,8,33,0),(1,8,1,4,33,0),(1,4,1,2,32,0),(1,2,1,1,30,2),(1,1,671,512,28,2)]),(false,21973,10000,[(0,1,1,16,35,0),(1,16,1,8,35,0),(1,8,1,4,35,0),(1,4,1,2,34,0),(1,2,1,1,32,2),(1,1,2,1,28,2),(2,1,21973,10000,27,1)]),(false,21973,10000,[(0,1,1,16,36,0),(1,16,1,8,36,0),(1,8,1,4,36,0),(1,4,1,2,35,0),(1,2,1,1,33,2),(1,1,2,1,29,2),(2,1,21973,10000,28,2)]),(false,21973,10000,[(0,1,1,16,37,0),(1,16,1,8,37,0),(1,8,1,4,37,0),(1,4,1,2,36,0),(1,2,1,1,34,2),(1,1,2,1,30,2),(2,1,21973,10000,29,2)]),(false,21973,10000,[(0,1,1,16,38,0),(1,16,1,8,38,0),(1,8,1,4,38,0),(1,4,1,2,37,0),(1,2,1,1,35,2),(1,1,2,1,31,2),(2,1,21973,10000,30,2)]),(true,1733,1024,[(0,1,1,16,39,0),(1,16,1,8,39,0),(1,8,1,4,38,0),(1,4,1,2,37,0),(1,2,1,1,35,2),(1,1,1733,1024,32,2)]),(true,867,512,[(0,1,1,16,40,0),(1,16,1,8,39,0),(1,8,1,4,38,0),(1,4,1,2,37,0),(1,2,1,1,35,2),(1,1,867,512,33,2)]),(true,847,512,[(0,1,1,16,40,0),(1,16,1,8,39,0),(1,8,1,4,38,0),(1,4,1,2,37,0),(1,2,1,1,35,2),(1,1,847,512,33,2)]),(true,1675,1024,[(0,1,1,16,40,0),(1,16,1,8,39,0),(1,8,1,4,38,0),(1,4,1,2,37,0),(1,2,1,1,36,2),(1,1,1675,1024,33,2)]),(true,1665,1024,[(0,1,1,16,40,0),(1,16,1,8,39,0),(1,8,1,4,38,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,1665,1024,33,2)]),(true,833,512,[(0,1,1,16,40,0),(1,16,1,8,39,0),(1,8,1,4,39,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,833,512,33,2)]),(true,1667,1024,[(0,1,1,16,40,0),(1,16,1,8,40,0),(1,8,1,4,39,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,1667,1024,33,2)]),(true,1667,1024,[(0,1,1,16,41,0),(1,16,1,8,40,0),(1,8,1,4,39,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,1667,1024,33,2)])] }
theorem plan : planOK G = true := by decide +kernel
theorem blk0 : blkOK G 0 = true := by decide +kernel
theorem blk1 : blkOK G 1 = true := by decide +kernel
theorem blk2 : blkOK G 2 = true := by decide +kernel
theorem blk3 : blkOK G 3 = true := by decide +kernel
theorem blk4 : blkOK G 4 = true := by decide +kernel
theorem blk5 : blkOK G 5 = true := by decide +kernel
theorem blk6 : blkOK G 6 = true := by decide +kernel
theorem blk7 : blkOK G 7 = true := by decide +kernel
theorem blk8 : blkOK G 8 = true := by decide +kernel
theorem blk9 : blkOK G 9 = true := by decide +kernel
theorem blk10 : blkOK G 10 = true := by decide +kernel
theorem blk11 : blkOK G 11 = true := by decide +kernel
theorem blk12 : blkOK G 12 = true := by decide +kernel
theorem blk13 : blkOK G 13 = true := by decide +kernel
theorem blk14 : blkOK G 14 = true := by decide +kernel
theorem blk15 : blkOK G 15 = true := by decide +kernel
theorem blk16 : blkOK G 16 = true := by decide +kernel
theorem blk17 : blkOK G 17 = true := by decide +kernel
theorem blk18 : blkOK G 18 = true := by decide +kernel
theorem blk19 : blkOK G 19 = true := by decide +kernel
theorem blk20 : blkOK G 20 = true := by decide +kernel
theorem blk21 : blkOK G 21 = true := by decide +kernel
theorem pts0 : ptsOK G 0 = true := by decide +kernel
theorem pts1 : ptsOK G 1 = true := by decide +kernel
theorem pts2 : ptsOK G 2 = true := by decide +kernel
theorem pts3 : ptsOK G 3 = true := by decide +kernel
theorem row0 : rowOK' G 0 = true := by decide +kernel
theorem row1 : rowOK' G 1 = true := by decide +kernel
theorem row2 : rowOK' G 2 = true := by decide +kernel
theorem row3 : rowOK' G 3 = true := by decide +kernel
theorem row4 : rowOK' G 4 = true := by decide +kernel
theorem row5 : rowOK' G 5 = true := by decide +kernel
theorem row6 : rowOK' G 6 = true := by decide +kernel
theorem row7 : rowOK' G 7 = true := by decide +kernel
theorem row8 : rowOK' G 8 = true := by decide +kernel
theorem row9 : rowOK' G 9 = true := by decide +kernel
theorem row10 : rowOK' G 10 = true := by decide +kernel
theorem row11 : rowOK' G 11 = true := by decide +kernel
theorem row12 : rowOK' G 12 = true := by decide +kernel
theorem row13 : rowOK' G 13 = true := by decide +kernel
theorem row14 : rowOK' G 14 = true := by decide +kernel
theorem row15 : rowOK' G 15 = true := by decide +kernel
theorem row16 : rowOK' G 16 = true := by decide +kernel
theorem row17 : rowOK' G 17 = true := by decide +kernel
theorem row18 : rowOK' G 18 = true := by decide +kernel
theorem row19 : rowOK' G 19 = true := by decide +kernel
theorem row20 : rowOK' G 20 = true := by decide +kernel
theorem row21 : rowOK' G 21 = true := by decide +kernel
theorem nb : G.BC.length = 22 := by decide +kernel
theorem npq : G.np = 4 := rfl
set_option maxRecDepth 100000 in
theorem ok : groupOK G := ⟨plan, by rw [nb]; exact (aS _ 21 (aS _ 20 (aS _ 19 (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (blkOK G)) blk0) blk1) blk2) blk3) blk4) blk5) blk6) blk7) blk8) blk9) blk10) blk11) blk12) blk13) blk14) blk15) blk16) blk17) blk18) blk19) blk20) blk21), by rw [npq]; exact (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (ptsOK G)) pts0) pts1) pts2) pts3), by rw [nb]; exact (aS _ 21 (aS _ 20 (aS _ 19 (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (rowOK' G)) row0) row1) row2) row3) row4) row5) row6) row7) row8) row9) row10) row11) row12) row13) row14) row15) row16) row17) row18) row19) row20) row21)⟩
theorem lf : leafOK G = true := by decide +kernel
theorem m1q : G.m1 = 170 := rfl
theorem m2q : G.m2 = 178 := rfl
end M170_178
namespace M179_191
set_option maxRecDepth 100000 in
def G : GD := { m1 := 179,m2 := 191,gc := [(0,96579811904238490,0,0,0),(96579811904238490,193159623808476980,0,1,0),(193159623808476980,289739435712715470,0,1,0),(289739435712715470,386319247616953960,0,1,0),(386319247616953960,482899059521192450,482899059521192450,0,3),(482899059521192450,761402467561682736,278503408040490286,0,0),(761402467561682736,1200527742140930967,439125274579248231,0,0),(1200527742140930967,1892910676091744947,692382933950813980,0,0),(1892910676091744947,2984613101295190627,1091702425203445680,0,0),(2984613101295190627,4705935402516904647,1721322301221714020,0,0),(4705935402516904647,7419999598290496912,2714064195773592265,0,0),(7419999598290496912,11699351846008205266,4279352247717708354,0,0),(11699351846008205266,18446744073709551616,6747392227701346350,0,1)],gm := [(0,96579811904238490,0,0,0),(96579811904238490,193159623808476980,0,1,0),(193159623808476980,289739435712715470,0,1,0),(289739435712715470,386319247616953960,0,1,0),(386319247616953960,482899059521192450,482899059521192450,0,3),(482899059521192450,606366667539215272,123467608018022822,0,0),(606366667539215272,761402467561682736,155035800022467464,0,0),(761402467561682736,956077813382583411,194675345820900675,0,0),(956077813382583411,1200527742140930967,244449928758347556,0,0),(1200527742140930967,1507478616778050746,306950874637119779,0,0),(1507478616778050746,1892910676091744947,385432059313694201,0,0),(1892910676091744947,2376889985557747013,483979309466002066,0,0),(2376889985557747013,2984613101295190627,607723115737443614,0,0),(2984613101295190627,3747718833664055072,763105732368864445,0,0),(3747718833664055072,4705935402516904647,958216568852849575,0,0),(4705935402516904647,5909148737022735522,1203213334505830875,0,0),(5909148737022735522,7419999598290496912,1510850861267761390,0,0),(7419999598290496912,9317144734179053355,1897145135888556443,0,0),(9317144734179053355,11699351846008003815,2382207111828950460,0,0),(11699351846008003815,14690641556160488439,2991289710152484624,0,0),(14690641556160488439,18446744073709551616,3756102517549063177,0,1)],gf := [(0,96579811904238490,0,0,0),(96579811904238490,193159623808476980,0,1,0),(193159623808476980,289739435712715470,0,1,0),(289739435712715470,386319247616953960,0,1,0),(386319247616953960,482899059521192450,482899059521192450,0,3),(482899059521192450,528941866806081167,46042807284888717,0,0),(528941866806081167,579374701490867054,50432834684785887,0,0),(579374701490867054,634616137978472155,55241436487605101,0,0),(634616137978472155,695124660338721618,60508522360249463,0,0),(695124660338721618,761402467561682736,66277807222961118,0,0),(761402467561682736,833999641626819670,72597174065136934,0,0),(833999641626819670,913518712990424487,79519071363604817,0,0),(913518712990424487,1000619661364612709,87100948374188222,0,0),(1000619661364612709,1096025393322902353,95405731958289644,0,0),(1096025393322902353,1200527742140930967,104502348818028614,0,0),(1200527742140930967,1314994039769286588,114466297628355621,0,0),(1314994039769286588,1440374315336636112,125380275567349524,0,0),(1440374315336636112,1577709180069691760,137334864733055648,0,0),(1577709180069691760,1728138463990174319,150429283920482559,0,0),(1728138463990174319,1892910676091744947,164772212101570628,0,0),(1892910676091744947,2073393366518238735,180482690426493788,0,0),(2073393366518238735,2271084476737305508,197691110219066773,0,0),(2271084476737305508,2487624771915773327,216540295178467819,0,0),(2487624771915773327,2724811458682363128,237186686766589801,0,0),(2724811458682363128,2984613101295190627,259801642612827499,0,0),(2984613101295190627,3269185960018879431,284572858723688804,0,0),(3269185960018879431,3580891887307247664,311705927288368233,0,0),(3580891887307247664,3922317930339688816,341426043032441152,0,0),(3922317930339688816,4296297802563574145,373979872223885329,0,0),(4296297802563574145,4705935402516904647,409637599953330502,0,0),(4705935402516904647,5154630575061121076,448695172544216429,0,0),(5154630575061121076,5646107328873656622,491476753812535546,0,0),(5646107328873656622,6184444744380664841,538337415507008219,0,0),(6184444744380664841,6774110828658706684,589666084278041843,0,0),(6774110828658706684,7419999598290496912,645888769631790228,0,0),(7419999598290496912,8127471697939950950,707472099649454038,0,0),(8127471697939950950,8902398891778070640,774927193838119690,0,0),(8902398891778070640,9751212797015349756,848813905237279116,0,0),(9751212797015349756,10680958264012539789,929745466997190033,0,0),(10680958264012539789,11699351846008003815,1018393581995464026,0,0),(11699351846008003815,12814845843735493922,1115493997727490107,0,0),(12814845843735493922,14036698456482312363,1221852612746818441,0,0),(14036698456482312363,15375050621816845569,1338352165334533206,0,0),(15375050621816845569,16841010181725393452,1465959559908547883,0,0),(16841010181725393452,18446744073709551616,1605733891984158164,0,1)],gd := [(0,96579811904238490,0,0,0),(96579811904238490,193159623808476980,0,1,0),(193159623808476980,289739435712715470,0,1,0),(289739435712715470,386319247616953960,0,1,0),(386319247616953960,482899059521192450,482899059521192450,0,3),(482899059521192450,654176551609012851,171277492087820401,0,0),(654176551609012851,886203756742779268,232027205133766417,0,0),(886203756742779268,1200527742140930967,314323985398151699,0,0),(1200527742140930967,1626338016154990449,425810274014059482,0,0),(1626338016154990449,2203177194451465025,576839178296474576,0,0),(2203177194451465025,2984613101295190627,781435906843725602,0,0),(2984613101295190627,4043213313416925219,1058600212121734592,0,0),(4043213313416925219,5477284104495344257,1434070791078419038,0,0),(5477284104495344257,7419999598290496912,1942715493795152655,0,0),(7419999598290496912,10051768903761239105,2631769305470742193,0,0),(10051768903761239105,13616989698745942730,3565220794984703625,0,0),(13616989698745942730,18446744073709551616,4829754374963608886,0,1)],xf := false,UG := [(0,1,0,0,179),(1013,3895,2405553436346951689,2405553436389788507,179),(2026,3895,4851842170120466100,4851842170208309823,179),(2368,3035,7380287102603509524,7380287105097791254,179),(3923,3771,10033712231055123506,10033712231248539640,179),(3381,2600,12857047145372825139,12857047146646102930,179),(3923,2514,15898098942404273491,15898098948518664544,179),(1826,1003,19208368649961720726,19208368673622211612,179),(7846,3771,22843908048756437316,22843908049297328249,179),(3923,1676,26866283440114084059,26866283441678539327,179),(8117,3121,31343607438129090670,31343607442248041806,179),(2097,733,36351698823917229945,36351698833967078117,179),(3923,1257,41975367052837026138,41975367075861123597,179),(13595,4021,48309838067186822373,48309838117208982957,179),(3652,1003,55462383214094510556,55462383317951966967,179),(14879,3814,63554115638832037201,63554115846157741850,179),(15692,3771,72722060278259064871,72722060281023213247,179),(1826,413,83121479024110540416,83121479029245211368,179),(3923,838,94928449918509599580,94928449927794125682,179),(11227,2272,108342937362991669704,108342937379379766085,179),(19615,3771,123592073975069935704,123592074003374747892,179),(21983,4025,140934102051706834643,140934102099641450818,179),(22183,3877,160662706750914720223,160662706830653335886,179),(15421,2578,183111921557168403183,183111921687662664139,179),(7846,1257,208661928857869576424,208661929068251241728,179),(25364,3901,237745390898664230742,237745391233196671524,179),(27190,4021,270854796039128186315,270854796564350513577,179),(11769,1676,308550806299069832354,308550807114023222762,179),(27461,3771,351471771409421460764,351471772660180421956,179),(25093,3327,400344515682131026653,400344517582310724970,179),(19615,2514,455996606269859134826,455996609129371835725,179),(21712,2693,519370476655487810676,519370476685077409325,179),(31384,3771,591539297104796062850,591539297148405337125,179),(30571,3562,673725181349663833534,673725181413435731081,179),(3652,413,767319868179141783682,767319868271716334094,179),(31113,3418,873908033943198095474,873908034076657504299,179),(3923,419,995294908647887679954,995294908839036217010,179),(32939,3423,1133535999238870168720,1133535999510959583959,179),(31655,3203,1290972115360113735750,1290972115745160570338,179),(40785,4021,1470269471561017717725,1470269472102904285150,179),(3010,293,1569048901969454179775,1569048902611020180916,179),(40122,3881,1620900154063163495947,1620900154760911147076,183),(25439,2453,1647464446548900640663,1647464447276471046921,187),(30423,2929,1660909437237617816129,1660909437980552376004,189),(28399,2732,1667672952516563259230,1667672953267295546634,191),(23169,2228,1671065159296810549616,1671065160051471096570,191),(41833,4022,1672763667806326651762,1672763668562958481578,191),(42430,4079,1673612922421365021761,1673612923178983579027,191),(42611,4096,1674464091752954053507,1674464092511562291632,192)],BC := [(0,2,0,4034343863919100955,8066663699842758549,0,20256950731536875),(2,6,0,3283315209510123432,5809640073030878750,214048305671572220415,161696430109704984),(6,10,0,2706449477878009760,3940326054930402092,614879248986457362137,383473245157625347),(10,14,0,2003504983034726095,2542935671245874357,946502666696113357676,610885607372149438),(14,18,0,1361015716749990279,1575409130089051581,1193908046372803991196,799266072052500342),(18,22,0,862234057879713764,939540938577879940,1364605876534700469353,936888770868852957),(22,26,1,515923567500914665,540292226545068457,1476124101976368285193,1028861674154235648),(26,30,1,283316099236713554,288062050139962995,1546404395536881960621,1089276613430396917),(30,34,1,133345610283869307,131430196061277315,1589696229337871662437,1127708341399333999),(34,36,1,80768651241076596,77038454566395322,1615989456940060788265,1141226532860746995),(36,37,1,58477545521228032,54322708370856258,1624910474666542085102,1146899865080348860),(37,38,2,42466706545232457,38474256817376647,1628586886861553701546,1150811838358670173),(38,39,2,24670456174078105,20604519829359380,1631821803111197890935,1155296171382262009),(39,40,2,16553337640139572,12431681624198600,1634667520702664427964,1157350793814695702),(40,41,2,12664294199172748,8522966036353033,1635959101850416692149,1158334261140350913),(41,42,2,14353557068083565,8877519864752500,1673145932143046023885,1157685066092107145),(42,43,2,16791212870980059,10102590518026035,1710031176800276979407,1156857870078481935),(43,44,2,17938100916445570,10683816373106762,1728476932001333584077,1156466394609682063),(44,45,2,19268146279130159,11476222166202152,1746846371241698393686,1156031195007386601),(45,46,2,19153903445143528,11360630477080336,1746885593341918614382,1156060034934720248),(46,47,2,19096864587248284,11302919082305830,1746905172767317346476,1156074433956761788),(47,48,2,19039521341612593,11245133919668801,1746914947664186566583,1156088851457640384)],SA := [(0,120579407716545702),(1,119283525876807165),(5,92333410943609771),(9,51984716787660342),(13,22362453353956613),(16,10329293548762107),(17,7815437621385364),(19,4356769921936446),(20,3215465168439372),(21,2357482688157047),(22,1718380792542626),(24,899847225450849),(25,647413009734923),(26,464447212846185),(28,237655718359108),(29,169778417952698),(30,121322180324050),(31,86809728487421),(32,62273087698888),(33,44852651804561),(34,32496439183911),(35,23737122944733),(36,17528330292655),(37,13125676607336),(38,10000695061076),(39,7778955265338),(40,6920718224567),(41,6382961436912)],np := 4,RW := [(true,5,64,[(0,1,1,16,0,0),(1,16,5,64,0,0)]),(true,95,1024,[(0,1,1,16,1,0),(1,16,95,1024,1,0)]),(true,127,1024,[(0,1,1,16,5,0),(1,16,127,1024,5,0)]),(true,45,256,[(0,1,1,16,9,0),(1,16,1,8,9,0),(1,8,45,256,9,0)]),(true,65,256,[(0,1,1,16,13,0),(1,16,1,8,13,0),(1,8,1,4,13,0),(1,4,65,256,13,0)]),(true,381,1024,[(0,1,1,16,17,0),(1,16,1,8,17,0),(1,8,1,4,17,0),(1,4,381,1024,16,1)]),(true,279,512,[(0,1,1,16,21,0),(1,16,1,8,21,0),(1,8,1,4,21,0),(1,4,1,2,20,1),(1,2,279,512,19,1)]),(true,203,256,[(0,1,1,16,25,0),(1,16,1,8,25,0),(1,8,1,4,25,0),(1,4,1,2,24,1),(1,2,203,256,22,1)]),(true,1157,1024,[(0,1,1,16,29,0),(1,16,1,8,29,0),(1,8,1,4,29,0),(1,4,1,2,28,0),(1,2,1,1,26,1),(1,1,1157,1024,25,1)]),(true,169,128,[(0,1,1,16,33,0),(1,16,1,8,33,0),(1,8,1,4,33,0),(1,4,1,2,32,0),(1,2,1,1,30,2),(1,1,169,128,28,2)]),(true,1453,1024,[(0,1,1,16,35,0),(1,16,1,8,35,0),(1,8,1,4,35,0),(1,4,1,2,34,0),(1,2,1,1,32,2),(1,1,1453,1024,30,2)]),(false,21973,10000,[(0,1,1,16,36,0),(1,16,1,8,36,0),(1,8,1,4,36,0),(1,4,1,2,35,0),(1,2,1,1,33,2),(1,1,2,1,29,2),(2,1,21973,10000,28,2)]),(true,105,64,[(0,1,1,16,37,0),(1,16,1,8,37,0),(1,8,1,4,37,0),(1,4,1,2,36,0),(1,2,1,1,34,2),(1,1,105,64,31,2)]),(true,1731,1024,[(0,1,1,16,38,0),(1,16,1,8,38,0),(1,8,1,4,38,0),(1,4,1,2,37,0),(1,2,1,1,35,2),(1,1,1731,1024,32,2)]),(true,1757,1024,[(0,1,1,16,39,0),(1,16,1,8,39,0),(1,8,1,4,38,0),(1,4,1,2,37,0),(1,2,1,1,35,2),(1,1,1757,1024,32,2)]),(true,1725,1024,[(0,1,1,16,40,0),(1,16,1,8,39,0),(1,8,1,4,38,0),(1,4,1,2,37,0),(1,2,1,1,35,2),(1,1,1725,1024,33,2)]),(true,211,128,[(0,1,1,16,40,0),(1,16,1,8,39,0),(1,8,1,4,38,0),(1,4,1,2,37,0),(1,2,1,1,36,2),(1,1,211,128,33,2)]),(true,1671,1024,[(0,1,1,16,40,0),(1,16,1,8,39,0),(1,8,1,4,38,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,1671,1024,33,2)]),(true,413,256,[(0,1,1,16,40,0),(1,16,1,8,39,0),(1,8,1,4,39,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,413,256,33,2)]),(true,1653,1024,[(0,1,1,16,40,0),(1,16,1,8,40,0),(1,8,1,4,39,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,1653,1024,33,2)]),(true,1653,1024,[(0,1,1,16,41,0),(1,16,1,8,40,0),(1,8,1,4,39,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,1653,1024,33,2)]),(true,1653,1024,[(0,1,1,16,41,0),(1,16,1,8,40,0),(1,8,1,4,39,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,1653,1024,33,2)])] }
theorem plan : planOK G = true := by decide +kernel
theorem blk0 : blkOK G 0 = true := by decide +kernel
theorem blk1 : blkOK G 1 = true := by decide +kernel
theorem blk2 : blkOK G 2 = true := by decide +kernel
theorem blk3 : blkOK G 3 = true := by decide +kernel
theorem blk4 : blkOK G 4 = true := by decide +kernel
theorem blk5 : blkOK G 5 = true := by decide +kernel
theorem blk6 : blkOK G 6 = true := by decide +kernel
theorem blk7 : blkOK G 7 = true := by decide +kernel
theorem blk8 : blkOK G 8 = true := by decide +kernel
theorem blk9 : blkOK G 9 = true := by decide +kernel
theorem blk10 : blkOK G 10 = true := by decide +kernel
theorem blk11 : blkOK G 11 = true := by decide +kernel
theorem blk12 : blkOK G 12 = true := by decide +kernel
theorem blk13 : blkOK G 13 = true := by decide +kernel
theorem blk14 : blkOK G 14 = true := by decide +kernel
theorem blk15 : blkOK G 15 = true := by decide +kernel
theorem blk16 : blkOK G 16 = true := by decide +kernel
theorem blk17 : blkOK G 17 = true := by decide +kernel
theorem blk18 : blkOK G 18 = true := by decide +kernel
theorem blk19 : blkOK G 19 = true := by decide +kernel
theorem blk20 : blkOK G 20 = true := by decide +kernel
theorem blk21 : blkOK G 21 = true := by decide +kernel
theorem pts0 : ptsOK G 0 = true := by decide +kernel
theorem pts1 : ptsOK G 1 = true := by decide +kernel
theorem pts2 : ptsOK G 2 = true := by decide +kernel
theorem pts3 : ptsOK G 3 = true := by decide +kernel
theorem row0 : rowOK' G 0 = true := by decide +kernel
theorem row1 : rowOK' G 1 = true := by decide +kernel
theorem row2 : rowOK' G 2 = true := by decide +kernel
theorem row3 : rowOK' G 3 = true := by decide +kernel
theorem row4 : rowOK' G 4 = true := by decide +kernel
theorem row5 : rowOK' G 5 = true := by decide +kernel
theorem row6 : rowOK' G 6 = true := by decide +kernel
theorem row7 : rowOK' G 7 = true := by decide +kernel
theorem row8 : rowOK' G 8 = true := by decide +kernel
theorem row9 : rowOK' G 9 = true := by decide +kernel
theorem row10 : rowOK' G 10 = true := by decide +kernel
theorem row11 : rowOK' G 11 = true := by decide +kernel
theorem row12 : rowOK' G 12 = true := by decide +kernel
theorem row13 : rowOK' G 13 = true := by decide +kernel
theorem row14 : rowOK' G 14 = true := by decide +kernel
theorem row15 : rowOK' G 15 = true := by decide +kernel
theorem row16 : rowOK' G 16 = true := by decide +kernel
theorem row17 : rowOK' G 17 = true := by decide +kernel
theorem row18 : rowOK' G 18 = true := by decide +kernel
theorem row19 : rowOK' G 19 = true := by decide +kernel
theorem row20 : rowOK' G 20 = true := by decide +kernel
theorem row21 : rowOK' G 21 = true := by decide +kernel
theorem nb : G.BC.length = 22 := by decide +kernel
theorem npq : G.np = 4 := rfl
set_option maxRecDepth 100000 in
theorem ok : groupOK G := ⟨plan, by rw [nb]; exact (aS _ 21 (aS _ 20 (aS _ 19 (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (blkOK G)) blk0) blk1) blk2) blk3) blk4) blk5) blk6) blk7) blk8) blk9) blk10) blk11) blk12) blk13) blk14) blk15) blk16) blk17) blk18) blk19) blk20) blk21), by rw [npq]; exact (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (ptsOK G)) pts0) pts1) pts2) pts3), by rw [nb]; exact (aS _ 21 (aS _ 20 (aS _ 19 (aS _ 18 (aS _ 17 (aS _ 16 (aS _ 15 (aS _ 14 (aS _ 13 (aS _ 12 (aS _ 11 (aS _ 10 (aS _ 9 (aS _ 8 (aS _ 7 (aS _ 6 (aS _ 5 (aS _ 4 (aS _ 3 (aS _ 2 (aS _ 1 (aS _ 0 (allR_zero (rowOK' G)) row0) row1) row2) row3) row4) row5) row6) row7) row8) row9) row10) row11) row12) row13) row14) row15) row16) row17) row18) row19) row20) row21)⟩
theorem lf : leafOK G = true := by decide +kernel
theorem m1q : G.m1 = 179 := rfl
theorem m2q : G.m2 = 191 := rfl
end M179_191
theorem leaf (m : ℕ) (hm : 150 ≤ m) (hm' : m ≤ 191) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hτ : b - a < 2 * Real.log 3)
    (hout : (2 / 3 : ℝ) * ((13 / 25 : ℝ) * (m : ℝ)) ^ (1 / 4 : ℝ) ≤ (m : ℝ) / Real.sinh (b / 2)) : H4C m a b := by
  rcases Nat.lt_or_ge m 158 with h0 | h0
  · exact group_H4L M150_157.G M150_157.ok M150_157.lf m (by rw [M150_157.m1q]; omega) (by rw [M150_157.m2q]; omega) a b ha hab hτ hout
  rcases Nat.lt_or_ge m 170 with h1 | h1
  · exact group_H4L M158_169.G M158_169.ok M158_169.lf m (by rw [M158_169.m1q]; omega) (by rw [M158_169.m2q]; omega) a b ha hab hτ hout
  rcases Nat.lt_or_ge m 179 with h2 | h2
  · exact group_H4L M170_178.G M170_178.ok M170_178.lf m (by rw [M170_178.m1q]; omega) (by rw [M170_178.m2q]; omega) a b ha hab hτ hout
  exact group_H4L M179_191.G M179_191.ok M179_191.lf m (by rw [M179_191.m1q]; omega) (by rw [M179_191.m2q]; omega) a b ha hab hτ hout
end WDHPC5

theorem OMA.solution : OMA.R_mo_234062_R2_H3_R1_H4_R1_H2_R1_H3_R1.H2 := fun m hm hm' a b ha hab hτ hout =>
  WDHPC5.H4_of_C m a b (WDHPC5.leaf m hm hm' a b ha hab hτ hout)
