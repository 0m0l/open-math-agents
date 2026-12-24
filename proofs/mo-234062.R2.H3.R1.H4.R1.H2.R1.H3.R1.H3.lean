import OMAReductions.R_mo_234062_R2_H3_R1_H4_R1_H2_R1_H3_R1

/-! # mo-234062 path cells: H4 for 192 ≤ m ≤ 290 (4 m-groups)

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
namespace M192_210
set_option maxRecDepth 100000 in
def G : GD := { m1 := 192,m2 := 210,gc := [(0,87841638446235960,0,0,0),(87841638446235960,175683276892471920,0,1,0),(175683276892471920,263524915338707880,0,1,0),(263524915338707880,351366553784943840,0,1,0),(351366553784943840,439208192231179800,439208192231179800,0,3),(439208192231179800,700771762047154681,261563569815974881,0,0),(700771762047154681,1118105425101348726,417333663054194045,0,0),(1118105425101348726,1783975624230188340,665870199128839614,0,0),(1783975624230188340,2846394406466708982,1062418782236520642,0,0),(2846394406466708982,4541520078593980873,1695125672127271891,0,0),(4541520078593980873,7246151333565262123,2704631254971281250,0,0),(7246151333565262123,11561483432918465477,4315332099353203354,0,0),(11561483432918465477,18446744073709551616,6885260640791086139,0,1)],gm := [(0,87841638446235960,0,0,0),(87841638446235960,175683276892471920,0,1,0),(175683276892471920,263524915338707880,0,1,0),(263524915338707880,351366553784943840,0,1,0),(351366553784943840,439208192231179800,439208192231179800,0,3),(439208192231179800,554783470171267008,115575277940087208,0,0),(554783470171267008,700771762047154681,145988291875887673,0,0),(700771762047154681,885176089206389555,184404327159234874,0,0),(885176089206389555,1118105425101348726,232929335894959171,0,0),(1118105425101348726,1412328865279204381,294223440177855655,0,0),(1412328865279204381,1783975624230188340,371646758950983959,0,0),(1783975624230188340,2253419232651407130,469443608421218790,0,0),(2253419232651407130,2846394406466708982,592975173815301852,0,0),(2846394406466708982,3595407813943569008,749013407476860026,0,0),(3595407813943569008,4541520078593980873,946112264650411865,0,0),(4541520078593980873,5736596706577544356,1195076627983563483,0,0),(5736596706577544356,7246151333565262123,1509554626987717767,0,0),(7246151333565262123,9152937156751149821,1906785823185887698,0,0),(9152937156751149821,11561483432918465477,2408546276167315656,0,0),(11561483432918465477,14603825731618611815,3042342298700146338,0,0),(14603825731618611815,18446744073709551616,3842918342090939801,0,1)],gf := [(0,87841638446235960,0,0,0),(87841638446235960,175683276892471920,0,1,0),(175683276892471920,263524915338707880,0,1,0),(263524915338707880,351366553784943840,0,1,0),(351366553784943840,439208192231179800,439208192231179800,0,3),(439208192231179800,482227156992194872,43018964761015072,0,0),(482227156992194872,529459684618689845,47232527626494973,0,0),(529459684618689845,581318479417345932,51858794798656087,0,0),(581318479417345932,638256668693416319,56938189276070387,0,0),(638256668693416319,700771762047154681,62515093353738362,0,0),(700771762047154681,769409998469355382,68638236422200701,0,0),(769409998469355382,844771119223152829,75361120753797447,0,0),(844771119223152829,927513608210546792,82742488987393963,0,0),(927513608210546792,1018360445616156251,90846837405609459,0,0),(1018360445616156251,1118105425101348726,99744979485192475,0,0),(1118105425101348726,1227620089746070489,109514664644721763,0,0),(1227620089746070489,1347861347342498045,120241257596427556,0,0),(1347861347342498045,1479879831581808100,132018484239310055,0,0),(1479879831581808100,1624829082190694671,144949250608886571,0,0),(1624829082190694671,1783975624230188340,159146542039493669,0,0),(1783975624230188340,1958710034632144339,174734410401955999,0,0),(1958710034632144339,2150559092657453299,191849058025308960,0,0),(2150559092657453299,2361199120461162030,210640027803708731,0,0),(2361199120461162030,2592470630312949413,231271509851787383,0,0),(2592470630312949413,2846394406466708982,253923776153759569,0,0),(2846394406466708982,3125189162195786004,278794755729077022,0,0),(3125189162195786004,3431290926274110339,306101764078324335,0,0),(3431290926274110339,3767374328297694552,336083402023584213,0,0),(3767374328297694552,4136375968833430795,369001640535736243,0,0),(4136375968833430795,4541520078593980873,405144109760550078,0,0),(4541520078593980873,4986346690841868971,444826612247888098,0,0),(4986346690841868971,5474742573189270949,488395882347401978,0,0),(5474742573189270949,6010975189057478264,536232615868207315,0,0),(6010975189057478264,6599729985553854383,588754796496376119,0,0),(6599729985553854383,7246151333565262123,646421348011407740,0,0),(7246151333565262123,7955887477800781728,709736144235519605,0,0),(7955887477800781728,8735139889533222383,779252411732440655,0,0),(8735139889533222383,9590717453285299974,855577563752077591,0,0),(9590717453285299974,10530095960909483030,939378507624183056,0,0),(10530095960909483030,11561483432918465477,1031387472008982447,0,0),(11561483432918465477,12693891837819797682,1132408404901332205,0,0),(12693891837819797682,13937215836116460814,1243323998296663132,0,0),(13937215836116460814,15302319237017959230,1365103400901498416,0,0),(15302319237017959230,16801129923291185526,1498810686273226296,0,0),(16801129923291185526,18446744073709551616,1645614150418366090,0,1)],gd := [(0,87841638446235960,0,0,0),(87841638446235960,175683276892471920,0,1,0),(175683276892471920,263524915338707880,0,1,0),(263524915338707880,351366553784943840,0,1,0),(351366553784943840,439208192231179800,439208192231179800,0,3),(439208192231179800,599709883532311618,160501691301131818,0,0),(599709883532311618,818864380874030036,219154497341718418,0,0),(818864380874030036,1118105425101348726,299241044227318690,0,0),(1118105425101348726,1526699378848103430,408593953746754704,0,0),(1526699378848103430,2084607534359679790,557908155511576360,0,0),(2084607534359679790,2846394406466708982,761786872107029192,0,0),(2846394406466708982,3886564249444634283,1040169842977925301,0,0),(3886564249444634283,5306847719607034457,1420283470162400174,0,0),(5306847719607034457,7246151333565262123,1939303613958227666,0,0),(7246151333565262123,9894142798734132303,2647991465168870180,0,0),(9894142798734132303,13509800888133093948,3615658089398961645,0,0),(13509800888133093948,18446744073709551616,4936943185576457668,0,1)],xf := false,UG := [(0,1,0,0,192),(1001,3797,2438597533830187570,2438597533878027171,192),(1325,2513,4919626295052855266,4919626295151024388,192),(2326,2941,7486258953010890672,7486258955803642656,192),(3327,3155,10183154371459947866,10183154371676641765,192),(3327,2524,13057239013371114718,13057239014800625277,192),(4652,2941,16158522294382670646,16158522301263018690,192),(1325,718,19540966364937237622,19540966391625948482,192),(5977,2834,23263431913119211732,23263431913729870989,192),(6978,2941,27390686177836618262,27390686179606986096,192),(3327,1262,31994546422896384897,31994546427568350211,192),(3651,1259,37155114711498502392,37155114722924066613,192),(9304,2941,42962196884313676626,42962196910549467902,192),(5977,1744,49516828640475350552,49516828697603849928,192),(1325,359,56933059842715133933,56933059961590342898,192),(11630,2941,65339958127166108600,65339958364990241654,192),(5977,1417,74883775799298929875,74883775802471459701,192),(2326,519,85730596460799891502,85730596466705147749,192),(13956,2941,98069148251125294493,98069148261824631423,192),(10629,2122,112114125163902886782,112114125182825747247,192),(3327,631,128109934154636871807,128109934187383910481,192),(16282,2941,146334862142891933627,146334862198457676859,192),(21935,3782,167106068145716858041,167106068238328765927,192),(22259,3671,190784954253243184751,190784954405096815397,192),(18608,2941,217783555643899347704,217783555889185634885,192),(26587,4034,248571646912032934815,248571647302812501768,192),(5977,872,283684922604797754858,283684923219496232974,192),(20934,2941,323734428974397475928,323734429929995131026,192),(28589,3873,369416994618470311743,369416996087861294632,192),(17607,2303,421527466914322209244,421527469150869858940,192),(23260,2941,480972661669267925770,480972665041319608281,192),(28236,3455,548786874920638724330,548786874955543581405,192),(31239,3703,626150165434241010145,626150165485778376144,192),(25586,2941,714408590947909098082,714408591023412844887,192),(4652,519,815097917483849446246,815097917593655441112,192),(36539,3960,929970115448514905453,929970115607105962323,192),(27912,2941,1061024110837781239128,1061024111065340839528,192),(38188,3915,1210540050906651154898,1210540051231162605382,192),(10629,1061,1381119834525764066860,1381119834985836405149,192),(30238,2941,1575731498708396216004,1575731499357052856755,192),(38217,3670,1683089583745830113819,1683089584514508766525,193),(37893,3616,1739480896250868599031,1739480897087241759084,202),(29697,2825,1768380957152033327401,1768380958024353620741,206),(42020,3991,1783010878536000600057,1783010879426843895147,208),(14267,1354,1790370702595929506728,1790370703496174067979,209),(19132,1815,1794062154813856104991,1794062155718836987067,210),(30206,2865,1795910752004976645039,1795910752912334630853,210),(16723,1586,1796835694430902268256,1796835695339450945252,210),(43193,4096,1797761193642812344636,1797761194552553315239,211)],BC := [(0,2,0,4024449491161349953,8047002311759616804,0,20807394071859510),(2,6,0,3263077030112394760,5765369787315088063,232638723880306733088,165555726437065293),(6,10,0,2676831482556503040,3884925868523215697,667516619937000611520,391118094000668711),(10,14,0,1967861036123410497,2489119666922391970,1025559316850182548960,620339325096152051),(14,18,0,1325994208497915486,1530576571241737696,1290807806162714644128,808295598526102760),(18,22,0,832724044805526629,905978671633401086,1472337776004709619808,944205905034421573),(22,26,1,493757773147833382,517145650353533825,1589933928956449566240,1034114482969326104),(26,30,1,268095773571233850,273477997765571240,1663425764300884790112,1092667609002599605),(30,34,1,123771462120761974,123303650317112609,1708328341086576553152,1129624770533837427),(34,36,1,73408837740197311,71427562281202939,1735385407252465555296,1142558071050356814),(36,37,1,52111278492879502,49812177506585033,1744510500744635412480,1147974421541736474),(37,38,2,37073121243271533,34892827921932118,1748260099942398572448,1151642342412958910),(38,39,2,20125458813704233,17938119047518847,1751553216209390517504,1155912105019313785),(39,40,2,12399045428467720,10191093228112226,1754444711061925799040,1157866848003126933),(40,41,2,9528601454117856,6994225557849612,1764899775342723324652,1158542596605431565),(41,42,2,14673404728840393,9519119182713329,1847857204870804443788,1156819931161336145),(42,43,2,16601582369033581,10432336907956988,1884775040166521222456,1156158785988531820),(43,44,2,17512166029459717,10866154032046946,1903236712559696598032,1155844676726667838),(44,45,2,17954678240696860,11077564418283012,1912468219300879732745,1155691558424531990),(45,46,2,18496588879923546,11394272721559796,1921659521598168916515,1155513829266890635),(46,47,2,18442734782065106,11339823793840697,1921679859005340374850,1155527415132655659),(47,48,2,18388697803133336,11285395914738732,1921690019166471409695,1155540995813445970)],SA := [(0,120826319370659984),(1,119491988645742965),(5,91848440860812181),(9,50934819020104586),(13,21458521774265169),(16,9736377634162426),(17,7321366549024843),(19,4030352100390764),(20,2955760165023005),(21,2153366471637035),(22,1559688939904897),(24,806554155867473),(25,576714497614654),(26,411217373197277),(28,207952746916008),(29,147724792467675),(30,104993831820532),(31,74741694386303),(32,53358883007169),(33,38262517834168),(34,27612053795996),(35,20100382898900),(36,14801677516909),(37,11061583552387),(38,8418429647151),(39,6547044134660),(40,5793110161623),(41,5204315184730)],np := 4,RW := [(true,19,256,[(0,1,1,16,0,0),(1,16,19,256,0,0)]),(true,91,1024,[(0,1,1,16,1,0),(1,16,91,1024,1,0)]),(true,61,512,[(0,1,1,16,5,0),(1,16,61,512,5,0)]),(true,175,1024,[(0,1,1,16,9,0),(1,16,1,8,9,0),(1,8,175,1024,9,0)]),(true,127,512,[(0,1,1,16,13,0),(1,16,1,8,13,0),(1,8,127,512,13,0)]),(true,187,512,[(0,1,1,16,17,0),(1,16,1,8,17,0),(1,8,1,4,17,0),(1,4,187,512,16,1)]),(true,553,1024,[(0,1,1,16,21,0),(1,16,1,8,21,0),(1,8,1,4,21,0),(1,4,1,2,20,1),(1,2,553,1024,19,1)]),(true,405,512,[(0,1,1,16,25,0),(1,16,1,8,25,0),(1,8,1,4,25,0),(1,4,1,2,24,1),(1,2,405,512,22,1)]),(true,291,256,[(0,1,1,16,29,0),(1,16,1,8,29,0),(1,8,1,4,29,0),(1,4,1,2,28,0),(1,2,1,1,26,1),(1,1,291,256,25,1)]),(true,1365,1024,[(0,1,1,16,33,0),(1,16,1,8,33,0),(1,8,1,4,33,0),(1,4,1,2,32,0),(1,2,1,1,30,2),(1,1,1365,1024,28,2)]),(true,735,512,[(0,1,1,16,35,0),(1,16,1,8,35,0),(1,8,1,4,35,0),(1,4,1,2,34,0),(1,2,1,1,32,2),(1,1,735,512,30,2)]),(false,21973,10000,[(0,1,1,16,36,0),(1,16,1,8,36,0),(1,8,1,4,36,0),(1,4,1,2,35,0),(1,2,1,1,33,2),(1,1,2,1,29,2),(2,1,21973,10000,28,2)]),(true,853,512,[(0,1,1,16,37,0),(1,16,1,8,37,0),(1,8,1,4,37,0),(1,4,1,2,36,0),(1,2,1,1,34,2),(1,1,853,512,31,2)]),(true,55,32,[(0,1,1,16,38,0),(1,16,1,8,38,0),(1,8,1,4,38,0),(1,4,1,2,37,0),(1,2,1,1,35,2),(1,1,55,32,32,2)]),(true,111,64,[(0,1,1,16,39,0),(1,16,1,8,39,0),(1,8,1,4,38,0),(1,4,1,2,37,0),(1,2,1,1,35,2),(1,1,111,64,32,2)]),(true,1697,1024,[(0,1,1,16,40,0),(1,16,1,8,39,0),(1,8,1,4,38,0),(1,4,1,2,37,0),(1,2,1,1,35,2),(1,1,1697,1024,33,2)]),(true,833,512,[(0,1,1,16,40,0),(1,16,1,8,39,0),(1,8,1,4,38,0),(1,4,1,2,37,0),(1,2,1,1,36,2),(1,1,833,512,33,2)]),(true,1651,1024,[(0,1,1,16,40,0),(1,16,1,8,39,0),(1,8,1,4,38,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,1651,1024,33,2)]),(true,1643,1024,[(0,1,1,16,40,0),(1,16,1,8,39,0),(1,8,1,4,39,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,1643,1024,33,2)]),(true,817,512,[(0,1,1,16,40,0),(1,16,1,8,40,0),(1,8,1,4,39,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,817,512,33,2)]),(true,1635,1024,[(0,1,1,16,41,0),(1,16,1,8,40,0),(1,8,1,4,39,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,1635,1024,33,2)]),(true,1635,1024,[(0,1,1,16,41,0),(1,16,1,8,40,0),(1,8,1,4,39,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,1635,1024,33,2)])] }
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
theorem m1q : G.m1 = 192 := rfl
theorem m2q : G.m2 = 210 := rfl
end M192_210
namespace M211_238
set_option maxRecDepth 100000 in
def G : GD := { m1 := 211,m2 := 238,gc := [(0,77507328040796435,0,0,0),(77507328040796435,155014656081592870,0,1,0),(155014656081592870,232521984122389306,0,1,0),(232521984122389306,310029312163185741,0,1,0),(310029312163185741,387536640203982176,387536640203982176,0,3),(387536640203982176,628078083073292652,240541442869310476,0,0),(628078083073292652,1017922016946513724,389843933873221072,0,0),(1017922016946513724,1649739515688644904,631817498742131180,0,0),(1649739515688644904,2673721979007686582,1023982463319041678,0,0),(2673721979007686582,4333283620258989841,1659561641251303259,0,0),(4333283620258989841,7022924253543165448,2689640633284175607,0,0),(7022924253543165448,11382007132055404104,4359082878512238656,0,0),(11382007132055404104,18446744073709551616,7064736941654147512,0,1)],gm := [(0,77507328040796435,0,0,0),(77507328040796435,155014656081592870,0,1,0),(155014656081592870,232521984122389306,0,1,0),(232521984122389306,310029312163185741,0,1,0),(310029312163185741,387536640203982176,387536640203982176,0,3),(387536640203982176,493359169469910572,105822529265928396,0,0),(493359169469910572,628078083073292652,134718913603382080,0,0),(628078083073292652,799583960020376261,171505876947083609,0,0),(799583960020376261,1017922016946513724,218338056926137463,0,0),(1017922016946513724,1295880463332192475,277958446385678751,0,0),(1295880463332192475,1649739515688644904,353859052356452429,0,0),(1649739515688644904,2100224940984661568,450485425296016664,0,0),(2100224940984661568,2673721979007686582,573497038023025014,0,0),(2673721979007686582,3403820743922806589,730098764915120007,0,0),(3403820743922806589,4333283620258989841,929462876336183252,0,0),(4333283620258989841,5516549885045656884,1183266264786667043,0,0),(5516549885045656884,7022924253543165448,1506374368497508564,0,0),(7022924253543165448,8940636103863895866,1917711850320730418,0,0),(8940636103863895866,11382007132055404104,2441371028191508238,0,0),(11382007132055404104,14490030110740386796,3108022978684982692,0,0),(14490030110740386796,18446744073709551616,3956713962969164820,0,1)],gf := [(0,77507328040796435,0,0,0),(77507328040796435,155014656081592870,0,1,0),(155014656081592870,232521984122389306,0,1,0),(232521984122389306,310029312163185741,0,1,0),(310029312163185741,387536640203982176,387536640203982176,0,3),(387536640203982176,426828041378717851,39291401174735675,0,0),(426828041378717851,470103102538650634,43275061159932783,0,0),(470103102538650634,517765717319302042,47662614780651408,0,0),(517765717319302042,570260729154017780,52495011834715738,0,0),(570260729154017780,628078083073292652,57817353919274872,0,0),(628078083073292652,691757398449401529,63679315376108877,0,0),(691757398449401529,761893005352794443,70135606903392914,0,0),(761893005352794443,839139491542866429,77246486190071986,0,0),(839139491542866429,924217811844561886,85078320301695457,0,0),(924217811844561886,1017922016946513724,93704205101951838,0,0),(1017922016946513724,1121126664412794085,103204647466280361,0,0),(1121126664412794085,1234794981081334686,113668316668540601,0,0),(1234794981081334686,1359987853024597846,125192871943263160,0,0),(1359987853024597846,1497873726984818690,137885873960220844,0,0),(1497873726984818690,1649739515688644904,151865788703826214,0,0),(1649739515688644904,1817002608827169219,167263093138524315,0,0),(1817002608827169219,2001224101798047880,184221492970878661,0,0),(2001224101798047880,2204123365679668172,202899263881620292,0,0),(2204123365679668172,2427594094419871587,223470728740203415,0,0),(2427594094419871587,2673721979007686582,246127884587814995,0,0),(2673721979007686582,2944804173589321039,271082194581634457,0,0),(2944804173589321039,3243370735205377526,298566561616056487,0,0),(3243370735205377526,3572208237251103045,328837502045725519,0,0),(3572208237251103045,3934385777047646053,362177539796543008,0,0),(3934385777047646053,4333283620258989841,398897843211343788,0,0),(4333283620258989841,4772624749496507242,439341129237517401,0,0),(4772624749496507242,5256509611559611602,483884862063104360,0,0),(5256509611559611602,5789454387617234208,532944776057622606,0,0),(5789454387617234208,6376433143504173407,586978755886939199,0,0),(6376433143504173407,7022924253543165448,646491110038992041,0,0),(7022924253543165448,7734961531157361866,712037277614196418,0,0),(7734961531157361866,8519190543499130685,784229012341768819,0,0),(8519190543499130685,9382930635670714148,863740092171583463,0,0),(9382930635670714148,10334243243449808455,951312607779094307,0,0),(10334243243449808455,11382007132055404104,1047763888605595649,0,0),(11382007132055404104,12536001263205414649,1153994131150010545,0,0),(12536001263205414649,13806996063857784146,1270994800652369497,0,0),(13806996063857784146,15206853948468451084,1399857884610666938,0,0),(15206853948468451084,16748640032960412440,1541786084491961356,0,0),(16748640032960412440,18446744073709551616,1698104040749139176,0,1)],gd := [(0,77507328040796435,0,0,0),(77507328040796435,155014656081592870,0,1,0),(155014656081592870,232521984122389306,0,1,0),(232521984122389306,310029312163185741,0,1,0),(310029312163185741,387536640203982176,387536640203982176,0,3),(387536640203982176,534703896820539438,147167256616557262,0,0),(534703896820539438,737758001732692245,203054104912152807,0,0),(737758001732692245,1017922016946513724,280164015213821479,0,0),(1017922016946513724,1404478474175285062,386556457228771338,0,0),(1404478474175285062,1937829962985692808,533351488810407746,0,0),(1937829962985692808,2673721979007686582,735892016021993774,0,0),(2673721979007686582,3689069401121976928,1015347422114290346,0,0),(3689069401121976928,5089995576632940947,1400926175510964019,0,0),(5089995576632940947,7022924253543165448,1932928676910224501,0,0),(7022924253543165448,9689883680337323036,2666959426794157588,0,0),(9689883680337323036,13369622446246944061,3679738765909621025,0,0),(13369622446246944061,18446744073709551616,5077121627462607555,0,1)],xf := false,UG := [(0,1,0,0,211),(1091,4066,2482270765920535350,2482270765975769536,211),(1523,2838,5009289292698946170,5009289292812392949,211),(1523,1892,7626605915671853937,7626605918907352928,211),(1523,1419,10381401950614704067,10381401950865961333,211),(5455,4066,13323331220370745218,13323331222032894961,211),(1523,946,16505440674427357903,16505440682451782325,211),(7637,4066,19985068813413738879,19985068844639941725,211),(3046,1419,23824970251570655107,23824970252285981606,211),(4569,1892,28094339268993003189,28094339271073206305,211),(7183,2677,32870142519841326548,32870142525347861165,211),(1523,516,38238477506316491173,38238477519824241824,211),(1523,473,44296107906313714576,44296107937424337090,211),(11968,3431,51152231408025824303,51152231475970726458,211),(10229,2723,58930438701589005184,58930438843385206406,211),(14582,3623,67770944734817577344,67770944736791641792,211),(15889,3701,77833108214108837229,77833108217906740007,211),(16321,3578,89298319648489873312,89298319655578108039,211),(18503,3831,102373235605693995672,102373235618570650138,211),(16105,3159,117293575760391223244,117293575783224480724,211),(21981,4096,134328277985903769092,134328278025520370863,211),(20674,3669,153784423188639872460,153784423256034925853,211),(1523,258,176012741889109266558,176012742001724200617,211),(25093,4066,201413704638530574079,201413704823651221877,211),(3046,473,230445816056969523243,230445816356748734736,211),(7399,1103,263631787967982742866,263631788446781267728,211),(28073,4024,301570079143629560654,301570079898674237227,211),(16105,2223,344944551312475080460,344944552489192307167,211),(20458,2723,394537099386331370616,394537101200253838727,211),(13275,1706,451241703159238140128,451241705927085716737,211),(29164,3623,516080488585205780039,516080488614234132788,211),(27857,3349,590222318373980813940,590222318417304196049,211),(21981,2560,675003655432146882054,675003655496269413470,211),(1523,172,771952914203020831225,771952914297189923484,211),(16321,1789,882817440364554035974,882817440501836932938,211),(38401,4089,1009594564434816916306,1009594564633571706662,211),(37006,3831,1154573556629394868239,1154573556915275783736,211),(19151,1929,1320364187955870812877,1320364188364537895066,211),(32210,3159,1509955881170721180222,1509955881751505356930,211),(16105,1539,1726766509792666782119,1726766510613495065618,211),(11860,1119,1846579329257582763600,1846579330231465491363,218),(42482,3983,1909567891755554446542,1909567892815843232198,228),(39042,3649,1941862779789156712462,1941862780895349839615,233),(18989,1772,1958214748536733837595,1958214749666586189763,236),(12419,1158,1966442248879648229313,1966442250021510822417,237),(39825,3712,1970569035705919422941,1970569036853832950460,238),(18457,1720,1972635642299887072222,1972635643450837495644,238),(42305,3942,1973669664337225679802,1973669665489697293374,238),(21981,2048,1974704338702942858632,1974704339856937745364,239)],BC := [(0,2,0,4011651675344530304,8021566923735667257,0,21547264824735666),(2,6,0,3236611896621459308,5707524702850237737,260085628707907221426,170703223474557273),(6,10,0,2638091323877992903,3812841701522346273,745125402823957423381,401216304388441209),(10,14,0,1921557899079556877,2419647764994149769,1141874084258685857128,632677554297747187),(14,18,0,1280984012709140915,1473246699354656811,1433064783579101364872,819926317340163118),(18,22,0,795271880565010207,863499739240128661,1630215527909270426682,953500858115100436),(22,26,1,466004105452681575,488163003465208440,1756511338881267944322,1040689756507195833),(26,30,1,249362919413102660,255467462423232140,1834572090264802823633,1096828415889310404),(30,34,1,112280293642740680,113490250387813198,1881756917312556849034,1131896220951845924),(34,36,1,64742604125752040,64789172388719602,1909895259859323333229,1144085316025324571),(36,37,1,44707011890158986,44558921596053231,1919310037944522362361,1149175708828880970),(37,38,2,30878375971091371,30788612362749748,1923163902061359357111,1152540715324394528),(38,39,2,15002400354480808,14981908119968178,1926540201792003216708,1156539391398627264),(39,40,2,7769213815690978,7768484401915377,1929497431707814885174,1158368125958284554),(40,41,2,9162327727737529,7223905580267062,1994891382387125699424,1157732115387382478),(41,42,2,13692725787236744,9381301330879697,2087087746633899988656,1156217447455636424),(42,43,2,15691695822452436,10348675087000140,2133199885171702647745,1155541388090157969),(43,44,2,16894832837821278,10977407815295478,2160837372401273303534,1155138934437704070),(44,45,2,17216874643870426,11114253023658868,2170078988125861644765,1155025358594542617),(45,46,2,17632966825307281,11349451278917482,2179278249851258420235,1154888395438713214),(46,47,2,17583118385570443,11299097529903206,2179299621341614451519,1154900960530310459),(47,48,2,17533115824733384,11248762711775937,2179310297799822196779,1154913520956694038)],SA := [(0,121171346536186960),(1,119784316009273710),(5,91205536421650257),(9,49564210048771671),(13,20308358294272994),(16,8998409535739329),(17,6711080295666089),(20,2642267025584875),(21,1908848221762166),(23,979809843646821),(24,697271154829036),(25,494493747318563),(26,349745800953231),(28,174107085762269),(29,122752709444286),(30,86614676379921),(31,61233909591048),(32,43433124875237),(33,30959576701520),(34,22222617411564),(35,16102721079155),(36,11813745617373),(37,8805059876481),(38,6691243184092),(39,5202966948823),(40,4467736501286),(41,4014653589459)],np := 4,RW := [(true,71,1024,[(0,1,1,16,0,0),(1,16,71,1024,0,0)]),(true,43,512,[(0,1,1,16,1,0),(1,16,43,512,1,0)]),(true,29,256,[(0,1,1,16,5,0),(1,16,29,256,5,0)]),(true,167,1024,[(0,1,1,16,9,0),(1,16,1,8,9,0),(1,8,167,1024,9,0)]),(true,245,1024,[(0,1,1,16,13,0),(1,16,1,8,13,0),(1,8,245,1024,13,0)]),(true,365,1024,[(0,1,1,16,17,0),(1,16,1,8,17,0),(1,8,1,4,17,0),(1,4,365,1024,16,1)]),(true,17,32,[(0,1,1,16,21,0),(1,16,1,8,21,0),(1,8,1,4,21,0),(1,4,1,2,20,1),(1,2,17,32,20,1)]),(true,805,1024,[(0,1,1,16,25,0),(1,16,1,8,25,0),(1,8,1,4,25,0),(1,4,1,2,24,1),(1,2,805,1024,23,1)]),(true,1169,1024,[(0,1,1,16,29,0),(1,16,1,8,29,0),(1,8,1,4,29,0),(1,4,1,2,28,0),(1,2,1,1,26,1),(1,1,1169,1024,25,1)]),(true,345,256,[(0,1,1,16,33,0),(1,16,1,8,33,0),(1,8,1,4,33,0),(1,4,1,2,32,0),(1,2,1,1,30,2),(1,1,345,256,28,1)]),(true,1489,1024,[(0,1,1,16,35,0),(1,16,1,8,35,0),(1,8,1,4,35,0),(1,4,1,2,34,0),(1,2,1,1,32,2),(1,1,1489,1024,30,2)]),(true,805,512,[(0,1,1,16,36,0),(1,16,1,8,36,0),(1,8,1,4,36,0),(1,4,1,2,35,0),(1,2,1,1,33,2),(1,1,805,512,31,2)]),(true,1737,1024,[(0,1,1,16,37,0),(1,16,1,8,37,0),(1,8,1,4,37,0),(1,4,1,2,36,0),(1,2,1,1,34,2),(1,1,1737,1024,31,2)]),(true,897,512,[(0,1,1,16,38,0),(1,16,1,8,38,0),(1,8,1,4,38,0),(1,4,1,2,37,0),(1,2,1,1,35,2),(1,1,897,512,32,2)]),(true,1755,1024,[(0,1,1,16,39,0),(1,16,1,8,39,0),(1,8,1,4,38,0),(1,4,1,2,37,0),(1,2,1,1,35,2),(1,1,1755,1024,33,2)]),(true,1679,1024,[(0,1,1,16,40,0),(1,16,1,8,39,0),(1,8,1,4,38,0),(1,4,1,2,37,0),(1,2,1,1,36,2),(1,1,1679,1024,33,2)]),(true,1645,1024,[(0,1,1,16,40,0),(1,16,1,8,39,0),(1,8,1,4,38,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,1645,1024,33,2)]),(true,203,128,[(0,1,1,16,40,0),(1,16,1,8,39,0),(1,8,1,4,39,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,203,128,34,2)]),(true,1617,1024,[(0,1,1,16,40,0),(1,16,1,8,40,0),(1,8,1,4,39,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,1617,1024,34,2)]),(true,805,512,[(0,1,1,16,41,0),(1,16,1,8,40,0),(1,8,1,4,39,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,805,512,34,2)]),(true,1611,1024,[(0,1,1,16,41,0),(1,16,1,8,40,0),(1,8,1,4,39,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,1611,1024,34,2)]),(true,1611,1024,[(0,1,1,16,41,0),(1,16,1,8,40,0),(1,8,1,4,39,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,1611,1024,34,2)])] }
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
theorem m1q : G.m1 = 211 := rfl
theorem m2q : G.m2 = 238 := rfl
end M211_238
namespace M239_259
set_option maxRecDepth 100000 in
def G : GD := { m1 := 239,m2 := 259,gc := [(0,71222950091542670,0,0,0),(71222950091542670,142445900183085340,0,1,0),(142445900183085340,213668850274628010,0,1,0),(213668850274628010,284891800366170681,0,1,0),(284891800366170681,356114750457713351,356114750457713351,0,3),(356114750457713351,583285503168008700,227170752710295349,0,0),(583285503168008700,955371766456328792,372086263288320092,0,0),(955371766456328792,1564817241615900552,609445475159571760,0,0),(1564817241615900552,2563036804762339569,998219563146439017,0,0),(2563036804762339569,4198035072634761795,1634998267872422226,0,0),(4198035072634761795,6876022395902172907,2677987323267411112,0,0),(6876022395902172907,11262336586264557154,4386314190362384247,0,0),(11262336586264557154,18446744073709551616,7184407487444994462,0,1)],gm := [(0,71222950091542670,0,0,0),(71222950091542670,142445900183085340,0,1,0),(142445900183085340,213668850274628010,0,1,0),(213668850274628010,284891800366170681,0,1,0),(284891800366170681,356114750457713351,356114750457713351,0,3),(356114750457713351,455759334963320471,99644584505607120,0,0),(455759334963320471,583285503168008700,127526168204688229,0,0),(583285503168008700,746494810102557006,163209306934548306,0,0),(746494810102557006,955371766456328792,208876956353771786,0,0),(955371766456328792,1222694652112310610,267322885655981818,0,0),(1222694652112310610,1564817241615900552,342122589503589942,0,0),(1564817241615900552,2002669264503664244,437852022887763692,0,0),(2002669264503664244,2563036804762339569,560367540258675325,0,0),(2563036804762339569,3280200969276985031,717164164514645462,0,0),(3280200969276985031,4198035072634761795,917834103357776764,0,0),(4198035072634761795,5372688635889604417,1174653563254842622,0,0),(5372688635889604417,6876022395902172907,1503333760012568490,0,0),(6876022395902172907,8800004465757032841,1923982069854859934,0,0),(8800004465757032841,11262336586264557154,2462332120507524313,0,0),(11262336586264557154,14413654660730343440,3151318074465786286,0,0),(14413654660730343440,18446744073709551616,4033089412979208176,0,1)],gf := [(0,71222950091542670,0,0,0),(71222950091542670,142445900183085340,0,1,0),(142445900183085340,213668850274628010,0,1,0),(213668850274628010,284891800366170681,0,1,0),(284891800366170681,356114750457713351,356114750457713351,0,3),(356114750457713351,393050367561735309,36935617104021958,0,0),(393050367561735309,433816884141606084,40766516579870775,0,0),(433816884141606084,478811634584702373,44994750443096289,0,0),(478811634584702373,528473164125908163,49661529541205790,0,0),(528473164125908163,583285503168008700,54812339042100537,0,0),(583285503168008700,643782884923881484,60497381755872784,0,0),(643782884923881484,710554952369016315,66772067445134831,0,0),(710554952369016315,784252505245656194,73697552876639879,0,0),(784252505245656194,865593843141383028,81341337895726834,0,0),(865593843141383028,955371766456328792,89777923314945764,0,0),(955371766456328792,1054461303501813582,99089537045484790,0,0),(1054461303501813582,1163828239039087482,109366935537273900,0,0),(1163828239039087482,1284538527384963689,120710288345876207,0,0),(1284538527384963689,1417768681827837863,133230154442874174,0,0),(1417768681827837863,1564817241615900552,147048559788062689,0,0),(1564817241615900552,1727117428282866328,162300186666965776,0,0),(1727117428282866328,1906251114665720738,179133686382854410,0,0),(1906251114665720738,2103964242765379136,197713128099658398,0,0),(2103964242765379136,2322183840722248377,218219597956869241,0,0),(2322183840722248377,2563036804762339569,240852964040091192,0,0),(2563036804762339569,2828870629176068886,265833824413729317,0,0),(2828870629176068886,3122276286374698448,293405657198629562,0,0),(3122276286374698448,3446113480027261743,323837193652563295,0,0),(3446113480027261743,3803538517411351319,357425037384089576,0,0),(3803538517411351319,4198035072634761795,394496555223410476,0,0),(4198035072634761795,4633448140565027540,435413067930265745,0,0),(4633448140565027540,5114021512410564041,480573371845536501,0,0),(5114021512410564041,5644439138194171973,530417625783607932,0,0),(5644439138194171973,6229870779280238143,585431641086066170,0,0),(6229870779280238143,6876022395902172907,646151616621934764,0,0),(6876022395902172907,7589191760798000303,713169364895827396,0,0),(7589191760798000303,8376329840997181564,787138080199181261,0,0),(8376329840997181564,9245108546026338364,868778705029156800,0,0),(9245108546026338364,10203995502835832375,958886956809494011,0,0),(10203995502835832375,11262336586264557154,1058341083428724779,0,0),(11262336586264557154,12430447009414195487,1168110423149638333,0,0),(12430447009414195487,13719711861773737267,1289264852359541780,0,0),(13719711861773737267,15142697074975619447,1422985213201882180,0,0),(15142697074975619447,16713271897739967369,1570574822764347922,0,0),(16713271897739967369,18446744073709551616,1733472175969584247,0,1)],gd := [(0,71222950091542670,0,0,0),(71222950091542670,142445900183085340,0,1,0),(142445900183085340,213668850274628010,0,1,0),(213668850274628010,284891800366170681,0,1,0),(284891800366170681,356114750457713351,356114750457713351,0,3),(356114750457713351,494824023245693064,138709272787979713,0,0),(494824023245693064,687561561733363148,192737538487670084,0,0),(687561561733363148,955371766456328792,267810204722965644,0,0),(955371766456328792,1327495984273418734,372124217817089942,0,0),(1327495984273418734,1844565278288472577,517069294015053843,0,0),(1844565278288472577,2563036804762339569,718471526473866992,0,0),(2563036804762339569,3561358190945488969,998321386183149400,0,0),(3561358190945488969,4948532982689557443,1387174791744068474,0,0),(4948532982689557443,6876022395902172907,1927489413212615464,0,0),(6876022395902172907,9554282886328628443,2678260490426455536,0,0),(9554282886328628443,13275745222469815101,3721462336141186658,0,0),(13275745222469815101,18446744073709551616,5170998851239736515,0,1)],xf := false,UG := [(0,1,0,0,239),(1083,3989,2511812186593608130,2511812186654395786,239),(1825,3361,5069981460772779248,5069981460897709836,239),(3249,3989,7721723339713532111,7721723343282657789,239),(3650,3361,10515974418301101027,10515974418578427066,239),(3991,2940,13504309685896984230,13504309687735083156,239),(5475,3361,16741876989068326353,16741876997960501581,239),(4392,2311,20288431198650213785,20288431233328449872,239),(7300,3361,24209428720734888628,24209428721529930866,239),(4733,1937,28577233786690426499,28577233789007267882,239),(9125,3361,33472455169279455964,33472455175425169758,239),(8383,2807,38985443736039940741,38985443751146725639,239),(10950,3361,45217941970741583168,45217942005605870097,239),(4733,1341,52284982846221109406,52284982922516547131,239),(12775,3361,60316984631077866585,60316984790614944075,239),(15683,3851,69462195930928666873,69462195933151047424,239),(14600,3361,79889392701499729641,79889392705783186966,239),(18591,4028,91791026034516733970,91791026042525607220,239),(16425,3361,105386739618913789917,105386739633488831355,239),(18591,3604,120927470254537945810,120927470280428411307,239),(22241,4096,138700022703468206497,138700022748467699863,239),(21158,3711,159032408766028709552,159032408842713824300,239),(16766,2807,182299891514055527319,182299891642414699421,239),(12033,1927,208931876983609302067,208931877194973453997,239),(14941,2293,239419900036890452008,239419900379750748917,239),(24808,3655,274326618285534654013,274326618834072548484,239),(23725,3361,314296289138558670950,314296290005046338842,239),(25891,3532,360066605876478289557,360066607229161518352,239),(29541,3886,412482265875717396390,412482267964414362558,239),(29541,3752,472510664892874670623,472510668085370916313,239),(31366,3851,541259678799536997368,541259678833030400788,239),(33472,3977,619998215361646041271,619998215411715289929,239),(22241,2560,710179236777041303151,710179236851269748396,239),(25149,2807,813467350478302681631,813467350587491605863,239),(18591,2014,931768726744644549910,931768726904084447379,239),(37924,3991,1067266731395745741547,1067266731626957400865,239),(25891,2649,1222462135489898210418,1222462135823006572443,239),(39408,3923,1400219142585638748084,1400219143062595818042,239),(18591,1802,1603818620452525608295,1603818621131469397908,239),(4733,447,1837018100933954193128,1837018101895080823555,239),(16054,1497,1966039007565676967212,1966039008706949267928,239),(23710,2197,2033908673382195829387,2033908674625232507362,248),(2923,270,2068716791845094439974,2068716793142212401031,254),(41203,3800,2086343991133184793596,2086343992458180965028,257),(21247,1958,2095213638090442636893,2095213639429591646571,258),(9173,845,2099662835382733341949,2099662836729013289103,259),(28469,2622,2101890668509643692639,2101890669859502210192,259),(42990,3959,2103005583312606844294,2103005584664258241553,259),(22241,2048,2104121096684449971296,2104121098037896537196,260)],BC := [(0,2,0,4003274585520341644,8004977787743762263,0,22034382508398508),(2,6,0,3219442576526267549,5669672600696958981,297991127965692353105,174036760392886014),(6,10,0,2613455220082845488,3766241245639931687,852824564596857981643,407587398493349895),(10,14,0,1893029121913424477,2375711502446889013,1304645839592917566558,640125555471612365),(14,18,0,1254708807092285119,1438241413744420104,1634153497521929326671,826441266743642219),(18,22,0,775420098283680467,839050194257631317,1855623509113522849994,958032202959142496),(22,26,1,453311207163544317,472915416070993597,1996429839410004623773,1043196189913492985),(26,30,1,243720623832577702,247909421668266889,2082812302851828407975,1097431489920638105),(30,34,1,112469527903587789,111775395640153486,2134650802318282112778,1130965064645073564),(34,36,1,67328609169673636,65401296356011426,2165348571937129038246,1142522444812326669),(36,37,1,48390865083897625,46206675532853788,2175564909372607125209,1147327813758864489),(37,38,2,35143544788421482,33074482456978292,2179736096205484446312,1150557735208588556),(38,39,2,20229048098106008,18150025291840739,2183384300222463912532,1154310585051107486),(39,40,2,13448620459297487,11352036925611401,2186574373348381507692,1156022925733206376),(40,41,2,10207031563909945,8107337164365421,2188015695653665900020,1156840898231447823),(41,42,2,13352353079870880,9439423539285444,2271120520059664709828,1155766688650977909),(42,43,2,15464077933167744,10487685326283452,2326421965635302102678,1155059851470739630),(43,44,2,16451814571707935,10982609849831320,2354076729002575081782,1154727214335482816),(44,45,2,16708250008500003,11079615093488178,2363325013160933011908,1154635191659241587),(45,46,2,17054969317106819,11270392229363494,2372529447922888467720,1154520671318888491),(46,47,2,17007663462888448,11222633974856519,2372551540154510646148,1154532589412703026),(47,48,2,16960225841784416,11174898751345438,2372562578673434670834,1154544501812699847)],SA := [(0,121319880562791152),(1,119897892629146875),(5,90697925753243083),(9,48603580294217835),(13,19535094742118998),(16,8513916365250512),(17,6313269963823217),(20,2441798265629326),(21,1753345633733831),(23,888955677705278),(24,628663597278097),(25,443016769727266),(26,311325055765124),(28,152941040993031),(29,107092131977287),(30,75031873894845),(31,52657957442624),(32,37066500712948),(33,26211887131081),(34,18658982912919),(35,13404068492938),(36,9746837982083),(37,7199552239379),(38,5422987570230),(39,4181509549170),(40,3708173085516),(41,3359665621766)],np := 4,RW := [(true,63,1024,[(0,1,63,1024,0,0)]),(true,77,1024,[(0,1,1,16,1,0),(1,16,77,1024,1,0)]),(true,105,1024,[(0,1,1,16,5,0),(1,16,105,1024,5,0)]),(true,19,128,[(0,1,1,16,9,0),(1,16,1,8,9,0),(1,8,19,128,9,0)]),(true,225,1024,[(0,1,1,16,13,0),(1,16,1,8,13,0),(1,8,225,1024,13,0)]),(true,337,1024,[(0,1,1,16,17,0),(1,16,1,8,17,0),(1,8,1,4,17,0),(1,4,337,1024,16,1)]),(true,505,1024,[(0,1,1,16,21,0),(1,16,1,8,21,0),(1,8,1,4,21,0),(1,4,505,1024,20,1)]),(true,47,64,[(0,1,1,16,25,0),(1,16,1,8,25,0),(1,8,1,4,25,0),(1,4,1,2,24,1),(1,2,47,64,23,1)]),(true,549,512,[(0,1,1,16,29,0),(1,16,1,8,29,0),(1,8,1,4,29,0),(1,4,1,2,28,0),(1,2,1,1,26,1),(1,1,549,512,26,1)]),(true,325,256,[(0,1,1,16,33,0),(1,16,1,8,33,0),(1,8,1,4,33,0),(1,4,1,2,32,0),(1,2,1,1,30,2),(1,1,325,256,29,2)]),(true,1403,1024,[(0,1,1,16,35,0),(1,16,1,8,35,0),(1,8,1,4,35,0),(1,4,1,2,34,0),(1,2,1,1,32,2),(1,1,1403,1024,30,2)]),(true,1519,1024,[(0,1,1,16,36,0),(1,16,1,8,36,0),(1,8,1,4,36,0),(1,4,1,2,35,0),(1,2,1,1,33,2),(1,1,1519,1024,31,2)]),(true,1639,1024,[(0,1,1,16,37,0),(1,16,1,8,37,0),(1,8,1,4,37,0),(1,4,1,2,36,0),(1,2,1,1,34,2),(1,1,1639,1024,32,2)]),(true,847,512,[(0,1,1,16,38,0),(1,16,1,8,38,0),(1,8,1,4,38,0),(1,4,1,2,37,0),(1,2,1,1,35,2),(1,1,847,512,32,2)]),(true,861,512,[(0,1,1,16,39,0),(1,16,1,8,39,0),(1,8,1,4,38,0),(1,4,1,2,37,0),(1,2,1,1,35,2),(1,1,861,512,33,2)]),(true,1663,1024,[(0,1,1,16,40,0),(1,16,1,8,39,0),(1,8,1,4,38,0),(1,4,1,2,37,0),(1,2,1,1,36,2),(1,1,1663,1024,33,2)]),(true,1625,1024,[(0,1,1,16,40,0),(1,16,1,8,39,0),(1,8,1,4,38,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,1625,1024,34,2)]),(true,1607,1024,[(0,1,1,16,40,0),(1,16,1,8,39,0),(1,8,1,4,39,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,1607,1024,34,2)]),(true,1601,1024,[(0,1,1,16,40,0),(1,16,1,8,40,0),(1,8,1,4,39,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,1601,1024,34,2)]),(true,797,512,[(0,1,1,16,41,0),(1,16,1,8,40,0),(1,8,1,4,39,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,797,512,34,2)]),(true,1595,1024,[(0,1,1,16,41,0),(1,16,1,8,40,0),(1,8,1,4,39,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,1595,1024,34,2)]),(true,1595,1024,[(0,1,1,16,41,0),(1,16,1,8,40,0),(1,8,1,4,39,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,1595,1024,34,2)])] }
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
theorem m1q : G.m1 = 239 := rfl
theorem m2q : G.m2 = 259 := rfl
end M239_259
namespace M260_290
set_option maxRecDepth 100000 in
def G : GD := { m1 := 260,m2 := 290,gc := [(0,63609462323136384,0,0,0),(63609462323136384,127218924646272769,0,1,0),(127218924646272769,190828386969409154,0,1,0),(190828386969409154,254437849292545539,0,1,0),(254437849292545539,318047311615681924,318047311615681924,0,3),(318047311615681924,528348195059416541,210300883443734617,0,0),(528348195059416541,877705313100972066,349357118041555525,0,0),(877705313100972066,1458066146244854060,580360833143881994,0,0),(1458066146244854060,2422176162195108589,964110015950254529,0,0),(2422176162195108589,4023779974465476543,1601603812270367954,0,0),(4023779974465476543,6684404518388423278,2660624543922946735,0,0),(6684404518388423278,11104300943141829212,4419896424753405934,0,0),(11104300943141829212,18446744073709551616,7342443130567722404,0,1)],gm := [(0,63609462323136384,0,0,0),(63609462323136384,127218924646272769,0,1,0),(127218924646272769,190828386969409154,0,1,0),(190828386969409154,254437849292545539,0,1,0),(254437849292545539,318047311615681924,318047311615681924,0,3),(318047311615681924,409926484915929849,91879173300247925,0,0),(409926484915929849,528348195059416541,118421710143486692,0,0),(528348195059416541,680980189117828322,152631994058411781,0,0),(680980189117828322,877705313100972066,196725123983143744,0,0),(877705313100972066,1131261421339725811,253556108238753745,0,0),(1131261421339725811,1458066146244854060,326804724905128249,0,0),(1458066146244854060,1879279931872427046,421213785627572986,0,0),(1879279931872427046,2422176162195108589,542896230322681543,0,0),(2422176162195108589,3121907099205146866,699730937010038277,0,0),(3121907099205146866,4023779974465476543,901872875260329677,0,0),(4023779974465476543,5186190609909694809,1162410635444218266,0,0),(5186190609909694809,6684404518388423278,1498213908478728469,0,0),(6684404518388423278,8615430308341028261,1931025789952604983,0,0),(8615430308341028261,11104300943141829212,2488870634800800951,0,0),(11104300943141829212,14312169563542282732,3207868620400453520,0,0),(14312169563542282732,18446744073709551616,4134574510167268884,0,1)],gf := [(0,63609462323136384,0,0,0),(63609462323136384,127218924646272769,0,1,0),(127218924646272769,190828386969409154,0,1,0),(190828386969409154,254437849292545539,0,1,0),(254437849292545539,318047311615681924,318047311615681924,0,3),(318047311615681924,352028178743715316,33980867128033392,0,0),(352028178743715316,389639635688253133,37611456944537817,0,0),(389639635688253133,431269582569118851,41629946880865718,0,0),(431269582569118851,477347363598574143,46077781029455292,0,0),(477347363598574143,528348195059416541,51000831460842398,0,0),(528348195059416541,584798066377157929,56449871317741388,0,0),(584798066377157929,647279164831693074,62481098454535145,0,0),(647279164831693074,716435879859718866,69156715028025792,0,0),(716435879859718866,792981448868211309,76545569008492443,0,0),(792981448868211309,877705313100972066,84723864232760757,0,0),(877705313100972066,971481259423148569,93775946322176503,0,0),(971481259423148569,1075276431990739159,103795172567590590,0,0),(1075276431990739159,1190161306746376961,114884874755637802,0,0),(1190161306746376961,1317320731613016021,127159424866639060,0,0),(1317320731613016021,1458066146244854060,140745414631838039,0,0),(1458066146244854060,1613849107363606626,155782961118752566,0,0),(1613849107363606626,1786276259171104804,172427151807498178,0,0),(1786276259171104804,1977125903233178262,190849644062073458,0,0),(1977125903233178262,2188366338726106273,211240435492928011,0,0),(2188366338726106273,2422176162195108589,233809823469002316,0,0),(2422176162195108589,2680966736182303134,258790573987194545,0,0),(2680966736182303134,2967407058453704333,286440322271401199,0,0),(2967407058453704333,3284451288306475876,317044229852771543,0,0),(3284451288306475876,3635369213848201054,350917925541725178,0,0),(3635369213848201054,4023779974465476543,388410760617275489,0,0),(4023779974465476543,4453689386275843499,429909411810366956,0,0),(4453689386275843499,4929531255510794615,475841869234951116,0,0),(4929531255510794615,5456213105911232759,526681850400438144,0,0),(5456213105911232759,6039166791739122445,582953685827889686,0,0),(6039166791739122445,6684404518388423278,645237726649300833,0,0),(6684404518388423278,7398580848366458454,714176329978035176,0,0),(7398580848366458454,8189061332124607016,790480483758148562,0,0),(8189061332124607016,9063998471558948199,874937139434341183,0,0),(9063998471558948199,10032415799615133302,968417328056185103,0,0),(10032415799615133302,11104300943141829212,1071885143526695910,0,0),(11104300943141829212,12290708628781885149,1186407685640055937,0,0),(12290708628781885149,13603874694238289126,1313166065456403977,0,0),(13603874694238289126,15057342280750380635,1453467586512091509,0,0),(15057342280750380635,16666101508248688843,1608759227498308208,0,0),(16666101508248688843,18446744073709551616,1780642565460862773,0,1)],gd := [(0,63609462323136384,0,0,0),(63609462323136384,127218924646272769,0,1,0),(127218924646272769,190828386969409154,0,1,0),(190828386969409154,254437849292545539,0,1,0),(254437849292545539,318047311615681924,318047311615681924,0,3),(318047311615681924,446112160460958163,128064848845276239,0,0),(446112160460958163,625743568465377332,179631408004419169,0,0),(625743568465377332,877705313100972066,251961744635594734,0,0),(877705313100972066,1231121909147481774,353416596046509708,0,0),(1231121909147481774,1726845141028401885,495723231880920111,0,0),(1726845141028401885,2422176162195108589,695331021166706704,0,0),(2422176162195108589,3397488993837576679,975312831642468090,0,0),(3397488993837576679,4765521039884666584,1368032046047089905,0,0),(4765521039884666584,6684404518388423278,1918883478503756694,0,0),(6684404518388423278,9375945125726192070,2691540607337768792,0,0),(9375945125726192070,13151260783035865542,3775315657309673472,0,0),(13151260783035865542,18446744073709551616,5295483290673686074,0,1)],xf := false,UG := [(0,1,0,0,260),(1026,3721,2551245932212668523,2551245932281629774,260),(2127,3857,5151062456164926687,5151062456306775741,260),(2494,3015,7848940340621347663,7848940344683140346,260),(4254,3857,10696239349224449804,10696239349540307181,260),(5647,4096,13747164708856535219,13747164710955364622,260),(6381,3857,17059799320163128287,17059799330344807026,260),(2127,1102,20697204334383445344,20697204374206121989,260),(5647,2560,24728624993896958361,24728624994810928886,260),(9167,3694,29230810624264416995,29230810626935244032,260),(5647,2048,34289470461846258561,34289470468950644572,260),(12387,4084,40000888026054196138,40000888043565469264,260),(12762,3857,46473851126657780883,46473851167180978643,260),(1760,491,53831518611399770969,53831518700315408884,260),(2127,551,62214003657465380095,62214003843879967026,260),(16941,4096,71780855756324258199,71780855758923105453,260),(5647,1280,82714221329575247585,82714221334596507103,260),(17967,3833,95222231158286411632,95222231167697310967,260),(9167,1847,109543013058897220057,109543013076064400873,260),(2127,406,125949205983133261373,125949206013699930297,260),(5647,1024,144753087425612970534,144753087478863719705,260),(20828,3597,166312681248645331179,166312681339601441771,260),(20461,3373,191038400601751750501,191038400754348115477,260),(25082,3955,219400972981896609525,219400973233745613808,260),(16941,2560,251940312793580148262,251940313203041979245,260),(28235,4096,289275901803871519896,289275902460450496529,260),(3520,491,332118465847095198580,332118466886593812958,260),(29995,4029,381283705663568574258,381283707290003859363,260),(31021,4018,437707476412102965975,437707478929161657430,260),(2127,266,502464112341833940639,502464116197722065554,260),(16941,2048,576786059056656951630,576786059097128670491,260),(30729,3595,662088521857209272947,662088521917842802681,260),(5647,640,759995262109188034264,759995262199274803992,260),(20828,2289,872370228877720129121,872370229010526041456,260),(36009,3841,1001352690934222962666,1001352691128572521140,260),(39529,4096,1149398105056847707592,1149398105339299036531,260),(32489,3273,1319324912418493648365,1319324912826311726826,260),(3887,381,1514368011983683058996,1514368012568886772993,260),(2127,203,1738240725557611545984,1738240726392461196709,260),(39971,3717,1995204206848245735544,1995204208032653410141,260),(29995,2754,2137596631009423276078,2137596632417359626171,265),(16868,1539,2212559480935787532074,2212559482470101679320,278),(34029,3095,2251020839502878046281,2251020841104382622124,284),(42903,3896,2270501536646119451655,2270501538282266464115,287),(40501,3675,2280304982921909057605,2280304984575645085094,289),(24266,2201,2285222636468294380640,2285222638130892763589,290),(7719,700,2287685473895136951350,2287685475562183610558,290),(36735,3331,2288917646081649285985,2288917647750923914933,290),(5647,512,2290150738949757835737,2290150740621263738615,291)],BC := [(0,2,0,3992101362817945315,7982751937871319280,0,22725500079975346),(2,6,0,3195895240886679986,5618329524645992735,329101341785365772740,178779478700814850),(6,10,0,2578965238785082884,3702770883439670232,940523339178728810050,416736124833223616),(10,14,0,1852290259198350741,2315377510577931384,1435446400949226044860,651083054237437513),(14,18,0,1215779598656105733,1389204048687780856,1793315536251514565810,836568733782562264),(18,22,0,743601956363955060,803241298499936180,2031507935364560070600,965987010080027577),(22,26,1,430108823819937457,448787610980900878,2181425878340741921850,1048750894239077981),(26,30,1,228262798298802548,233052948649557925,2272488671633789056500,1100923635990210169),(30,34,1,103066642524244963,103705280621711665,2326612167883779732060,1132883800725479438),(34,36,1,60252877971111300,59922487392258705,2358365804552124591510,1143831788333548045),(36,37,1,42345021918689944,41850763445877486,2368858527948924375780,1148372312266199225),(37,38,2,30072084800035677,29637508760794428,2373127861602632429230,1151358595892007716),(38,39,2,16021577889817364,15635504335818447,2376853606549963926190,1154893349914863699),(39,40,2,9637845972035090,9264889925456113,2380104267390328691030,1156504685946192781),(40,41,2,8965014346485841,7638429160746755,2427369942988668821265,1156537899460910624),(41,42,2,13103395090488476,9593601042611960,2547193076757798543968,1155166340390236250),(42,43,2,14726530072333544,10344635000237152,2602539165872496505102,1154617591771931013),(43,44,2,15489388074048003,10699796660016717,2630215697059471302981,1154358075992476378),(44,45,2,16039750939264446,10988751660757014,2648637235391889058089,1154175461157576365),(45,46,2,16309762428935031,11130960183718197,2657848336806791919365,1154085725380699926),(46,47,2,16265674845991153,11086482375710091,2657871433435035593400,1154096825657088549),(47,48,2,16221466669894142,11042017399869915,2657882970237141784160,1154107922778204634)],SA := [(0,121659887060367757),(1,120189089215187832),(5,90127922183029967),(9,47403393315429956),(13,18573584684461301),(16,7921926405369504),(17,5830685130594934),(20,2204552787617241),(21,1571010567698255),(23,784556787466591),(24,550694891135977),(25,385207248059729),(26,268728411300388),(28,130153545542028),(29,90516881479363),(30,63004164112406),(32,30750559942861),(33,21629050310096),(34,15323217121057),(35,10963062355344),(36,7946333771299),(37,5856798265134),(38,4407108757452),(39,3399074355182),(40,2953634636259),(41,2642846916550)],np := 4,RW := [(true,59,1024,[(0,1,59,1024,0,0)]),(true,73,1024,[(0,1,1,16,1,0),(1,16,73,1024,1,0)]),(true,25,256,[(0,1,1,16,5,0),(1,16,25,256,5,0)]),(true,73,512,[(0,1,1,16,9,0),(1,16,1,8,9,0),(1,8,73,512,9,0)]),(true,109,512,[(0,1,1,16,13,0),(1,16,1,8,13,0),(1,8,109,512,13,0)]),(true,329,1024,[(0,1,1,16,17,0),(1,16,1,8,17,0),(1,8,1,4,17,0),(1,4,329,1024,16,1)]),(true,249,512,[(0,1,1,16,21,0),(1,16,1,8,21,0),(1,8,1,4,21,0),(1,4,249,512,20,1)]),(true,187,256,[(0,1,1,16,25,0),(1,16,1,8,25,0),(1,8,1,4,25,0),(1,4,1,2,24,1),(1,2,187,256,23,1)]),(true,1103,1024,[(0,1,1,16,29,0),(1,16,1,8,29,0),(1,8,1,4,29,0),(1,4,1,2,28,1),(1,2,1,1,26,1),(1,1,1103,1024,26,1)]),(true,1311,1024,[(0,1,1,16,33,0),(1,16,1,8,33,0),(1,8,1,4,33,0),(1,4,1,2,32,0),(1,2,1,1,30,2),(1,1,1311,1024,29,2)]),(true,355,256,[(0,1,1,16,35,0),(1,16,1,8,35,0),(1,8,1,4,35,0),(1,4,1,2,34,0),(1,2,1,1,32,2),(1,1,355,256,30,2)]),(false,21973,10000,[(0,1,1,16,36,0),(1,16,1,8,36,0),(1,8,1,4,36,0),(1,4,1,2,35,0),(1,2,1,1,33,2),(1,1,2,1,29,2),(2,1,21973,10000,29,2)]),(false,21973,10000,[(0,1,1,16,37,0),(1,16,1,8,37,0),(1,8,1,4,37,0),(1,4,1,2,36,0),(1,2,1,1,34,2),(1,1,2,1,30,2),(2,1,21973,10000,30,2)]),(true,1725,1024,[(0,1,1,16,38,0),(1,16,1,8,38,0),(1,8,1,4,38,0),(1,4,1,2,37,0),(1,2,1,1,35,2),(1,1,1725,1024,32,2)]),(true,429,256,[(0,1,1,16,39,0),(1,16,1,8,39,0),(1,8,1,4,38,0),(1,4,1,2,37,0),(1,2,1,1,35,2),(1,1,429,256,33,2)]),(true,819,512,[(0,1,1,16,40,0),(1,16,1,8,39,0),(1,8,1,4,38,0),(1,4,1,2,37,0),(1,2,1,1,36,2),(1,1,819,512,33,2)]),(true,1605,1024,[(0,1,1,16,40,0),(1,16,1,8,39,0),(1,8,1,4,38,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,1605,1024,34,2)]),(true,1589,1024,[(0,1,1,16,40,0),(1,16,1,8,39,0),(1,8,1,4,39,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,1589,1024,34,2)]),(true,789,512,[(0,1,1,16,40,0),(1,16,1,8,40,0),(1,8,1,4,39,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,789,512,34,2)]),(true,1573,1024,[(0,1,1,16,41,0),(1,16,1,8,40,0),(1,8,1,4,39,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,1573,1024,34,2)]),(true,1573,1024,[(0,1,1,16,41,0),(1,16,1,8,40,0),(1,8,1,4,39,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,1573,1024,34,2)]),(true,787,512,[(0,1,1,16,41,0),(1,16,1,8,40,0),(1,8,1,4,39,0),(1,4,1,2,38,0),(1,2,1,1,36,2),(1,1,787,512,34,2)])] }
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
theorem m1q : G.m1 = 260 := rfl
theorem m2q : G.m2 = 290 := rfl
end M260_290
theorem leaf (m : ℕ) (hm : 192 ≤ m) (hm' : m ≤ 290) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hτ : b - a < 2 * Real.log 3)
    (hout : (2 / 3 : ℝ) * ((13 / 25 : ℝ) * (m : ℝ)) ^ (1 / 4 : ℝ) ≤ (m : ℝ) / Real.sinh (b / 2)) : H4C m a b := by
  rcases Nat.lt_or_ge m 211 with h0 | h0
  · exact group_H4L M192_210.G M192_210.ok M192_210.lf m (by rw [M192_210.m1q]; omega) (by rw [M192_210.m2q]; omega) a b ha hab hτ hout
  rcases Nat.lt_or_ge m 239 with h1 | h1
  · exact group_H4L M211_238.G M211_238.ok M211_238.lf m (by rw [M211_238.m1q]; omega) (by rw [M211_238.m2q]; omega) a b ha hab hτ hout
  rcases Nat.lt_or_ge m 260 with h2 | h2
  · exact group_H4L M239_259.G M239_259.ok M239_259.lf m (by rw [M239_259.m1q]; omega) (by rw [M239_259.m2q]; omega) a b ha hab hτ hout
  exact group_H4L M260_290.G M260_290.ok M260_290.lf m (by rw [M260_290.m1q]; omega) (by rw [M260_290.m2q]; omega) a b ha hab hτ hout
end WDHPC5

theorem OMA.solution : OMA.R_mo_234062_R2_H3_R1_H4_R1_H2_R1_H3_R1.H3 := fun m hm hm' a b ha hab hτ hout =>
  WDHPC5.H4_of_C m a b (WDHPC5.leaf m hm hm' a b ha hab hτ hout)
