import OMAReductions.R_mo_264127_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1
import Mathlib
open scoped BigOperators
namespace OMA.H4E6
noncomputable def srR (A e : ℝ) : ℝ :=
 if A+e=0 then 0 else A*e*(A ^ 2+3*A*e+e ^ 2) / (A+e) ^ 3
noncomputable def dRdA (A e : ℝ) : ℝ := e ^ 3*(4*A+e) / (A+e) ^ 4
noncomputable def dRde (A e : ℝ) : ℝ := A ^ 3*(4*e+A) / (A+e) ^ 4
noncomputable def srHY (ys a0 ae : ℝ) : ℝ :=
 let A := 5*a0 / (5+ys)
 let β := 16*ys / (16*ys+1)
 (1 - β)*min A ae+β*srR A ae
noncomputable def srHDef (d k a1 a0 ae : ℕ) : ℝ :=
 if a1≤ d - k then min (a0 : ℝ) ae else
  let ys := ((a1 : ℝ) - ↑(d - k)) / (↑(d - 2)*↑(d - k))
  let A := 5*(a0 : ℝ) / (5+ys);let β := 16*ys / (16*ys+1)
  let R := if A+ae=0 then 0 else A*ae*(A ^ 2+3*A*ae+(ae : ℝ) ^ 2) / (A+ae) ^ 3
  (1 - β)*min A ae+β*R
noncomputable def thDef (d k a1 a0 ae : ℕ) : ℝ :=
 if k≤ d - 2 then (((a1 : ℝ)+srHDef d k a1 a0 ae) / ↑(d - k) - k) / ↑(d - 1 - k) else 0
noncomputable def xVDef (d k : ℕ) (θ : ℝ) : ℝ := (k : ℝ)+θ*((d : ℝ) - 1 - k)
noncomputable def cwY (z A0 e : ℝ) : ℝ :=
 let c := 5 / (5+z)
 let β := 16*z / (16*z+1)
 (1 - c)+β*(c*(1 - dRdA A0 e)+dRde A0 e)
def ValidAlpha (d m r1 r0 e : ℕ) (α : ℝ) : Prop := 0≤ α∧∀ (a du w : Fin (d - m)→ ℕ),(∑ r,a r=r1)→ (∑ r,w r=e)→ (∀ r,a r+du r+w r≤ d - 1∧du r≤ d - m - 1∧r1 - a r+du r+(e - w r)≤ (d - 1)*(d - m - 1))→ -α≤ ∑ r,(a r : ℝ)*(thDef d m r1 r0 e - thDef d (m+1) (r1 - a r+du r) (r0+w r) (e - w r))
def H4Primal (d m r1 r0 e : ℕ) (α : ℝ) : Prop := ∀ c,c≤ d - m∧c≤ d - 1∧c≤ e →
 let θ0 := thDef d m r1 r0 e
 let θW := thDef d m (r1+c) (r0+d - 2 - c) (e - c)
 let H0 := srHDef d m r1 r0 e
 let μ0 := ↑(d - m)*xVDef d m θ0
 let μW := ↑(d - m)*xVDef d m θW
 let x1 := xVDef d (m+1) θ0
 let C1 := (↑(d - (m+1)) : ℝ)*↑(d - 1 - (m+1))
 let B1 := ∑ j ∈ Finset.Ico (m+1) (d - 1),↑(d - 1 - j) / (xVDef d j θ0*(xVDef d j θ0 - 1))
 let P1 := ∏ j ∈ Finset.Ico (m+1) (d - 1),xVDef d j (max θ0 θW)*(xVDef d j θ0 - 1) / (xVDef d j θ0*(xVDef d j (max θ0 θW) - 1))
 let Q0 := H0*↑(d - m) - (r0 - H0)*max 0 (μW - μ0) / (xVDef d m θ0 - 1) - r0*max μ0 μW*(1 - P1)
 let Mlin := max 0 (max μ0 μW - ↑(d - (m+1))*x1 - 1)*B1+C1 / x1
 let Mc := ↑(d - (m+1))*xVDef d (m+2) θ0*∑ j ∈ Finset.Ico (m+2) (d - 1),↑(d - 1 - j) / (xVDef d j θ0*(xVDef d j θ0 - 1))
 α*(Mlin+(1 - 1 / x1)*Mc)≤ Q0∧α*(Mlin+Mc)≤ H0+Q0
noncomputable def om4_v (v : ℝ) : ℝ := v ^ 2*(v+2) / (v+1) ^ 3
noncomputable def omdA4_v (v : ℝ) : ℝ := v ^ 2*(v ^ 2+4*v+6) / (v+1) ^ 4
noncomputable def de4_v (v : ℝ) : ℝ := v ^ 3*(v+4) / (v+1) ^ 4
noncomputable def dA4_v (v : ℝ) : ℝ := (4*v+1) / (v+1) ^ 4
def letN (v : Nat) (k : Nat→ Bool) : Bool :=
 match v with | 0 => k 0 | n+1 => k (Nat.add n 1)
noncomputable def toR (n : Nat) : ℝ := (n : ℝ) / (65536 : ℝ)
private noncomputable def hFun (x : ℝ) : ℝ := Real.log (1 / x) / (1 - x)
private noncomputable def Phi0 (x : ℝ) : ℝ := 1 / (1 - x) - x * Real.log (1 / x) / (1 - x) ^ 2
private noncomputable def FExp (y : ℝ) : ℝ := hFun (Real.exp (-y))
private noncomputable def fExp (y : ℝ) : ℝ := Phi0 (Real.exp (-y))
inductive VRow | mk (r0 r1 r2 r3 r4 r5 r6 : Nat)
inductive VTable | mk (vL vR omL omR omdAL omdAR deL deR dAL dAR : Nat) (rows : List VRow)
def S : Nat := 65536
def LOG2_LO : Nat := 45425
def INV7 : Nat := 9363
def XCUT : Nat := 64
def letNN (v : Nat) (k : Nat → Nat) : Nat := match v with | 0 => k 0 | n + 1 => k (Nat.add n 1)
def nmin (a b : Nat) : Nat := match Nat.ble a b with | true => a | false => b
def nmax (a b : Nat) : Nat := match Nat.ble a b with | true => b | false => a
def nlt (a b : Nat) : Bool := Nat.ble (Nat.add a 1) b
def ngt (a b : Nat) : Bool := Nat.ble (Nat.add b 1) a
def band (a b : Bool) : Bool := match a with | true => b | false => false
def fmulLo (a b : Nat) : Nat := Nat.div (Nat.mul a b) 65536
def fmulHi (a b : Nat) : Nat := Nat.div (Nat.add 65535 (Nat.mul a b)) 65536
def fdivLo (a b : Nat) : Nat := Nat.div (Nat.mul 65536 a) b
def fdivHi (a b : Nat) : Nat := Nat.div (Nat.sub (Nat.add (Nat.mul 65536 a) b) 1) b
def bor (a b : Bool) : Bool := match a with | true => true | false => b
def mulDivHi (a b c : Nat) : Nat := match c with | 0 => 0 | n + 1 => Nat.div (Nat.add (Nat.mul a b) n) (Nat.succ n)
def IsTrue : Bool → Prop | true => True | false => False
instance instDecIsTrue : (b : Bool) → Decidable (IsTrue b)
  | true => isTrue trivial | false => isFalse id
def isqrtFast (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | _ =>
    letNN (match Nat.ble 65536 n with | true => 256 | false => match Nat.ble 256 n with | true => 16 | false => 1) fun x0 =>
    letNN (match Nat.ble (Nat.mul 256 (Nat.mul x0 x0)) n with | true => Nat.mul x0 16 | false => x0) fun x1 =>
    letNN (match Nat.ble (Nat.mul 16 (Nat.mul x1 x1)) n with | true => Nat.mul x1 4 | false => x1) fun x2 =>
    letNN (match Nat.ble (Nat.mul 4 (Nat.mul x2 x2)) n with | true => Nat.mul x2 2 | false => x2) fun x3 =>
    letNN (Nat.div (Nat.add x3 (Nat.div n x3)) 2) fun y1 =>
    letNN (Nat.div (Nat.add y1 (Nat.div n y1)) 2) fun y2 =>
    letNN (Nat.div (Nat.add y2 (Nat.div n y2)) 2) fun y3 =>
    letNN (Nat.div (Nat.add y3 (Nat.div n y3)) 2) fun y4 =>
    match Nat.ble (Nat.mul y4 y4) n with
    | true => y4
    | false =>
      letNN (Nat.sub y4 1) fun y5 =>
      match Nat.ble (Nat.mul y5 y5) n with | true => y5 | false => 0
def logLoFast (x : Nat) : Nat :=
  match Nat.ble x 65536 with
  | true => 0
  | false =>
    letNN (match Nat.ble 16777216 x with | true => 8 | false => 0) fun k0 =>
    letNN (match Nat.ble 16777216 x with | true => Nat.div x 256 | false => x) fun m0 =>
    letNN (match Nat.ble 16777216 m0 with | true => Nat.add k0 8 | false => k0) fun k1 =>
    letNN (match Nat.ble 16777216 m0 with | true => Nat.div m0 256 | false => m0) fun m1 =>
    letNN (match Nat.ble 1048576 m1 with | true => Nat.add k1 4 | false => k1) fun k2 =>
    letNN (match Nat.ble 1048576 m1 with | true => Nat.div m1 16 | false => m1) fun m2 =>
    letNN (match Nat.ble 262144 m2 with | true => Nat.add k2 2 | false => k2) fun k3 =>
    letNN (match Nat.ble 262144 m2 with | true => Nat.div m2 4 | false => m2) fun m3 =>
    letNN (match Nat.ble 131072 m3 with | true => Nat.add k3 1 | false => k3) fun k4 =>
    letNN (match Nat.ble 131072 m3 with | true => Nat.div m3 2 | false => m3) fun m4 =>
    letNN (fdivLo (Nat.sub m4 65536) (Nat.add m4 65536)) fun t =>
    letNN (fmulLo t t) fun t2 =>
    Nat.add (Nat.mul k4 45425) (fdivLo (Nat.mul 6 t) (Nat.sub 196608 t2))
def phi0Hi (x_lo : Nat) : Nat :=
  match x_lo with
  | 0 => 65536
  | _ =>
    match Nat.ble 65536 x_lo with
    | true => 32768
    | false =>
      let cap := fdivHi 65536 (Nat.add 65536 x_lo)
      let omx := Nat.sub 65536 x_lo
      match Nat.ble omx 512 with
      | true => cap
      | false =>
        let t1 := fdivHi 65536 omx
        let lg := logLoFast (fdivLo 65536 x_lo)
        let t2 := fdivLo (fmulLo x_lo lg) (fmulHi omx omx)
        nmin cap (Nat.sub t1 t2)
def invPhi0Lo (x_lo : Nat) : Nat :=
  let p := phi0Hi x_lo; match p with | 0 => 65536 | _ => fdivLo 65536 p
def betaLo (yL : Nat) : Nat := let z := Nat.mul 16 yL; fdivLo z (Nat.add 65536 z)
def betaHi (yR : Nat) : Nat := let z := Nat.mul 16 yR; fdivHi z (Nat.add 65536 z)
def c5Lo (yR : Nat) : Nat := fdivLo 327680 (Nat.add 327680 yR)
def c5Hi (yL : Nat) : Nat := fdivHi 327680 (Nat.add 327680 yL)
inductive Cand | mk (Ap0 An0 Ap1 An1 Ap2 Ap4 An4 An5 An6 : Nat)
inductive OCandPair | none | some (lo hi : Cand)
inductive SecBox
  | none
  | s0
  | p1 (s1_hi c1_lo lp0 ln0 lom lde : Nat)
  | p2 (s2_hi c2_lo lp0 ln0 lom lde : Nat)
  | lc4 (lc pen1_c pen2 : Nat)
inductive CandBox
  | none
  | lq (g_c0 g_om g_omdA k_quad : Nat) (sb : SecBox)
  | q7 (Ly_w exM den8 : Nat)
  | a1 (M0t_hi : Nat)
inductive DmuEp | mk (dc0 dn0 dpom dpomdA dnomdA dnde dpinvv : Nat)
inductive T3Opt | mk (sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 : Nat)
inductive ScaledEp | mk (ec0 en0 ep1 ep2 en2 en3 ep4 : Nat)
inductive DmuBox | mk (tau_max mvtA1_hi mvtE1_hi gW1_lo dmuD_hi_box : Nat) (can_U2 : Bool)
                      (u2_eps ep_tan_box : List DmuEp)
def fN (v : Nat) (k : Nat → Bool) : Bool := match v with | 0 => k 0 | n + 1 => k (Nat.add n 1)
def fCand (v : Nat) (k : Nat → Cand) : Cand := match v with | 0 => k 0 | n + 1 => k (Nat.add n 1)
def fT3 (v : Nat) (k : Nat → T3Opt) : T3Opt := match v with | 0 => k 0 | n + 1 => k (Nat.add n 1)
def fT3B (b : Bool) (k : Bool → T3Opt) : T3Opt := match b with | false => k false | true => k true
def fU2 (v : Nat) (k : Nat → List DmuEp × Nat) : List DmuEp × Nat := match v with | 0 => k 0 | n + 1 => k (Nat.add n 1)
def fU2P (p : DmuEp × Nat) (k : DmuEp × Nat → List DmuEp × Nat) : List DmuEp × Nat := match p with | (a, b) => k (a, b)
def fDE (v : Nat) (k : Nat → DmuEp) : DmuEp := match v with | 0 => k 0 | n + 1 => k (Nat.add n 1)
def fSB (v : Nat) (k : Nat → SecBox) : SecBox := match v with | 0 => k 0 | n + 1 => k (Nat.add n 1)
def fCB (v : Nat) (k : Nat → CandBox) : CandBox := match v with | 0 => k 0 | n + 1 => k (Nat.add n 1)
def fDmu (v : Nat) (k : Nat → DmuBox) : DmuBox := match v with | 0 => k 0 | n + 1 => k (Nat.add n 1)
def fDmuB (b : Bool) (k : Bool → DmuBox) : DmuBox := match b with | false => k false | true => k true
def fDmuP (p : List DmuEp × Nat) (k : List DmuEp × Nat → DmuBox) : DmuBox := match p with | (a, b) => k (a, b)
def mkON (v : Nat) : Option Nat := match v with | 0 => Option.some 0 | n + 1 => Option.some (Nat.add n 1)
def mkON2 (a b : Nat) : Option (Nat × Nat) := match a with | 0 => (match b with | 0 => Option.some (0, 0) | m + 1 => Option.some (0, Nat.add m 1)) | n + 1 => (match b with | 0 => Option.some (Nat.add n 1, 0) | m + 1 => Option.some (Nat.add n 1, Nat.add m 1))
def mkDE (a0 a1 a2 a3 a4 a5 a6 : Nat) : DmuEp :=
  fDE a0 fun v0 => fDE a1 fun v1 => fDE a2 fun v2 => fDE a3 fun v3 =>
  fDE a4 fun v4 => fDE a5 fun v5 => fDE a6 fun v6 => DmuEp.mk v0 v1 v2 v3 v4 v5 v6
def mkT3 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Nat) : T3Opt :=
  fT3 a0 fun v0 => fT3 a1 fun v1 => fT3 a2 fun v2 => fT3 a3 fun v3 =>
  fT3 a4 fun v4 => fT3 a5 fun v5 => fT3 a6 fun v6 => fT3 a7 fun v7 =>
  fT3 a8 fun v8 => fT3 a9 fun v9 => T3Opt.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
def mkDmuBox (a0 a1 a2 a3 a4 : Nat) (cu : Bool) (u2 tan : List DmuEp) : DmuBox :=
  fDmu a0 fun v0 => fDmu a1 fun v1 => fDmu a2 fun v2 => fDmu a3 fun v3 => fDmu a4 fun v4 =>
  DmuBox.mk v0 v1 v2 v3 v4 cu u2 tan
def mkSBp1 (a0 a1 a2 a3 a4 a5 : Nat) : SecBox :=
  fSB a0 fun v0 => fSB a1 fun v1 => fSB a2 fun v2 => fSB a3 fun v3 => fSB a4 fun v4 => fSB a5 fun v5 => SecBox.p1 v0 v1 v2 v3 v4 v5
def mkSBp2 (a0 a1 a2 a3 a4 a5 : Nat) : SecBox :=
  fSB a0 fun v0 => fSB a1 fun v1 => fSB a2 fun v2 => fSB a3 fun v3 => fSB a4 fun v4 => fSB a5 fun v5 => SecBox.p2 v0 v1 v2 v3 v4 v5
def mkSBlc4 (a0 a1 a2 : Nat) : SecBox :=
  fSB a0 fun v0 => fSB a1 fun v1 => fSB a2 fun v2 => SecBox.lc4 v0 v1 v2
def mkCBlq (a0 a1 a2 a3 : Nat) (sb : SecBox) : CandBox :=
  fCB a0 fun v0 => fCB a1 fun v1 => fCB a2 fun v2 => fCB a3 fun v3 => CandBox.lq v0 v1 v2 v3 sb
def mkCBq7 (a0 a1 a2 : Nat) : CandBox :=
  fCB a0 fun v0 => fCB a1 fun v1 => fCB a2 fun v2 => CandBox.q7 v0 v1 v2
def mkCBa1 (a0 : Nat) : CandBox := fCB a0 fun v0 => CandBox.a1 v0
def mkCand (a0 b0 a1 b1 a2 a4 b4 b5 b6 : Nat) : Cand :=
  fCand a0 fun v0 => fCand b0 fun v1 => fCand a1 fun v2 => fCand b1 fun v3 =>
  fCand a2 fun v4 => fCand a4 fun v5 => fCand b4 fun v6 => fCand b5 fun v7 =>
  fCand b6 fun v8 => Cand.mk v0 v1 v2 v3 v4 v5 v6 v7 v8
def mobiusMcHiCore (wL wR sL sR f1L d_f1L g : Nat) : Option Nat :=
  match Nat.ble 65536 g with
  | true => (Option.none : Option Nat)
  | false =>
    let g5 := Nat.mul 5 g
    let pAL := match Nat.ble g5 196608 with
      | true => Nat.add g (fmulLo (Nat.div (Nat.sub 196608 g5) 2) wL)
      | false => Nat.sub g (fmulHi (Nat.div (Nat.add (Nat.sub g5 196608) 1) 2) wL)
    let pAR := match Nat.ble g5 196608 with
      | true => Nat.add g (fmulLo (Nat.div (Nat.sub 196608 g5) 2) wR)
      | false => Nat.sub g (fmulHi (Nat.div (Nat.add (Nat.sub g5 196608) 1) 2) wR)
    let sl1g := fmulLo sL (Nat.sub 65536 g)
    let bBp := Nat.add sl1g 98304
    let bBn := Nat.add (Nat.div (Nat.add g5 1) 2) (fmulHi (Nat.div (Nat.add (Nat.mul 5 sl1g) 1) 2) wR)
    let pBL := match Nat.ble bBn bBp with
      | true => Nat.add g (fmulLo (Nat.sub bBp bBn) wL)
      | false => Nat.sub g (fmulHi (Nat.sub bBn bBp) wL)
    let pBR := match Nat.ble bBn bBp with
      | true => Nat.add g (fmulLo (Nat.sub bBp bBn) wR)
      | false => Nat.sub g (fmulHi (Nat.sub bBn bBp) wR)
    match bor (bor (Nat.beq pAL 0) (Nat.beq pAR 0)) (bor (Nat.beq pBL 0) (Nat.beq pBR 0)) with
    | true => (Option.none : Option Nat)
    | false =>
      let sqL := isqrtFast (Nat.mul pAL pBL)
      let sqR := isqrtFast (Nat.mul pAR pBR)
      match bor (Nat.beq sqL 0) (Nat.beq sqR 0) with
      | true => (Option.none : Option Nat)
      | false =>
        let phi := phi0Hi (nmin 65535 (fdivLo sqL (Nat.sub 65536 wL)))
        let posm := Nat.add 131072 (fmulHi sR (Nat.sub 65536 g))
        let negm := Nat.mul 3 g
        let M0 := Nat.sub (match Nat.ble negm posm with
          | true => Nat.add g (fmulHi (Nat.sub posm negm) wL)
          | false => Nat.sub g (fmulLo (Nat.sub negm posm) wL))
          (Nat.mul 3 (fmulLo sl1g (fmulLo wL wL)))
        let MR := Nat.sub (match Nat.ble negm posm with
          | true => Nat.add g (fmulHi (Nat.sub posm negm) wR)
          | false => Nat.sub g (fmulLo (Nat.sub negm posm) wR))
          (Nat.mul 3 (fmulLo sl1g (fmulLo wL (Nat.sub (Nat.mul 2 wR) wL))))
        let E0 := fmulLo sqL f1L
        let ER := Nat.add (fmulLo sqR f1L) (fmulLo (nmin sqL sqR) (fmulLo d_f1L (Nat.sub wR wL)))
        match bor (Nat.beq E0 0) (Nat.beq ER 0) with
        | true => (Option.none : Option Nat)
        | false => let r := fmulHi phi (nmax (fdivHi M0 E0) (fdivHi MR ER)); mkON r
def mobiusExcHi (wR pL pR gL xL xR t_top a0 ch ce : Nat) : Option Nat :=
  let exc_arg := Nat.sub (Nat.add (Nat.mul 2 xR) t_top) (Nat.add 65536 pL)
  match exc_arg with
  | 0 => Option.some 0
  | _ =>
    match bor (Nat.ble 65536 (Nat.mul 2 wR)) (Nat.ble 65536 pR) with
    | true => (Option.none : Option Nat)
    | false =>
      let A0_lo := Nat.add gL (fmulLo (Nat.sub 65536 gL) a0)
      let B0_lo := Nat.add xL (fmulLo (Nat.sub 65536 xL) a0)
      let gm0 := nmin 65535 (isqrtFast (Nat.mul A0_lo B0_lo))
      match gm0 with
      | 0 => (Option.none : Option Nat)
      | _ =>
        let den := fmulLo (Nat.sub 65536 pR) gm0
        match den with
        | 0 => (Option.none : Option Nat)
        | _ =>
          let ib1 := fdivHi (fmulHi (fmulHi ch ch) (phi0Hi gm0)) den
          let r := fmulHi (fmulHi exc_arg ce) ib1; mkON r
def mobiusXw1Hi (wR pR gL xL xR t_top a0 ch : Nat) : Option Nat :=
  match Nat.ble 65536 pR with
  | true => (Option.none : Option Nat)
  | false =>
    let A0_lo := Nat.add gL (fmulLo (Nat.sub 65536 gL) a0)
    let B0_lo := Nat.add xL (fmulLo (Nat.sub 65536 xL) a0)
    let gm0 := nmin 65535 (isqrtFast (Nat.mul A0_lo B0_lo))
    match gm0 with
    | 0 => (Option.none : Option Nat)
    | _ =>
      let den := fmulLo (Nat.sub 65536 pR) gm0
      match den with
      | 0 => (Option.none : Option Nat)
      | _ =>
        let XW_hi := nmin 65536 (Nat.add xR (fmulHi wR t_top))
        let r := fmulHi XW_hi (fdivHi (fmulHi (fmulHi ch ch) (phi0Hi gm0)) den); mkON r
def mobiusT3AtGe (wL wR sL sR g_e gR f0L d_f0L invP t_top : Nat) : Option Nat :=
  let g3 := Nat.mul 3 g_e
  let pAL := match Nat.ble g3 65536 with
    | true => Nat.add g_e (fmulLo (Nat.div (Nat.sub 65536 g3) 2) wL)
    | false => Nat.sub g_e (fmulHi (Nat.div (Nat.add (Nat.sub g3 65536) 1) 2) wL)
  let pAR := match Nat.ble g3 65536 with
    | true => Nat.add g_e (fmulLo (Nat.div (Nat.sub 65536 g3) 2) wR)
    | false => Nat.sub g_e (fmulHi (Nat.div (Nat.add (Nat.sub g3 65536) 1) 2) wR)
  let c_lo := Nat.add (fmulLo sL (Nat.sub 65536 g_e)) t_top
  let XW_lo_ge := Nat.add g_e (fmulLo c_lo wL)
  let c_hi_gR := Nat.add (fmulHi sR (Nat.sub 65536 gR)) t_top
  let XW_gR_L := Nat.add gR (fmulHi c_hi_gR wL)
  let XW_ge_R := Nat.add g_e (fmulLo c_lo wR)
  let XW_gR_R := Nat.add gR (fmulHi c_hi_gR wR)
  let r_xw := match band (ngt XW_gR_L 0) (ngt XW_gR_R 0) with
    | true => nmin 65536 (nmin (fdivLo XW_lo_ge XW_gR_L) (fdivLo XW_ge_R XW_gR_R))
    | false => 0
  let bBp := Nat.add c_lo (Nat.div r_xw 2)
  let bBn := Nat.add (Nat.div (Nat.add g3 1) 2) (fmulHi (Nat.div (Nat.add (Nat.mul 3 c_lo) 1) 2) wR)
  let pBL := match Nat.ble bBn bBp with
    | true => Nat.add g_e (fmulLo (Nat.sub bBp bBn) wL)
    | false => Nat.sub g_e (fmulHi (Nat.sub bBn bBp) wL)
  let pBR := match Nat.ble bBn bBp with
    | true => Nat.add g_e (fmulLo (Nat.sub bBp bBn) wR)
    | false => Nat.sub g_e (fmulHi (Nat.sub bBn bBp) wR)
  match bor (bor (Nat.beq pAL 0) (Nat.beq pAR 0)) (bor (Nat.beq pBL 0) (Nat.beq pBR 0)) with
  | true => (Option.none : Option Nat)
  | false =>
    let sqL := isqrtFast (Nat.mul pAL pBL)
    let sqR := isqrtFast (Nat.mul pAR pBR)
    match bor (Nat.beq sqL 0) (Nat.beq sqR 0) with
    | true => (Option.none : Option Nat)
    | false =>
      let c_hi := Nat.add (fmulHi sR (Nat.sub 65536 g_e)) t_top
      let N0 := fmulHi (Nat.sub 65536 wL) (Nat.add g_e (fmulHi c_hi wL))
      let c1m2 := fmulHi c_hi (Nat.sub 65536 (Nat.mul 2 wL))
      let dw := Nat.sub wR wL
      let NR := match Nat.ble g_e c1m2 with
        | true => Nat.add N0 (fmulHi (Nat.sub c1m2 g_e) dw)
        | false => Nat.sub N0 (fmulLo (Nat.sub g_e c1m2) dw)
      let dfac := Nat.div (fmulLo (fmulLo (Nat.sub 65536 wR) (fmulLo sL t_top)) r_xw) 2
      let D0 := Nat.add (fmulLo (fmulLo sqL f0L) invP) (fmulLo dfac wL)
      let DR := Nat.add (Nat.add (fmulLo (fmulLo sqR f0L) invP) (fmulLo (fmulLo (nmin sqL sqR) (fmulLo d_f0L dw)) invP)) (fmulLo dfac wR)
      match bor (Nat.beq D0 0) (Nat.beq DR 0) with
      | true => (Option.none : Option Nat)
      | false => let r := nmax (fdivHi N0 D0) (fdivHi NR DR); mkON r
def mobiusT3Hi (wL wR sL sR gL gR t_top r0A_hi : Nat) : Option Nat :=
  match bor (bor (Nat.ble 65536 (Nat.mul 3 wR)) (Nat.ble 65536 gR)) (ngt gL gR) with
  | true => (Option.none : Option Nat)
  | false =>
    match t_top with
    | 0 => Option.some 0
    | _ =>
      let d0L := Nat.sub 65536 (Nat.div (Nat.mul 3 wL) 2)
      match d0L with
      | 0 => (Option.none : Option Nat)
      | _ =>
        let a0L := Nat.div (fdivLo wL (Nat.sub 65536 wL)) 2
        let A0_lo := Nat.add gL (fmulLo (Nat.sub 65536 gL) a0L)
        let XW_lo_box := Nat.add gL (fmulLo (Nat.add (fmulLo sL (Nat.sub 65536 gL)) t_top) wL)
        let B0_lo := Nat.add XW_lo_box (fmulLo (Nat.sub 65536 XW_lo_box) a0L)
        let gm_lo := nmin 65535 (isqrtFast (Nat.mul A0_lo B0_lo))
        let XW_hi_raw := Nat.add gR (fmulHi (Nat.add (fmulHi sR (Nat.sub 65536 gR)) t_top) wR)
        match bor (bor (Nat.beq gm_lo 0) (Nat.beq XW_hi_raw 0)) (Nat.ble 65536 XW_hi_raw) with
        | true => (Option.none : Option Nat)
        | false =>
          let d0sq := fmulHi d0L d0L
          let f0L := fdivLo (fmulLo (Nat.sub 65536 wL) (Nat.sub 65536 (fmulHi sR wL))) d0sq
          let df0n := Nat.sub (Nat.sub 131072 sR) (fmulHi (Nat.div (Nat.add (Nat.sub 196608 sR) 1) 2) wL)
          let d0cu := fmulHi d0sq d0L
          let d_f0L := match d0cu with | 0 => 0 | _ => fdivLo df0n d0cu
          let invP := invPhi0Lo gm_lo
          match mobiusT3AtGe wL wR sL sR gL gR f0L d_f0L invP t_top with
          | Option.none => (Option.none : Option Nat)
          | Option.some r1 =>
            match band (ngt gR gL) (nlt (fmulLo (Nat.sub 65536 (Nat.div (Nat.add (Nat.mul 3 wR) 1) 2)) (Nat.add sL t_top)) 65536) with
            | false => let res := fmulHi r0A_hi (fmulHi t_top r1); mkON res
            | true =>
              match mobiusT3AtGe wL wR sL sR gR gR f0L d_f0L invP t_top with
              | Option.none => (Option.none : Option Nat)
              | Option.some r2 => let res := fmulHi r0A_hi (fmulHi t_top (nmax r1 r2)); mkON res
def rprodT3NegE (pL pR wL wR r_w_lo c_lo XW_lo dXW_hi X1_gap_lo Xbm1_gap_lo t_top t_pos_lo t_pos_hi K_T1_lo base_S2 : Nat) : Option Nat :=
  let om3wL := Nat.sub 65536 (Nat.mul 3 wL)
  let den_sp := fmulLo (Nat.sub 65536 (Nat.mul 2 wR)) Xbm1_gap_lo
  let e1_opt : Option Nat := match den_sp with
    | 0 => (Option.none : Option Nat)
    | _ =>
      let T1n_sp := fdivHi om3wL den_sp
      let pT3 := fmulHi pR T1n_sp
      match nlt pT3 65536 with
      | false => (Option.none : Option Nat)
      | true =>
        let extra_K := match ngt t_top t_pos_hi with
          | true => fmulLo (Nat.sub (fdivLo 65536 (Nat.sub 65536 wL)) t_top) K_T1_lo
          | false => 0
        let lhs1 := fmulLo (Nat.add base_S2 extra_K) (Nat.sub 65536 pT3)
        match Nat.ble T1n_sp lhs1 with
        | false => (Option.none : Option Nat)
        | true => let e1 := Nat.sub lhs1 T1n_sp; mkON e1
  let th_den := fmulHi (fdivHi om3wL (Nat.sub 65536 wR)) dXW_hi
  let th_lo := match th_den with | 0 => 65536 | _ => nmin 65536 (fdivLo pL th_den)
  let XW1g := Nat.add (fmulLo (Nat.sub 65536 r_w_lo) (Nat.sub XW_lo pR)) (fmulLo r_w_lo (Nat.sub 65536 pR))
  let XWbg := Nat.add (fmulLo (Nat.sub 65536 c_lo) (Nat.sub XW_lo pR)) (fmulLo c_lo (Nat.sub 65536 pR))
  let z1_lo := Nat.add (fmulLo (Nat.sub 65536 th_lo) X1_gap_lo) (fmulLo th_lo XW1g)
  let zbm1_lo := Nat.add (fmulLo (Nat.sub 65536 th_lo) Xbm1_gap_lo) (fmulLo th_lo XWbg)
  let den_dir := match band (ngt z1_lo 0) (ngt zbm1_lo 0) with
    | true => fmulLo z1_lo zbm1_lo
    | false => fmulLo X1_gap_lo Xbm1_gap_lo
  match den_dir with
  | 0 => e1_opt
  | _ =>
    let T1n_dir := fdivHi (fmulHi om3wL (Nat.sub t_top t_pos_lo)) den_dir
    let pT2 := fmulHi pR T1n_dir
    match nlt pT2 65536 with
    | false => e1_opt
    | true =>
      let lhs2 := fmulLo base_S2 (Nat.sub 65536 pT2)
      match Nat.ble T1n_dir lhs2 with
      | false => e1_opt
      | true =>
        let e2 := Nat.sub lhs2 T1n_dir
        match e1_opt with | Option.none => mkON e2 | Option.some e1 => let m := nmax e1 e2; mkON m
def rprodT3One (sL_r sR_r pL pR wL wR r_w_lo r_w_hi X0_lo X0_hi gap_lo gL_i t_top r0A_lo r0A_hi : Nat) : Option (Nat × Nat) :=
  let dXW_hi := fmulHi wR t_top
  let dXW_lo := fmulLo wL t_top
  let XW_hi := Nat.add X0_hi dXW_hi
  let XW_lo := Nat.add X0_lo dXW_lo
  match band (band (nlt XW_hi 65536) (nlt X0_hi 65536)) (nlt (Nat.mul 3 wR) 65536) with
  | false => (Option.none : Option (Nat × Nat))
  | true =>
    let X1_lo := Nat.add X0_lo (fmulLo r_w_lo (Nat.sub 65536 X0_lo))
    let X1_hi := nmin 65536 (Nat.add X0_hi (fmulHi r_w_hi (Nat.sub 65536 X0_hi)))
    let X1_gap_lo := Nat.add (fmulLo (Nat.sub 65536 r_w_lo) gap_lo) (fmulLo r_w_lo (Nat.sub 65536 pR))
    match band (ngt X1_lo 0) (ngt X1_gap_lo 0) with
    | false => (Option.none : Option (Nat × Nat))
    | true =>
      let t_pos_lo := fdivLo (Nat.sub 65536 X0_hi) (Nat.sub 65536 wL)
      let t_pos_hi := fdivHi (Nat.sub 65536 X0_lo) (Nat.sub 65536 wR)
      let ratio_XW_X1 := match Nat.ble t_top t_pos_lo with
        | true =>
          let dXW_lhi := fmulHi wL t_top
          let rd_lo := fdivHi (Nat.add X0_lo dXW_lhi) X1_lo
          let rd_hi := fdivHi (Nat.add X0_hi dXW_lhi) (Nat.add X0_hi (fmulLo r_w_lo (Nat.sub 65536 X0_hi)))
          nmin 65536 (nmax rd_lo rd_hi)
        | false =>
          let r_inc := Nat.add 65536 (mulDivHi wR (Nat.sub t_top t_pos_lo) (Nat.add X0_hi (fmulLo wR (Nat.sub 65536 X0_hi))))
          let r_w := nmax 65536 (fdivHi (fmulHi (Nat.sub 65536 wL) t_top) (Nat.sub 65536 X0_hi))
          nmin r_inc r_w
      let dh := Nat.sub (fdivHi (Nat.sub 65536 X0_lo) (Nat.sub 65536 wR)) sL_r
      let X1_gap_hi := nmin (Nat.sub X1_hi pL) (Nat.add X0_hi (fmulHi wR dh))
      let P_hi := Nat.div (Nat.add (Nat.add X1_gap_hi XW_hi) 1) 2
      let Q_hi := Nat.div (Nat.add (Nat.add (Nat.sub 65536 X0_lo) (Nat.sub 65536 XW_lo)) 1) 2
      match band (ngt P_hi 0) (ngt Q_hi 0) with
      | false => (Option.none : Option (Nat × Nat))
      | true =>
        let c_lo := Nat.sub 65536 r_w_hi
        let L1_hi := Nat.add P_hi (fmulHi r_w_hi Q_hi)
        let L1_s_lo := Nat.add P_hi (fmulLo r_w_hi Q_hi)
        let L2_s_lo := Nat.add P_hi (fmulLo c_lo Q_hi)
        let L2_s_hi := Nat.add P_hi (fmulHi c_lo Q_hi)
        let L2_hi := nmin 65536 (Nat.add P_hi (fmulHi (Nat.sub 65536 r_w_lo) Q_hi))
        match band (band (ngt L1_hi 0) (ngt L1_s_lo 0)) (ngt L2_s_lo L1_hi) with
        | false => (Option.none : Option (Nat × Nat))
        | true =>
          let lg_S2 := logLoFast (fdivLo L2_s_lo L1_hi)
          let pen_I := Nat.sub (fdivHi P_hi L1_s_lo) (fdivLo P_hi L2_s_hi)
          let I_lo := fdivLo (Nat.sub lg_S2 pen_I) (fmulHi Q_hi Q_hi)
          let err_S2 := match Nat.ble P_hi (fmulLo r_w_lo Q_hi) with
            | true => 0
            | false =>
              let ga_lo := fdivLo (fmulLo r_w_lo r_w_lo) (fmulHi L1_hi L1_hi)
              let d_pq := Nat.mul 4 (fmulLo P_hi Q_hi)
              let e1 := match d_pq with | 0 => I_lo | _ => Nat.sub (fdivHi r_w_hi d_pq) ga_lo
              let d_qq := Nat.mul 16 (fmulLo Q_hi Q_hi)
              let e2 := match d_qq with | 0 => I_lo | _ => fdivHi 65536 d_qq
              let em := nmin e1 e2
              match Nat.ble (fmulHi (Nat.sub 65536 r_w_lo) Q_hi) P_hi with
              | false => em
              | true =>
                let d_l2 := fmulLo L2_s_lo L2_s_lo
                match d_l2 with | 0 => em | _ => nmin em (Nat.sub (fdivHi (fmulHi r_w_hi (Nat.sub 65536 r_w_lo)) d_l2) ga_lo)
          let S2_lo := Nat.sub I_lo err_S2
          let K_T1_lo := fdivLo (Nat.sub 65536 (Nat.mul 3 wR)) (fmulHi L1_hi L2_hi)
          let Xbm1_gap_lo := Nat.add (fmulLo (Nat.sub 65536 c_lo) gap_lo) (fmulLo c_lo (Nat.sub 65536 pR))
          match Xbm1_gap_lo with
          | 0 => (Option.none : Option (Nat × Nat))
          | _ =>
            let base_S2 := fmulLo (fmulLo t_top (Nat.sub 65536 wR)) S2_lo
            let e_opt : Option Nat := match Nat.ble t_top t_pos_lo with
              | true => let e := Nat.add (fmulLo (Nat.sub t_pos_lo t_top) K_T1_lo) base_S2; mkON e
              | false => rprodT3NegE pL pR wL wR r_w_lo c_lo XW_lo dXW_hi X1_gap_lo Xbm1_gap_lo t_top t_pos_lo t_pos_hi K_T1_lo base_S2
            match e_opt with
            | Option.none => (Option.none : Option (Nat × Nat))
            | Option.some E_lo =>
              let omp0 := nmax (fdivLo X1_gap_lo (Nat.add pR X1_gap_lo)) 32768
              let ompX1_lo := match band (ngt wR 0) (ngt sR_r 0) with
                | false => omp0
                | true =>
                  let num_r := fmulLo (Nat.sub 65536 pR) (Nat.add (fdivLo gL_i wR) (fdivLo (Nat.sub 65536 gL_i) (Nat.sub 65536 wL)))
                  nmax omp0 (fdivLo num_r (Nat.add num_r sR_r))
              let xw_end_den := Nat.sub 65536 (Nat.add (fmulLo r_w_lo (Nat.sub 65536 XW_lo)) pL)
              let XW_end_lo := match xw_end_den with | 0 => XW_lo | _ => fdivLo XW_lo xw_end_den
              let end_den := Nat.sub 65536 (Nat.add (fmulLo r_w_lo (Nat.sub 65536 XW_hi)) pL)
              let end_lo := match end_den with | 0 => 65536 | _ => fdivLo 65536 end_den
              let XW_E_lo := fmulLo XW_lo E_lo
              let XW_comb_E := Nat.add (Nat.add XW_end_lo XW_E_lo) (fmulLo pL (fmulLo end_lo XW_E_lo))
              let sub_term := fmulLo ompX1_lo XW_comb_E
              let out := fmulHi r0A_hi (Nat.sub ratio_XW_X1 sub_term)
              let cad := match Nat.ble sub_term ratio_XW_X1 with
                | false => 0
                | true =>
                  let omwp_lo := Nat.sub 65536 (Nat.add r_w_hi pR)
                  let d_end_lo := match band (ngt end_den 0) (ngt xw_end_den 0) with
                    | true => fdivLo omwp_lo (fmulHi end_den xw_end_den)
                    | false => 0
                  let C_E := Nat.add d_end_lo (Nat.add E_lo (fmulLo pL (fmulLo end_lo E_lo)))
                  fmulLo r0A_lo (fmulLo ompX1_lo C_E)
              mkON2 out cad
def contT3St (pL pR wL wR r_w_hi xL xR t_top r0A_lo r0A_hi T3 : Nat) : Nat :=
  let XW_lo := nmin 65536 (Nat.add xL (fmulLo wL t_top))
  let XW_hi := nmin 65536 (Nat.add xR (fmulHi wR t_top))
  match band (nlt XW_hi 65536) (ngt XW_lo 0) with
  | false => 0
  | true =>
    let P1_lo := Nat.sub 65536 (mulDivHi pR (fdivHi T3 r0A_hi) XW_lo)
    let Ps_hi := Nat.div (Nat.add (Nat.add XW_hi (Nat.sub XW_hi pL)) 1) 2
    let Qs_hi := Nat.sub 65536 XW_lo
    let L1s_hi := Nat.add Ps_hi (fmulHi r_w_hi Qs_hi)
    let omh := Nat.sub 65536 r_w_hi
    let zs_lo := match L1s_hi with | 0 => 0 | _ => fdivLo (fmulLo Qs_hi omh) L1s_hi
    match band (ngt zs_lo 0) (ngt Qs_hi 0) with
    | false => 0
    | true =>
      let num := fdivLo (Nat.mul 3 (fmulLo zs_lo zs_lo)) (Nat.add 393216 (Nat.mul 4 zs_lo))
      let S_sum_lo := fdivLo (fmulLo (Nat.sub 65536 wR) num) (fmulHi Qs_hi Qs_hi)
      fmulLo (fmulLo r0A_lo XW_lo) (fmulLo P1_lo S_sum_lo)
def prepSecBox (sub : Nat) (vt : VTable) (z0_lo rh_lo K_sub : Nat) : SecBox :=
  match sub, K_sub with
  | 0, 0 => SecBox.s0
  | _, _ =>
    match vt with
    | VTable.mk _ _ _ _ omdAL omdAR deL deR _ _ _ =>
      fSB (c5Hi z0_lo) fun c0_hi =>
      fSB (c5Lo z0_lo) fun c0_lo =>
      fSB (betaLo z0_lo) fun bz_lo =>
      fSB (fmulLo rh_lo rh_lo) fun rh2 =>
      fSB (fmulLo rh2 rh_lo) fun rh3 =>
      fSB (Nat.sub 65536 c0_hi) fun lam_c0_raw =>
      fSB (fmulLo (fmulLo bz_lo c0_lo) rh2) fun lam_omdA =>
      fSB (fmulLo bz_lo rh3) fun lam_de =>
      fSB (Nat.add (Nat.add lam_c0_raw (fmulLo lam_omdA omdAL)) (fmulLo lam_de deL)) fun cw_raw_lo =>
      match Nat.ble K_sub cw_raw_lo with
      | false => SecBox.none
      | true =>
        match sub with
        | 0 => SecBox.s0
        | _ =>
          fSB (Nat.sub lam_c0_raw K_sub) fun lam_pos0 =>
          fSB (Nat.sub K_sub lam_c0_raw) fun lam_neg0 =>
          fSB (Nat.sub cw_raw_lo K_sub) fun lam_v_lo =>
          fSB (Nat.sub (Nat.add (Nat.add lam_pos0 (fmulHi lam_omdA omdAR)) (fmulHi lam_de deR)) lam_neg0) fun lam_v_hi =>
          match sub with
          | 1 => match band (band (ngt lam_v_hi 0) (nlt lam_v_hi 131072)) (Nat.ble lam_v_lo lam_v_hi) with
            | false => SecBox.none
            | true =>
              fSB (Nat.sub 524288 (Nat.mul 3 lam_v_lo)) fun dL =>
              fSB (Nat.sub 524288 (Nat.mul 3 lam_v_hi)) fun dH =>
              match band (ngt dL 0) (ngt dH 0) with
              | false => SecBox.none
              | true =>
                fSB (fmulLo dL dH) fun den_lo =>
                fSB (fmulHi dL dH) fun den_hi =>
                fSB (fmulLo lam_v_lo lam_v_hi) fun lh_lo =>
                match den_lo with
                | 0 => SecBox.none
                | _ =>
                  fSB (fdivHi (Nat.sub (Nat.mul 8 (Nat.add lam_v_lo lam_v_hi)) (Nat.mul 3 lh_lo)) den_lo) fun s1_hi =>
                  fSB (match den_hi with | 0 => 0 | _ => fdivLo (Nat.mul 8 lh_lo) den_hi) fun c1_lo =>
                  mkSBp1 s1_hi c1_lo lam_pos0 lam_neg0 lam_omdA lam_de
          | 2 => match band (band (ngt lam_v_hi 0) (nlt lam_v_hi 131072)) (Nat.ble lam_v_lo lam_v_hi) with
            | false => SecBox.none
            | true =>
              fSB (Nat.div (Nat.add (Nat.add lam_v_lo lam_v_hi) 7) 8) fun s2_hi =>
              fSB (Nat.div (fmulLo lam_v_lo lam_v_hi) 8) fun c2_lo =>
              mkSBp2 s2_hi c2_lo lam_pos0 lam_neg0 lam_omdA lam_de
          | _ => match lam_v_lo with
            | 0 => SecBox.none
            | _ =>
              fSB (nmin lam_v_lo 131071) fun lc =>
              fSB (fmulHi lc lc) fun lc2 =>
              fSB (fdivHi lc2 (Nat.sub 524288 (Nat.mul 3 lc))) fun pen1_c =>
              fSB (Nat.add (Nat.div lc2 8) 1) fun pen2 =>
              mkSBlc4 lc pen1_c pen2
def mkPairWith (blo bhi : Cand) (ap4l an4l an5l an6l ap4h an4h an5h an6h : Nat) : OCandPair :=
  match blo, bhi with
  | Cand.mk l0 l1 l2 l3 l4 _ _ _ _, Cand.mk h0 h1 h2 h3 h4 _ _ _ _ =>
    OCandPair.some (mkCand l0 l1 l2 l3 l4 ap4l an4l an5l an6l) (mkCand h0 h1 h2 h3 h4 ap4h an4h an5h an6h)
def applySecBox (sb : SecBox) (aD_lo aD_hi : Nat) (blo bhi : Cand) : OCandPair :=
  match sb with
  | SecBox.none => OCandPair.none
  | SecBox.s0 => OCandPair.some blo bhi
  | SecBox.p1 s1_hi c1_lo lp0 ln0 lom lde =>
    let th_lo := fmulHi s1_hi (Nat.sub 65536 aD_lo)
    let th_hi := fmulHi s1_hi (Nat.sub 65536 aD_hi)
    match band (Nat.ble th_lo aD_lo) (Nat.ble th_hi aD_hi) with
    | false => OCandPair.none
    | true =>
      let net_lo := Nat.sub aD_lo th_lo
      let net_hi := Nat.sub aD_hi th_hi
      mkPairWith blo bhi
        (fmulHi net_lo ln0) (Nat.add (fmulLo net_lo lp0) (fmulLo c1_lo (Nat.sub 65536 aD_lo))) (fmulLo net_lo lom) (fmulLo net_lo lde)
        (fmulHi net_hi ln0) (Nat.add (fmulLo net_hi lp0) (fmulLo c1_lo (Nat.sub 65536 aD_hi))) (fmulLo net_hi lom) (fmulLo net_hi lde)
  | SecBox.p2 s2_hi c2_lo lp0 ln0 lom lde =>
    match band (Nat.ble s2_hi aD_lo) (Nat.ble s2_hi aD_hi) with
    | false => OCandPair.none
    | true =>
      let net_lo := Nat.sub aD_lo s2_hi
      let net_hi := Nat.sub aD_hi s2_hi
      mkPairWith blo bhi
        (fmulHi net_lo ln0) (Nat.add (fmulLo net_lo lp0) c2_lo) (fmulLo net_lo lom) (fmulLo net_lo lde)
        (fmulHi net_hi ln0) (Nat.add (fmulLo net_hi lp0) c2_lo) (fmulLo net_hi lom) (fmulLo net_hi lde)
  | SecBox.lc4 lc pen1_c pen2 =>
    let p1_lo := fmulHi pen1_c (Nat.sub 65536 aD_lo)
    let p1_hi := fmulHi pen1_c (Nat.sub 65536 aD_hi)
    let use1 := Nat.ble p1_lo pen2
    let pen_lo := match use1 with | true => p1_lo | false => pen2
    let pen_hi := match use1 with | true => p1_hi | false => pen2
    match Nat.ble pen_lo (fmulLo lc aD_lo) with
    | false => OCandPair.none
    | true =>
      let gain_lo := Nat.sub (fmulLo lc aD_lo) pen_lo
      let gain_hi := Nat.sub (fmulLo lc aD_hi) pen_hi
      match bor (ngt gain_lo 0) (ngt gain_hi 0) with
      | false => OCandPair.none
      | true => mkPairWith blo bhi 0 gain_lo 0 0 0 gain_hi 0 0
def mkM0t (wL wR yL yR ylo_lo H0A_lo Ly_hi : Nat) : Nat :=
  let ysw := match ngt wL 0 with | true => nmin (fdivHi yR wL) (fdivHi (Nat.sub 65536 yL) (Nat.sub 65536 wR)) | false => fdivHi (Nat.sub 65536 yL) (Nat.sub 65536 wR)
  nmin (fmulHi Ly_hi ysw) (match ngt wL 0 with | true => fdivHi (Nat.sub (fdivHi (Nat.add 327680 yR) (Nat.add 327680 ylo_lo)) H0A_lo) wL | false => 6553600)
def _sbBr (sb : SecBox) (f : SecBox → CandBox) : CandBox := match sb with | SecBox.none => CandBox.none | s => f s
def prepCandBox (vt : VTable) (b_exact cid wL wR pL pR yL yR ylo_lo yhi_lo yhi_hi bhi_hi H0A_lo qR Ly_hi K_hi : Nat) : CandBox :=
  match vt with
  | VTable.mk _ _ omL omR omdAL omdAR deL _ _ _ _ =>
    let is_b5 := bor (Nat.beq b_exact 0) (Nat.ble 5 b_exact)
    match Nat.ble cid 3 with
    | true => match band is_b5 (nlt K_hi 65536) with
      | false => CandBox.none
      | true =>
        fCB (fmulLo (Nat.mul 4 (Nat.sub 131072 (Nat.mul 2 K_hi))) (fmulLo (fmulLo (Nat.sub 65536 wR) (Nat.sub 65536 wR)) (Nat.sub 65536 pR))) fun den_K3 =>
        match den_K3 with
        | 0 => CandBox.none
        | _ =>
          fCB (fdivLo (Nat.add 327680 yL) (Nat.add 327680 yhi_hi)) fun rh_lo =>
          _sbBr (prepSecBox cid vt ylo_lo rh_lo K_hi) fun sb =>
            fCB (fdivLo (Nat.sub 65536 yR) (Nat.sub 65536 wL)) fun fac_g =>
            fCB (fmulLo fac_g (fdivLo 65536 (Nat.add 327680 yhi_hi))) fun g_c0 =>
            fCB (fmulHi (fdivHi (Nat.sub 65536 yL) (Nat.sub 65536 wR)) (fdivHi bhi_hi (Nat.add 327680 yhi_lo))) fun g_omdA =>
            fCB (fmulLo fac_g (fdivLo 1048576 (fmulHi (Nat.add (Nat.mul 16 yR) 65536) (Nat.add (Nat.mul 16 yhi_hi) 65536)))) fun g_om =>
            fCB (fdivHi (fmulHi (Nat.mul 4 (fmulHi Ly_hi Ly_hi)) qR) den_K3) fun K3_fac =>
            mkCBlq g_c0 g_om g_omdA K3_fac sb
    | false => match Nat.beq cid 4 with
      | true =>
        let M0t_hi := mkM0t wL wR yL yR ylo_lo H0A_lo Ly_hi
        let exM := match ngt K_hi 131072 with | true => fmulHi (fdivHi (Nat.sub K_hi 131072) K_hi) (fmulHi M0t_hi (Nat.sub 65536 pL)) | false => 0
        let Ly_w := fdivHi Ly_hi (Nat.sub 65536 wR)
        let den8 := Nat.mul 8 (Nat.sub 65536 pR)
        mkCBq7 Ly_w exM den8
      | false => match Nat.ble cid 8 with
        | true => match nlt K_hi 131072 with
          | false => CandBox.none
          | true =>
            let den_K := fmulLo (Nat.mul 4 (Nat.sub 131072 K_hi)) (fmulLo (fmulLo (Nat.sub 65536 wR) (Nat.sub 65536 wR)) (Nat.sub 65536 pR))
            match den_K with
            | 0 => CandBox.none
            | _ =>
              _sbBr (prepSecBox (Nat.sub cid 5) vt ylo_lo 65536 0) fun sb =>
                let K_fac := fdivHi (fmulHi (fmulHi Ly_hi Ly_hi) qR) den_K
                mkCBlq 0 0 0 K_fac sb
        | false => match Nat.beq cid 9 with
          | false => mkCBa1 (mkM0t wL wR yL yR ylo_lo H0A_lo Ly_hi)
          | true =>
          fCB (fdivLo (Nat.add 327680 yL) (Nat.add 327680 yhi_hi)) fun rh_lo =>
          fCB (fmulLo rh_lo rh_lo) fun rh2 =>
          fCB (fmulLo rh2 rh_lo) fun rh3 =>
          fCB (Nat.add (fmulLo (fmulLo (c5Lo yhi_hi) rh2) omdAL) (fmulLo rh3 deL)) fun W =>
          fCB (Nat.add (fdivLo 65536 (Nat.add 327680 yR)) (fdivLo (Nat.mul 16 W) (Nat.add (Nat.mul 16 yR) 65536))) fun S_cw =>
          match band is_b5 (ngt S_cw 0) with
          | false => CandBox.none
          | true =>
            fCB (fdivHi K_hi S_cw) fun yt1 =>
            fCB (match ngt W K_hi with | true => nmin yt1 (fdivHi K_hi (Nat.mul 16 (Nat.sub W K_hi))) | false => yt1) fun y_thr =>
            match ngt yL y_thr with
            | false => CandBox.none
            | true =>
              fCB (Nat.sub yL y_thr) fun y_gap =>
              fCB (fdivHi wR (Nat.sub 65536 wR)) fun r_w_hi =>
              fCB (Nat.add (fdivHi (Nat.sub 65536 (fmulLo (betaLo yhi_lo) omdAL)) (Nat.add 327680 yhi_lo))
                             (fdivHi (Nat.mul 16 omR) (fmulLo (Nat.add (Nat.mul 16 yL) 65536) (Nat.add (Nat.mul 16 yhi_lo) 65536)))) fun gy_hi =>
              fCB (match Nat.ble yR wL with | true => 0 | false => fdivHi (Nat.sub yR wL) (Nat.sub 65536 wR)) fun ylo_hi =>
              fCB (Nat.add (fdivLo (Nat.sub 65536 (fmulHi (betaHi ylo_hi) omdAR)) (Nat.add 327680 ylo_hi))
                             (fdivLo (Nat.mul 16 omL) (fmulHi (Nat.add (Nat.mul 16 yR) 65536) (Nat.add (Nat.mul 16 ylo_hi) 65536)))) fun Ly_lo =>
              fCB (match Ly_lo with | 0 => 65536 | _ => nmin 65536 (fdivHi gy_hi Ly_lo)) fun gr =>
              fCB (nmax 131072 (Nat.add 65536 (fdivHi (fmulHi gr (fmulHi r_w_hi (Nat.sub 65536 yL))) y_gap))) fun cK =>
              fCB (fmulHi cK K_hi) fun cKK =>
              match nlt cKK 131072 with
              | false => CandBox.none
              | true =>
                fCB (fmulLo (Nat.mul 4 (Nat.sub 131072 cKK)) (fmulLo (fmulLo (Nat.sub 65536 wR) (Nat.sub 65536 wR)) (Nat.sub 65536 pR))) fun den_K3s =>
                match den_K3s with
                | 0 => CandBox.none
                | _ =>
                  fCB (fdivLo (Nat.sub 65536 yR) (Nat.sub 65536 wL)) fun fac_g =>
                  fCB (fmulLo fac_g (fdivLo 65536 (Nat.add 327680 yhi_hi))) fun g_c0 =>
                  fCB (fmulHi (fdivHi (Nat.sub 65536 yL) (Nat.sub 65536 wR)) (fdivHi bhi_hi (Nat.add 327680 yhi_lo))) fun g_omdA =>
                  fCB (fmulLo fac_g (fdivLo 1048576 (fmulHi (Nat.add (Nat.mul 16 yR) 65536) (Nat.add (Nat.mul 16 yhi_hi) 65536)))) fun g_om =>
                  fCB (fmulHi cK Ly_hi) fun cKLy =>
                  fCB (fdivHi (fmulHi (fmulHi cKLy cKLy) qR) den_K3s) fun K3s_fac =>
                  mkCBlq g_c0 g_om g_omdA K3s_fac SecBox.s0
def applyCandBox (cb : CandBox) (qR b0_lo_i aD_lo_i aD_hi_i : Nat) : OCandPair :=
  match cb with
  | CandBox.none => OCandPair.none
  | CandBox.lq g_c0 g_om g_omdA k_quad sb =>
    let mkC (aD : Nat) : Cand :=
      mkCand
        (Nat.add (Nat.mul 2 aD) (fmulHi (fmulHi aD aD) k_quad))
        (match g_c0 with | 0 => 0 | _ => fmulLo aD g_c0)
        0
        (Nat.add (Nat.mul 2 (fmulLo aD b0_lo_i)) (match g_om with | 0 => 0 | _ => fmulLo aD g_om))
        (match g_omdA with | 0 => 0 | _ => fmulHi aD g_omdA)
        0 0 0 0
    applySecBox sb aD_lo_i aD_hi_i (mkC aD_lo_i) (mkC aD_hi_i)
  | CandBox.q7 Ly_w exM den8 =>
    let tq_lo := Nat.add (fmulHi Ly_w aD_lo_i) exM
    let tq_hi := Nat.add (fmulHi Ly_w aD_hi_i) exM
    OCandPair.some
      (mkCand (Nat.add (Nat.mul 2 aD_lo_i) (mulDivHi qR (fmulHi tq_lo tq_lo) den8)) 0 0 (Nat.mul 2 (fmulLo aD_lo_i b0_lo_i)) 0 0 0 0 0)
      (mkCand (Nat.add (Nat.mul 2 aD_hi_i) (mulDivHi qR (fmulHi tq_hi tq_hi) den8)) 0 0 (Nat.mul 2 (fmulLo aD_hi_i b0_lo_i)) 0 0 0 0 0)
  | CandBox.a1 M0t_hi =>
    OCandPair.some
      (mkCand (Nat.add (Nat.mul 2 aD_lo_i) (fmulHi aD_lo_i M0t_hi)) 0 0 (Nat.mul 2 (fmulLo aD_lo_i b0_lo_i)) 0 0 0 0 0)
      (mkCand (Nat.add (Nat.mul 2 aD_hi_i) (fmulHi aD_hi_i M0t_hi)) 0 0 (Nat.mul 2 (fmulLo aD_hi_i b0_lo_i)) 0 0 0 0 0)
def scaleEpsK (sl : Nat) (acc : List ScaledEp) (k : List ScaledEp → Bool) : List DmuEp → Bool
  | [] => k acc
  | DmuEp.mk dc0 dn0 dpom dpomdA dnomdA dnde dpinvv :: rest =>
    fN (fmulHi sl dc0) fun ec0 => fN (fmulLo sl dn0) fun en0 =>
    fN (fmulHi sl dpom) fun ep1 => fN (fmulHi sl dpomdA) fun ep2 =>
    fN (fmulLo sl dnomdA) fun en2 => fN (fmulLo sl dnde) fun en3 =>
    fN (fmulHi sl dpinvv) fun ep4 =>
    scaleEpsK sl (ScaledEp.mk ec0 en0 ep1 ep2 en2 en3 ep4 :: acc) k rest
def checkFusedNoEp (hp0 hn0 hp1 hn1 hp2 hp4 hn4 hn5 hn6 lp0 ln0 lp1 ln1 lp2 lp4 ln4 ln5 ln6 : Nat) : List VRow → Bool
  | [] => true
  | VRow.mk c0 c1 c2 _ c4 c5 c6 :: rs =>
    match Nat.ble
      (Nat.add (Nat.add (Nat.mul hp0 c0) (Nat.mul hp1 c1)) (Nat.add (Nat.mul hp2 c2) (Nat.mul hp4 c4)))
      (Nat.add (Nat.add (Nat.mul hn0 c0) (Nat.mul hn1 c1)) (Nat.add (Nat.mul hn4 c4) (Nat.add (Nat.mul hn5 c5) (Nat.mul hn6 c6)))) with
    | false => false
    | true => match Nat.ble
      (Nat.add (Nat.add (Nat.mul lp0 c0) (Nat.mul lp1 c1)) (Nat.add (Nat.mul lp2 c2) (Nat.mul lp4 c4)))
      (Nat.add (Nat.add (Nat.mul ln0 c0) (Nat.mul ln1 c1)) (Nat.add (Nat.mul ln4 c4) (Nat.add (Nat.mul ln5 c5) (Nat.mul ln6 c6)))) with
      | false => false
      | true => checkFusedNoEp hp0 hn0 hp1 hn1 hp2 hp4 hn4 hn5 hn6 lp0 ln0 lp1 ln1 lp2 lp4 ln4 ln5 ln6 rs
def checkEpsRow (hp hn lp ln c0 c1 c2 c3 c4 : Nat) : List ScaledEp → Bool
  | [] => true
  | ScaledEp.mk ec0 en0 ep1 ep2 en2 en3 ep4 :: rest =>
    let ep := Nat.add (Nat.add (Nat.mul ec0 c0) (Nat.mul ep1 c1)) (Nat.add (Nat.mul ep2 c2) (Nat.mul ep4 c4))
    let en := Nat.add (Nat.mul en0 c0) (Nat.add (Nat.mul en2 c2) (Nat.mul en3 c3))
    match Nat.ble (Nat.add hp ep) (Nat.add hn en) with
    | false => false
    | true => match Nat.ble (Nat.add lp ep) (Nat.add ln en) with
      | false => false
      | true => checkEpsRow hp hn lp ln c0 c1 c2 c3 c4 rest
def checkFusedWithEp (hp0 hn0 hp1 hn1 hp2 hp4 hn4 hn5 hn6 lp0 ln0 lp1 ln1 lp2 lp4 ln4 ln5 ln6 : Nat)
    (seps : List ScaledEp) : List VRow → Bool
  | [] => true
  | VRow.mk c0 c1 c2 c3 c4 c5 c6 :: rs =>
    fN (Nat.add (Nat.add (Nat.mul hp0 c0) (Nat.mul hp1 c1)) (Nat.add (Nat.mul hp2 c2) (Nat.mul hp4 c4))) fun hp =>
    fN (Nat.add (Nat.add (Nat.mul hn0 c0) (Nat.mul hn1 c1)) (Nat.add (Nat.mul hn4 c4) (Nat.add (Nat.mul hn5 c5) (Nat.mul hn6 c6)))) fun hn =>
    fN (Nat.add (Nat.add (Nat.mul lp0 c0) (Nat.mul lp1 c1)) (Nat.add (Nat.mul lp2 c2) (Nat.mul lp4 c4))) fun lp =>
    fN (Nat.add (Nat.add (Nat.mul ln0 c0) (Nat.mul ln1 c1)) (Nat.add (Nat.mul ln4 c4) (Nat.add (Nat.mul ln5 c5) (Nat.mul ln6 c6)))) fun ln =>
    match checkEpsRow hp hn lp ln c0 c1 c2 c3 c4 seps with
    | false => false
    | true => checkFusedWithEp hp0 hn0 hp1 hn1 hp2 hp4 hn4 hn5 hn6 lp0 ln0 lp1 ln1 lp2 lp4 ln4 ln5 ln6 seps rs
def checkOneEq (rows : List VRow) (lAp0 lAn0 lAp1 lAn1 lAp2 lAp4 lAn4 lAn5 lAn6 hAp0 hAn0 hAp1 hAn1 hAp2 hAp4 hAn4 hAn5 hAn6 : Nat)
    (b0_lo b0_hi Mh sl qc qom chn cln clp aD_lo aD_hi : Nat) (eps : List DmuEp) : Bool :=
  fN b0_lo fun b0_lo => fN b0_hi fun b0_hi => fN Mh fun Mh => fN sl fun sl => fN qc fun qc => fN qom fun qom => fN chn fun chn => fN cln fun cln => fN clp fun clp => fN aD_lo fun aD_lo => fN aD_hi fun aD_hi =>
  let db0 := Nat.sub b0_hi b0_lo
  let le_h := Nat.ble (Nat.mul 2 (fmulHi aD_hi Mh)) 65536
  let b0_ph := match le_h with | true => b0_hi | false => match Nat.ble 65536 (Nat.mul 2 (fmulLo aD_hi Mh)) with | true => b0_lo | false => b0_hi
  let n1_addh := match le_h with | true => fmulLo Mh (Nat.mul 2 (fmulLo aD_hi db0)) | false => 0
  let le_l := Nat.ble (Nat.mul 2 (fmulHi aD_lo Mh)) 65536
  let b0_pl := match le_l with | true => b0_hi | false => match Nat.ble 65536 (Nat.mul 2 (fmulLo aD_lo Mh)) with | true => b0_lo | false => b0_hi
  let n1_addl := match le_l with | true => fmulLo Mh (Nat.mul 2 (fmulLo aD_lo db0)) | false => 0
  fN (Nat.add (fmulHi Mh hAp0) qc) fun hp0 =>
  fN (Nat.add (Nat.add (fmulLo Mh hAn0) 65536) chn) fun hn0 =>
  fN (Nat.add (Nat.add (fmulHi Mh hAp1) qom) b0_ph) fun hp1 =>
  fN (Nat.add (fmulLo Mh hAn1) n1_addh) fun hn1 =>
  fN (fmulHi Mh hAp2) fun hp2 => fN (fmulHi Mh hAp4) fun hp4 =>
  fN (fmulLo Mh hAn4) fun hn4 => fN (fmulLo Mh hAn5) fun hn5 => fN (fmulLo Mh hAn6) fun hn6 =>
  fN (Nat.add (Nat.add (fmulHi Mh lAp0) qc) clp) fun lp0 =>
  fN (Nat.add (Nat.add (fmulLo Mh lAn0) 65536) cln) fun ln0 =>
  fN (Nat.add (Nat.add (fmulHi Mh lAp1) qom) b0_pl) fun lp1 =>
  fN (Nat.add (fmulLo Mh lAn1) n1_addl) fun ln1 =>
  fN (fmulHi Mh lAp2) fun lp2 => fN (fmulHi Mh lAp4) fun lp4 =>
  fN (fmulLo Mh lAn4) fun ln4 => fN (fmulLo Mh lAn5) fun ln5 => fN (fmulLo Mh lAn6) fun ln6 =>
  match eps with
  | [DmuEp.mk dc0 0 0 0 0 0 0] =>
    fN (fmulHi sl dc0) fun ec0 => fN (Nat.add hp0 ec0) fun hp0' => fN (Nat.add lp0 ec0) fun lp0' =>
    checkFusedNoEp hp0' hn0 hp1 hn1 hp2 hp4 hn4 hn5 hn6 lp0' ln0 lp1 ln1 lp2 lp4 ln4 ln5 ln6 rows
  | [DmuEp.mk 0 dn0 dpom 0 0 0 dpinvv] =>
    fN (fmulLo sl dn0) fun en0 => fN (fmulHi sl dpom) fun ep1 => fN (fmulHi sl dpinvv) fun ep4 =>
    fN (Nat.add hn0 en0) fun hn0' => fN (Nat.add hp1 ep1) fun hp1' => fN (Nat.add hp4 ep4) fun hp4' =>
    fN (Nat.add ln0 en0) fun ln0' => fN (Nat.add lp1 ep1) fun lp1' => fN (Nat.add lp4 ep4) fun lp4' =>
    checkFusedNoEp hp0 hn0' hp1' hn1 hp2 hp4' hn4 hn5 hn6 lp0 ln0' lp1' ln1 lp2 lp4' ln4 ln5 ln6 rows
  | _ => scaleEpsK sl [] (fun seps => checkFusedWithEp hp0 hn0 hp1 hn1 hp2 hp4 hn4 hn5 hn6 lp0 ln0 lp1 ln1 lp2 lp4 ln4 ln5 ln6 seps rows) eps
def checkPrimalFused (rows : List VRow) (l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 : Nat)
    (b0_lo b0_hi M1_hi M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_extra_om Q_extra_om2 aD_lo aD_hi : Nat)
    (t23_ok : Bool) (eps : List DmuEp) : Bool :=
  match match t23_ok with | true => true | false => checkOneEq rows 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 b0_lo b0_hi 0 sl1 qc1 Q_extra_om hn1 ln1 lp1 aD_lo aD_hi eps with
  | false => false
  | true =>
  fN M1_hi fun M1_hi => fN M2_adj fun M2_adj =>
  match Nat.ble M2_adj (Nat.add M1_hi (Nat.div M1_hi 8)) with
  | true =>
    let Mmax := nmax M1_hi M2_adj
    match checkOneEq rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 b0_lo b0_hi Mmax sl1 qc1 Q_extra_om hn1 ln1 lp1 aD_lo aD_hi eps with
    | true => true
    | false => match Nat.ble M2_adj M1_hi with
      | true => false
      | false => match checkOneEq rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 b0_lo b0_hi M2_adj sl2 qc2 Q_extra_om2 hn2 ln2 lp2 aD_lo aD_hi eps with
        | false => false
        | true => checkOneEq rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 b0_lo b0_hi M1_hi sl1 qc1 Q_extra_om hn1 ln1 lp1 aD_lo aD_hi eps
  | false =>
    match checkOneEq rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 b0_lo b0_hi M2_adj sl2 qc2 Q_extra_om2 hn2 ln2 lp2 aD_lo aD_hi eps with
    | false => false
    | true => checkOneEq rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 b0_lo b0_hi M1_hi sl1 qc1 Q_extra_om hn1 ln1 lp1 aD_lo aD_hi eps
def mkU2Ep (vL vR omdAL omdAR deL deR bw ip_hi ip_lo ipp_lo ipp_hi mvtE2_hi cW2_lo cW2_hi gW2_lo : Nat) : DmuEp × Nat :=
  let c0 := Nat.sub (fmulHi ip_hi (Nat.add 65536 (fmulHi bw mvtE2_hi))) (Nat.add (fmulLo ipp_lo cW2_lo) (fmulLo ip_lo gW2_lo))
  let omdAp := fmulHi ipp_hi (fmulHi cW2_hi bw)
  let dep := fmulLo ip_lo bw
  let sc := match Nat.ble omdAp (fmulLo dep vL) with
    | true => Nat.sub (Nat.add c0 (fmulHi omdAp (Nat.add omdAL 1))) (fmulLo dep deL)
    | false => match Nat.ble (fmulHi dep vR) omdAp with
      | true => Nat.sub (Nat.add c0 (fmulHi omdAp omdAR)) (fmulLo dep (Nat.sub deR 1))
      | false => Nat.sub (Nat.add c0 (fmulHi omdAp omdAR)) (fmulLo dep deL)
  (mkDE c0 0 0 omdAp 0 dep 0, sc)
def computeU2 (vL vR omL omdAL omdAR deL deR wL wR_u2 pL pR_u2 yL yR qL qR : Nat) : List DmuEp × Nat :=
  fU2 (fdivHi 65536 (Nat.sub 65536 pR_u2)) fun ip_hi =>
  fU2 (fdivLo 65536 (Nat.sub 65536 pL)) fun ip_lo =>
  fU2 (fdivLo pL (Nat.sub 65536 pL)) fun ipp_lo =>
  fU2 (fdivHi pR_u2 (Nat.sub 65536 pR_u2)) fun ipp_hi =>
  fU2 (fdivHi wR_u2 (Nat.sub 65536 pR_u2)) fun t2 =>
  fU2 (match ngt vL 0 with | true => nmin t2 (fdivHi qR vL) | false => t2) fun tw2 =>
  fU2 (fdivHi tw2 (Nat.add 327680 yL)) fun omr2_hi =>
  fU2 (nmin (fdivHi (Nat.mul 5 (fmulHi vR omr2_hi)) 786432) (fmulHi (Nat.mul 12 (fmulHi vR (fmulHi vR vR))) omr2_hi)) fun mvtE2_hi =>
  fU2 (nmin 65536 (Nat.add yL (fdivLo wL (Nat.sub 65536 pL)))) fun yW2_lo =>
  fU2 (nmin 65536 (Nat.add yR tw2)) fun yW2_hi =>
  fU2 (betaLo yW2_lo) fun bW2_0 =>
  fU2 (betaHi yW2_hi) fun bW2_1 =>
  fU2 (c5Lo yW2_hi) fun cW2_lo =>
  fU2 (c5Hi yW2_lo) fun cW2_hi =>
  fU2 (fmulLo qL (Nat.add (fdivLo (Nat.sub 65536 (fmulHi bW2_1 omdAR)) (Nat.add 327680 yW2_hi))
                          (fdivLo (Nat.mul 16 omL) (fmulHi (Nat.add (Nat.mul 16 yR) 65536) (Nat.add (Nat.mul 16 yW2_hi) 65536))))) fun gW2_lo =>
  fU2P (mkU2Ep vL vR omdAL omdAR deL deR bW2_0 ip_hi ip_lo ipp_lo ipp_hi mvtE2_hi cW2_lo cW2_hi gW2_lo) fun p0 =>
  fU2P (mkU2Ep vL vR omdAL omdAR deL deR bW2_1 ip_hi ip_lo ipp_lo ipp_hi mvtE2_hi cW2_lo cW2_hi gW2_lo) fun p1 =>
  ([p0.1, p1.1], nmax p0.2 p1.2)
def computeDmuBox (vt : VTable) (can_Dp1 : Bool) (wL wR pL pR sR_eff yL yR uL qL qR H0A_lo : Nat) : DmuBox :=
  match vt with
  | VTable.mk vL vR omL _ omdAL omdAR deL deR dAL dAR _ =>
    fDmu (nmin 65536 (fdivHi sR_eff (Nat.sub 65536 pR))) fun tm0 =>
    fDmu (fmulLo vL wL) fun vwL =>
    fDmu (match ngt vwL 0 with | true => nmin tm0 (fdivHi qR vwL) | false => tm0) fun tau_max =>
    fDmu (fmulHi tau_max wR) fun tw0 =>
    fDmu (match ngt vL 0 with | true => nmin tw0 (fdivHi qR vL) | false => tw0) fun tau_w1_hi =>
    fDmuB (match can_Dp1 with | false => false | true => match ngt vL 0 with | false => true | true => Nat.ble wL (fdivHi (fmulHi (Nat.sub 65536 pL) qR) vL)) fun can_U2 =>
    fDmu (match band can_U2 (ngt vL 0) with | true => nmin wR (fdivHi (fmulHi (Nat.sub 65536 pL) qR) vL) | false => wR) fun wR_u2 =>
    fDmu (match can_U2 with | true => wR_u2 | false => pR) fun pR_u2 =>
    fDmu (fdivHi wR_u2 (Nat.sub 65536 pR_u2)) fun t2 =>
    fDmu (match ngt vL 0 with | true => nmin t2 (fdivHi qR vL) | false => t2) fun tw2 =>
    fDmu (match can_U2 with | false => tau_w1_hi | true => nmax tau_w1_hi tw2) fun tau_w_top =>
    fDmu (nmin 65536 (Nat.add yR tau_w_top)) fun yW_hi =>
    fDmu (betaLo yL) fun bW_lo =>
    fDmu (betaHi yW_hi) fun bW_hi =>
    fDmu (c5Hi yL) fun cW_hi =>
    fDmu (c5Lo yW_hi) fun cW_lo =>
    fDmu (fdivHi tau_w1_hi (Nat.add 327680 yL)) fun omr1_hi =>
    fDmu (nmin (Nat.add (Nat.div omr1_hi 2) 1) (fmulHi (Nat.mul 12 (fmulHi vR vR)) omr1_hi)) fun mvtA1_hi =>
    fDmu (nmin (fdivHi (Nat.mul 5 (fmulHi vR omr1_hi)) 786432) (fmulHi (Nat.mul 12 (fmulHi vR (fmulHi vR vR))) omr1_hi)) fun mvtE1_hi =>
    fDmu (nmin 65536 (Nat.add yR tau_w1_hi)) fun yW1_hi =>
    fDmu (betaHi yW1_hi) fun bW1_hi =>
    fDmu (c5Lo yW1_hi) fun cW1_lo =>
    fDmu (fmulLo qL (Nat.add (fdivLo (Nat.sub 65536 (fmulHi bW1_hi omdAR)) (Nat.add 327680 yW1_hi))
                             (fdivLo (Nat.mul 16 omL) (fmulHi (Nat.add (Nat.mul 16 yR) 65536) (Nat.add (Nat.mul 16 yW1_hi) 65536))))) fun gW1_lo =>
    fDmu (match Nat.ble mvtA1_hi omdAL with | true => bW_lo | false => bW1_hi) fun bW_mA =>
    fDmu (match Nat.ble mvtE1_hi deL with | true => bW_lo | false => bW1_hi) fun bW_mE =>
    fDmu (fmulHi cW_hi (Nat.add 65536 (fmulHi bW_mA mvtA1_hi))) fun U0_c0 =>
    fDmu (fmulLo cW1_lo bW_lo) fun U0_omdA =>
    fDmu (Nat.sub U0_c0 (fmulLo U0_omdA omdAL)) fun U0_sc =>
    fDmu (Nat.add (Nat.sub (fmulHi tau_max (Nat.add 65536 (fmulHi bW_mE mvtE1_hi))) (fmulLo tau_max gW1_lo))
                  (fmulHi (Nat.sub 65536 tau_max) U0_c0)) fun U1_c0 =>
    fDmu (fmulLo (Nat.sub 65536 tau_max) U0_omdA) fun U1_omdA =>
    fDmu (fmulLo tau_max bW_lo) fun U1_de =>
    fDmu (Nat.sub (Nat.sub U1_c0 (fmulLo U1_omdA omdAL)) (fmulLo U1_de deL)) fun U1_sc =>
    fDmuP (match can_U2 with | false => ([], 0) | true => computeU2 vL vR omL omdAL omdAR deL deR wL wR_u2 pL pR_u2 yL yR qL qR) fun u2_pair =>
    fDmu (match can_U2 with | true => fdivHi 65536 (Nat.sub 65536 pR_u2) | false => 65536) fun cap1 =>
    fDmu (match ngt wL 0 with | true => fdivHi (fmulHi (Nat.sub 65536 yL) (Nat.sub 65536 (fmulLo H0A_lo uL))) wL | false => 6553600) fun cap_top =>
    fDmu (match band (ngt wL 0) (ngt vL 0) with | true => fmulHi (fdivHi qR wL) (Nat.sub (fdivHi 65536 vL) H0A_lo) | false => 6553600) fun cap_e =>
    fDmu (fdivHi tau_w_top (Nat.add 327680 yL)) fun omr_all =>
    fDmu (nmin (Nat.add (Nat.div omr_all 2) 1) (fmulHi (Nat.mul 12 (fmulHi vR vR)) omr_all)) fun mvtA_all =>
    fDmu (nmin (fdivHi (Nat.mul 5 (fmulHi vR omr_all)) 786432) (fmulHi (Nat.mul 12 (fmulHi vR (fmulHi vR vR))) omr_all)) fun mvtE_all =>
    fDmu (fdivLo (Nat.add 327680 yL) (Nat.add 327680 yW_hi)) fun r_lo =>
    fDmu (fmulHi cW_hi (Nat.add dAR mvtA_all)) fun R_t0 =>
    fDmu (Nat.add (fmulHi tau_max (Nat.add (Nat.sub 65536 deL) mvtE_all)) (fmulHi (Nat.sub 65536 tau_max) R_t0)) fun R_t1 =>
    fDmu (fdivHi 65536 (Nat.sub 65536 pR_u2)) fun ip_hi =>
    fDmu (fdivLo pL (Nat.sub 65536 pL)) fun ip_lo =>
    fDmu (match can_U2 with
      | false => nmax R_t0 R_t1
      | true => nmax (nmax R_t0 R_t1) (Nat.sub (fmulHi ip_hi (Nat.add (Nat.sub 65536 deL) mvtE_all)) (fmulLo ip_lo (fmulLo cW_lo dAL)))) fun R_L2 =>
    fDmu (fdivHi qR wL) fun qw_hi =>
    fDmu (fdivHi (fmulHi (Nat.sub 65536 yL) (Nat.sub 65536 (fmulLo r_lo uL))) wL) fun e_gap_top =>
    fDmu (match ngt vL 0 with | true => nmin (fmulHi qw_hi (Nat.sub (fdivHi 65536 vL) r_lo)) e_gap_top | false => e_gap_top) fun e_gap_hi =>
    fDmu (match band (ngt wL 0) (ngt vR 16384) with
      | false => 6553600
      | true => nmax (Nat.add (fmulHi (Nat.sub 65536 bW_lo) e_gap_hi) (fmulHi bW_lo R_L2))
                     (Nat.add (fmulHi (Nat.sub 65536 bW_hi) e_gap_hi) (fmulHi bW_hi R_L2))) fun l2_cap =>
    fDmu (nmin cap1 (nmin cap_top (nmin cap_e (nmin l2_cap (nmax U0_sc (nmax U1_sc u2_pair.2)))))) fun dmuD_hi_box =>
    mkDmuBox tau_max mvtA1_hi mvtE1_hi gW1_lo dmuD_hi_box can_U2 u2_pair.1
      (mkDE U0_c0 0 0 0 U0_omdA 0 0 :: mkDE U1_c0 0 0 0 U1_omdA U1_de 0 :: u2_pair.1)
def checkScoupPt (rows : List VRow) (l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 : Nat)
    (wL b0_lo_i b0_hi_i aD_lo_i aD_hi_i
     bWl bWl_mE u0c u0o mvtE1_hi gW1_lo exc_n C1_n Mc_n X1_hi M2_adj
     sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_extra_om Q_extra_om2 sv tm_s : Nat) (t23_ok : Bool) : Bool :=
  let sMc := fmulLo sv Mc_n
  let m1_s := Nat.add exc_n (match Nat.ble sMc 65536 with
    | true => Nat.add Mc_n (fmulHi C1_n (Nat.sub 65536 sMc))
    | false => Nat.sub Mc_n (fmulLo (fdivLo wL X1_hi) (Nat.sub sMc 65536)))
  let u1c := Nat.add (Nat.sub (fmulHi tm_s (Nat.add 65536 (fmulHi bWl_mE mvtE1_hi))) (fmulLo tm_s gW1_lo))
                (fmulHi (Nat.sub 65536 tm_s) u0c)
  let u1o := fmulLo (Nat.sub 65536 tm_s) u0o
  let u1d := fmulLo tm_s bWl
  checkPrimalFused rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 b0_lo_i b0_hi_i m1_s M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_extra_om Q_extra_om2 aD_lo_i aD_hi_i t23_ok
    [mkDE u0c 0 0 0 u0o 0 0, mkDE u1c 0 0 0 u1o u1d 0]
def mkT3Opt (oid t3 st t_top wL wR pL T2_c0 t2_c0_extra T2_c0_2 t2_c0_2 cad xL extra_lo aD_lo aD_hi : Nat) : T3Opt :=
  fT3 (fdivHi t3 (Nat.add 65536 wL)) fun t3_2 =>
  fT3 (Nat.add aD_hi extra_lo) fun aD_hi_x =>
  fT3 (Nat.add aD_lo extra_lo) fun aD_lo_x =>
  fT3B (band (ngt cad 0) (ngt aD_hi_x xL)) fun use_cad =>
  fT3 (match use_cad with | true => fmulLo cad (Nat.sub aD_hi_x xL) | false => 0) fun hn1 =>
  fT3 (match use_cad with | true => fmulLo cad (Nat.sub aD_lo_x xL) | false => 0) fun ln1 =>
  fT3 (match use_cad with | true => fmulHi cad (Nat.sub xL aD_lo_x) | false => 0) fun lp1 =>
  fT3 (match use_cad with | true => fdivLo cad (Nat.add 65536 wR) | false => 0) fun c2_lo =>
  fT3 (match use_cad with | true => fdivHi cad (Nat.add 65536 wL) | false => 0) fun c2_hi =>
  fT3 (match use_cad with | true => fmulLo c2_lo (Nat.sub aD_hi_x xL) | false => 0) fun hn2 =>
  fT3 (match use_cad with | true => fmulLo c2_lo (Nat.sub aD_lo_x xL) | false => 0) fun ln2 =>
  fT3 (match use_cad with | true => fmulHi c2_hi (Nat.sub xL aD_lo_x) | false => 0) fun lp2 =>
  match oid with
  | 0 => mkT3 T2_c0 (Nat.add t3 t2_c0_extra) T2_c0_2 (Nat.add t3_2 t2_c0_2) hn1 ln1 lp1 hn2 ln2 lp2
  | _ =>
    fT3 (match oid with | 1 => 8 | 2 => 6 | 3 => 4 | _ => 2) fun frac =>
    fT3 (Nat.div (Nat.mul st frac) 8) fun sstar =>
    fT3 (fdivLo st (Nat.add 65536 wR)) fun st_2 =>
    fT3 (nmin st_2 sstar) fun ss2 =>
    fT3 (Nat.sub t3 (fmulLo (nmin st sstar) t_top)) fun v1 =>
    fT3 (Nat.sub t3_2 (fmulLo ss2 t_top)) fun v2 =>
    fT3 (Nat.add T2_c0 (fmulHi sstar (Nat.sub 65536 pL))) fun sl1 =>
    fT3 (Nat.add T2_c0_2 (fmulHi ss2 (Nat.sub 65536 pL))) fun sl2 =>
    mkT3 sl1 (Nat.add v1 t2_c0_extra) sl2 (Nat.add v2 t2_c0_2) hn1 ln1 lp1 hn2 ln2 lp2
def checkOneBin (vt : VTable) (b_exact : Nat) (can_Dp1 : Bool) (t3m oid disc : Nat)
    (wL wR sL_eff sR_eff pL pR yL yR qL qR H0A_lo H0A_1mp_lo g_lo_box g_hi_box gap_lo
     aD_lo aD_hi extra_lo extra_hi r_w_lo r_w_hi
     r0A_lo r0A_hi T2_c0 t2_c0_extra Q_extra_om T2_c0_2 t2_c0_2 Q_extra_om2 a0 ch ce
     mc_ok f1L d_f1L : Nat) (mc_box : Option Nat)
    (cb : CandBox)
    (tau_max mvtA1_hi mvtE1_hi gW1_lo dmuD_hi_box : Nat) (can_U2 : Bool)
    (u2_eps ep_tan_box : List DmuEp)
    (xL xR : Nat) : Bool :=
  match vt with
  | VTable.mk vL _ _ omR omdAL _ deL _ _ _ rows =>
    let aD_lo_i := nmax aD_lo (Nat.sub xL extra_hi)
    let aD_hi_i := nmin aD_hi (Nat.sub xR extra_lo)
    match ngt aD_lo_i aD_hi_i with
    | true => true
    | false =>
      let yR_i := nmin yR aD_hi_i
      let yL_i := match ngt aD_lo_i pR with | true => nmax yL (fdivLo (Nat.sub aD_lo_i pR) (Nat.sub 65536 pL)) | false => yL
      match ngt yL_i yR_i with
      | true => true
      | false =>
        let qR_i := match ngt H0A_1mp_lo 0 with | true => nmin qR (fdivHi (Nat.sub xR aD_lo_i) H0A_1mp_lo) | false => qR
        match nlt qR_i qL with
        | true => true
        | false =>
          let b0_lo_i := betaLo yL_i
          let b0_hi_i := betaHi yR_i
          fN aD_lo_i fun aD_lo_i => fN aD_hi_i fun aD_hi_i => fN yL_i fun yL_i => fN yR_i fun yR_i => fN qR_i fun qR_i => fN b0_lo_i fun b0_lo_i => fN b0_hi_i fun b0_hi_i =>
          match applyCandBox cb qR b0_lo_i aD_lo_i aD_hi_i with
          | OCandPair.none => false
          | OCandPair.some (Cand.mk l0 l1 l2 l3 l4 l5 l6 l7 l8) (Cand.mk h0 h1 h2 h3 h4 h5 h6 h7 h8) =>
            let tightQ := band (nlt qR_i qR) (band (ngt wL 0) (ngt vL 0))
            let vwL := fmulLo vL wL
            let tau_max_i := match band tightQ (ngt vwL 0) with | true => nmin tau_max (fdivHi qR_i vwL) | false => tau_max
            let dmuD_0 := match tightQ with | true => nmin dmuD_hi_box (fmulHi (fdivHi qR_i wL) (Nat.sub (fdivHi 65536 vL) H0A_lo)) | false => dmuD_hi_box
            let tightY := bor (bor (ngt yL_i yL) (nlt yR_i yR)) (nlt tau_max_i tau_max)
            let tw1_i := let t0 := fmulHi tau_max_i wR; match ngt vL 0 with | true => nmin t0 (fdivHi qR_i vL) | false => t0
            let yW1_hi_i := nmin 65536 (Nat.add yR_i tw1_i)
            let bW1_hi_i := match tightY with | true => betaHi yW1_hi_i | false => 0
            let bWl := match tightY with | true => betaLo yL_i | false => 0
            let bWl_mA := match Nat.ble mvtA1_hi omdAL with | true => bWl | false => bW1_hi_i
            let bWl_mE := match Nat.ble mvtE1_hi deL with | true => bWl | false => bW1_hi_i
            let u0c := match tightY with | true => fmulHi (c5Hi yL_i) (Nat.add 65536 (fmulHi bWl_mA mvtA1_hi)) | false => 0
            let u0o := match tightY with | true => fmulLo (c5Lo yW1_hi_i) bWl | false => 0
            let u1c := match tightY with | true => Nat.add (Nat.sub (fmulHi tau_max_i (Nat.add 65536 (fmulHi bWl_mE mvtE1_hi))) (fmulLo tau_max_i gW1_lo)) (fmulHi (Nat.sub 65536 tau_max_i) u0c) | false => 0
            let dmuD_hi_i := match band tightY (match can_U2 with | true => false | false => true) with
              | false => dmuD_0
              | true =>
                let u0sc := Nat.sub u0c (fmulLo u0o omdAL)
                let u1sc := Nat.sub (Nat.sub u1c (fmulLo (fmulLo (Nat.sub 65536 tau_max_i) u0o) omdAL)) (fmulLo (fmulLo tau_max_i bWl) deL)
                nmin dmuD_0 (nmax u0sc u1sc)
            let t_top := nmin 65536 (fmulHi (Nat.sub 65536 pL) dmuD_hi_i)
            let gL_i := nmax g_lo_box (match ngt xL pR with | true => fdivLo (Nat.sub xL pR) (Nat.sub 65536 pR) | false => 0)
            let gR_i := nmax gL_i (nmin g_hi_box (match ngt xR pL with | true => nmin 65536 (fdivHi (Nat.sub xR pL) (Nat.sub 65536 pL)) | false => 0))
            fN dmuD_hi_i fun dmuD_hi_i => fN t_top fun t_top => fN gL_i fun gL_i => fN gR_i fun gR_i =>
            let needSt := band (ngt t3m 0) (ngt oid 0)
            let mayNeg := bor (bor (ngt l1 0) (ngt h1 0)) (bor (bor (ngt l6 0) (ngt h6 0)) (bor (bor (ngt l7 0) (ngt h7 0))
              (bor (bor (ngt l8 0) (ngt h8 0)) (bor (ngt l3 (Nat.mul 2 (fmulLo aD_lo_i b0_lo_i))) (ngt h3 (Nat.mul 2 (fmulLo aD_hi_i b0_lo_i)))))))
            let fin (M1 M2_adj exc_n C1_n Mc_n X1_hi sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 : Nat) : Bool :=
              let t23_ok := match mayNeg with
                | false => true
                | true => Nat.ble (Nat.add (Nat.add qc1 lp1) (Nat.add (fmulHi (Nat.add Q_extra_om b0_hi_i) omR) (fmulHi sl1 dmuD_hi_i))) 65536
              match disc with
              | 0 => checkPrimalFused rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 b0_lo_i b0_hi_i M1 M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_extra_om Q_extra_om2 aD_lo_i aD_hi_i t23_ok [mkDE dmuD_hi_i 0 0 0 0 0 0]
              | 1 => match tightY with
                | false => checkPrimalFused rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 b0_lo_i b0_hi_i M1 M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_extra_om Q_extra_om2 aD_lo_i aD_hi_i t23_ok ep_tan_box
                | true =>
                  let u1o := fmulLo (Nat.sub 65536 tau_max_i) u0o
                  let u1d := fmulLo tau_max_i bWl
                  checkPrimalFused rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 b0_lo_i b0_hi_i M1 M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_extra_om Q_extra_om2 aD_lo_i aD_hi_i t23_ok
                    (mkDE u0c 0 0 0 u0o 0 0 :: mkDE u1c 0 0 0 u1o u1d 0 :: u2_eps)
              | 2 => match ngt wL 0 with
                | false => false
                | true =>
                  let qw := fdivHi qR_i wL
                  let qwb := fmulHi qw b0_hi_i
                  checkPrimalFused rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 b0_lo_i b0_hi_i M1 M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_extra_om Q_extra_om2 aD_lo_i aD_hi_i t23_ok [mkDE 0 qw qwb 0 0 0 qw]
              | _ =>
                match band (band (ngt t3m 0) (match can_Dp1 with | true => false | false => true)) (nlt sL_eff sR_eff) with
                | false => false
                | true =>
                  let bWlS := betaLo yL_i
                  let bWhS := betaHi yW1_hi_i
                  let bWmA := match Nat.ble mvtA1_hi omdAL with | true => bWlS | false => bWhS
                  let bWmE := match Nat.ble mvtE1_hi deL with | true => bWlS | false => bWhS
                  let u0cS := fmulHi (c5Hi yL_i) (Nat.add 65536 (fmulHi bWmA mvtA1_hi))
                  let u0oS := fmulLo (c5Lo yW1_hi_i) bWlS
                  let t_cap := match ngt vwL 0 with | true => nmin 65536 (fdivHi qR_i vwL) | false => 65536
                  let tmL := nmin t_cap (fdivHi sL_eff (Nat.sub 65536 pR))
                  let tmR := nmin t_cap (fdivHi sR_eff (Nat.sub 65536 pR))
                  match checkScoupPt rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 wL b0_lo_i b0_hi_i aD_lo_i aD_hi_i bWlS bWmE u0cS u0oS mvtE1_hi gW1_lo exc_n C1_n Mc_n X1_hi M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_extra_om Q_extra_om2 sL_eff tmL t23_ok with
                  | false => false
                  | true =>
                    match checkScoupPt rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 wL b0_lo_i b0_hi_i aD_lo_i aD_hi_i bWlS bWmE u0cS u0oS mvtE1_hi gW1_lo exc_n C1_n Mc_n X1_hi M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_extra_om Q_extra_om2 sR_eff tmR t23_ok with
                    | false => false
                    | true =>
                      let smid_lo := fmulLo t_cap (Nat.sub 65536 pR)
                      let smid_hi := fmulHi t_cap (Nat.sub 65536 pR)
                      match band (nlt sL_eff smid_hi) (nlt smid_lo sR_eff) with
                      | false => true
                      | true => checkScoupPt rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 wL b0_lo_i b0_hi_i aD_lo_i aD_hi_i bWlS bWmE u0cS u0oS mvtE1_hi gW1_lo exc_n C1_n Mc_n X1_hi M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_extra_om Q_extra_om2 (nmax sL_eff smid_lo) t_cap t23_ok
            match b_exact with
            | 0 =>
              match mc_ok with
              | 0 => false
              | _ =>
                match (match Nat.beq gL_i g_lo_box with | true => mc_box | false => mobiusMcHiCore wL wR sL_eff sR_eff f1L d_f1L gL_i) with
                | Option.none => false
                | Option.some Mc_n =>
                  match mobiusExcHi wR pL pR gL_i xL xR t_top a0 ch ce with
                  | Option.none => false
                  | Option.some exc_n =>
                    let X1_lo := Nat.add xL (fmulLo r_w_lo (Nat.sub 65536 xL))
                    let X1_hi := nmin 65536 (Nat.add xR (fmulHi r_w_hi (Nat.sub 65536 xR)))
                    let C1_n := let c0 := fdivHi wR X1_lo
                          let c1 := match ngt wR 0 with
                            | false => c0
                            | true => let iden := Nat.add (fdivLo xL wR) (fdivLo (Nat.sub 65536 xR) (Nat.sub 65536 wL))
                                      match ngt iden 0 with | true => nmin c0 (fdivHi 65536 iden) | false => c0
                          match nlt xR 65536 with | true => nmin c1 (fdivHi (Nat.sub 65536 wL) (Nat.sub 65536 xR)) | false => c1
                    fN X1_hi fun X1_hi => fN C1_n fun C1_n =>
                    let ompX1 := Nat.sub 65536 (fdivLo pL X1_hi)
                    let m1_c0 := Nat.add C1_n (fmulHi ompX1 Mc_n)
                    let sMc := fmulLo (match can_Dp1 with | true => 65536 | false => sL_eff) Mc_n
                    let m1_can := match Nat.ble sMc 65536 with
                      | true => Nat.add Mc_n (fmulHi C1_n (Nat.sub 65536 sMc))
                      | false => Nat.sub Mc_n (fmulLo (fdivLo wL X1_hi) (Nat.sub sMc 65536))
                    let M1 := Nat.add exc_n (nmin m1_c0 m1_can)
                    let M2_adj := fdivHi (Nat.add exc_n (Nat.add C1_n Mc_n)) (Nat.add 65536 wL)
                    match t3m with
                    | 0 =>
                      match mobiusXw1Hi wR pR gL_i xL xR t_top a0 ch with
                      | Option.none => false
                      | Option.some xw1 =>
                        let exp_sl := fmulHi r0A_hi (fmulHi (fmulHi (Nat.sub 65536 wL) (Nat.sub 65536 pL)) xw1)
                        let sl1 := Nat.add T2_c0 exp_sl
                        let sl2 := Nat.add T2_c0_2 (fdivHi exp_sl (Nat.add 65536 wL))
                        fin M1 M2_adj exc_n C1_n Mc_n X1_hi sl1 t2_c0_extra sl2 t2_c0_2 0 0 0 0 0 0
                    | _ =>
                      let t3_opt : Option (Nat × Nat) := match t3m with
                        | 1 => match mobiusT3Hi wL wR sL_eff sR_eff gL_i gR_i t_top r0A_hi with | Option.none => (Option.none : Option (Nat × Nat)) | Option.some v => Option.some (v, 0)
                        | _ => rprodT3One (match can_Dp1 with | true => 65536 | false => sL_eff) (match can_Dp1 with | true => 65536 | false => sR_eff) pL pR wL wR r_w_lo r_w_hi xL xR (nmax gap_lo (Nat.sub xL pR)) gL_i t_top r0A_lo r0A_hi
                      match t3_opt with
                      | Option.none => false
                      | Option.some (t3, cad_v) =>
                        let st := match needSt with | false => 0 | true => contT3St pL pR wL wR r_w_hi xL xR t_top r0A_lo r0A_hi t3
                        match mkT3Opt oid t3 st t_top wL wR pL T2_c0 t2_c0_extra T2_c0_2 t2_c0_2 cad_v xL extra_lo aD_lo_i aD_hi_i with
                        | T3Opt.mk sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 => fin M1 M2_adj exc_n C1_n Mc_n X1_hi sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2
            | _ => false
def checkBinsAux (chk : Nat → Nat → Bool) (X0_lo dX0 Nx : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, xi =>
    fN (Nat.add X0_lo (Nat.div (Nat.mul dX0 xi) Nx)) fun xL =>
    fN (Nat.add X0_lo (Nat.div (Nat.mul dX0 (Nat.add xi 1)) Nx)) fun xR =>
    match chk xL xR with
    | false => false
    | true => fN (Nat.add xi 1) fun xi' => checkBinsAux chk X0_lo dX0 Nx rem xi'
def _cbBr (cb : CandBox) (f : CandBox → Bool) : Bool := match cb with | CandBox.none => false | c => f c
private lemma _cbBr_true {cb : CandBox} {f : CandBox → Bool} (h : _cbBr cb f = true) : f cb = true := by cases cb with | none => cases h | lq _ _ _ _ _ | q7 _ _ _ | a1 _ => exact h
def evalTagCore (t : Nat) (vt : VTable) (b_exact : Nat) (can_Dp1 : Bool)
    (wL wR sL_eff sR_eff pL pR yL yR uL uR H0A_lo H0A_hi qL qR X0_lo X0_hi : Nat) : Bool :=
  match vt with
  | VTable.mk _ _ _ omR omdAL _ _ _ _ _ _ =>
    let sm := Nat.mod t 4
    let t3m := Nat.mod (Nat.div t 4) 4
    let oid := Nat.mod (Nat.div t 16) 8
    let disc := Nat.mod (Nat.div t 128) 4
    let cid := Nat.div t 512
    let aD_lo := Nat.add yL (fmulLo pL (Nat.sub 65536 yL))
    let aD_hi := nmin 65536 (Nat.add yR (fmulHi pR (Nat.sub 65536 yR)))
    let ylo_lo := match Nat.ble yL wR with | true => 0 | false => fdivLo (Nat.sub yL wR) (Nat.sub 65536 wL)
    let r_w_lo := fdivLo wL (Nat.sub 65536 wL)
    let r_w_hi := fdivHi wR (Nat.sub 65536 wR)
    let yhi_lo := nmin 65536 (Nat.add yL (fmulLo (Nat.sub 65536 yL) r_w_lo))
    let yhi_hi := nmin 65536 (Nat.add yR (fmulHi (Nat.sub 65536 yR) r_w_hi))
    let blo_lo := betaLo ylo_lo
    let bhi_hi := betaHi yhi_hi
    let Ly_hi := Nat.add (fdivHi (Nat.sub 65536 (fmulLo blo_lo omdAL)) (Nat.add 327680 ylo_lo))
                  (fdivHi (Nat.mul 16 omR) (fmulLo (Nat.add (Nat.mul 16 yL) 65536) (Nat.add (Nat.mul 16 ylo_lo) 65536)))
    let K_hi := fdivHi (fmulHi Ly_hi qR) (Nat.sub 65536 wR)
    _cbBr (prepCandBox vt b_exact cid wL wR pL pR yL yR ylo_lo yhi_lo yhi_hi bhi_hi H0A_lo qR Ly_hi K_hi) fun cb =>
      let g_lo_box := Nat.sub 65536 (fmulHi (Nat.sub 65536 yL) (Nat.sub 65536 (fmulLo H0A_lo uL)))
      let g_hi_box := Nat.sub 65536 (fmulLo (Nat.sub 65536 yR) (Nat.sub 65536 (fmulHi H0A_hi uR)))
      let gap_lo := nmax (fmulLo (Nat.sub 65536 pR) g_lo_box) (Nat.sub 64 pR)
      let extra_lo := fmulLo (Nat.sub 65536 pR) (fmulLo qL H0A_lo)
      let extra_hi := fmulHi (Nat.sub 65536 pL) (fmulHi qR H0A_hi)
      match computeDmuBox vt can_Dp1 wL wR pL pR sR_eff yL yR uL qL qR H0A_lo with
      | DmuBox.mk tau_max mvtA1_hi mvtE1_hi gW1_lo dmuD_hi_box can_U2 u2_eps ep_tan_box =>
        let y_over_den := match yR with | 0 => 0 | _ => match qL with | 0 => 65536 | _ => nmin 65536 (fdivHi yR (Nat.add yR (fmulLo H0A_lo qL)))
        let fac_T2_y := fmulHi wR y_over_den
        let T2_c0 := fdivHi fac_T2_y 327680
        let T2_om_lin := fmulHi (fmulHi (fdivHi 1048576 (Nat.add (Nat.mul 16 yL) 65536)) fac_T2_y) dmuD_hi_box
        let yq_den := Nat.add yR (fmulLo H0A_lo qR)
        let T2_om_cap := match yq_den with | 0 => 0 | _ => fmulHi (fdivHi 2097152 (Nat.mul 5 (Nat.add (Nat.mul 16 yL) 65536))) (mulDivHi yR qR yq_den)
        let use_cap := nlt T2_om_cap (fmulLo T2_om_lin omR)
        let t2_c0_extra := match use_cap with | true => T2_om_cap | false => 0
        let Q_extra_om := match use_cap with | true => 0 | false => T2_om_lin
        let t2_c0_2 := fdivHi t2_c0_extra (Nat.add 65536 wL)
        let Q_extra_om2 := fdivHi Q_extra_om (Nat.add 65536 wL)
        let T2_c0_2 := fdivHi T2_c0 (Nat.add 65536 wL)
        let r0A_hi := Nat.add 65536 (fdivHi yR 327680)
        let r0A_lo := Nat.add 65536 (fdivLo yL 327680)
        let a0 := fdivLo wL (Nat.mul 2 (Nat.sub 65536 wL))
        let ch := Nat.sub 65536 a0
        let ce := fdivHi (fmulHi wR (Nat.sub 65536 wR)) (Nat.sub 65536 (Nat.mul 2 wR))
        let H0A_1mp_lo := fmulLo (Nat.sub 65536 pR) H0A_lo
        let Nx := match Nat.ble X0_hi (Nat.add X0_lo 16) with
          | true => 1
          | false => match sm with | 0 => 1 | 1 => 2 | 2 => 4 | _ => 8
        let dX0 := Nat.sub X0_hi X0_lo
        match b_exact with
        | 0 =>
          match Nat.ble 65536 (Nat.mul 3 wR) with
          | true => false
          | false =>
            let d1L := Nat.sub 65536 (Nat.div (Nat.mul 5 wL) 2)
            match d1L with
            | 0 => false
            | _ =>
              let d1sq := fmulHi d1L d1L
              let f1L := fdivLo (fmulLo (Nat.sub 65536 (Nat.mul 2 wL)) (Nat.sub 65536 (fmulHi sR_eff wL))) d1sq
              let df1n := Nat.sub (Nat.sub 196608 sR_eff) (fmulHi (Nat.sub 327680 (Nat.div (Nat.mul 3 sR_eff) 2)) wL)
              let d1cu := fmulHi d1sq d1L
              let d_f1L := match d1cu with | 0 => 0 | _ => fdivLo df1n d1cu
              fN wL fun wL => fN wR fun wR => fN sL_eff fun sL_eff => fN sR_eff fun sR_eff =>
              fN pL fun pL => fN pR fun pR => fN qL fun qL => fN qR fun qR =>
              fN H0A_lo fun H0A_lo => fN H0A_1mp_lo fun H0A_1mp_lo => fN g_lo_box fun g_lo_box =>
              fN g_hi_box fun g_hi_box => fN gap_lo fun gap_lo => fN aD_lo fun aD_lo => fN aD_hi fun aD_hi =>
              fN extra_lo fun extra_lo => fN extra_hi fun extra_hi => fN r_w_lo fun r_w_lo => fN r_w_hi fun r_w_hi =>
              fN r0A_lo fun r0A_lo => fN r0A_hi fun r0A_hi => fN T2_c0 fun T2_c0 => fN t2_c0_extra fun t2_c0_extra =>
              fN Q_extra_om fun Q_extra_om => fN T2_c0_2 fun T2_c0_2 => fN t2_c0_2 fun t2_c0_2 =>
              fN Q_extra_om2 fun Q_extra_om2 => fN a0 fun a0 => fN ch fun ch => fN ce fun ce =>
              fN f1L fun f1L => fN d_f1L fun d_f1L => fN X0_lo fun X0_lo => fN dX0 fun dX0 =>
              let mc_box := mobiusMcHiCore wL wR sL_eff sR_eff f1L d_f1L g_lo_box
              checkBinsAux (checkOneBin vt 0 can_Dp1 t3m oid disc
                wL wR sL_eff sR_eff pL pR yL yR qL qR H0A_lo H0A_1mp_lo g_lo_box g_hi_box gap_lo
                aD_lo aD_hi extra_lo extra_hi r_w_lo r_w_hi
                r0A_lo r0A_hi T2_c0 t2_c0_extra Q_extra_om T2_c0_2 t2_c0_2 Q_extra_om2 a0 ch ce
                1 f1L d_f1L mc_box cb tau_max mvtA1_hi mvtE1_hi gW1_lo dmuD_hi_box can_U2 u2_eps ep_tan_box)
                X0_lo dX0 Nx Nx 0
        | _ => false
def evalTagCont (tag : Nat) (vt : VTable) (b_exact : Nat) (can_Dp1 : Bool)
    (wL wR sL_eff sR_eff pL pR yL yR uL uR : Nat) : Bool :=
  match bor (bor (ngt pL pR) (ngt uL uR)) (ngt yL yR) with
  | true => true
  | false =>
    match vt with
    | VTable.mk _ _ omL omR _ _ _ _ _ _ _ =>
      let b0_lo := betaLo yL
      let b0_hi := betaHi yR
      let H0A_lo := Nat.sub 65536 (fmulHi b0_hi omR)
      let H0A_hi := Nat.sub 65536 (fmulLo b0_lo omL)
      let X0_hi := Nat.sub 65536 (fmulLo (fmulLo (Nat.sub 65536 pR) (Nat.sub 65536 yR)) (Nat.sub 65536 (fmulHi H0A_hi uR)))
      match Nat.ble X0_hi 64 with
      | true => true
      | false => match tag with
        | 0 => false
        | t + 1 =>
          let X0_lo := nmax 64 (Nat.sub 65536 (fmulHi (fmulHi (Nat.sub 65536 pL) (Nat.sub 65536 yL)) (Nat.sub 65536 (fmulLo H0A_lo uL))))
          match bor (Nat.ble 65536 X0_lo) (ngt X0_lo X0_hi) with
          | true => false
          | false =>
            let qL := fmulLo uL (Nat.sub 65536 yR)
            let qR := fmulHi uR (Nat.sub 65536 yL)
            evalTagCore t vt b_exact can_Dp1 wL wR sL_eff sR_eff pL pR yL yR uL uR H0A_lo H0A_hi qL qR X0_lo X0_hi
def evalTag (tag : Nat) (vt : VTable) (b_exact : Nat) (can_Dp1 : Bool)
    (wL0 wR0 sL0 sR0 yL yR uL uR : Nat) : Bool :=
  match b_exact with
  | 0 =>
    match can_Dp1 with
    | true =>
      let wR := nmin wR0 9363
      match ngt wL0 wR with | true => true | false => evalTagCont tag vt 0 true wL0 wR 65536 65536 wL0 wR yL yR uL uR
    | false =>
      let sR_eff := match ngt wL0 0 with
        | true => nmin (nmin sR0 (fdivHi 9363 wL0)) (fdivHi 65536 (Nat.add 65536 wL0))
        | false => sR0
      match ngt sL0 sR_eff with
      | true => true
      | false =>
        let pL := fmulLo sL0 wL0
        let pR := nmin 9363 (nmin (fmulHi sR_eff wR0) (fdivHi wR0 (Nat.add 65536 wR0)))
        evalTagCont tag vt 0 false wL0 wR0 sL0 sR_eff pL pR yL yR uL uR
  | _ => false
def chooseAxis (b_exact : Nat) (can_Dp1 : Bool) (vR wL wR sL sR yL yR uL uR : Nat) : Nat :=
  let p_est := match can_Dp1 with
    | true => match b_exact with | 0 => wL | _ => Nat.div 65536 b_exact
    | false => match b_exact with | 0 => fmulLo sL wL | _ => sL
  let X0_est := nmax 64 (Nat.add (Nat.add yL p_est) (Nat.div (fmulLo uL (Nat.sub 65536 yR)) 2))
  let c0 := band (Nat.beq b_exact 0) (ngt (Nat.sub wR wL) 1)
  let c1 := band (match can_Dp1 with | true => false | false => true) (ngt (Nat.sub sR sL) 1)
  let c2 := ngt (Nat.sub yR yL) 1
  let c3 := ngt (Nat.sub uR uL) 1
  let sc0 := match c0 with | true => Nat.div (Nat.mul (Nat.mul 2500 (Nat.sub wR wL)) 65536) X0_est | false => 0
  let sc1 := match c1 with
    | true => match b_exact with
      | 0 => Nat.add (Nat.div (Nat.mul (Nat.mul 2000 (Nat.sub sR sL)) wR) X0_est) (Nat.mul 100 (Nat.sub sR sL))
      | _ => Nat.div (Nat.mul (Nat.mul 2000 (Nat.sub sR sL)) 65536) X0_est
    | false => 0
  let c2k := match b_exact with | 0 => 1500 | _ => 900
  let c3k := match b_exact with | 0 => 1000 | _ => 500
  let sc2 := match c2 with | true => Nat.div (Nat.mul (Nat.mul c2k (Nat.sub yR yL)) 65536) X0_est | false => 0
  let sc3 := match c3 with
    | true => Nat.add (Nat.div (Nat.mul (Nat.mul c3k (Nat.sub uR uL)) (nmax (Nat.sub 65536 yR) 256)) X0_est)
                      (Nat.div (Nat.mul (Nat.mul 200 (Nat.sub uR uL)) 65536) (nmax vR 1))
    | false => 0
  let upd (ba bs : Nat) (can : Bool) (ax sc : Nat) (k : Nat → Nat → Nat) : Nat :=
    match can with
    | false => k ba bs
    | true => match bor (Nat.beq ba 4) (ngt sc bs) with | true => k ax sc | false => k ba bs
  upd 4 0 c0 0 sc0 fun a0 s0 =>
  upd a0 s0 c1 1 sc1 fun a1 s1 =>
  upd a1 s1 c2 2 sc2 fun a2 s2 =>
  upd a2 s2 c3 3 sc3 fun a3 _ => a3
inductive H4Tree
  | leaf (tag : Nat)
  | step (l r : H4Tree)
  | rep (d : Nat) (sub : H4Tree)
  | auto1 (fuel t1 : Nat)
  | auto2 (fuel t1 t2 : Nat)
  | auto3 (fuel t1 t2 t3 : Nat)
def checkAutoTry (vt : VTable) (b_exact : Nat) (can_Dp1 : Bool) (t1 t2 t3 wL wR sL sR yL yR uL uR : Nat) : Bool :=
  match evalTag t1 vt b_exact can_Dp1 wL wR sL sR yL yR uL uR with
  | true => true
  | false => match t2 with
    | 0 => false
    | _ => match evalTag t2 vt b_exact can_Dp1 wL wR sL sR yL yR uL uR with
      | true => true
      | false => match t3 with
        | 0 => false
        | _ => evalTag t3 vt b_exact can_Dp1 wL wR sL sR yL yR uL uR
def checkAuto (vt : VTable) (b_exact : Nat) (can_Dp1 : Bool) (t1 t2 t3 : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, wL, wR, sL, sR, yL, yR, uL, uR =>
    checkAutoTry vt b_exact can_Dp1 t1 t2 t3 wL wR sL sR yL yR uL uR
  | f + 1, wL, wR, sL, sR, yL, yR, uL, uR =>
    match checkAutoTry vt b_exact can_Dp1 t1 t2 t3 wL wR sL sR yL yR uL uR with
    | true => true
    | false =>
      let vR := match vt with | VTable.mk _ vR _ _ _ _ _ _ _ _ _ => vR
      match chooseAxis b_exact can_Dp1 vR wL wR sL sR yL yR uL uR with
      | 0 => fN (Nat.div (Nat.add wL wR) 2) fun m =>
             match checkAuto vt b_exact can_Dp1 t1 t2 t3 f wL m sL sR yL yR uL uR with
             | true => checkAuto vt b_exact can_Dp1 t1 t2 t3 f m wR sL sR yL yR uL uR | false => false
      | 1 => fN (Nat.div (Nat.add sL sR) 2) fun m =>
             match checkAuto vt b_exact can_Dp1 t1 t2 t3 f wL wR sL m yL yR uL uR with
             | true => checkAuto vt b_exact can_Dp1 t1 t2 t3 f wL wR m sR yL yR uL uR | false => false
      | 2 => fN (Nat.div (Nat.add yL yR) 2) fun m =>
             match checkAuto vt b_exact can_Dp1 t1 t2 t3 f wL wR sL sR yL m uL uR with
             | true => checkAuto vt b_exact can_Dp1 t1 t2 t3 f wL wR sL sR m yR uL uR | false => false
      | 3 => fN (Nat.div (Nat.add uL uR) 2) fun m =>
             match checkAuto vt b_exact can_Dp1 t1 t2 t3 f wL wR sL sR yL yR uL m with
             | true => checkAuto vt b_exact can_Dp1 t1 t2 t3 f wL wR sL sR yL yR m uR | false => false
      | _ => false
def checkRep (vt : VTable) (b_exact : Nat) (can_Dp1 : Bool)
    (go : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, wL, wR, sL, sR, yL, yR, uL, uR => go wL wR sL sR yL yR uL uR
  | d + 1, wL, wR, sL, sR, yL, yR, uL, uR =>
    let vR := match vt with | VTable.mk _ vR _ _ _ _ _ _ _ _ _ => vR
    match chooseAxis b_exact can_Dp1 vR wL wR sL sR yL yR uL uR with
    | 0 => fN (Nat.div (Nat.add wL wR) 2) fun m =>
           match checkRep vt b_exact can_Dp1 go d wL m sL sR yL yR uL uR with
           | true => checkRep vt b_exact can_Dp1 go d m wR sL sR yL yR uL uR | false => false
    | 1 => fN (Nat.div (Nat.add sL sR) 2) fun m =>
           match checkRep vt b_exact can_Dp1 go d wL wR sL m yL yR uL uR with
           | true => checkRep vt b_exact can_Dp1 go d wL wR m sR yL yR uL uR | false => false
    | 2 => fN (Nat.div (Nat.add yL yR) 2) fun m =>
           match checkRep vt b_exact can_Dp1 go d wL wR sL sR yL m uL uR with
           | true => checkRep vt b_exact can_Dp1 go d wL wR sL sR m yR uL uR | false => false
    | 3 => fN (Nat.div (Nat.add uL uR) 2) fun m =>
           match checkRep vt b_exact can_Dp1 go d wL wR sL sR yL yR uL m with
           | true => checkRep vt b_exact can_Dp1 go d wL wR sL sR yL yR m uR | false => false
    | _ => false
def checkTree (vt : VTable) (b_exact : Nat) (can_Dp1 : Bool) :
    H4Tree → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | H4Tree.leaf t, wL, wR, sL, sR, yL, yR, uL, uR =>
    evalTag t vt b_exact can_Dp1 wL wR sL sR yL yR uL uR
  | H4Tree.auto1 f t1, wL, wR, sL, sR, yL, yR, uL, uR =>
    checkAuto vt b_exact can_Dp1 t1 0 0 f wL wR sL sR yL yR uL uR
  | H4Tree.auto2 f t1 t2, wL, wR, sL, sR, yL, yR, uL, uR =>
    checkAuto vt b_exact can_Dp1 t1 t2 0 f wL wR sL sR yL yR uL uR
  | H4Tree.auto3 f t1 t2 t3, wL, wR, sL, sR, yL, yR, uL, uR =>
    checkAuto vt b_exact can_Dp1 t1 t2 t3 f wL wR sL sR yL yR uL uR
  | H4Tree.rep d sub, wL, wR, sL, sR, yL, yR, uL, uR =>
    checkRep vt b_exact can_Dp1 (checkTree vt b_exact can_Dp1 sub) d wL wR sL sR yL yR uL uR
  | H4Tree.step l r, wL, wR, sL, sR, yL, yR, uL, uR =>
    let vR := match vt with | VTable.mk _ vR _ _ _ _ _ _ _ _ _ => vR
    match chooseAxis b_exact can_Dp1 vR wL wR sL sR yL yR uL uR with
    | 0 => fN (Nat.div (Nat.add wL wR) 2) fun m =>
           match checkTree vt b_exact can_Dp1 l wL m sL sR yL yR uL uR with
           | true => checkTree vt b_exact can_Dp1 r m wR sL sR yL yR uL uR | false => false
    | 1 => fN (Nat.div (Nat.add sL sR) 2) fun m =>
           match checkTree vt b_exact can_Dp1 l wL wR sL m yL yR uL uR with
           | true => checkTree vt b_exact can_Dp1 r wL wR m sR yL yR uL uR | false => false
    | 2 => fN (Nat.div (Nat.add yL yR) 2) fun m =>
           match checkTree vt b_exact can_Dp1 l wL wR sL sR yL m uL uR with
           | true => checkTree vt b_exact can_Dp1 r wL wR sL sR m yR uL uR | false => false
    | 3 => fN (Nat.div (Nat.add uL uR) 2) fun m =>
           match checkTree vt b_exact can_Dp1 l wL wR sL sR yL yR uL m with
           | true => checkTree vt b_exact can_Dp1 r wL wR sL sR yL yR m uR | false => false
    | _ => false
structure BitSt where
  cur : Nat
  rem : Nat
  rest : List Nat
def fBS (v : Nat) (k : Nat → Nat × BitSt) : Nat × BitSt := match v with | 0 => k 0 | n + 1 => k (Nat.add n 1)
def getNth : Nat → List Nat → Nat
  | _, [] => 0
  | 0, w :: _ => w
  | n + 1, _ :: ws => getNth n ws
def lookupTagW (idx : Nat) (tws : List Nat) : Nat :=
  let w := getNth (Nat.div idx 15) tws
  let p := Nat.pow 65536 (Nat.mod idx 15)
  Nat.mod (Nat.div w p) 65536
def readBits (n : Nat) (st : BitSt) : Nat × BitSt :=
  match st with
  | BitSt.mk cur rem rest =>
    match Nat.ble n rem with
    | true =>
      let pow2 := Nat.pow 2 n
      fBS (Nat.mod cur pow2) fun v =>
      fBS (Nat.div cur pow2) fun cur' =>
      fBS (Nat.sub rem n) fun rem' =>
      (v, BitSt.mk cur' rem' rest)
    | false =>
      match rest with
      | [] => (cur, BitSt.mk 0 0 [])
      | w :: ws =>
        let need := Nat.sub n rem
        let powNeed := Nat.pow 2 need
        fBS (Nat.add cur (Nat.mul (Nat.mod w powNeed) (Nat.pow 2 rem))) fun v =>
        fBS (Nat.div w powNeed) fun cur' =>
        fBS (Nat.sub 240 need) fun rem' =>
        (v, BitSt.mk cur' rem' ws)
def readTagW (tws : List Nat) (st : BitSt) : Nat × BitSt :=
  match readBits 1 st with
  | (0, st1) =>
    match readBits 4 st1 with
    | (idx, st2) => fBS (lookupTagW idx tws) fun t => (t, st2)
  | (_, st1) =>
    match readBits 1 st1 with
    | (0, st2) =>
      match readBits 6 st2 with
      | (idx, st3) => fBS (lookupTagW (Nat.add 16 idx) tws) fun t => (t, st3)
    | (_, st2) =>
      match readBits 10 st2 with
      | (idx, st3) => fBS (lookupTagW (Nat.add 80 idx) tws) fun t => (t, st3)
def decodeTreeAuxW (tws : List Nat) : Nat → BitSt → H4Tree × BitSt
  | 0, st => (H4Tree.leaf 0, st)
  | fuel + 1, st =>
    match readBits 2 st with
    | (0, st1) =>
      match decodeTreeAuxW tws fuel st1 with
      | (l, st2) =>
        match decodeTreeAuxW tws fuel st2 with
        | (r, st3) => (H4Tree.step l r, st3)
    | (1, st1) =>
      match readTagW tws st1 with
      | (t, st2) => (H4Tree.leaf t, st2)
    | (2, st1) =>
      match readBits 4 st1 with
      | (d, st2) =>
        match decodeTreeAuxW tws fuel st2 with
        | (sub, st3) => (H4Tree.rep d sub, st3)
    | (_, st1) =>
      match readBits 2 st1 with
      | (subop, st2) =>
        match readBits 4 st2 with
        | (f, st3) =>
          match subop with
          | 0 =>
            match readTagW tws st3 with
            | (t1, st4) => (H4Tree.auto1 f t1, st4)
          | 1 =>
            match readTagW tws st3 with
            | (t1, st4) =>
              match readTagW tws st4 with
              | (t2, st5) => (H4Tree.auto2 f t1 t2, st5)
          | _ =>
            match readTagW tws st3 with
            | (t1, st4) =>
              match readTagW tws st4 with
              | (t2, st5) =>
                match readTagW tws st5 with
                | (t3, st6) => (H4Tree.auto3 f t1 t2 t3, st6)
def decodeTreeW (tws : List Nat) (words : List Nat) : H4Tree :=
  match decodeTreeAuxW tws 131072 (BitSt.mk 0 0 words) with
  | (tr, _) => tr
structure ShardSpec where
  vt : VTable
  b_ex : Nat
  dp1 : Bool
  ws : List Nat
  wL : Nat
  wR : Nat
  sL : Nat
  sR : Nat
  yL : Nat
  yR : Nat
  uL : Nat
  uR : Nat
def checkBatch (tws : List Nat) : List ShardSpec → Bool
  | [] => true
  | ShardSpec.mk vt b d ws wL wR sL sR yL yR uL uR :: rest =>
    match checkTree vt b d (decodeTreeW tws ws) wL wR sL sR yL yR uL uR with
    | true => checkBatch tws rest
    | false => false
private def vt_v14_11 : VTable := .mk 49152 57344 18915 21885 37585 41676 14002 17318 23860 27951 [.mk 1152480 332640 660960 246240 1536640 881280 328320,.mk 1771875 591675 1126755 468195 2025000 1287720 535080,.mk 1256752 373680 736560 280368 1624448 952704 362880,.mk 1626750 527926 1014398 412286 1917000 1196104 486472,.mk 1370040 419544 820152 319032 1716960 1028832 400608,.mk 1493100 470764 912492 362796 1814400 1109888 441728]
private abbrev v11 := vt_v14_11
private def vt_v8_5 : VTable := .mk 40960 49152 15660 18916 32640 37586 10612 14003 27950 32896 [.mk 714025 170625 355625 115625 1142440 569000 185000,.mk 1152480 332640 660960 246240 1536640 881280 328320,.mk 786526 195350 403550 134750 1212744 622920 208200,.mk 1048208 291600 585360 212112 1448832 809856 293760,.mk 865956 223460 457380 156900 1287104 680896 233920,.mk 952952 255384 517752 182520 1365728 743136 262368]
private abbrev v26 := vt_v8_5
private def vt_v8_7 : VTable := .mk 57344 65536 21884 24576 41675 45056 17317 20480 20480 23861 [.mk 1771875 591675 1126755 468195 2025000 1287720 535080,.mk 2621440 983040 1802240 819200 2621440 1802240 819200,.mk 1917000 655424 1239112 524104 2133000 1379336 583688,.mk 2424832 888832 1642496 733184 2490368 1687552 753664,.mk 2073600 725760 1361920 586432 2246400 1476352 636160,.mk 2242560 803328 1496064 655872 2365440 1579008 692736]
private abbrev v27 := vt_v8_7
private def twAll : List Nat := [0x9980208080a12090295080b029712980d9808070c980398089802980808,0x3961398129b039c080c0296039712080c970897089b080512970c08029b,0x139c120a129c02070d9712050c07039b0809120b089c029c120702050806,0x1296099c139b129a0201120c0317139708010206029a09970005020b1206,0x89a0c05034713470948099b0c950395091703480c06000113080c960318,0xd9c1295020a0d960c0b03150947131703160308009a0c9c0c9b1348020c,0x34609081408090b094b090c039a0c830d9b009b09180345140508961316,0x916139a02810d17140100091307049513180c81131509380c0103071299,0x12010d880803034b06950c82009c030114060d950c0c0d1809370338000a,0x94c032809960d16030b03370496134b13370c0a0802134613960c84094a,0x49808881305130b031b0883069a0302134c092813060c88030c09071338,0xd9a0927049b069608950c9a1301099a034c0946009914020949031c0d08,0x1395130c091b090a12880d02091a033500950204034a0299140706050306,0x202139909150d0704970d87069b0388130203360d4705960d371327031a,0x133b130a0d480305091913880d15049c0c020899030a069c009809060d28,0x93b1328040510960117009600971005088213490e97020309360f971326,0x59c0c8605951097134a0902093c0804091c0d0313190118033b09030988,0x9010909000c131c02880282028300070d04059805970d380325059b1309,0x385013a0697000813360d011345030303990c991287010107970c87074c,0x31909261403148200060d461198049a033c03c8032b0e05088101160284,0x7960148079b079c03270da70db8148303a80c0408870d270e8314950884,0x945000b0d450c030e080209132903b8131b0f9b1404011c03ab15380e95,0x904132b074b1083149709990e961496131a109814810dc6119c0e07014a,0x38c1099048505880d990401100a0326059a120201190329040b030403c7,0x128b1304028a09390198019913a7092a093a019c038b1095019b05360f96,0x1020e980115010b133a109b0795040a092904060f9803b703870c090d86,0x386092b109c0925109a]
private abbrev Sp := ShardSpec.mk
private abbrev Cb (xs : List ShardSpec) : Type := PLift (checkBatch twAll xs = true)
private abbrev T := true
private abbrev F := false
private def c0 : Cb [Sp v26 0 F [0xd0083420d020d020d083400834083420d0834020d020d083420d00834000,0x34083420d0834020d00083420d020d020d020d0834020d08340834083420,0xd0083420d020d020d0834020d08340834083420d0020d020d083420d008,0x83420d08340834083420d020d000834020d0834083420d00834083420d02,0x3408340020d020d08340834083420d020d0083420d0834020d083420d000,0x20d08340834020d0834083420d0083420d08340020d083420d020d020d08,0x83420d0020d0083420d020d08340834020d083420d020d00083420d020d0,0x20d0834083420d020d0834020d083400834083420d020d0834083420d00] 0 910 32768 65536 10240 11264 0 3072] := ⟨by decide +kernel⟩
private def c1 : Cb [Sp v11 0 F [0x94025094094025094094250094250250009425094094094094250250000,0x509425025025094002509425094002509425094009425094002509425025,0x940cd03340cd00334033402503340cd00cd033400cd00cd000250940942,0xcd00cd033400940cd03340cd00cd0334003340cd000940cd02503340cd00,0x340cd00cd03340cd0003340cd025033400cd033403340cd0000942503340,0x40cd003340cd00cd0334000942503340cd00cd00940cd033403340cd0003,0x3340cd00cd00cd00cd02509403340cd000cd033403340cd000cd0334033,0x25] 0 3641 0 65536 0 8192 28672 57344] := ⟨by decide +kernel⟩
private def c2 : Cb [Sp v27 0 F [0xcb40032d032d0cb40cb432d032d0cb4032d0cb40cb40cb432d032d00000,0x2d0cb432d00cb40cb40cb432d0cb4032d032d00cb432d0cb40cb432d032d,0x432d000cb40cb432d0cb40cb432d032d0cb40032d000cb432d032d032d03,0x2d0cb4032d032d032d0cb432d00cb40cb4032d0cb432d032d032d0cb40cb,0x2d032d0cb400cb40cb432d0cb40cb40032d0cb40cb40cb432d00cb40cb43,0x32d0cb40cb40cb432d0032d032d0cb40cb432d032d0cb40032d0cb40cb43,0x5d45d41755d45d405d5755d45d41755d575005d5755d41755d400cb432d0,0x1755d45d45d5751755d405d575175175] 0 3641 0 65536 4096 8192 0 8192] := ⟨by decide +kernel⟩
private def c3 : Cb [Sp v26 0 F [0xd0083420d020d08340834020d020d0834083420d020d008340083420d00,0xd0834020d0834083420d00834083420d020d00020d0834020d083408342,0xd0020d0834083420d0083420d020d0834020d020d083408340083420d02,0x8340083420d020d0834020d020d08340834020d083408340834083420d02,0x20d0834020d0834083420d020d00834083420d020d08340834020d0020d0,0x834083420d0083420d020d0834020d020d0834083400083420d0083420d0,0x83408340083420d020d0834020d0834083420d00834083420d020d0020d0,0x20d0834083420d00834083420d020d0083420d020d0834020d020d0] 910 1820 32768 65536 10240 12288 0 3072,Sp v26 0 F [0x41] 0 1820 0 32768 12288 14336 0 3072] := ⟨by decide +kernel⟩
private def c4 : Cb [Sp v26 0 F [0xd020d083400834083420d020d08340834020d0834083420d020d0020d000,0xd0ff400ff401f747dd07dd07dd1f74020d08340834083420d0083420d020,0xff43fd03fd03fd0ff403fd0ff40ff40ff43fd003fd03fd0ff43fd00ff43f,0xd1f7403d4f53d43d4f50f5003d403fd0ff40ff43fd00ff40ff43fd03fd00,0xcd2b34acd0acd0acd2b342b3400acd07dd1f741f747dd01f741f747dd07d,0x1a251002b34acd0acd2b340acd0acd2b34acd02b342b34acd2b340acd00a,0x51a25128d128946881468944a344a251a20144a344a251a25128851a25] 0 910 32768 65536 12288 13312 0 3072,Sp v26 0 F [0x51] 0 1820 0 32768 14336 16384 0 6144] := ⟨by decide +kernel⟩
private def c5 : Cb [Sp v26 0 F [0x9442881468944a344a251a2051a25128d10a344a34428946894688005100,0x4689468851a251a20144a344a344289468d10a21468d10a34688144a3468,0x344a344a21468944a344a251a251000a251a25128d128851a25128d12881,0x4a34428946894688510a344a34428d128d100a344a34428946894688510a,0x31d1462c4345345d14d1462c4d140a34] 0 3641 0 65536 40960 49152 0 49152,Sp v26 0 F [0x51] 0 1820 0 32768 16384 18432 0 6144] := ⟨by decide +kernel⟩
private def c6 : Cb [Sp v26 0 F [0x53543540354354d50d50d5354354354d50d500d50354d50d50d535435400,0x8851a34428946894400a3468851a34400b16c52c50d5354354354d50d50d,0x51a21468d10a34428d10a346885128d1a2144028d1289468851a251a2146,0x8d10a344a214689468851a251a214688014689468851a251a34400a344a2,0x51a251a21468851a2510a344a34428d128d10a344028d12] 1820 3641 32768 65536 8192 10240 0 6144,Sp v26 0 F [0x3264] 1820 3641 0 32768 16384 20480 0 6144] := ⟨by decide +kernel⟩
private def c7 : Cb [Sp v26 0 F [0x43d403d43d4f50f50f53d43d43d43d4f50f50f500f503d4f50f53d43d400,0x5cd7350cd4cd735cd433500335cd40b14f53d43d43d4f50f50f50f53d43d,0x5335cd7350cd40335cd4cd4cd735335cd40cd735335335cd4cd4335cd433,0x35335cd40cd735335335cd4cd4335cd4cd4cd7353350cd7350cd735cd433,0xd40cd735335cd4335cd4335cd4cd4cd4335cd4cd4cd735335cd433500cd7,0x335cd4cd7350cd7350cd735335cd43350cd735335335cd4cd7350c] 1820 3641 32768 65536 12288 14336 0 6144,Sp v26 0 F [0x3264] 0 3641 0 32768 20480 24576 0 12288] := ⟨by decide +kernel⟩
private def c8 : Cb [Sp v11 0 F [0xa251a251289468944a214689468944a344a2051a251a25128d1288014400,0x4a21468944a344a214689468944a34400a21468d128851a344a2051a3440,0x8d128d128d10a214688144a346894428d1a251028d10a251a25128946894,0x2894689440289468944a344a21468944a344a201468946894688510a3442,0xa344a344a251a2051a25128d1] 0 910 32768 65536 17408 18432 0 3584,Sp v26 0 F [0xd5354] 0 3641 0 32768 24576 28672 0 12288] := ⟨by decide +kernel⟩
private def c9 : Cb [Sp v11 0 F [0x284290a10a42810a04290a10a4290a010a10a4284290a10a428042800104,0xa004290a10a42810a4284290a010a10a4284284290a10a042810a4290a04,0x4290a10a4290a010a04290a10a10a42842810a4284284284290a10a42810,0x42810a4290a010a4284284290a10a42810a10a428010a4284290a10a0428,0x18da251a251a21442880c6d1a2031a51a2031a0031a51a2004290a10a428,0xea3a8ea03a8ea3a803a864750751d4750323a99001d40] 0 3641 0 65536 28672 32768 0 14336,Sp v11 0 F [0x20d0834] 0 1820 0 32768 12288 14336 0 3584] := ⟨by decide +kernel⟩
private def c10 : Cb [Sp v26 0 F [0x7a21e8001284a04a12804a728493964c9002592072c90250949324394000,0x12495095095920000bfa2fe82fe8bfa021e887a087a21e8087a21e821e88,0x4a012649264849924992499212648024b26484a92a0092a4a92849924992,0xa68ba281a2e8ba29a28012f1388004a1284a12801284a01284a12804a128,0xbaaeaa6aa0017a05e817a017a017a05e8005e817a05e805e8068ba2e8a68,0x1284a04a04a12804a12812811227117f4e22fe87117f4e206a] 1820 3641 0 65536 0 4096 6144 12288,Sp v26 0 F [0x20d08340834] 0 1820 0 32768 10240 12288 0 3072] := ⟨by decide +kernel⟩
private def c11 : Cb [Sp v26 0 F [0xb432d0000cb432d032d032d0cb432d0032d0cb40cb40cb432d0cb40cb400,0xcb40cb432d0cb40cb432d0032d032d0cb432d032d0cb400cb4032d0cb40c,0xcb432d032d0cb400cb432d0cb40cb432d000cb432d0032d0cb40cb432d00,0xcb432d032d0032d0cb40cb40cb432d0cb40cb40032d0cb40cb432d0032d0,0xcb40cb432d0cb40cb432d0032d00cb432d032d0cb4000cb432d032d032d0,0x2d032d0cb40032d0cb400cb432d032d0cb4032d032d0cb432d032d0cb400,0x32d0cb432d000cb432d00cb432d032d0cb40cb40cb432d0032d0cb40cb43,0x32d0cb40cb432d00cb432d0cb40cb400cb432d032d0cb40] 910 1820 0 65536 4096 6144 0 3072,Sp v26 0 F [0x1468944] 0 3641 0 32768 16384 20480 6144 12288] := ⟨by decide +kernel⟩
private def c12 : Cb [Sp v26 0 F [0xa25128d128851a21468944a251a25128851a251a2510a344a344a2005100,0x5128d128d10a34428d128944a344a2510a344a344a21468946894400a251,0xd1028851a344a2051a25128d12885128d1a2144a3468851028d1a251a200,0x4a344a251a20144a344a3442894689468851028d128d12885128d1a21468,0x51a25128d12894688146894] 0 910 32768 65536 16384 17408 0 3072,Sp v11 0 F [0x20d08340834] 0 1820 0 32768 10240 12288 0 3584] := ⟨by decide +kernel⟩
private def c13 : Cb [Sp v11 0 F [0x505154551405154551405154514551545014551451545014551451545000,0x545514000515451451451455145154505154551405154551401455145154,0x154505154551405154514551405154514551545014551451545014551451,0x1024c9c2061c2619218709864818709264e1000254952542549501455145,0x4a1281284a01284a04a12801284a04a12804a1281284a0061c249c21270e,0x1284a12804a1284a004a1281284a00] 0 1820 0 65536 0 2048 3584 7168,Sp v26 0 F [0xc990c990] 1820 3641 0 32768 12288 16384 0 6144] := ⟨by decide +kernel⟩
private def c14 : Cb [Sp v26 0 F [0xb432d032d0cb400cb4032d0cb432d0000cb432d0cb4032d0cb40cb432d00,0xb432d000cb4032d0cb40cb432d00cb40cb432d0cb40cb432d0032d032d0c,0x32d0cb4032d0cb40cb40cb432d032d032d0cb400cb432d032d0cb40cb40c,0x32d0cb4032d0cb40cb432d032d0032d0cb40cb432d00cb432d0cb40cb400,0x32d032d0cb432d032d00cb40cb432d0cb40cb4032d00cb432d000cb432d0,0x2d032d0032d0cb40cb40cb432d032d032d0cb40032d00cb432d032d0cb40,0x32d032d0cb40cb432d032d000cb432d00cb432d032d032d0cb40cb40cb43,0x32d0cb40cb40cb40cb432d0cb4032d00cb432d0] 910 1820 0 65536 6144 8192 0 3072,Sp v27 0 F [0xf5094257498d0] 0 3641 0 65536 8192 16384 32768 49152,Sp v26 0 F [0xf5] 0 1820 0 32768 18432 20480 0 6144] := ⟨by decide +kernel⟩
private def c15 : Cb [Sp v27 0 F [0x20d000834083420d0834083420d0083420d020d020d083408340020d000,0x3420d083400834020d083420d020d020d08340834020d08340834083420d,0x44a344a34428d128946894400f5083420d020d083420d0020d020d083408,0x51a3440a251a344a251a2510a344a251a25100a20051a251a21468946881,0x468946894400f5a344a344289468d128946894428d1289468944028851a2,0x14689468851a2144a344a344a21] 0 910 32768 65536 18432 20480 0 4096,Sp v11 0 F [0xd5354] 0 3641 0 32768 20480 24576 0 7168,Sp v11 0 F [0x1224] 0 3641 0 32768 24576 28672 0 14336,Sp v26 0 F [0x9] 0 3641 0 32768 28672 32768 0 12288] := ⟨by decide +kernel⟩
private def c16 : Cb [Sp v27 0 F [0x8d10a251a344289468d10a2051a344289468946885128d128d10a2000510,0x6084120c120c12081468944a344a21468d128851a25128d128d10a20146,0x50f53d4f50f503d43d4f53d40f53d4f500f503d4f50f50f53d43d43d4083,0x89468d10a214689468851a251a2051a251a2510a344a344a251a2510000f,0x1468944a344a21468944a3468851028d12] 0 3641 0 65536 32768 40960 0 16384,Sp v27 0 F [0x9324] 455 910 0 65536 0 1024 0 2048,Sp v27 0 F [0xf53d4] 0 3641 0 32768 20480 24576 0 8192,Sp v11 0 F [0x51] 0 1820 0 32768 14336 16384 0 3584] := ⟨by decide +kernel⟩
private def c17 : Cb [Sp v26 0 F [0xc3840c38430e1c21870e1308061c3870861c3840c261c38430e1c2061000,0xa8a28aa28028a00590d4b21a8590d4350d4003ed0fb43ed03ed0fb4030e1,0x264800a2a8aa2a8a28aa280a2a8aa28a2a8a00a28a2a8aa28a2a8a028aa2,0x942d0a50b42850a01264c909326481264c90932648049932492126492649,0x2cd92a5a96a501b5932648036b25b5924924c9002cd0b42942d0a142] 455 910 0 65536 0 1024 0 1536,Sp v26 0 F [0x1870e10c38430e10] 0 227 0 65536 0 256 384 768] := ⟨by decide +kernel⟩
private def c18 : Cb [Sp v11 0 F [0xb432d032d0cb40cb432d000cb432d032d032d032d0cb432d032d0000cb40,0x2d0cb4032d00cb432d00cb432d032d032d0cb40cb4032d0cb40cb40cb40c,0xb40cb40cb40cb432d032d0cb40cb432d000032d032d0cb432d00cb40cb43,0xcb432d032d0cb4032d032d032d0cb40cb432d032d032d0cb40cb40032d0c,0xcb432d00cb4032d0cb40cb432d0032d0cb432d00cb40cb40cb432d032d00,0xcb40cb40cb432d032d0032d0cb432d0032d00cb432d0cb40cb4032d032d0,0x32d0cb40cb400cb432d032d0cb40cb432d000cb40cb432d032d0cb4032d0,0x32d0cb40cb432d00cb432d032d032d0] 0 910 0 65536 8192 10240 0 3584,Sp v26 0 F [0x145514515450515450] 0 113 0 65536 0 128 192 384,Sp v11 0 F [0xf5] 0 1820 0 32768 16384 18432 0 3584] := ⟨by decide +kernel⟩
private def c19 : Cb [Sp v27 0 F [0x51008521421421485085021485085085214214850214850852140214000,0x344a344a251003d4f50f53d428d128946894428d12894689468851a251a2,0xa344a344a34428d128d102880051a251a2146894688144a344a251a2510a,0xa344a251a251006559528d1a2144a3468d10a346880510a344a251a2510,0x51a251a2146894688144a344a251a251] 0 1820 32768 65536 24576 28672 0 8192,Sp v27 0 F [0xf53d43d43d4f50f50] 910 1820 32768 65536 18432 20480 0 4096,Sp v11 0 F [0xf5] 0 1820 0 32768 18432 20480 0 7168] := ⟨by decide +kernel⟩
private def c20 : Cb [Sp v26 0 F [0x7f5fd4fd43f5fd7f5fd4fd403f5fd43f5fd7f53f50fd7f5fd4fd4fd40000,0xd7f53f53f5fd7f53f50fd7f5fd4fd40fd7f5fd7f500fd7f503f5fd4fd4fd,0xfd7f53f5fd43f5fd7f53f5fd43f5fd400fd7f5fd43f5fd7f5fd4fd400f,0x7f5fd40fd7f50fd400fd7f53f53f5fd43f5fd4fd4fd7f5fd4fd7f50fd7f5,0xd4fd7f5fd7f50fd403f5fd43f5fd4fd4fd7f53f5fd43f50fd7f53f53f5fd,0x3f5fd4fd4fd7f50fd7f53f5fd7f53f503f5f] 0 455 0 65536 1024 2048 0 1536,Sp v11 0 F [0xfbde57953ef4e540fbd3ef4fbd00] 0 3641 0 65536 8192 16384 28672 57344] := ⟨by decide +kernel⟩
private def c21 : Cb [Sp v11 0 F [0xd032d00cb432d032d032d0cb432d0032d0cb40cb40cb432d0cb400032d00,0xcb40cb432d0cb4032d032d0cb40cb4032d0cb4032d0cb432d00cb40cb432,0xb4032d0cb40cb40cb40cb432d0cb400cb432d032d032d032d0cb432d0000,0x32d0cb432d00cb40cb432d0cb4032d00cb432d00cb432d032d032d0cb40c,0x2d0032d0cb432d0032d032d0cb40cb432d032d0cb400cb432d0cb400cb40,0x32d0cb40cb4032d0cb432d000cb432d032d00cb432d032d0cb40cb40cb43,0xcb40cb432d0032d00cb432d032d032d0cb40cb432d032d0cb400cb400cb4,0x32d0cb40cb40cb40cb432d032d0] 0 1820 0 65536 6144 8192 0 3584,Sp v27 0 F [0xd3a4d2009a69d269001d0] 1820 3641 32768 65536 20480 24576 0 8192] := ⟨by decide +kernel⟩
private def c22 : Cb [Sp v26 0 F [0xd40fd0fd7f50fd400fdfd7f5fd4fd43f5fd7f503f500fdfd40fdfd400000,0xcbd000a3428d0cbd32f4cbd0cbd32f40003f40fd00fd03f40fd00fd40fdf,0x3f5fd43f50fd7f5fd4fd7f50fd4002d4b50b5028d0a3432f4cbd32f432f4,0x3f5fd4fd4fd4fd7f5fd7f53f503f5fd4fd7f5fd4fd403f5fd43f5fd7f5,0xd7f5000b52d42d4b52d42d42d4b50b5003f5fd7f5fd406942532f4cbd094,0xb50d4350d406d435006754506740fd7f53f5fd43f5fd7f53f5fd43f5fd4f,0x1] 0 455 0 65536 512 1024 0 1536,Sp v27 0 F [0x61] 227 455 0 65536 0 512 0 1024,Sp v27 0 F [0xf5] 0 1820 0 32768 18432 20480 0 4096,Sp v27 0 F [0x9] 0 3641 0 32768 24576 28672 0 8192] := ⟨by decide +kernel⟩
private def c23 : Cb [Sp v26 0 F [0x28d10a251a25128d10a344a251a2051a251a25128851a251a25128805100,0x10a344a251a2051a251a25128851a251a2512880510a346894428d1a2510,0x85128d1a21440a3468944a344a2005128d1a21468d1028d10a251a25128d,0x4a2144a346885128d1a21440a3468944a344a201468944a344a2144a3468,0x1468944a34] 0 910 32768 65536 14336 15360 0 1536] := ⟨by decide +kernel⟩
private def c24 : Cb [Sp v11 0 F [0xde8116977a1168011681870987086130e13098430e1309870984c2610000,0x430e10c261c261c218430e13098709842cd92c966c964022db2177a11685,0x6845a045a1168116845a116801168116845a045a045a116845a000061c38,0x68116845a045a045a045a1168116845a011680045a11681168116845a011,0x28aa2a8a0166c966c8592cd92c8033a0ce8116845a045a045a1168045a11,0x28aa2a8a0a2a8aa280a2a8aa280a2a8aa2828aa28] 0 56 0 65536 0 128 0 224] := ⟨by decide +kernel⟩
private def c25 : Cb [Sp v11 0 F [0xa1281284a04a004a1281284b2400942502509400942509424c9094094000,0x281281284a04a12804a1284a004a1281284a001284a04a12804a1284a004,0x24c909593264801264c90256492a004a810204a92a12a4a84a92a00004a1,0xbd02f402f40bd00bd00bd000bd02f402f40bd00bd00bd02f400259324,0x94094250025094094250094250940002f40bd00bd02f402f40bd002f40bd,0x25094250094250940094250940094250250940250] 1820 3641 0 65536 0 4096 7168 14336] := ⟨by decide +kernel⟩
private def c26 : Cb [Sp v26 0 F [0x6bd327a87a864f50f500f500dd327a87a864f50f500f50354d50d535400,0xcd735335cd4335cd4335cd7350cd4cd735cd433500335cd4cd7350095655,0xcd4cd4cd7353350cd7350cd735cd4335335cd7350cd40335cd4cd4cd7350,0xcd4cd735335cd4335cd400cd735cd4335cd73500cd735335335cd4cd4335,0xcd735335335cd4cd7350cd73500cd735335cd4335cd4335cd4cd4335cd4,0x335cd4cd7350cd7350cd735335] 1820 3641 32768 65536 10240 12288 0 6144,Sp v27 0 F [0xf56543d43d43d5950f50f53d43d40] 1820 3641 32768 65536 24576 28672 0 8192] := ⟨by decide +kernel⟩
private def c27 : Cb [Sp v27 0 F [0x4083420d020d08340020d020d083420d020d0834083420d0008340000834,0xd020d020d020d0834083420d00834083420d020d0834020d0083420d083,0xd08340834083420d000834083420d0834083420d020d08340020d0008342,0xd020d083420d0020d020d0834083420d083400834020d083420d020d020,0xd00834083420d020d08340834083420d020d00020d08340834083408342,0x834020d020d0834083420d020d020d083408340020d0834083420d008342,0x83420d020d0083420d0834020d020d083408340083420d020d0834020d0,0x20d083420d00834] 0 1820 0 65536 16384 18432 0 4096] := ⟨by decide +kernel⟩
private def c28 : Cb [Sp v26 0 F [0xd08340834020d020d083420d020d00834020d083400083420d020d08340,0xd020d08340834083420d00020d08340834020d0834083420d0083408342,0x834083420d020d0020d08340834083420d020d020d083408340083420d02,0x83420d08340834020d0020d08340083420d020d020d08340834020d08340,0x34083400083420d0083420d020d020d0834020d0834083420d020d008340,0x834020d083408340834083420d020d0020d08340834083420d020d020d08,0x8340834083420d020d0083420d020d020d020d083408340083420d020d0,0x20d0834] 910 1820 0 65536 8192 10240 0 3072,Sp v27 0 F [0x34e90f50f53d43d434e90f50f53d4f5003d4] 1820 3641 0 65536 16384 20480 0 8192] := ⟨by decide +kernel⟩
private def c29 : Cb [Sp v26 0 F [0xd0834020d08340834083420d0020d020d083420d0083420d08340083400,0xd0020d0020d083420d0083420d083400834083420d020d0083420d020d02,0x83420d020d020d083400834083420d020d08340834020d0834083420d020,0x83420d0834020d083420d0020d020d08340834020d08340834083420d00,0x83420d020d0083420d020d08340020d083420d020d020d083408340020d0,0x20d08340834083420d020d000834083420d020d020d08340834020d08340,0x834083420d00834083420d020d08340834020d0834083420d020d000834,0x20d] 0 910 32768 65536 11264 12288 0 1536,Sp v26 0 F [0x64751d41d40751d47500c8ea641d40751d47500] 0 1820 32768 65536 24576 28672 6144 12288] := ⟨by decide +kernel⟩
private def c30 : Cb [Sp v26 0 F [0x88146885128d1289468851a25128d1028d128d128851a251a25128805100,0x44289468944a251a25128d1028d128d128851a251a25100a21468d10a346,0x2510a251a344289468d10a2051a344a251a25100289468944a34688510a3,0xa344a251a2510a251a344289468d10a2051a344a251a25100a344a251a] 0 910 32768 65536 15360 16384 0 1536,Sp v27 0 F [0xe5394394e50394e50394e50e5394e500e5394e500] 910 1820 0 65536 0 2048 0 4096] := ⟨by decide +kernel⟩
private def c31 : Cb [Sp v26 0 F [0x35cd4cd4cd4cd735cd4335335cd4cd7353350335cd7350cd735cd4033500,0xcd7350cd735335335cd7350cd4cd735cd43350cd735cd4335cd735003353,0x5335cd40cd735335cd4cd73500cd7350cd735cd4cd4335cd735335033500,0xd7353350cd735335cd4cd40cd40cd735335335335cd4cd4335cd4cd73533,0x350cd4cd735335335cd4cd4cd4335cd4cd4cd7353353350335cd4335cd4c,0x335cd7350cd7350cd7] 0 3641 0 65536 12288 16384 6144 12288,Sp v11 0 F [0x185614614615851850615851851856146140] 0 3641 0 65536 32768 40960 28672 57344] := ⟨by decide +kernel⟩
private def c32 : Cb [Sp v27 0 F [0x409425025025094250002509409425094250094002509409425094094000,0x509400942502509400250940942500942509400942509400942509402509,0x250942502509400942509425009425000094250250250940942500942502,0x509400094250250250940940942502509400250942502509402509409400,0x940094250250250250940942500942502509400094250250250940942502,0x25094250094094250] 0 3641 0 65536 0 4096 8192 16384] := ⟨by decide +kernel⟩
private def c33 : Cb [Sp v26 0 F [0x34400a251a251a21468851a251289468944a214689468851a251a2005100,0x10a346894402894689468851a21468944a251a25128851a251a2510a344a,0x2051a251a2144a344a3468814428d1a251028d128d10a251a34428d1a205,0x51a251a25128d1028d1289468944a3440289468946885128d128d10a] 0 910 32768 65536 17408 18432 0 3072,Sp v27 0 F [0x1ea7a87a9ea1ea07a9ea1ea7a87a807aa33a1ea8ce81a4] 1820 3641 0 65536 8192 12288 0 8192] := ⟨by decide +kernel⟩
private def c34 : Cb [Sp v11 0 F [0x3f5fd43f5fd4fd7f50fd4fd7f50fd7f53f5fd4fd4fd4fd7f53f53f500000,0x5fd4fd43f5fd4fd4fd4fd7f53f50fd7f53f53f5fd4fd7f53f53f5fd4fd40,0xfd40fd4fd7f53f53f5fd7f53f5fd403f500fd7f5fd43f5fd7f503f5fd43f,0x430d03f5fd4fd7f5fd40fd7f50fd7f50fd7f53f53f5fd4fd43f5fd4fd7f5,0xb6ada8036ada836adab6a0dab6a0da801fa07e807e807e96430d2c861a16,0xdab6adab6a36a036ada] 0 910 0 65536 1024 2048 0 1792,Sp v27 0 F [0x6d01b401b401b406d01b4006d001b406d006d006d01b401b406d001b40] 0 3641 0 65536 32768 40960 32768 65536] := ⟨by decide +kernel⟩
private def c35 : Cb [Sp v26 0 F [0x7d5f57d47d47d5f51f5005d5751751755d45d575017532fa865f51f5000,0x2b40ad1f58561507d47d6151f507d6158541f58541f5001f57d47d47d5f5,0x85a1685a140a1685a140a1685a142850a1685a14a14285285a16850a1400,0xd0834083420d0020d020d083420d020d0834008340d53074354d50d5002,0xcd40335cd4cd735cd40335cd7353350cd735cd4cd40cd73500f53d408342,0xcd735335cd7350335cd4cd735] 910 1820 0 65536 2048 4096 0 3072,Sp v26 0 F [0x2850d5750d40d43500d43503500a14350d435006d7a56d40] 0 910 0 65536 1024 2048 1536 3072] := ⟨by decide +kernel⟩
private def c36 : Cb [Sp v27 0 F [0xd32b40032d060d1834183460d060d1834060d183460d0183460d00183400,0x3430343034c0d30340c0d0c0d00cb432d0cad0cb40cb432d00cb4cad032,0xd0cb432d0032d0cb432d0cb400001f74197465d065d065d0c0d3034c0d03,0x400cb432d0cb432d032d0000cb432d032d0cb40cb40cb432d032d00cb432,0xb40032d0cb40cb40cb432d032d032d0cb40cb4032d0cb432d032d0cb40cb,0xcb40cb432d0032d0cb432d032d0032d0cb40cb432d032d0cb400cb432d0c,0x32d0cb40cb40cb432d032d00cb432d032d0cb400cb432d032d032d0] 0 1820 0 65536 8192 12288 0 4096] := ⟨by decide +kernel⟩
private def c37 : Cb [Sp v26 0 F [0x340834083420d020d00834083420d0834020d020d083420d008340000834,0xd020d083420d00834083420d0834020d00083420d020d020d0834020d08,0xd000834020d08340834083420d0083420d020d020d0834020d0834083402,0x8340834083420d020d0083420d0834020d083420d00083420d0834083420,0x8340834020d083420d0083420d08340020d083420d020d08340020d020d0,0x8340834020d0083420d08340834020d083420d020d00083420d020d020d0,0x20d0834083420d020d0834020d083400834083420d020d0] 0 910 0 65536 9216 10240 0 3072,Sp v11 0 F [0x145515455140515455154500514515455154501455154551401450] 56 113 0 65536 0 128 0 224] := ⟨by decide +kernel⟩
private def c38 : Cb [Sp v11 0 F [0x3454d054d054d28d128944a344a2510153454d1534054d153454d003d400,0x89468944a251a25128851a251a25128d128814689468944a344a20051015,0x4d054d03d43d454d3d41534f500f503d4a346894428d1a251028d128d102,0xd1289468944a344a20144a344a251a25128851a25128d12894400f515345,0x1468944a344a251a251028] 0 910 32768 65536 16384 17408 0 3584,Sp v27 0 F [0xf53d43d4f50f503d4f50f53d43d403d4f53d40f53d4f5003d4f50] 1820 3641 0 65536 12288 16384 0 8192] := ⟨by decide +kernel⟩
private def c39 : Cb [Sp v11 0 F [0xa344a34428946894688510a344a251a2510a344a25128d128944000214,0x344a21468d100a344a34428946894688510a344a251a2510a344a251a251,0x4a34688510a251a251a2144a344a34428851028d128d128851a3440a344a,0x51a251a2146894688144a344a34428d128d128d100a2146894] 0 3641 0 65536 32768 36864 0 14336,Sp v26 0 F [0xc24ae10c24ae1030e12540515455145141455154514500] 0 455 0 65536 0 512 768 1536] := ⟨by decide +kernel⟩
private def c40 : Cb [Sp v26 0 F [0xa344a251a214689468851a205103fd0ff40ff43fd00ff43fd0ff400ff400,0x34428d1289468814689468944a214689468944a20144054d153415341534,0x6959a56685668566959a159a005128d1a2510a34689440a344289468944a,0xd12880159a5668566959a05668566959a5668159a159a566959a05668056,0x51a25128d12885128d1a2144a3468851028d1a25128] 0 910 32768 65536 13312 14336 0 1536,Sp v11 0 F [0x145515451450515455140515455140515455141455154501455154500] 0 113 0 65536 0 256 224 448] := ⟨by decide +kernel⟩
private def c41 : Cb [Sp v27 0 F [0x551414551545014551545014551451545051545145514051545145514000,0x250940940250940025094250250094250942500940025495c26105154514,0x94250250940009425025094250250940009425094094094250025094250,0x98d263498d001f50947d4abd094094002509409425094009425025094094,0x263498d098d263426340263498d2634263498d00098d2634263498d26340,0x263498d098d098d26342634098d] 0 1820 0 65536 0 4096 4096 8192,Sp v27 0 F [0x3a5514515453a51455140e97a5e940515451451455145141455154500] 0 227 0 65536 0 512 512 1024] := ⟨by decide +kernel⟩
private def c42 : Cb [Sp v27 0 F [0x51a2510a344a251a251008962528d128946094428d1289460c10a2000104,0x7a9ea1ea4287a90a07a87a90a1ea1ea4287a801468946894688144a344a2,0xcd0ccd0ccd0ccd33343334333428d128d10a251a344289468944a344a200,0x3503350cd735335335cd4cd4cd7350335cd4cd4cd735335335cd4003334c,0x335cd4cd735cd40cd4cd735cd4335cd4cd7] 0 3641 0 65536 28672 32768 0 16384,Sp v26 0 F [0xf53d43d43d4f503d4f53d403d4f50f50f53d40f53d4f50f500] 1820 3641 0 32768 8192 12288 0 6144] := ⟨by decide +kernel⟩
private def c43 : Cb [Sp v11 0 F [0x3420d020d020d0083420d020d08340834020d0834083420d020d00083400,0x40020d0083420d0834020d083420d0020d0834020d020d08340834083408,0xd020d020d083408340834020d0834083420d020d0083420d020d0834083,0x340083420d0020d020d083420d0083420d08340083420d00834083420d02,0x83420d08340834083420d020d0020d0834020d083420d020d020d083408,0x8340834083420d000834083420d020d08340834020d0834083420d020d00,0x20d0834083420d020d020d08340083420d020d0] 0 910 32768 65536 14336 15360 0 3584,Sp v11 0 F [0x4850cd735cd4076d335335cd73501db41db40153454d0cb4153432d003d4,0x8521421] 0 1820 0 65536 8192 10240 3584 7168] := ⟨by decide +kernel⟩
private def c44 : Cb [Sp v27 0 F [0x14689468944028851a251a2144a3468944a344a21468944a344a20144000,0x1468944a344a2144a346885128d128d128801eb468946885128d1a344a2,0xa2144a344a3468d128851a344a2005128d1a21468d1a2510a346894400a2,0x1ea7a87a87a9ea1ea1468946885128d1a21468d1028851a251] 0 1820 32768 65536 20480 22528 0 4096,Sp v26 0 F [0x193264326403264c8064c864c864c8640c9900] 0 1820 32768 65536 20480 24576 6144 12288] := ⟨by decide +kernel⟩
private def c45 : Cb [Sp v26 0 F [0x2d0cb40cb40cb432d032d00cb40cb432d0cb40cb4032d0cb432d000032d0,0xb40cb4032d032d0cb432d032d00cb432d0cb40cb4000cb432d032d032d03,0xcb40cb432d0cb40cb432d0032d0032d0cb40cb40cb40cb432d032d032d0c,0xb400cb4032d0cb40cb432d00cb432d032d00cb432d0cb4032d0cb432d000,0xcb40cb432d0032d0cb432d00cb432d0cb40032d032d0cb432d032d032d0c,0xcb40cb40cb400cb432d0cb4032d0cb432d000cb40cb432d032d0cb4032d0,0x32d0cb40cb432d032d032d00cb432d032d0] 0 910 0 65536 7168 8192 0 3072,Sp v11 0 F [0xd41d4f50753d43d403d43d43d4f50853d43d43d4850f50f53d4008dd0f50,0xf53] 910 1820 32768 65536 20480 22528 0 3584] := ⟨by decide +kernel⟩
private def c46 : Cb [Sp v11 0 F [0xd00cb432d032d032d0cb432d0032d032d0cb40cb40cb432d0cb400cb4000,0xcb40cb432d032d032d0cb40cb4032d032d0cb4032d0cb40cb40cb432d032,0x2d0cb4032d0cb40cb40cb40cb432d0cb400cb432d032d032d0cb432d0000,0x2d032d0cb400cb432d00cb4032d0cb40cb40cb432d032d00cb40cb432d03,0xcb4032d00cb432d032d0cb40cb432d0032d0cb432d0032d032d0cb40cb43,0x32d032d032d0cb40cb432d032d000cb432d0cb4032d0cb432d000cb432d0,0x32d0cb40cb40cb432d032d0cb4032d00cb4] 0 1820 0 65536 4096 6144 0 3584,Sp v11 0 F [0x61c38709840c38708184c3870e1030e1c20610] 113 227 0 65536 0 256 0 448] := ⟨by decide +kernel⟩
private def c47 : Cb [Sp v11 0 F [0x128d1a205128d1a21468d100a344a344a2144a344a34428d128d1000f500,0xdba29a29a29a29a2e8a1a29a2e8a68ba29a281a28c2b0a30ac2a1018528d,0xf683da5101ed007b41ed01ed289468813a8aa0aa0aa4ea0aa2a8003da03,0xa84ba4ea19ba66e93a84ea12e93a93a99ba4ea0003da0f680f683da00f68,0x3da0f683da003da03da0f683da03da00f683da03da03da0f680f6804eb3,0xf683da] 0 3641 0 65536 49152 65536 0 57344] := ⟨by decide +kernel⟩
private def c48 : Cb [Sp v27 0 F [0xd40d4350516cd9022d08b40fd08b4003f40e97a5e94e94e97a53a5000000,0x28d000a3428d0a340a3428d0a3428d0028d028d0a3428d0a340000514350,0x45515450145514515455140145067419d028d0a3428d0a340a340a3428d0,0x459d16740167459d0167459d167459d059d059d167416740000145515451,0x9d1674167459d1674059d059d167459d1674016740059d167459d059d167,0x51545515451450515455140515451455154500515b56d416745] 0 227 0 65536 0 256 0 512] := ⟨by decide +kernel⟩
private def c49 : Cb [Sp v11 0 F [0x894428d10a251a251289468944a21468944a344a21468944a344a2014400,0x468851a251289468944a21468944a344a21468944a344a2005128d128946,0x2144a344a3442881468d1a214428d10a346894688510a3440a251a251a21,0xa344a344a251a2051a251a25128d100a251a251a] 0 910 32768 65536 18432 19456 0 3584,Sp v27 0 F [0x5d3d43d43574f50cd735335cd4cd4335cd735033528d128d10a251a34400,0xd] 0 3641 0 65536 8192 16384 16384 32768] := ⟨by decide +kernel⟩
private def c50 : Cb [Sp v26 0 F [0x264924515451455142c8a2a8a28a0a2a8a28a28a0a2a8a28a28a59145000,0x90b36402cd9b364b25900b366cd902c859b366c859b3640b259b2059b201,0x4514500087d21f421f53521f44d40255452554514500125494b366cd92cd,0x515450516ca8a59514014551451545051545051545514515450514515451,0x51545145514145514145514514] 0 56 0 65536 0 64 0 192,Sp v11 0 F [0xd545005154502f34bcd2f342f34bcd0bcd00bcd2f34bcd0bcd2f3400bcd0,0x28a1ad90d40515455140] 227 455 0 65536 0 512 0 896] := ⟨by decide +kernel⟩
private def c51 : Cb [Sp v26 0 F [0xaa1aa6a86a9aa6a806a81aa6a86a86a9aa1aa06a9aa1aa1aa6a86a800104,0xaa1aa6a806a86a9aa1aa1aa6a86a81aa6a86a86a9aa1aa006a9aa1aa6a81,0x6a806a9aa6a81aa1aa6a9aa01aa6a86a9aa1aa06a9aa6a801aa6a9aa06a9,0x1aa06a9aa1aa1aa6a86a9aa06a81aa1aa6a86a9aa06a86a9aa1aa6a81aa0,0x1aa6a9aa06a9aa6a806a86a9aa1aa6a86a9aa01aa6a86a9aa0] 0 3641 0 65536 32768 36864 0 12288,Sp v11 0 F [0x7517505d5751755d45d41750053425025094025053409425005340942500,0x1750945d45d5] 1820 3641 32768 65536 0 4096 0 3584] := ⟨by decide +kernel⟩
private def c52 : Cb [Sp v26 0 F [0x340834083420d020d00834083420d08340834020d083420d020d000020d0,0x34020d020d083420d020d0083420d0834083400083420d020d020d020d08,0xd0834083420d0020d0020d08340834083420d0083420d020d020d083408,0x834020d08340834083420d020d0083420d0834020d083420d00083408342,0x20d08340834020d083420d0083420d08340020d020d083420d020d083400,0x20d020d0834083408340083420d0834020d083420d000834083420d020d0,0x20d083420d020d008340834] 0 910 0 65536 8192 9216 0 3072,Sp v26 0 F [0x453450d1745345d14d17450345d17450345345d14354d50d1745d140d140,0x345d14d14d17] 0 3641 0 65536 32768 40960 24576 49152] := ⟨by decide +kernel⟩
private def c53 : Cb [Sp v26 0 F [0xd5755355d54355d54d5417516b4022eaba82d68105ad05d45ad16b4000,0x4f404f40017517f57505d45fd05d45fd5d417517f405d5751755d45d575,0xb45ad05ad05ad16b405ad16b416b416b45ad02b5ad4053435014d071413d,0x1755d45d57500355497550494d5755d543550d5755d54355355494d54016,0x5d417510f443d175017510f57505d443d5d401755d45d57505d5751755d4,0x5d443d10f410f4] 2730 3641 32768 65536 2048 4096 3072 6144,Sp v27 0 F [0x8304824182410830482418241020c120c12084182418241003d4] 0 1820 0 65536 18432 20480 4096 8192] := ⟨by decide +kernel⟩
private def c54 : Cb [Sp v26 0 F [0x4a251a251a2510a34688146894428851a251289468d10a34688146885100,0x40a344a344a344028d10a3468851a3440a34400a3468851a344a20146894,0x251a251a201468851a344a21468d12881440a344a251a2510a344a344a34,0x1468944a251a2510a344a251a251a2051a] 0 3641 0 65536 8192 12288 6144 12288] := ⟨by decide +kernel⟩
private def c55 : Cb [Sp v26 0 F [0xcd735cd40cd4cd735335cd4335cd4cd735033508304cd483048304335000,0x35cd4cd7350cd48304cd735335cd40cd420c133520e6a41cd43350335cd4,0x80510c9ea193d43d40f50cd10c992880d7a1440cd60e6a104cd60e6a1043,0x8190d50d532640d53206a851a251a2144a251a25128d128851a25128d128,0xd5326a] 0 1820 32768 65536 22528 24576 0 6144] := ⟨by decide +kernel⟩
private def c56 : Cb [Sp v27 0 F [0x4083420d020d08340020d020d083420d020d0834083420d0008340000834,0x20d00083420d020d020d083408340834083420d020d020d0083420d083,0x34020d083420d020d0834083420d000834083420d0834083420d020d0834,0x340834083420d020d00020d08340834083420d020d020d020d0834083408,0x834083420d020d020d083408340020d0834083420d00834083420d020d08,0x20d020d0083420d020d020d083408340083420d020d020d0834020d020d0,0x20d083408340834] 0 1820 0 65536 14336 16384 0 4096] := ⟨by decide +kernel⟩
private def c57 : Cb [Sp v27 0 F [0x3403340cd0334000cd0334033403340cd00cd00cd003340cd00cd0334000,0xd003340cd00cd0334003340cd00cd033400cd003340cd00cd0334000cd03,0xcd00cd033400cd00cd033403340cd0033400cd0334033400cd033403340c,0xcd03340033423d08f408f400cd033400cd08f423d003340cd0002503340,0xcd00cd033400cd00cd033400cd03340334003340cd08f408f4033408f40,0xcd033403340cd00334033408f40cd08f4033423d0023d08f423d000334,0x11bd09425025] 0 3641 0 65536 0 16384 49152 65536] := ⟨by decide +kernel⟩
private def c58 : Cb [Sp v11 0 F [0x20d1a21068d1028906094428d12894689442894689060851a24182051000,0xd428d1a21468d1028906094428d12894689442894689468851a251820510,0xd5354354d50d50d5003d4d53d4354f500f50f50f53d4354f50d53d403d43,0xd5354354d50d53540354354d50d5354d50354d500d50354d50d53543540] 0 1820 32768 65536 22528 24576 0 7168,Sp v26 0 F [0x83420d0083420d0020d0083420d020d08340834020d0834083420d020d00,0x20d0834083420d020d020d083400834083420d020d08340] 0 910 32768 65536 11264 12288 1536 3072] := ⟨by decide +kernel⟩
private def c59 : Cb [Sp v26 0 F [0x514551405154514551414551405154514514551451545051545145514000,0x145154505154514505154514514551414551451545001455145154505154,0x15f457d057d057d15f415f457d000515451451455141455145154501455,0xd15f415f457d0057d15f415f457d015f457d057d15f40057d15f415f457d,0x25494495250053525095494125254494495251250015f457d057d15f4057,0x1] 2730 3641 32768 65536 0 2048 3072 6144,Sp v27 0 F [0x1c261c2061c261c2061c261c26130818709870861c26130e1030e130e100,0x61c26] 0 455 0 65536 0 1024 1024 2048] := ⟨by decide +kernel⟩
private def c60 : Cb [Sp v26 0 F [0x8d1a251002894689468851a251289468944a21468d128851a344a2005100,0x46885128d1a214428d1a25100a251a251a21468944a344a2510a34689442,0x3440289468946885128d128d10a2051a251a2144a344a21468d128814689,0x146894689468814689468944a] 0 910 32768 65536 18432 19456 0 3072,Sp v11 0 F [0xd5354354d500354e14354d50d53540d5354354d50354d50d535400d53150,0xd5354354d50354d50d53540] 910 1820 32768 65536 14336 16384 0 3584] := ⟨by decide +kernel⟩
private def c61 : Cb [Sp v26 0 F [0x354d50d53540d5354d500d5354354d50354d53543540078d1e340354d500,0x66a66b9a99a866a1aa6a864354d50d5320009a19ae6a1060904830482104,0x51a21468944a344a2051a251a21468d10a34428d1a21468801468819ae6a,0x51a251a21468944a344a2051a251a21468944a344a201468851a2] 1820 3641 32768 65536 24576 28672 0 12288,Sp v11 0 F [0xf5a2510f53d402880c687a9ea1eb44a21ea7a851a27a81ea7a8051018d0,0x3d4f50f5a2510f53d4] 910 1820 32768 65536 16384 18432 0 3584] := ⟨by decide +kernel⟩
private def c62 : Cb [Sp v11 0 F [0x4a3440289468944a224a21468944a224a2051a209a20244826882400f500,0x344a34428d128d12880144a344a251a2510a344a251a251028d128d10a34,0x1a344289468944a344a2051a34428d128d100a344a25128d12894689440a,0x1a2e8a30ba2868a68ba29a28c2b0a68a05] 0 3641 0 65536 40960 49152 0 57344,Sp v11 0 F [0x29654502ca8a595154500515451455145154501455145154501455154500,0x145514b2a2a8a028aa] 0 227 0 65536 0 512 448 896] := ⟨by decide +kernel⟩
private def c63 : Cb [Sp v11 0 F [0xc3430d7d41f5030d00fd03f403f40fd00fd00fd00fd03f403f403f40000,0x40fd1f51f51f503f47d47d400fd03f47d47d5f500fd7d403f5f51f5007d4,0xcb40cb432d0cb400cb401f503f40fd003f40fd0c3407d47d40fd1f507d,0xb40cb432d032d00cb432d0cb4032d032d0cb432d0032d032d0cb40cb432d,0xd060d18340fd000cb432d0cb4032d0cb432d0032d032d0cb4032d0cb40c,0x60d183460d01834183460d18340183460d03f406] 0 910 0 65536 2048 4096 0 3584,Sp v26 0 F [0xb9a99a801aa6286286a9aa18a6280faaea2ea517d4a23eb447d47d5f5000,0x19ae6a66a66b9a866b9a99ae6a66] 1820 3641 0 32768 4096 8192 0 6144] := ⟨by decide +kernel⟩
private def c64 : Cb [Sp v26 0 F [0xdb41db476d076d00076d0f53d4f53d43d40f50f53d4f50f503d403d4f500,0x1db41db476d076d1db4076d076d1db41db401db476d076d076d1db41db41,0x1db476d076d076d1db41db4076d1db41db41db41db476d076d0076d1db4,0x3a8ea0ea0ea641d4323a801443d4f53d4f50f503d43d4f53d43d40f500f5,0xd5354354354d50d50354d50d50d535435401d4750750751d41d4323a80] 910 1820 32768 65536 12288 14336 0 3072,Sp v11 0 F [0x5b21a801ad90d40c384c384c261c261030e130e130e100c384c384c38400,0x1a86a590d435003] 0 455 0 65536 0 1024 896 1792] := ⟨by decide +kernel⟩
private def c65 : Cb [Sp v11 0 F [0xa34428d1a205128d1a214428d12894689442894689468851a251a2051000,0x4428d1a21468d1028946894428d128d12885128d128d10a344a3440a2051,0xd1075a2146883ad100a344a344a3440a34688144a344a344a3440a346881,0xeb441d47501d6883a8ea05128] 0 1820 32768 65536 24576 26624 0 7168,Sp v27 0 F [0x834020d083420d00834083420d08340083420d0834020d020d0834000834,0x8340834083420d020d0083420d0834020d020d083408340083420d020d0,0x20d] 0 1820 0 65536 16384 18432 4096 8192] := ⟨by decide +kernel⟩
private def c66 : Cb [Sp v26 0 F [0x500fd0003f7f5fd7f500fd7f5fd403f4fd43f5fd7f503f43f53f5fd40000,0xd059d0167459d1674167459d0167400a16853f5fd7f5fd4fd40fd7f5fd7f,0x9d167459d059d0059d167459d167416740059d167459d0059d167459d059,0x6d46d46d5b51b5001b56d5b56d406d5b51b56d5b500059d1674167416745,0x164952c92a1649506d5b51b56d5b51b56d41b56d401b56d46d5b5] 0 227 0 65536 256 512 0 768,Sp v26 0 F [0x4a3440a344a251a25128d128d1002894689468944289468944a344a25100,0x28d128946894] 0 910 32768 65536 15360 16384 1536 3072] := ⟨by decide +kernel⟩
private def c67 : Cb [Sp v26 0 F [0x8d10028d128d10a344a34428d10a3468851a3440028d1a2510a346894400,0x1468944a346881468944a34688014689468851a251a21468851a251a2146,0x89468851a251a214688051a251a2146894428d128d10a344a34428d1a200,0x28d128d10a344a2146] 1820 3641 32768 65536 6144 8192 3072 6144,Sp v11 0 F [0xa8ba8baaea51a22eb445d400a3457505d68d100a3445d575a2ba80515d40,0x1468944a344a344a202eab] 910 1820 0 65536 2048 4096 0 3584] := ⟨by decide +kernel⟩
private def c68 : Cb [Sp v26 0 F [0xea0ea3a80ea3a83a83a8ea01ea10a428428904810a10a428244824085000,0x8304830482104028d128d128851a251a2510289468d10a251a34428803a8,0x1288144a3468851a3440a206a9aa1aa6a81aa6a86a9aa01aa41824182104,0x8304830482106090609040a344a34428d128d] 0 910 32768 65536 20480 22528 0 6144,Sp v27 0 F [0xd5354354d503540354d50d5354354354d500d5354354d50d50d535400354,0xd5354354354d50d53540d50354d53540d50] 0 3641 0 65536 24576 28672 8192 16384] := ⟨by decide +kernel⟩
private def c69 : Cb [Sp v26 0 F [0xa344a3442881468946885128d1a214689468814428d12894689468851000,0xa2051a344289468851a344289468814689468851a251a3440289468944,0x8944a251a251a2510a344a3440289468d10a25128d128946894428d128d1,0x323a83a8ea3a80ea03a946] 0 1820 32768 65536 24576 26624 0 6144,Sp v27 0 F [0x468946885128d12894689440a344a344a251a251028d128d128946894400,0x1] 0 1820 32768 65536 20480 22528 4096 8192] := ⟨by decide +kernel⟩
private def c70 : Cb [Sp v26 0 F [0x3740dd00dd0037403740dd037403740dd0037400dd003740dd00dd037400,0x54d50354d50d53540d50d5354d50354d5354035400d5354003740dd00dd0,0xd50d50d53543540d5354354d50354354d53540d5354d500d500d53543543,0x540354d50d50d53543540d5354354354d50d53540d500354d50d53540354,0xd5354354d50354d50354d50d5354d500d53] 1820 3641 32768 65536 14336 16384 0 6144,Sp v27 0 F [0x2774183460d060d060d18341834183460d060d0060d183460d060d0060d0,0x9dd09dd027749dd09dd09dd277427740083420d020d08340834083432d00,0x9dd277427742774] 0 1820 0 65536 8192 12288 4096 8192] := ⟨by decide +kernel⟩
private def c71 : Cb [Sp v11 0 F [0x545514514000094250250250940942500940250940940942514502509400,0x545014551451451545145514005154551451414551545014551545145051,0x515451451455141455145141455145154505154505154514514551451,0x250094250250250250940940250942502500942500942509409402509425,0x25094094094250] 1820 3641 0 32768 0 4096 0 7168,Sp v26 0 F [0xe5394394e50394e50932648499249924924c90093264c90093264c9000,0x9425025025395ad40434e579505d498d] 0 1820 0 65536 0 4096 6144 12288] := ⟨by decide +kernel⟩
private def c72 : Cb [Sp v26 0 F [0x514551545005154551545145051545514051451545514145515450145000,0x70818400c384c38430e1c2184090d243490d090d01455154505154505154,0x950515455145141455154514500c3870e130e1030e1c2610309870e10c38,0x94b352859a96a50096d25b496d096d096d096d25b425b425b40095254254,0x59a] 227 455 0 65536 0 512 0 768,Sp v26 0 F [0x264326400f50214850850852142142148500852142142148508508521400,0x64c86688668819320510c990c990c9903] 0 1820 32768 65536 16384 18432 3072 6144] := ⟨by decide +kernel⟩
private def c73 : Cb [Sp v26 0 F [0xd00fd003f40fd03f40fd0003f403f40fd03f403f400fd03f40fd00fd0000,0xb432d032d00cb432d0cb40cb432d00cb40032d01ef47bd07bd00fd03f40f,0xf400e8d3a343a340cb432d032d0cb40cb4032d0cb40cb432d032d0032d0c,0x1154544547d44edbd413b44ed2f5013b44ed0007bd1ef47bd01ef47bd1e,0xd013b44ed04ed04ed13b413b404ed13b413b413b44ed04ed13b404ed13b4,0x3d7c87af903d4f5013b44e] 0 910 0 65536 2048 3072 0 3072,Sp v11 0 F [0x509425175005d425025175005d6a5175a96a52a5007d4351f57d42d5f500,0x175d17453450023408d008d02341750945d7950945d405d42517] 0 1820 0 65536 2048 4096 3584 7168] := ⟨by decide +kernel⟩
private def c74 : Cb [Sp v26 0 F [0x65d07bd7d465d1f501ef5f519747d401ef47bd197407bd1ef465d007d400,0xcb4032d0cb40cb432d032d0032d0cb432d00cb432d0cb40032d0217465d0,0x1ef6f5030340065d1974197465d19740032d0cb40cb40cb40cb432d032d0,0x97465d065d065d19741974065d004ed13b413b413b44ed04ed07d4c0dbd4,0xbf404bf44bf52fd4bf412fd4bf52fd0013b44ed065d04ed13b41974065d1,0x12fd4bf52fd12fd04bf52fd4bf44] 0 910 0 65536 3072 4096 0 3072,Sp v11 0 F [0x2d032d0cb40032d0cb400cb432d0cb4032d032d0cb432d032d000cb432d0,0xcb4032d0cb40cb432d000cb432d00cb432d032d032d0cb40cb432d00cb43,0x32d0cb40cb40cb432d032d0] 910 1820 0 65536 8192 10240 0 3584] := ⟨by decide +kernel⟩
private def c75 : Cb [Sp v26 0 F [0xa819a8019ae6a66b9a866b9a80026809b8a9ea00268026e2a7a8009a0640,0x6a066a066b9a99a99ae6a66a19ae6a66a66b9a99a866a66b9ae6a19ae6b9,0x66b9a819ae6a019ae6a66a66b9a99a866b9a99ae6a19a99ae6b9a866b9ae,0x819ae6a19ae6a66b9a866b9a819ae6a66b9a99ae6a066b9a866b9a99ae6a,0x66b9a99ae6a66b9a] 1820 3641 32768 65536 16384 18432 0 6144,Sp v27 0 F [0x540354d50d5354d50354354d500d5354354d50d50d5354d500d535400354,0xd5354d50354354d50d53540d50354d50d50d5354354d503] 0 3641 0 65536 20480 24576 8192 16384] := ⟨by decide +kernel⟩
private def c76 : Cb [Sp v11 0 F [0xd735cd40335cd4cd4cd4cd735335cd4335335cd400cd735335335cd4cd40,0x35335cd4335cd4cd7350335cd4335cd4cd4cd7350cd735cd4335cd73500c,0x5335cd4cd40335cd40cd735335335cd7350cd4cd735cd43350cd73500cd7,0xcd735335cd40cd7350cd735335cd7350335cd4cd4335cd4cd7353350cd73,0x335cd4cd7350] 1820 3641 0 65536 8192 12288 0 7168,Sp v26 0 F [0xa201468944a344a251a251a2005128d1289468944a21468944a344a25100,0x1468944a344a251a251] 0 910 32768 65536 14336 15360 1536 3072] := ⟨by decide +kernel⟩
private def c77 : Cb [Sp v26 0 F [0x2d032d032d0cb40cb40cb432d032d00cb432d0cb4032d0cb432d000032d0,0xcb40cb40cb432d032d032d0cb4032d032d0cb432d00cb432d0cb4000cb43,0xcb432d00cb432d032d0cb400cb40cb432d0cb40cb432d0032d0032d0cb40,0xcb4032d0cb432d00cb432d0032d032d0cb432d032d0cb400cb4032d0cb40,0x32d0cb40cb40cb400cb432d0cb4032d0cb432d000cb40cb432d032d032d0,0x32d0cb40cb432d032d032d00cb432d0] 0 910 0 65536 6144 7168 0 3072,Sp v27 0 F [0x19ae6a66b9a99ae6a66b9a819ae6b9a8066b9a83ae6b9a83a866a3a80104,0x66a3a99a99a8ea0eb9ae6a066a19ae6a66a66a3a83a8ea19a8] 0 3641 0 65536 16384 20480 8192 16384] := ⟨by decide +kernel⟩
private def c78 : Cb [Sp v26 0 F [0xda00da00da036803680024f504890f5049ea0269a128fa9468944a34400,0x6e8e5a0e5a00e5a3968e5a03968e5a03968e5a00193200da036803680368,0x5ba03968e5a39683968e5a00e5a16e816e83968e5a03968e5a0e5a00e5a1,0xd1a251028d10a3468851a21468800e5a16e85ba16e8039685ba039685ba0,0x1468944a34428d128d128d1028] 0 3641 0 65536 4096 8192 6144 12288,Sp v26 0 F [0xea0eb441d688511d4a23a805101d6894689441d4075a20ea3a944a34400,0xea3a83ad1075a203a8eb4402883a8ea] 0 1820 32768 65536 18432 20480 3072 6144] := ⟨by decide +kernel⟩
private def c79 : Cb [Sp v27 0 F [0xd020d0083420d083420d020d00834020d083420d020d0834083400000834,0x3420d0834083420d020d08340083400083420d020d020d08340834083420,0xd020d020d020d083408340834020d083420d020d0834083420d00083408,0x20d08340834083420d020d0083420d0834083420d00020d0834083408342,0x20d020d08340083420d020d020d08340834020d0834083420d020d083400,0x20d08340834083420d020d0083420d0] 0 1820 0 65536 12288 14336 0 4096,Sp v11 0 F [0x20d020d020d0834083420d0083420d020d08340020d020d083420d008340,0x20d020d0834020d0834083420d000834083420d0834083420d0020d00834,0x20d0834083420d00834] 910 1820 32768 65536 10240 12288 0 3584] := ⟨by decide +kernel⟩
private def c80 : Cb [Sp v26 0 F [0xa251a2051a25128d12894688051a251a251a2051a251a251a20051a25100,0x128d1028d128d128d10028d1028d1a21468d1028d128851a21468944a344,0xa346881468946881468851a251a2510a34428d1289468944a344028d128d,0xa344] 1820 3641 32768 65536 16384 20480 6144 12288,Sp v26 0 F [0x64c944c80510214850850852142142148500852142142148508508521400,0x193219321932064c864c80199a193219a219a20] 0 1820 32768 65536 14336 16384 3072 6144] := ⟨by decide +kernel⟩
private def c81 : Cb [Sp v11 0 F [0xd083408340834083420d020d00834083420d0834020d083420d0020d000,0x34020d083420d020d0083420d08340020d0083420d020d020d0834020d02,0x20d020d0834083420d0083420d00834083420d020d020d020d0834083408,0x83420d08340834083420d0020d0834020d083420d020d08340083420d00,0x83420d020d0834083420d000834083420d08340834020d083420d020d00,0x20d0834083420d020d020d08340] 0 910 32768 65536 13312 14336 0 3584,Sp v11 0 F [0x1144501142af4096484a1242524c924801284a04b2708004b84938425000,0x9425025025094094250094250250940094250250940045] 0 1820 0 65536 0 4096 7168 14336] := ⟨by decide +kernel⟩
private def c82 : Cb [Sp v11 0 F [0x28d128d10a34428d1289468944a21468944a344a21468944a344a2005100,0x46894428d10289468d10a34428d128946894428d1a2510a344a344a20051,0xa344a3440a344a344a3440289468d10a251a251a21440a346894428d10a3,0xa344] 0 910 32768 65536 19456 20480 0 3584,Sp v27 0 F [0x428d028d0a340028d0a34028d0a3428d028d0a340a340a3428d028d00000,0x8d0a3428d0a3400a340a3428d0a3428d0028d000a3428d0a340a3428d0a3,0x1450a3428d265994028d0a3428d02] 0 227 0 65536 256 512 0 512] := ⟨by decide +kernel⟩
private def c83 : Cb [Sp v11 0 F [0xfd0ff40ff40ff40ff43fd03fd03fd00ff43fd0ff403fd0ff43fd000ff400,0xfd0ff40ff43fd00ff43fd0ff4003fd00ff43fd03fd0ff403fd0ff403fd03,0xfd00ff43fd0ff400ff43fd00ff40ff43fd03fd03fd03fd0ff40ff40ff403,0x6d076d003d4b3d3d42cf4f500f50f52cf4b3d0b3d3d403d40f503fd0ff43,0x76d01db476d076d1db41db401db41db476d076d1db41db4076d1db41db47,0x76d1db41db476d0] 0 910 32768 65536 15360 16384 0 3584,Sp v11 0 F [0x3f500fd7f53f53f5fd43f5fd4fd7f53f5fd43f53f5fd4fd4fd7f5fd40000,0xb52d42d42d4b50b502d4b53f5fd4fd4fd7f50fd7f5fd4fd4fd7f53f5] 0 113 0 65536 128 256 0 224] := ⟨by decide +kernel⟩
private def c84 : Cb [Sp v26 0 F [0x502148521408521485000852148508500c5cd4cd7350c864c806299cd400,0x53d4f50f50008d02340234023408d0f50234023400214850850852142148,0x3ad0eb40eb47d5f51f503ad7d47d41f57d47d40eb5f50003d4f50f53d40f,0x14689468851a2510a344a34428d128d10a344a3440072e472e40] 1820 3641 32768 65536 4096 6144 3072 6144,Sp v26 0 F [0xa2c9145920a28a2c9248a280187098708616d5b5030e130e1c26130e1000,0x1254524925450516ca8a5951401455149228aa2828a] 56 113 0 65536 0 128 0 192] := ⟨by decide +kernel⟩
private def c85 : Cb [Sp v11 0 F [0xd5f51f51f57d41f5001d4751755d45d45d5750751d401751d45d5755d400,0x5d57505d57505d448245d44824003d4f50f50f53d43d43d401dd7d407747,0xd4f53d43d40f53d4f50f500f53d4f500175122eaba82eaba82eaba8ba809,0x3d4f50f53d40f53d40f53d43d40f53d43d4f503d4f50f503d4f503] 1820 3641 0 65536 4096 8192 0 7168,Sp v11 0 F [0x20d0834083420d0083420d020d08340020d020d083420d020d0834008340,0x83420d0083420d000834083420d0834083420d0020d0083420d020d08340,0x20d08340834083420d0083420d0834020d0834020d0] 910 1820 32768 65536 12288 14336 0 3584] := ⟨by decide +kernel⟩
private def c86 : Cb [Sp v27 0 F [0x250033425094000942509409425009425025009425025094025094094000,0x94000942509409425025000250940cd0250940250334094250025094094,0x502502509402509409425009425025000250942502509409425009425025,0x2244094250940942500942502500942502509402509409425000250942] 0 3641 0 65536 0 8192 24576 32768,Sp v11 0 F [0xa205128d128d128851028d128944a344a251a25128851a25128d12894400,0x51a251a2144a34688510a344a34428d1] 0 3641 0 65536 16384 32768 28672 57344] := ⟨by decide +kernel⟩
private def c87 : Cb [Sp v26 0 F [0x2d0cb40cb432d00cb432d032d0cb400cb432d0cb4032d0cb432d000cb400,0x2d0cb40cb432d0032d0cb432d00cb432d0cb40032d00cb432d032d032d03,0x2d0cb40cb432d00cb40032d0cb4032d0cb40cb40cb40cb432d032d0cb403,0x32d032d0cb432d032d0cb400cb4032d0cb40cb432d00cb432d00cb40cb43,0x32d032d00cb432d0cb40cb400cb432d00cb40cb432d032d0cb4032d0cb40,0x32d0cb40cb4] 0 910 0 65536 4096 5120 0 3072,Sp v26 0 F [0x54d503540852142148502148508508521421402142148521421485008500,0x505d45d533d17505d5751755d40214850850852142142148508500850d53,0x1754cf57] 1820 3641 32768 65536 4096 6144 0 3072] := ⟨by decide +kernel⟩
private def c88 : Cb [Sp v26 0 F [0x2d0cb40cb40cb432d032d0cb400cb432d0cb4032d0cb432d000032d0cb40,0x2d032d0cb40cb4032d0cb432d00cb432d0cb4000cb432d032d0cb4032d03,0x2d00cb40cb432d0cb40cb432d0032d0032d0cb40cb432d00cb40cb432d03,0xcb4032d0cb4032d032d0cb432d032d0cb400cb4032d0cb40cb432d00cb43,0x32d032d00cb432d032d0cb40cb400cb432d032d0cb400cb40cb432d032d0,0x32d0cb40cb4] 0 910 0 65536 5120 6144 0 3072,Sp v11 0 F [0x1db476d076d1db41db41db476d0076d1db41db476d076d076d1db4001db4,0xdb476d0076d01db476d076d076d1db41db476d01db476d076d1db401db40,0x76d1db41db41db41db476d1db4076d1db476d0076d1db41] 0 1820 0 65536 14336 16384 3584 7168] := ⟨by decide +kernel⟩
private def c89 : Cb [Sp v27 0 F [0x20144a344a251a2510a344a251a251028d128d10a344a344a34688005100,0x468d1028d128d10a344a344028851a251a21468944a344a2051a251a251a,0x2dd0b74e540b742dd3950006d01b406d001b406d01b4001b4a344a344a21,0xb7795395395e54e540] 0 3641 0 65536 40960 49152 0 65536,Sp v26 0 F [0x1a02eb45f51755d47d401751755d42d5750b55d405d4b55d42d575005d40,0x3ba0ee80046811a011a011a0468011a0468046811a00468046811a011a01,0x3ba0ee80ee80ee83ba03ba00ee83ba0] 1820 3641 32768 65536 2048 4096 0 3072] := ⟨by decide +kernel⟩
private def c90 : Cb [Sp v26 0 F [0x8944a346885100a251a251a21468944a344a21468d10a251a34428805100,0x5128d128851a3440a344a251a2510a3468805128d1289468944a344a2146,0x28d128d128851a251a251a20144a346885128d128d10a2051a2] 0 910 32768 65536 19456 20480 0 3072,Sp v26 0 F [0x3f53f5fd43f5fd4fd4fd40003f40fd03f40fd01354d44d5354d44d535000,0xfd7f53f53f5fd4fd4fd7f53f50fd7f53f5fd400695a51a569401ddfd7f5,0x3f5fd4fd4fd7f53f5] 455 910 0 65536 1024 2048 0 1536] := ⟨by decide +kernel⟩
private def c91 : Cb [Sp v26 0 F [0x2894689468851a251a201468944a344a2144a344a34428d128d128801440,0x94428851a25128d128946881468944a344a344003d4a344a34428d128d10,0x158518561585185185018561461585614039528d128d128d102894689468,0x6] 0 3641 0 65536 49152 57344 0 49152,Sp v11 0 F [0x5cd735003350cd735335cd4cd4cd7353350335cd4cd735335335cd4cd400,0x35335cd4335cd4cd735cd400cd4cd735335335cd4cd7353350cd735cd433,0x335cd4cd4cd7] 0 1820 32768 65536 20480 22528 3584 7168] := ⟨by decide +kernel⟩
private def c92 : Cb [Sp v11 0 F [0xfd7f53f5fd7f53f5fd403f53f5fd4fd4fd4fd7f5fd4fd4fd7f53f500000,0x7f53f5fd7f5fd403f500fd7f53f5fd43f53f5fd4fd43f5fd4fd4fd7f53f5,0x40a343f5fd4fd7f50fd4fd7f50fd7f53f5fd4fd43f5fd4fd7f5fd40fd4fd,0x1b50c346d5b56d406d46d5b51b56d41b500a3419d028d019d0a34067] 0 455 0 65536 512 1024 0 896,Sp v11 0 F [0xf53d40f53d43d43d4f500c990f532064c87a993d400a344078d1e341e340,0x3a9ea1ea7a803a8ea1ea3a80ea3a87a8ea0064013404d004d03d4f50f50,0x1ea7a87a9ea] 1820 3641 32768 65536 20480 24576 0 7168] := ⟨by decide +kernel⟩
private def c93 : Cb [Sp v26 0 F [0x252484a004b24252484a00ba80ae82ba0ae80ae82ba002ba0ae82ba06100,0xe10c38492061c261c21264861c261c21870987080061c26130e130849d54,0x924c9009324932424c99249920049921a84992499324920049c24924e124,0x12649264c] 1820 3641 0 32768 0 2048 0 6144,Sp v26 0 F [0x6a86a86a81aa6a86a86a9aa1aa06a9aa1aa1aa6a86a8001ba06e81ba0510,0x1421408521421485021421485085214085000dd03742886a9aa1aa1aa1aa,0x214850850850852142] 910 1820 32768 65536 18432 20480 0 3072] := ⟨by decide +kernel⟩
private def c94 : Cb [Sp v26 0 F [0x50354d50d504890d50000dd03740dd00dd00dd0374037400d5354354d500,0xa81aa6a81aa24354d50354d500d5354354d50126a86a890d500d5354354d,0x6886688193344033443219a219a20006e81ba01ba06e80193206a9aa1aa6,0x10a4284290a04290a04290a10a42810a42804286] 1820 3641 32768 65536 20480 24576 0 6144,Sp v11 0 F [0xa20144a344a251a2510a344a25128d1289440a344a34428d128d12880510,0x51a25128d128851a25128d128814689468851a251] 0 3641 0 65536 32768 40960 14336 28672] := ⟨by decide +kernel⟩
private def c95 : Cb [Sp v26 0 F [0x53540d5354354d50d500d50a344a251a2510a304825120c1821460851000,0x4689068814428d128946894420c128906094400d5354354d50354354d50d,0x1aa06a9aa6a806a9aa1aa1aa6a86a86a81aa6a9aa01068906885120c1a21,0x1aa6a86a9aa] 0 1820 32768 65536 28672 32768 0 12288,Sp v26 0 F [0x20d0834083420d0083420d0020d0834083420d020d0834020d00083420d0,0x83420d020d020d083420d0083420d08340083420d020d008340083420d0,0x83408340834083420d0834020d083420d0020d083420d0083420d0020d0,0x20d] 0 1820 0 65536 8192 10240 3072 6144] := ⟨by decide +kernel⟩
private def c96 : Cb [Sp v11 0 F [0x5145145154505154551414551545014551545000c3842570984953098400,0x450145515450145514515450515451455140515451455140051545514145,0x7e59200bae11755d4c3845d4014551451545145145514051545514145515,0x5d648baaea2ea7cb2493f2802eb245d] 0 910 0 65536 0 2048 1792 3584,Sp v26 0 F [0x140852142142142148508508500852142148502148508508521421400850,0x214850850852142140214850852140852142148500214214850850852142,0x85214214214850850] 0 3641 0 65536 32768 40960 12288 24576] := ⟨by decide +kernel⟩
private def c97 : Cb [Sp v26 0 F [0x53540d51d4354354d50d5000f53d4f53d43d40f50f53d4f50f503d400750,0xd50d53540d50d5354354d503540d53541d4354d50d50d53543540354d50d,0x8668866880668864334433440003740dd0374037403740dd00dd00354354,0x354d50d53540d50d5354354d503540cd10c] 910 1820 32768 65536 14336 16384 0 3072,Sp v26 0 F [0x32d032d032d0cb432d00cb432d00cb40cb4032d0cb40cb432d032d032d00,0x32d0cb4032d0cb432d00cb432d0cb400cb40cb432d032d000cb432d00cb4,0xcb40cb40cb432d0cb4032d0cb432d0032d032d0cb40cb40cb400cb432d0,0x32d0cb4] 0 1820 0 65536 6144 8192 3072 6144] := ⟨by decide +kernel⟩
private def c98 : Cb [Sp v11 0 F [0x50cd735cd40cd7353350cd4335cd4cd4cd735cd4335cd7350335cd433500,0xd735cd40cd4cd735cd4335cd735033500cd7350cd735335335335cd73533,0x53350335335cd7350cd735cd40cd40cd735335335cd4335cd4cd735cd40c,0x335cd4cd7350cd4cd735335cd4cd4335cd4cd73] 0 3641 0 65536 12288 16384 7168 14336,Sp v26 0 F [0xa21468944a205128d1289468944a251a25128814428d1a2144a346885100,0x1468d12885128d1a2510a21468946881468944a344a251] 1820 3641 32768 65536 6144 8192 0 3072] := ⟨by decide +kernel⟩
private def c99 : Cb [Sp v11 0 F [0x50d50354d50d535400d5354354354d50d50d5354d500d535435400354d50,0x50d53543540354d53540d5354d500354d500354d50d50d5354d50354354d,0x50d500d5354d50354d535400d50354d50d53540d50d5354354d50d50354d,0xd5354354d50354354d50d53543540d5354354d] 0 3641 0 65536 16384 20480 7168 14336,Sp v11 0 F [0x2d00cb432d032d0cb40032d0cb432d0032d0cb40cb432d032d032d0cb400,0x32d032d032d0cb40cb40cb432d032d000cb432d032d032d0cb40cb40cb43,0xcb432d00cb432d0cb4032d032d032d0cb432d00cb40cb432d000cb40cb4,0x32d0cb4] 0 1820 0 65536 4096 8192 3584 7168] := ⟨by decide +kernel⟩
private def c100 : Cb [Sp v11 0 F [0x5229035e940677a5e940d4024c924c99212649249324920049932424c900,0x99212649264926481264c90932424c9921264c90001755d5750c38708029,0x24c92492493249201a86a06a1a806a1a816a12e1094025c21280049924] 910 1820 0 65536 0 2048 0 3584,Sp v26 0 F [0x540d5354354d50354354d50d50d500d5354354d50354d50d50d535400d50,0xd50d50d53543543540354d50d53540d5354354d500354354d50d50d53543,0xd5354354354d50d50354d50] 0 3641 0 65536 24576 32768 12288 24576] := ⟨by decide +kernel⟩
private def c101 : Cb [Sp v26 0 F [0x2f3402f34352f342f34bcd002f3451445d5141175450145117445d014500,0xc384c384024c924e10c384c38430e130e100029b4bcd2f34350350bcd035,0x49924924c9924992004951545514920499228aa2a8a490024e124e130e10,0x932493264926480] 910 1820 32768 65536 0 1024 0 3072,Sp v26 0 F [0x35035009324932424c909324932409222e92445d093264c9009324932400,0xd4350d40d40d43500350d43500350d4350350d400d40350d43500d40d4,0x350d40d40d435] 1820 2730 32768 65536 0 2048 3072 6144] := ⟨by decide +kernel⟩
private def c102 : Cb [Sp v26 0 F [0xa251a25128d1288051a34428d128d10289468d128851a25128d128800144,0xa1aa6a86a81aa051a344289468d1028d1a2144a34688051a251a3440a251,0x6a9aa1aa6a81aa1aa6a9aa06a9aa6a806a81aa6a9aa1aa06a86a9aa1a] 0 3641 0 65536 36864 40960 0 12288,Sp v27 0 F [0x834083420d020d0020d0834083420d0834020d020d083420d008340020d0,0x8340834083420d020d020d000834083420d020d020d08340834020d08340,0x20d020d0083420d020d020d083408340083420d020d0834020d083420d00,0x20d083408340834] 0 1820 0 65536 12288 16384 4096 8192] := ⟨by decide +kernel⟩
private def c103 : Cb [Sp v11 0 F [0x40020d0834083420d008340834083420d020d08340834083420d020d0000,0xd0083420d020d0834020d020d020d08340834083420d020d020d0834083,0xd00834020d0834083420d0020d083420d008340834083420d0834020d02,0x8340083420d020d0834083420d00083420d08340834020d020d083420d02,0x20d0834083420d0083420d020d020d020d083408340] 0 910 32768 65536 10240 11264 0 3584,Sp v11 0 F [0x8340083420d020d08340834083420d0020d0834083420d020d020d000834,0x83420d020d020d020d083420d0083420d08340083420d0834020d083400,0x834083420d020d0834020d083420d0020d083420d0083420d08340020d0,0x20d08340834] 0 1820 0 65536 12288 14336 3584 7168] := ⟨by decide +kernel⟩
private def c104 : Cb [Sp v11 0 F [0x34020d08340834083420d020d00834083420d0834020d083420d0020d000,0xd08340834020d020d083420d0083420d0834008340083420d020d020d08,0x20d083420d020d0834008340834020d08340834083420d0083420d020d02,0x83420d08340834020d083420d020d00083420d0834083420d0020d020d0,0x20d0834083420d020d0083420d020d0834083400834] 0 910 32768 65536 12288 13312 0 3584,Sp v11 0 F [0x128d128946894428d128946894428d1289468944028d1a25128d12880510,0x28d128d10a344a251a21468944a344028d1a25128d128805] 910 1820 32768 65536 18432 20480 0 3584] := ⟨by decide +kernel⟩
private def c105 : Cb [Sp v11 0 F [0x8d10a346880510a346885128d128851a251a2144a3468851a251a2051000,0x51a25128d1288051a34428d10a344a34428d10289468946885128d1a2146,0x14689468d1028d128d128d100a251a25128d1288] 0 1820 32768 65536 26624 28672 0 7168,Sp v11 0 F [0x40d5354d5003540354d50d5354354354d500d5354354d50d50d535400354,0xd50d53540d5354d50354d535400d50354d50d50d50d5354354d50354d535,0xd5354354354354d50] 0 1820 0 65536 16384 18432 3584 7168] := ⟨by decide +kernel⟩
private def c106 : Cb [Sp v27 0 F [0x1745345d140d14d1745345d14345d14d14d1745d14345d14d17450034500,0xf53d43d43d4d14006f40e3745345345345d14345d14d17450345345d14d,0xd01ed007b41ed07b407b400047411d011d011d04743d40474011d0474d14,0x7b41ed007b407b41ed01ed07b41ed01ed0007b41ed01ed01ed01ed07b41e,0x1ed0] 0 3641 0 65536 49152 65536 0 65536,Sp v27 0 F [0x68d10a346880510a3468851289468944a344a251a251028d128d12881440,0x28d128946885128d128946894428d128d128814] 0 3641 0 65536 16384 24576 16384 32768] := ⟨by decide +kernel⟩
private def c107 : Cb [Sp v26 0 F [0x402509409425025025094000942509409402509409409425025025094000,0x940942502500942502509402509409425009425009425025094000942509,0xa96adaa05ab6adaa5aa05ab6a8412af40094250942500250940250940250,0x72bca9caf2a01284a16adaa5ab6a96] 0 3641 0 65536 0 8192 12288 24576,Sp v11 0 F [0x28d128851a34428d1a200510a344a251a25128d1028d1289468944a34400,0xa344a34428d128946894428d1a21468d1002894689468851a251] 0 1820 32768 65536 18432 20480 3584 7168] := ⟨by decide +kernel⟩
private def c108 : Cb [Sp v11 0 F [0x2510a346894400a251a251a21468944a344a21468d128851a344a2005100,0x468851028d1a2510a34428d1a2510a3440a251a25128d128946894428d1a,0xa344a344a2146894689468805128d1a2144a3] 0 910 32768 65536 20480 21504 0 3584,Sp v26 0 F [0xcd735cd4335335cd7350cd4335cd7350cd7350cd4cd735335cd4cd433500,0xcd7353350cd735335cd4cd4335cd7350335335cd4cd7350cd735cd40cd40,0x335cd4cd4] 0 3641 0 65536 16384 32768 24576 49152] := ⟨by decide +kernel⟩
private def c109 : Cb [Sp v26 0 F [0x3428d0a3428d000a3428d0a340a340a34028d0a3428d028d028d0a340000,0xd7f5fd4fd400a1428d0a3428d0a340a3400a3428d0a3428d028d0a34000a,0xcd90a3428d02cd90a3428d003f5fd7f5fd43f5fd7f503f53f5fd7f53f50f,0xb384b3842ce106d428d0a3428d028d0a340285a1685a14a1685002] 0 113 0 65536 128 256 0 384,Sp v26 0 F [0x45d4350005d5751755d41755d5b505d57505d45d5b56d41755d575017500,0x755001255d4495254940008d02340234023408d022445d4351750d41750d,0x10f443d043d10f40c5355d54d5755355355d54d5] 1820 3641 0 32768 2048 4096 0 6144] := ⟨by decide +kernel⟩
private def c110 : Cb [Sp v11 0 F [0x94094000942502509425025094250000942509402509425094025025000,0x250947d42500250942502500942502502509409425009425094009425025,0x25094094250025094250094250001b425006d7d401b4250006d01b42500,0x2509425009409409425094025094250] 0 3641 0 65536 0 8192 14336 28672,Sp v27 0 F [0x289468944a344a21468946885128d128d10a2051a251a251a251a200510,0x1468946894428d12894689440a344a344a344] 0 3641 0 65536 32768 40960 16384 32768] := ⟨by decide +kernel⟩
private def c111 : Cb [Sp v11 0 F [0xd020d020d0834083420d008340834083420d020d0834083420d0020d000,0xd020d08340834020d020d083420d0083420d0834008340083420d083402,0x834020d083420d020d00834083420d0020d08340834083420d0083420d02,0x83408340083420d0834020d083420d00083420d0834083420d0020d020d0,0x20d083420d020d00834083420d020d08340] 0 910 32768 65536 11264 12288 0 3584,Sp v27 0 F [0x30e130e10c38430e1c21870e1030e130e100c384c384c261c384c218400,0x1242524804684b2400964804684b24002545b47d511d17f4] 0 910 0 65536 0 2048 2048 4096] := ⟨by decide +kernel⟩
private def c112 : Cb [Sp v11 0 F [0x6a9aa1aa6a801aa6a86a86a9aa6a81aa1aa6a9aa06a81aa6a86a9aa00104,0x6a9aa1aa6a806a9aa6a81aa6a9aa006a806a9aa1aa1aa6a86a9aa6a806a8,0x1aa6a86a9aa01aa6a9aa06a9aa6a801aa06a9aa1aa6a81aa1aa6a86a9aa0,0x1aa6a86a9aa06a86a9aa1aa6a8] 0 3641 0 65536 20480 24576 7168 14336,Sp v26 0 F [0x4000542dd0b740b740b742dd02dd0b74015003d5153d4130d4c342d4b500,0x5d5755d41751755d41755d45d40f97e53e5175f957505d7e505d5751755d,0x1755d45d4] 0 1820 0 65536 2048 4096 3072 6144] := ⟨by decide +kernel⟩
private def c113 : Cb [Sp v27 0 F [0x33400940cd033403340cd003340cd00cd0334003340cd00cd033400cd000,0x40cd03340cd00cd033403340002503340cd00cd033400cd00cd03340cd00,0x9425025094025094094250025094094250094250250940002503340cd009,0x25094250940942500942502509400942502509402509409425000250] 0 3641 0 65536 0 8192 32768 40960,Sp v26 0 F [0xa3468851a34400a344a34428d10a346885128d1a214428d1a21468d1000,0x28d128d10a34428d1a2144a3468851] 0 1820 32768 65536 16384 20480 6144 12288] := ⟨by decide +kernel⟩
private def c114 : Cb [Sp v27 0 F [0xa2051a251a2144a3468851a3440a207ad1a251a3040a344a30608051000,0x28d12894688007a9ea1ea7a841825120c128851a25128d128c10a344a304,0x28d128d10a251a251a214428d128d12894428d1] 0 1820 32768 65536 22528 24576 0 8192,Sp v11 0 F [0x4a346894428d1a20051a251a2144a251a251a25128d1028d10a344a34400,0x28d128944a344a344a21468d128814] 0 3641 0 65536 8192 16384 14336 28672] := ⟨by decide +kernel⟩
private def c115 : Cb [Sp v26 0 F [0x451545014551545145514014514551545145514051545514515450051400,0x24c905340932414d024c99249093249324932424c9001455145145154551,0xa06aa3969aa836a1a86a1a81a8036a12a6a26a04a04a9a89a81280499324,0x1aa8e5a6abaaea] 910 1820 0 32768 0 2048 0 3072,Sp v26 0 F [0x7f5008b422dfd422d00fd7f5008b7f508b408b4022d08b7f5022d3f50000,0xb36400b366cd902cd9b364b364003f5fd7f50c343f53f5fd40067422d08b,0x1a86a06a59b366c964b36402cd9b364] 0 56 0 65536 64 128 0 192] := ⟨by decide +kernel⟩
private def c116 : Cb [Sp v26 0 F [0x8851a344a201440a344a251a251a2144a3440a344a251a25128946880144,0x51a344a21468d12880510a344a344289468946894428d128d12881468d12,0x28d128946885128d1a2144a344a344a20] 0 1820 0 65536 12288 14336 3072 6144,Sp v27 0 F [0xcd00334000cd0940334033403340940cd03340334003340cd00cd033400,0xcd033403340cd000cd0334002503340cd00cd033400cd00940cd03340334,0x33402509400cd033409409400cd03340cd003340cd002509409425003340,0x2503340cd00cd0] 0 3641 0 65536 0 8192 40960 49152] := ⟨by decide +kernel⟩
private def c117 : Cb [Sp v26 0 F [0x6d25b4025b496d25b425b4025b425b496d25b425b4096d25b496d0096d00,0x992492cc9b20bac95d405d648bac900025b496d096d25b4096d25b496d09,0x75175024c9249257592ba82ea1a80092a4a36a24a92a4a928928005a96a4,0x5d7a55d4175e94175e945d7a501755d5] 910 1820 32768 65536 1024 2048 0 3072,Sp v26 0 F [0x551414551400515451455145154505154501455145154514551414551400,0x141455141455145154505154500515455145145154501455145145154514,0x145514514515451451455141455140515451455] 0 910 0 65536 0 1024 1536 3072] := ⟨by decide +kernel⟩
private def c118 : Cb [Sp v26 0 F [0xb472d072d072d1cb400067419d0350d419d0350019d0d419d06740674000,0x410f410f443d01c50d4350350d41b56d46d5b506d5b51b56d4001cb6a51c,0xd008d0234023408d0010f443d043d043d10f4043d10f443d010f4043d10f,0x3408d00234023408d008d008d0234008d023408d0023408d00023408d008,0x8d023402] 1820 2730 32768 65536 2048 4096 3072 6144,Sp v26 0 F [0x54d53540354354d50d5354354354d500d50d5354354354d50d53540d5000,0x543540d5354354354d50d535400d50354d50d50d53543540d5354d535403,0xd5354354354d53540d53540354354d50d50d53] 0 1820 32768 65536 26624 28672 0 6144] := ⟨by decide +kernel⟩
private def c119 : Cb [Sp v26 0 F [0xa344a3442894689468851a2051a251a251a2051a251a251a2001468d100,0x51a3440a3468851a3440a344a344a3440028d10a344a34428d1a21468d10,0x14689468851a25128d128d10a2051a2] 1820 3641 32768 65536 20480 24576 6144 12288,Sp v11 0 F [0x588baaea2eaba80031621aac588c40049aba240751d45d45d47517507500,0xcd7350cd735cd40cd735335cd4cd405d588baaea31622ea02eac45d5880c,0x915752455d418b1188c4335cd4] 0 3641 0 65536 4096 8192 7168 14336] := ⟨by decide +kernel⟩
private def c120 : Cb [Sp v11 0 F [0x5fd01755d57505d5750394e50e5394394e505d4e500e5394394e50e5000,0x405fd17f40e7417f439d005fd17f45fd05fd017f45fd17f4017f45fd17f4,0x74009425094094025094250025094017f45fd05fd039d0e7405fd17f40e7,0x250940942212844250025094224403e74f9d3e740f9d3e] 1820 3641 32768 65536 2048 4096 3584 7168,Sp v11 0 F [0x354d50d50d5354d50354354d500d5354354354d50d53540d50d5354d5000,0x400354354d50d53540d5354354354d50d53540354d53540d5354d5000d50,0xd5354354d50354d50d53540d5354d50354d535] 0 3641 32768 65536 24576 28672 7168 14336] := ⟨by decide +kernel⟩
private def c121 : Cb [Sp v26 0 F [0x334000250942502500942509402509402509425002509409425009425000,0xd008d40cd0334033423503340cd00cd023503348d40cd023503348d40cd0,0x963503348d40cd033408d40cd235033408d40cd235033423503348d40c,0x395e54e5795395395e54e54e54395e57950f50] 0 3641 0 65536 0 16384 24576 49152,Sp v11 0 F [0x68944a344a251a344a20144a344a25128d1289468d128851a344a2005100,0x344a34428d128d10289468d10a3468814428d1a21468851a34428d102894,0xa] 0 910 32768 65536 21504 22528 0 3584] := ⟨by decide +kernel⟩
private def c122 : Cb [Sp v26 0 F [0xa2051a2144a344a344a2144a344a251a25128814689468851a344028d100,0x102894689468946881440a344a346885128d128d128801468851a25128d1,0xa346885128d1a214428d1a21468d] 0 3641 0 65536 16384 24576 12288 24576,Sp v27 0 F [0x5fd7f50fd7f5fd7f53f5fd403f5fd43f5fd7f53f5fd4fd4fd7f53f500000,0x1b5695a51a56943f5fd4fd7f53f5fd7f5fd40fd4fd7f5fd7f503f500fd7f] 0 455 0 65536 512 1024 0 1024] := ⟨by decide +kernel⟩
private def c123 : Cb [Sp v11 0 F [0x21402148508521408521421485085000d5354018d063418d018d001d4750,0x29d029d03d4f50f50f53d40f53d43d43d4f5008521421485021485085214,0x53d40214f50852140f5214f500853d42148503d4f53d43d400cd73500bf4,0xf53d43d43d4f503d4f50f50f] 1820 3641 0 65536 16384 20480 0 7168,Sp v11 0 F [0x34008340083420d020d083408340834020d0834083420d0834020d000834,0x20d083420d0020d0083420d020d020d0834083420d020d08340083420d08,0x20d08340834083420d020d0834083420d00] 0 1820 0 65536 10240 12288 3584 7168] := ⟨by decide +kernel⟩
private def c124 : Cb [Sp v11 0 F [0x6d1db4076d1db41db476d076d001db476d00f5c57150f500cd735335cd40,0xdb41db476d0076d076d1db41db476d01db476d076d1db41db401db476d07,0x1ea64f500c990f5327a804103d715c543d401db476d076d1db476d0076d1,0xf53d43d43d4f503d4f50f50f53d403d43264c8] 1820 3641 0 65536 12288 16384 0 7168,Sp v11 0 F [0x5fd43f5fd4fd7f53f5fd7f503f53f5fd4fd4fd7f5fd4fd4fd7f53f500000,0xf5fd4fd4fd7f50fd7f53f5fd4fd4fd4fd7f53f5fd43f500fd7f5fd43f53f,0x1b56d5b506d5b506d46d5b51b56d41b503e34f8d1354d43] 0 227 0 65536 256 512 0 448] := ⟨by decide +kernel⟩
private def c125 : Cb [Sp v26 0 F [0xf40df437d00df400df437d0df40df40df40df437d037d037d000df437d00,0x7dd54057d057dd54d5415f401d5037d0df40df437d037d0df4037d037d0d,0xd4351750d424aea1a80ba81a86a06a1a8490057d15f415f457d015f75505,0x1c3470d070d070d1c34070d1c341c341c3470d009fd27f427f49fd05] 1820 3641 32768 65536 0 2048 0 3072,Sp v26 0 F [0xa201468944a34428d128d128d1028d128d12881468851a344a21468d1000,0x1468851a2144a344a251a25128851a251a25128d100a251a344289468d10,0x28d1a2] 0 3641 0 65536 8192 16384 12288 24576] := ⟨by decide +kernel⟩
private def c126 : Cb [Sp v26 0 F [0x54354d50d50354354d50d53540d5354354d500d5354354d535400354d500,0x50d535400d50354d50d53543540d50d5354354d50354d500d53540d53543,0xd53540354d50d5354354d500354354d50d5354354354d50d500d5354354d,0xd5354354d50] 1820 3641 32768 65536 28672 32768 0 12288,Sp v11 0 F [0xa21468944a344289468944a344a2510a344a344a2051a34428d1a201440,0xd10a34688146885128d1289468944a21468944a344a251028d1a21468d10,0x1468] 0 3641 0 65536 16384 24576 14336 28672] := ⟨by decide +kernel⟩
private def c127 : Cb [Sp v26 0 F [0x23a02a8aa2a81468946885128d10a344a251a2510a344a251a2510000c74,0xc680f684ea0f693a93a871a03da0003da0f6808e823a00f6808e823a0aa0,0x680f680f683da03da012e84ba04ba071a1c681c680037b3a83da4ea071a1,0xf683da0f6803da0f683da003da03da0f] 0 3641 0 65536 57344 65536 0 49152,Sp v27 0 F [0x68851a3440a344289468944a344a21468944a344a2051a34428d1a201440,0x944a344a21468851a251a2144a344a34428851a251a21468946880144a34,0x1468] 0 3641 0 65536 24576 32768 16384 32768] := ⟨by decide +kernel⟩
private def c128 : Cb [Sp v11 0 F [0x30e130987098708018709870987081870e13081870e1c218430e1c261000,0x9425094009425030e130e10c387081870e10c3840c384c38430e130e10,0x942509409402509425002509409402509425] 1820 3641 32768 65536 0 2048 3584 7168,Sp v27 0 F [0x942500094250250940940940250940942502500250942500942502509400,0x25094094094250250250940940094250250940942500094250940250] 1820 3641 0 65536 0 4096 0 8192] := ⟨by decide +kernel⟩
private def c129 : Cb [Sp v11 0 F [0x885100a346881468944a344a344a3440a3468814428d1289468d10a25100,0x46881468d1028d128d128851028d1289468851a251a251a2051a3440a346,0x28d1a2144a34428d128d1a21] 0 3641 0 65536 8192 12288 7168 14336,Sp v27 0 F [0xfaf2a3ebca8001a1a68694518d4634028939a517d47d42735f509cd1f500,0x298a5ab6a96a83eafa8fa8fabea3eafa8fa81caf2a72bca872a3ebca9ca8,0x6] 0 3641 0 65536 4096 8192 8192 16384] := ⟨by decide +kernel⟩
private def c130 : Cb [Sp v26 0 F [0x510315289468944a251a25128851a251a2144a344a344288006e81ba1440,0xd41d4750751d40751d401d428d128944a344a2510a344a34428946894688,0xcd735335335cd4cd7353350cd735335cd403350751] 910 1820 32768 65536 20480 22528 0 6144,Sp v11 0 F [0x64cd735335335cd4cd7353350335cd4cd7350cd735335cd40001d0d53540,0x1468944a344a214689468851a251a2000268] 1820 3641 32768 65536 24576 28672 0 7168] := ⟨by decide +kernel⟩
private def c131 : Cb [Sp v27 0 F [0x6ad1ab4006ad06ad1ab46ad06ad1ab406ad1ab41ab41ab49ad06ad00000,0x6ad001ab46ad06ad1ab41ab41ab46ad1ab406ad06ad01ab46ad1ab46ad,0xd4006ad1ab41ab46ad06ad1ab406ad1ab46ad1ab401ab41ab46ad1ab46ad,0x1755d45d45d57505d5755d41751755d57501755d57505d45d5755] 0 1820 0 65536 2048 4096 0 4096,Sp v26 0 F [0x2d000cb432d00cb432d032d0cb40cb40cb4032d0cb40cb432d032d032d00,0xcb432d032d032d032d0cb40cb400cb432d032d032d0cb40cb40cb432d03,0x32d0cb40cb4] 0 1820 0 65536 4096 6144 3072 6144] := ⟨by decide +kernel⟩
private def c132 : Cb [Sp v27 0 F [0x81aa6a86a9aa6a806a9aa1aa6a801aa6a9aa009120908347d41210682400,0x906081aa6a9aa06a9aa6a806a81fe87fa1fe807fa07fa006a9aa1aa1aa6a,0x335cd4cd4335cd4cd735335cd40cd4cd735335335cd4cd40335cd420c120,0xcd735335] 0 3641 0 65536 8192 16384 8192 16384,Sp v26 0 F [0x689440a344a251a25128d128805128d1289468944a21468944a344a25100,0x51a25128d12894] 0 910 32768 65536 13312 14336 1536 3072] := ⟨by decide +kernel⟩
private def c133 : Cb [Sp v27 0 F [0x502509400942509425009425000250942502502509400942509409409400,0x500942502509400250940942509402509425002509409425025000250942,0x94250940250250942500250094250250940094250940940094250940942,0x25094] 0 3641 0 65536 0 8192 16384 24576,Sp v26 0 F [0x2883ad1075a200eb441d41d6883ad10000dd03740dd00dd0374037403350,0x14689448304a20006e81ba06e81ba0144a23a9468851288ea51a214428d1,0x1460946885128c128d10a214689448304a2] 910 1820 32768 65536 16384 18432 0 3072] := ⟨by decide +kernel⟩
private def c134 : Cb [Sp v26 0 F [0x45001b5c2611b5c20dab6ada81870984c38430e1c261c2184c384c261000,0x51545051545514051545515451450515455140514515455141455154501,0x5921f487d0b243e85921f487d21f40285a1685285a14014551545] 113 227 0 65536 0 256 0 384,Sp v26 0 F [0x20d020d08340834083420d0020d0834083420d020d0834020d0834000834,0xd020d0083420d020d08340083420d0834020d083420d0008340083420d0,0xd0020d083420d0083420d08340020d0083420d020d020d020d083408342,0x20d0834083420d00834083420d020d08340834020d0834083420d02] 0 1820 0 65536 10240 12288 3072 6144] := ⟨by decide +kernel⟩
private def c135 : Cb [Sp v26 0 F [0x870861c218709870861c20024b264924921870987086130e130e10c38400,0x9324932424c9093264c9024c9093264c9000c384c261c261c21870818709,0x54b24a9649264854b240] 0 1820 0 65536 0 2048 3072 6144,Sp v11 0 F [0x50024c99249924924c9001b51bf430e1c206b840d40c3870987098400950,0x2549530e130967a5e94e97a] 455 910 0 65536 0 1024 0 1792] := ⟨by decide +kernel⟩
private def c136 : Cb [Sp v26 0 F [0x354d5035400354d50d50063418d06340634063418d0634018d0018d06340,0x5354d50354354d50d53540d500d5354354354d50354d50d53540d50d5354,0x50354d53540d50354d50d53540d53540d5354d503540354d50d50d53540d,0xd5354d50354d] 1820 3641 32768 65536 18432 20480 0 6144,Sp v27 0 F [0x28814689468944289468944a344a25100a344a344a251a2510a346894400,0x51a344289468d1] 0 3641 0 65536 16384 32768 32768 65536] := ⟨by decide +kernel⟩
private def c137 : Cb [Sp v11 0 F [0x4a344a21468851a251a2510a251a251a2510a214689468851a251a200510,0xd1a2146885128d128d128851028d128d10a344a251a251a2005128d1a214,0x51a25128d1a214428] 0 3641 0 65536 24576 32768 14336 28672] := ⟨by decide +kernel⟩
private def c138 : Cb [Sp v27 0 F [0x6ad03f4006ad1ab406ad03f40fd06ad03f41ab41ab46ad03f406ad00000,0x7d5f51f57d401f57d4007d40fd1ab41ab403f46ad06ad01ab40fd1ab46ad,0xc341f57d5f51f51f51f57d47d47d41f57d5f57d47d5f5007d47d5f57d4,0x1d575403f40fd00fd00fd1750c345d430d] 0 910 0 65536 1024 2048 0 2048] := ⟨by decide +kernel⟩
private def c139 : Cb [Sp v11 0 F [0xa344a3442894689468d1288051a25128d128851a251a25128d128800144,0x4428d1a20510a346885128d128d128851028d128944a344a344a21468d10,0x28d128d10a251a3] 0 3641 0 65536 36864 40960 0 14336] := ⟨by decide +kernel⟩
private def _vrr0 : VRow → Nat | VRow.mk x _ _ _ _ _ _ => x
private def _vrr1 : VRow → Nat | VRow.mk _ x _ _ _ _ _ => x
private def _vrr2 : VRow → Nat | VRow.mk _ _ x _ _ _ _ => x
private def _vrr3 : VRow → Nat | VRow.mk _ _ _ x _ _ _ => x
private def _vrr4 : VRow → Nat | VRow.mk _ _ _ _ x _ _ => x
private def _vrr5 : VRow → Nat | VRow.mk _ _ _ _ _ x _ => x
private def _vrr6 : VRow → Nat | VRow.mk _ _ _ _ _ _ x => x
private def checkPolyLe0Loop (p0 n0 p1 n1 p2 n2 n3 p4 n4 n5 n6 : Nat) : List VRow → Bool
 | [] => true
 | (.mk r0 r1 r2 r3 r4 r5 r6) :: rest =>
  letN (Nat.add (Nat.add (Nat.add (Nat.mul p0 r0) (Nat.mul p1 r1)) (Nat.mul p2 r2)) (Nat.mul p4 r4)) fun lhs =>
  letN (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul n0 r0) (Nat.mul n1 r1))
   (Nat.mul n2 r2)) (Nat.mul n3 r3)) (Nat.mul n4 r4)) (Nat.mul n5 r5)) (Nat.mul n6 r6)) fun rhs =>
  match Nat.ble lhs rhs with
  | true => checkPolyLe0Loop p0 n0 p1 n1 p2 n2 n3 p4 n4 n5 n6 rest
  | false => false
private def scaleEp1 (sl : Nat) : DmuEp → ScaledEp
 | .mk dc0 dn0 dpom dpomdA dnomdA dnde dpinvv =>
  ScaledEp.mk (fmulHi sl dc0) (fmulLo sl dn0) (fmulHi sl dpom) (fmulHi sl dpomdA) (fmulLo sl dnomdA) (fmulLo sl dnde) (fmulHi sl dpinvv)
private def VTableValid (a b : ℝ) (vt : VTable) : Prop :=
 match vt with
 | .mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows =>
  0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ toR vL ≤ a ∧ b ≤ toR vR ∧ toR omL ≤ om4_v a ∧ om4_v b ≤ toR omR ∧
  toR omdAL ≤ omdA4_v a ∧ omdA4_v b ≤ toR omdAR ∧ toR deL ≤ de4_v a ∧ de4_v b ≤ toR deR ∧
  toR dAL ≤ dA4_v b ∧ dA4_v a ≤ toR dAR ∧
  ∃ D_sc : ℝ, 0 < D_sc ∧ ∀ v : ℝ, a ≤ v → v ≤ b →
   ∃ ws : List ℝ, ws.length = rows.length ∧ (∀ w ∈ ws, 0 ≤ w) ∧
    (List.zipWith (fun w r => w * (_vrr0 r : ℝ)) ws rows).sum = D_sc * (v * (v + 1) ^ 4) ∧
    (List.zipWith (fun w r => w * (_vrr1 r : ℝ)) ws rows).sum = D_sc * (v ^ 3 * (v + 2) * (v + 1)) ∧
    (List.zipWith (fun w r => w * (_vrr2 r : ℝ)) ws rows).sum = D_sc * (v ^ 3 * (v ^ 2 + 4 * v + 6)) ∧
    (List.zipWith (fun w r => w * (_vrr3 r : ℝ)) ws rows).sum = D_sc * (v ^ 4 * (v + 4)) ∧
    (List.zipWith (fun w r => w * (_vrr4 r : ℝ)) ws rows).sum = D_sc * ((v + 1) ^ 4) ∧
    (List.zipWith (fun w r => w * (_vrr5 r : ℝ)) ws rows).sum = D_sc * (v ^ 2 * (v ^ 2 + 4 * v + 6)) ∧
    (List.zipWith (fun w r => w * (_vrr6 r : ℝ)) ws rows).sum = D_sc * (v ^ 3 * (v + 4))
private structure H4Prm where
  d : ℕ
  m : ℕ
  r1 : ℕ
  r0 : ℕ
  e : ℕ
  hd : 8 ≤ d
  hm : 1 ≤ m
  hmd : m + 3 ≤ d
  hr1 : d - m < r1
  hr0 : 1 ≤ r0
  he : 1 ≤ e
  hr1e : r1 + e ≤ (d - 1) * (d - m)
  hH4 : 5 * (r0 : ℝ) ≤ (5 + ((r1 : ℝ) - ↑(d - m)) / (↑(d - 2) * ↑(d - m))) * (e : ℝ)
private noncomputable abbrev H4Prm.b (P : H4Prm) : ℝ := ↑(P.d - P.m)
private noncomputable abbrev H4Prm.b1 (P : H4Prm) : ℝ := P.b - 1
private noncomputable abbrev H4Prm.b2 (P : H4Prm) : ℝ := P.b - 2
private noncomputable abbrev H4Prm.D (P : H4Prm) : ℝ := ↑(P.d - 2)
private noncomputable abbrev H4Prm.dm1 (P : H4Prm) : ℝ := ↑(P.d - 1)
private noncomputable abbrev H4Prm.p (P : H4Prm) : ℝ := 1 / P.dm1
private noncomputable abbrev H4Prm.w (P : H4Prm) : ℝ := 1 / P.b
private noncomputable abbrev H4Prm.s (P : H4Prm) : ℝ := P.b / P.dm1
private noncomputable abbrev H4Prm.y (P : H4Prm) : ℝ := ((P.r1 : ℝ) - P.b) / (P.D * P.b)
private noncomputable abbrev H4Prm.A0 (P : H4Prm) : ℝ := 5 * (P.r0 : ℝ) / (5 + P.y)
private noncomputable abbrev H4Prm.v (P : H4Prm) : ℝ := P.A0 / (P.e : ℝ)
private noncomputable abbrev H4Prm.H0 (P : H4Prm) : ℝ := srHDef P.d P.m P.r1 P.r0 P.e
private noncomputable abbrev H4Prm.H0A (P : H4Prm) : ℝ := P.H0 / P.A0
private noncomputable abbrev H4Prm.β0 (P : H4Prm) : ℝ := 16 * P.y / (16 * P.y + 1)
private noncomputable abbrev H4Prm.aD (P : H4Prm) : ℝ := P.y + P.p * (1 - P.y)
private noncomputable abbrev H4Prm.q (P : H4Prm) : ℝ := P.A0 / (P.D * P.b)
private noncomputable abbrev H4Prm.u (P : H4Prm) : ℝ := P.q / (1 - P.y)
private noncomputable abbrev H4Prm.X0 (P : H4Prm) : ℝ := xVDef P.d P.m (thDef P.d P.m P.r1 P.r0 P.e) / P.dm1
private noncomputable abbrev H4Prm.g (P : H4Prm) : ℝ := (P.X0 - P.p) / (1 - P.p)
private noncomputable abbrev H4Prm.ylo (P : H4Prm) : ℝ := max 0 ((P.y - P.w) / (1 - P.w))
private noncomputable abbrev H4Prm.yhi (P : H4Prm) : ℝ := P.y + (1 - P.y) / P.b1
private noncomputable abbrev H4Prm.Ly (P : H4Prm) : ℝ :=
  P.A0 * (1 - (16 * P.ylo / (16 * P.ylo + 1)) * (1 - dRdA P.A0 (P.e : ℝ))) / (5 + P.ylo) +
  16 * (P.A0 - srR P.A0 (P.e : ℝ)) / ((16 * P.y + 1) * (16 * P.ylo + 1))
private noncomputable abbrev H4Prm.K (P : H4Prm) : ℝ := P.Ly / (P.D * P.b1)
private noncomputable def CandEval (v : ℝ) (c : Cand) : ℝ :=
  match c with
  | Cand.mk ap0 an0 ap1 an1 ap2 ap4 an4 an5 an6 =>
    (toR ap0 - toR an0) + (toR ap1 - toR an1) * om4_v v + toR ap2 * omdA4_v v +
    ((toR ap4 - toR an4) - toR an5 * omdA4_v v - toR an6 * de4_v v) / v
private def CandPairOk (P : H4Prm) (b0_lo_r aD_lo_r aD_hi_r : ℝ) (clo chi : Cand) : Prop :=
  ∃ α_raw : ℝ, ValidAlpha P.d P.m P.r1 P.r0 P.e (max 0 α_raw) ∧
    ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → P.aD = (1 - θ) * aD_lo_r + θ * aD_hi_r →
      α_raw * (P.b1 * P.b2) / (P.A0 * P.dm1) ≤
        (1 - θ) * (CandEval P.v clo + 2 * aD_lo_r * (b0_lo_r - P.β0) * om4_v P.v) +
        θ * (CandEval P.v chi + 2 * aD_hi_r * (b0_lo_r - P.β0) * om4_v P.v)
private noncomputable def DmuEpEval (v : ℝ) (ep : DmuEp) : ℝ :=
  match ep with
  | DmuEp.mk dc0 dn0 dpom dpomdA dnomdA dnde dpinvv =>
    (toR dc0 - toR dn0) + toR dpom * om4_v v + (toR dpomdA - toR dnomdA) * omdA4_v v -
    toR dnde * de4_v v + toR dpinvv / v
private noncomputable def ScaledEpEval (v : ℝ) (sep : ScaledEp) : ℝ :=
  match sep with
  | ScaledEp.mk ec0 en0 ep1 ep2 en2 en3 ep4 =>
    (toR ec0 - toR en0) + toR ep1 * om4_v v + (toR ep2 - toR en2) * omdA4_v v -
    toR en3 * de4_v v + toR ep4 / v
private def VTableTight (a b : ℝ) (vt : VTable) : Prop :=
  match vt with
  | VTable.mk _ _ _ _ omdAL _ _ deR _ _ _ =>
    omdA4_v a ≤ toR (Nat.add omdAL 1) ∧ toR (Nat.sub deR 1) ≤ de4_v b
private noncomputable def dmuRaw (P : H4Prm) (c : ℕ) : ℝ :=
  (c : ℝ) + srHDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c) - P.H0
private noncomputable def dmuD (P : H4Prm) (c : ℕ) : ℝ := max 0 (dmuRaw P c) / P.D
private lemma _hsrHDef_eq : ∀ d k a1 a0 ae, srHDef d k a1 a0 ae = if a1 ≤ d - k then min (a0 : ℝ) ae else let ys := ((a1 : ℝ) - ↑(d - k)) / (↑(d - 2) * ↑(d - k)); let A := 5 * (a0 : ℝ) / (5 + ys); let β := 16 * ys / (16 * ys + 1); (1 - β) * min A ae + β * srR A ae := by intro d k a1 a0 ae; unfold srHDef srR; split_ifs <;> rfl
private lemma _hVTableValid_eq : ∀ a b vL vR omL omR omdAL omdAR deL deR dAL dAR rows, VTableValid a b (VTable.mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows) ↔ 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ toR vL ≤ a ∧ b ≤ toR vR ∧ toR omL ≤ om4_v a ∧ om4_v b ≤ toR omR ∧ toR omdAL ≤ omdA4_v a ∧ omdA4_v b ≤ toR omdAR ∧ toR deL ≤ de4_v a ∧ de4_v b ≤ toR deR ∧ toR dAL ≤ dA4_v b ∧ dA4_v a ≤ toR dAR ∧ ∃ D_sc : ℝ, 0 < D_sc ∧ ∀ v : ℝ, a ≤ v → v ≤ b → ∃ ws : List ℝ, ws.length = rows.length ∧ (∀ w ∈ ws, 0 ≤ w) ∧ (List.zipWith (fun w r => w * (_vrr0 r : ℝ)) ws rows).sum = D_sc * (v * (v + 1) ^ 4) ∧ (List.zipWith (fun w r => w * (_vrr1 r : ℝ)) ws rows).sum = D_sc * (v ^ 3 * (v + 2) * (v + 1)) ∧ (List.zipWith (fun w r => w * (_vrr2 r : ℝ)) ws rows).sum = D_sc * (v ^ 3 * (v ^ 2 + 4 * v + 6)) ∧ (List.zipWith (fun w r => w * (_vrr3 r : ℝ)) ws rows).sum = D_sc * (v ^ 4 * (v + 4)) ∧ (List.zipWith (fun w r => w * (_vrr4 r : ℝ)) ws rows).sum = D_sc * ((v + 1) ^ 4) ∧ (List.zipWith (fun w r => w * (_vrr5 r : ℝ)) ws rows).sum = D_sc * (v ^ 2 * (v ^ 2 + 4 * v + 6)) ∧ (List.zipWith (fun w r => w * (_vrr6 r : ℝ)) ws rows).sum = D_sc * (v ^ 3 * (v + 4)) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl
private lemma _hcheckOneEq_elim : ∀ rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 b0_lo b0_hi Mh sl qc qom chn cln clp aD_lo aD_hi eps, checkOneEq rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 b0_lo b0_hi Mh sl qc qom chn cln clp aD_lo aD_hi eps = true → let db0 := Nat.sub b0_hi b0_lo; let le_h := Nat.ble (Nat.mul 2 (fmulHi aD_hi Mh)) 65536; let b0_ph := match le_h with | true => b0_hi | false => match Nat.ble 65536 (Nat.mul 2 (fmulLo aD_hi Mh)) with | true => b0_lo | false => b0_hi; let n1_addh := match le_h with | true => fmulLo Mh (Nat.mul 2 (fmulLo aD_hi db0)) | false => 0; let le_l := Nat.ble (Nat.mul 2 (fmulHi aD_lo Mh)) 65536; let b0_pl := match le_l with | true => b0_hi | false => match Nat.ble 65536 (Nat.mul 2 (fmulLo aD_lo Mh)) with | true => b0_lo | false => b0_hi; let n1_addl := match le_l with | true => fmulLo Mh (Nat.mul 2 (fmulLo aD_lo db0)) | false => 0; let hp0 := Nat.add (fmulHi Mh h0) qc; let hn0 := Nat.add (Nat.add (fmulLo Mh h1) 65536) chn; let hp1 := Nat.add (Nat.add (fmulHi Mh h2) qom) b0_ph; let hn1 := Nat.add (fmulLo Mh h3) n1_addh; let hp2 := fmulHi Mh h4; let hp4 := fmulHi Mh h5; let hn4 := fmulLo Mh h6; let hn5 := fmulLo Mh h7; let hn6 := fmulLo Mh h8; let lp0 := Nat.add (Nat.add (fmulHi Mh l0) qc) clp; let ln0 := Nat.add (Nat.add (fmulLo Mh l1) 65536) cln; let lp1 := Nat.add (Nat.add (fmulHi Mh l2) qom) b0_pl; let ln1 := Nat.add (fmulLo Mh l3) n1_addl; let lp2 := fmulHi Mh l4; let lp4 := fmulHi Mh l5; let ln4 := fmulLo Mh l6; let ln5 := fmulLo Mh l7; let ln6 := fmulLo Mh l8; (∃ dc0, eps = [DmuEp.mk dc0 0 0 0 0 0 0] ∧ checkFusedNoEp (Nat.add hp0 (fmulHi sl dc0)) hn0 hp1 hn1 hp2 hp4 hn4 hn5 hn6 (Nat.add lp0 (fmulHi sl dc0)) ln0 lp1 ln1 lp2 lp4 ln4 ln5 ln6 rows = true) ∨ (∃ dn0 dpom dpinvv, eps = [DmuEp.mk 0 dn0 dpom 0 0 0 dpinvv] ∧ checkFusedNoEp hp0 (Nat.add hn0 (fmulLo sl dn0)) (Nat.add hp1 (fmulHi sl dpom)) hn1 hp2 (Nat.add hp4 (fmulHi sl dpinvv)) hn4 hn5 hn6 lp0 (Nat.add ln0 (fmulLo sl dn0)) (Nat.add lp1 (fmulHi sl dpom)) ln1 lp2 (Nat.add lp4 (fmulHi sl dpinvv)) ln4 ln5 ln6 rows = true) ∨ scaleEpsK sl [] (fun seps => checkFusedWithEp hp0 hn0 hp1 hn1 hp2 hp4 hn4 hn5 hn6 lp0 ln0 lp1 ln1 lp2 lp4 ln4 ln5 ln6 seps rows) eps = true := by
  intro rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 b0_lo b0_hi Mh sl qc qom chn cln clp aD_lo aD_hi eps hok
  have hfN' : ∀ v k, fN v k = k v := fun v k => by cases v <;> rfl
  unfold checkOneEq at hok; simp only [hfN'] at hok
  split at hok
  · exact Or.inl ⟨_, rfl, hok⟩
  · exact Or.inr (Or.inl ⟨_, _, _, rfl, hok⟩)
  · exact Or.inr (Or.inr hok)
private lemma dRdA_le_one {A e : ℝ} (hA : 0≤ A) (he : 0≤ e) (hpos : 0< A+e) :
 dRdA A e≤ 1 :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1.dRdA_le_one dRdA (by intros; rfl) hA he hpos
private lemma srR_sub_le_tangent {A e A' e' : ℝ} (hA : 0< A) (he : 0< e)
 (hA' : 0≤ A') (he' : 0≤ e') :
 srR A' e' - srR A e≤ (A' - A)*dRdA A e+(e' - e)*dRde A e :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1.srR_sub_le_tangent srR (by intros; rfl) dRdA (by intros; rfl) dRde (by intros; rfl) hA he hA' he'
private lemma srHY_antitone {y₁ y₂ a0 ae : ℝ} (hy1 : 0≤ y₁) (hy : y₁≤ y₂)
 (ha0 : 0≤ a0) (hae : 0≤ ae) :
 srHY y₂ a0 ae≤ srHY y₁ a0 ae :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1.srHY_antitone srR (by intros; rfl) srHY (by intros; rfl) hy1 hy ha0 hae
private lemma H4_base_facts (d m r1 r0 e : ℕ)
 (hd : 8≤ d) (hm : 1≤ m) (hmd : m+3≤ d) (hr1 : d - m< r1) (hr0 : 1≤ r0) (he : 1≤ e)
 (hr1e : r1+e≤ (d - 1)*(d - m))
 (hH4 : 5*(r0 : ℝ)≤ (5+((r1 : ℝ) - ↑(d - m)) / (↑(d - 2)*↑(d - m)))*(e : ℝ)) :
 let b : ℝ := ↑(d - m)
 let b1 : ℝ := ↑(d - m - 1)
 let b2 : ℝ := ↑(d - m - 2)
 let D : ℝ := ↑(d - 2)
 let y : ℝ := ((r1 : ℝ) - b) / (D*b)
 let A0 : ℝ := 5*(r0 : ℝ) / (5+y)
 let H0 : ℝ := srHDef d m r1 r0 e
 let θ0 : ℝ := thDef d m r1 r0 e
 H0=srHY y (r0 : ℝ) (e : ℝ)∧b*xVDef d m θ0=(r1 : ℝ)+H0∧xVDef d m θ0=((r1 : ℝ)+H0) / b∧xVDef d (m+1) θ0=(b2*xVDef d m θ0+(D+1)) / b1∧xVDef d (m+2) θ0=((b2 - 1)*xVDef d m θ0+2*(D+1)) / b1∧0≤ H0∧H0≤ A0∧A0≤ (e : ℝ)∧H0≤ (r0 : ℝ)∧1< xVDef d m θ0∧xVDef d m θ0≤ D+1∧θ0≤ 1∧(∑ j ∈ Finset.Ico (m+1) (d - 1),↑(d - 1 - j) / (xVDef d j θ0*(xVDef d j θ0 - 1)))≤ b1*((D+1)*b2 / (D*(xVDef d m θ0+(D+1)))) / xVDef d m θ0 :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1.H4_base_facts srR (by intros; rfl) srHY (by intros; rfl) srHDef _hsrHDef_eq thDef (by intros; rfl) xVDef (by intros; rfl) d m r1 r0 e hd hm hmd hr1 hr0 he hr1e hH4
private lemma srHY_le_e {y r0 e : ℝ} (hy : 0≤ y) (hr0 : 0≤ r0) (he : 0≤ e) :
 srHY y r0 e≤ e :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1.srHY_le_e srR (by intros; rfl) srHY (by intros; rfl) hy hr0 he
private lemma srHY_mono_r0_e {y r0 r0' e e' : ℝ} (hy : 0≤ y)
 (hr0 : 0≤ r0) (hr0_le : r0≤ r0') (he : 0≤ e) (he_le : e≤ e') :
 srHY y r0 e≤ srHY y r0' e' :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1.srHY_mono_r0_e srR (by intros; rfl) srHY (by intros; rfl) hy hr0 hr0_le he he_le
private lemma dmu_bound_H4_le_D (d m r1 r0 e c : ℕ)
 (hd : 8≤ d) (hmd : m+3≤ d) (hr1 : d - m< r1) (hr0 : 1≤ r0) (he : 1≤ e)
 (hr1e : r1+e≤ (d - 1)*(d - m))
 (_hc_b : c≤ d - m) (hc_D : c≤ d - 2) (hc_e : c≤ e)
 (hH4 : 5*(r0 : ℝ)≤ (5+((r1 : ℝ) - ↑(d - m)) / (↑(d - 2)*↑(d - m)))*(e : ℝ)) :
 let b : ℝ := ↑(d - m)
 let D : ℝ := ↑(d - 2)
 let y : ℝ := ((r1 : ℝ) - b) / (D*b)
 let τ : ℝ := (c : ℝ) / D
 let yW : ℝ := y+τ / b
 let cW : ℝ := 5 / (5+yW)
 let βW : ℝ := 16*yW / (16*yW+1)
 let A0 : ℝ := 5*(r0 : ℝ) / (5+y)
 let A0' : ℝ := 5*(r0 : ℝ) / (5+yW)
 let gW : ℝ := A0*(1 - βW*(1 - dRdA A0 (e : ℝ))) / (5+yW)+16*(A0 - srR A0 (e : ℝ)) / ((16*y+1)*(16*yW+1))
 let r : ℝ := (5+y) / (5+yW)
 let mvtA : ℝ := min ((1 - r) / 2) (12*(A0 / (e : ℝ)) ^ 2*(1 - r))
 let mvtE : ℝ := min (5*(A0 / (e : ℝ))*(1 - r) / 12) (12*(A0 / (e : ℝ)) ^ 3*(1 - r))
 let H0 : ℝ := srHDef d m r1 r0 e
 let HW : ℝ := srHDef d m (r1+c) (r0+d - 2 - c) (e - c)
 let dmu : ℝ := max 0 ((c : ℝ)+HW - H0)
 dmu≤ D∧dmu≤ (e : ℝ) - H0∧dmu≤ (D+1)*b - ((r1 : ℝ)+H0)∧(c : ℝ)+HW - H0≤ D*(τ*(1 - βW*(dRde A0 (e : ℝ) - mvtE))+(1 - τ)*cW*(1 - βW*(1 - dRdA A0 (e : ℝ) - mvtA))) - gW*(τ / b)∧(c : ℝ)+HW - H0≤ (1 - βW)*((e : ℝ) - A0')+βW*((c : ℝ)*(1 - dRde A0 (e : ℝ)+mvtE)+(D - (c : ℝ))*cW*dRdA A0' (e : ℝ)) - gW*(τ / b) :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1.dmu_bound_H4_le_D srR (by intros; rfl) dRdA (by intros; rfl) dRde (by intros; rfl) srHY (by intros; rfl) srHDef _hsrHDef_eq d m r1 r0 e c hd hmd hr1 hr0 he hr1e _hc_b hc_D hc_e hH4
private lemma dmu_bound_H4_eq_Dp1 (d m r1 r0 e : ℕ)
 (hd : 8≤ d) (hm : 1≤ m) (hmd : m+3≤ d) (hr1 : d - m< r1) (hr0 : 1≤ r0) (he : 1≤ e)
 (hr1e : r1+e≤ (d - 1)*(d - m))
 (hc_b : d - 1≤ d - m) (hc_e : d - 1≤ e)
 (hH4 : 5*(r0 : ℝ)≤ (5+((r1 : ℝ) - ↑(d - m)) / (↑(d - 2)*↑(d - m)))*(e : ℝ)) :
 let b : ℝ := ↑(d - m)
 let D : ℝ := ↑(d - 2)
 let y : ℝ := ((r1 : ℝ) - b) / (D*b)
 let τ : ℝ := (D+1) / D
 let yW : ℝ := y+τ / b
 let cW : ℝ := 5 / (5+yW)
 let βW : ℝ := 16*yW / (16*yW+1)
 let A0 : ℝ := 5*(r0 : ℝ) / (5+y)
 let A0' : ℝ := 5*(r0 : ℝ) / (5+yW)
 let gW : ℝ := A0*(1 - βW*(1 - dRdA A0 (e : ℝ))) / (5+yW)+16*(A0 - srR A0 (e : ℝ)) / ((16*y+1)*(16*yW+1))
 let r : ℝ := (5+y) / (5+yW)
 let mvtE : ℝ := min (5*(A0 / (e : ℝ))*(1 - r) / 12) (12*(A0 / (e : ℝ)) ^ 3*(1 - r))
 let H0 : ℝ := srHDef d m r1 r0 e
 let HW : ℝ := srHDef d m (r1+(d - 1)) (r0+d - 2 - (d - 1)) (e - (d - 1))
 let dmu : ℝ := max 0 (((d - 1 : ℕ) : ℝ)+HW - H0)
 d - m=d - 1∧dmu≤ D+1∧dmu≤ (e : ℝ) - H0∧dmu≤ (D+1)*b - ((r1 : ℝ)+H0)∧((d - 1 : ℕ) : ℝ)+HW - H0≤ (D+1)*(1 - βW*(dRde A0 (e : ℝ) - mvtE)) - cW*(1 - βW*(1 - dRdA A0 (e : ℝ))) - gW*(τ / b)∧((d - 1 : ℕ) : ℝ)+HW - H0≤ (1 - βW)*((e : ℝ) - A0')+βW*((D+1)*(1 - dRde A0 (e : ℝ)+mvtE) - cW*dRdA A0 (e : ℝ)) - gW*(τ / b) :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1.dmu_bound_H4_eq_Dp1 srR (by intros; rfl) dRdA (by intros; rfl) dRde (by intros; rfl) srHY (by intros; rfl) srHDef _hsrHDef_eq d m r1 r0 e hd hm hmd hr1 hr0 he hr1e hc_b hc_e hH4
private lemma om4_v_le_3_8 {v : ℝ} (hv0 : 0≤ v) (hv1 : v≤ 1) :
 om4_v v≤ 3 / 8 :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1.om4_v_le_3_8 om4_v (by intros; rfl) hv0 hv1
private lemma om4_v_div_v_le {v : ℝ} (hv0 : 0≤ v) :
 om4_v v≤ (2 / 5)*v :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1.om4_v_div_v_le om4_v (by intros; rfl) hv0
private lemma w_div_X1_le_inv {w wL wR X0 xL xR : ℝ}
    (hw : 0 < w) (hwL : wL ≤ w) (hwR : w ≤ wR) (hw1 : wR < 1)
    (hX0 : 0 < X0) (_hxL0 : 0 ≤ xL) (hxL : xL ≤ X0) (hxR : X0 ≤ xR) (hxR1 : xR ≤ 1)
    (hden : 0 < xL / wR + (1 - xR) / (1 - wL)) :
 w / (X0 + w / (1 - w) * (1 - X0)) ≤ 1 / (xL / wR + (1 - xR) / (1 - wL)) :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1.w_div_X1_le_inv hw hwL hwR hw1 hX0 _hxL0 hxL hxR hxR1 hden
private lemma cont_M1_cancel {w p sL X1 Mc Mc_hi : ℝ}
    (_hw : 0 ≤ w) (hp : sL * w ≤ p) (hX1 : 0 < X1) (hpX1 : p ≤ X1)
    (hMc : Mc ≤ Mc_hi) (hMc_nn : 0 ≤ Mc_hi) :
 w / X1 + (1 - p / X1) * Mc ≤ Mc_hi + (w / X1) * (1 - sL * Mc_hi) :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1.cont_M1_cancel _hw hp hX1 hpX1 hMc hMc_nn
private lemma nmin_eq (a b : Nat) :
 nmin a b=min a b :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.nmin_eq nmin (by intros; rfl) a b
private lemma nmax_eq (a b : Nat) :
 nmax a b=max a b :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.nmax_eq nmax (by intros; rfl) a b
private lemma toR_nonneg (n : Nat) :
 0≤ toR n :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR (by intros; rfl) n
private lemma toR_add (a b : Nat) :
 toR (Nat.add a b)=toR a+toR b :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR (by intros; rfl) a b
private lemma toR_mul_nat (k a : Nat) :
 toR (Nat.mul k a)=(k : ℝ)*toR a :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_mul_nat toR (by intros; rfl) k a
private lemma toR_sub_eq {a b : Nat} (h : b≤ a) :
 toR (Nat.sub a b)=toR a - toR b :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR (by intros; rfl) h
private lemma toR_nmin (a b : Nat) :
 toR (nmin a b)=min (toR a) (toR b) :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nmin toR (by intros; rfl) nmin (by intros; rfl) a b
private lemma toR_nmax (a b : Nat) :
 toR (nmax a b)=max (toR a) (toR b) :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nmax toR (by intros; rfl) nmax (by intros; rfl) a b
private lemma toR_fmulLo_le (a b : Nat) :
 toR (fmulLo a b)≤ toR a*toR b :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_fmulLo_le S rfl toR (by intros; rfl) fmulLo (by intros; rfl) a b
private lemma toR_le_fmulHi (a b : Nat) :
 toR a*toR b≤ toR (fmulHi a b) :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_le_fmulHi S rfl toR (by intros; rfl) fmulHi (fun a b => by unfold fmulHi S; rw [show Nat.add 65535 (Nat.mul a b) = Nat.add (Nat.mul a b) 65535 from Nat.add_comm _ _]) a b
private lemma toR_fdivLo_le (a b : Nat) :
 toR (fdivLo a b)≤ toR a / toR b :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_fdivLo_le S rfl toR (by intros; rfl) fdivLo (fun a b => by unfold fdivLo S; rw [show Nat.mul 65536 a = Nat.mul a 65536 from Nat.mul_comm _ _]) a b
private lemma toR_le_fdivHi (a b : Nat) (hb : 0< b) :
 toR a / toR b≤ toR (fdivHi a b) :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_le_fdivHi S rfl toR (by intros; rfl) fdivHi (fun a b => by unfold fdivHi S; rw [show Nat.mul 65536 a = Nat.mul a 65536 from Nat.mul_comm _ _]) a b hb
private lemma fmulLo_sound {x y : ℝ} {a b : Nat} (hx : toR a≤ x) (hy : toR b≤ y) :
 toR (fmulLo a b)≤ x*y :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulLo_sound S rfl toR (by intros; rfl) fmulLo (by intros; rfl) hx hy
private lemma fdivLo_sound {x y : ℝ} {a b : Nat}
 (hx : toR a≤ x) (hy0 : 0< y) (hy : y≤ toR b) :
 toR (fdivLo a b)≤ x / y :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fdivLo_sound S rfl toR (by intros; rfl) fdivLo (fun a b => by unfold fdivLo S; rw [show Nat.mul 65536 a = Nat.mul a 65536 from Nat.mul_comm _ _]) hx hy0 hy
private lemma fdivHi_sound {x y : ℝ} {a b : Nat}
 (hx0 : 0≤ x) (hx : x≤ toR a) (hy : toR b≤ y) (hb : 0< b) :
 x / y≤ toR (fdivHi a b) :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fdivHi_sound S rfl toR (by intros; rfl) fdivHi (fun a b => by unfold fdivHi S; rw [show Nat.mul 65536 a = Nat.mul a 65536 from Nat.mul_comm _ _]) hx0 hx hy hb
private lemma fN_eq (v : Nat) (k : Nat → Bool) :
 fN v k = k v :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fN_eq fN (fun v k => by cases v <;> rfl) v k
private lemma toR_le_mulDivHi (a b c : Nat) (hc : 0 < c) :
 toR a * toR b / toR c ≤ toR (mulDivHi a b c) :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_le_mulDivHi toR (by intros; rfl) mulDivHi (by intros; rfl) a b c hc
private lemma betaLo_le {y : ℝ} {yL : Nat} (hy : toR yL ≤ y) :
 toR (betaLo yL) ≤ 16 * y / (16 * y + 1) :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.betaLo_le S rfl toR (by intros; rfl) fdivLo (fun a b => by unfold fdivLo S; rw [show Nat.mul 65536 a = Nat.mul a 65536 from Nat.mul_comm _ _]) betaLo (fun y => by dsimp only [betaLo]; rw [show Nat.add 65536 (Nat.mul 16 y) = Nat.add (Nat.mul 16 y) 65536 from Nat.add_comm _ _]) hy
private lemma le_betaHi {y : ℝ} {yR : Nat} (hy0 : 0 ≤ y) (hy : y ≤ toR yR) :
 16 * y / (16 * y + 1) ≤ toR (betaHi yR) :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.le_betaHi S rfl toR (by intros; rfl) fdivHi (fun a b => by unfold fdivHi S; rw [show Nat.mul 65536 a = Nat.mul a 65536 from Nat.mul_comm _ _]) betaHi (fun y => by dsimp only [betaHi]; rw [show Nat.add 65536 (Nat.mul 16 y) = Nat.add (Nat.mul 16 y) 65536 from Nat.add_comm _ _]) hy0 hy
private lemma fmulHi_s {x y : ℝ} {a b : Nat}
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : x ≤ toR a) (hy : y ≤ toR b) :
 x * y ≤ toR (fmulHi a b) :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulHi_s S rfl toR (by intros; rfl) fmulHi (fun a b => by unfold fmulHi S; rw [show Nat.add 65535 (Nat.mul a b) = Nat.add (Nat.mul a b) 65535 from Nat.add_comm _ _]) hx0 hy0 hx hy
private lemma omdA4_v_nonneg {v : ℝ} (hv : 0 ≤ v) :
 0 ≤ omdA4_v v :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.omdA4_v_nonneg omdA4_v (by intros; rfl) hv
private lemma omdA4_v_le_one {v : ℝ} (hv : 0 ≤ v) :
 omdA4_v v ≤ 1 :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.omdA4_v_le_one omdA4_v (by intros; rfl) hv
private lemma H4Prm.facts (P : H4Prm) :
    (3 : ℝ) ≤ P.b ∧ 0 < P.b1 ∧ 0 < P.b2 ∧ 0 < P.D ∧ P.dm1 = P.D + 1 ∧ 0 < P.dm1 ∧
    0 < P.A0 ∧ P.A0 ≤ (P.e : ℝ) ∧ 0 < P.v ∧ P.v ≤ 1 ∧ 0 < P.y ∧ P.y ≤ 1 ∧
    P.H0A = 1 - P.β0 * om4_v P.v ∧
    P.aD = ((P.r1 : ℝ) / P.b) / P.dm1 ∧
    P.X0 = P.aD + (1 - P.p) * P.q * P.H0A ∧
    P.q ≤ 1 - P.y ∧
    P.p = P.s * P.w ∧ 1 - P.p = P.D / P.dm1 ∧
    P.A0 / (P.D * P.b) = P.v * ((P.e : ℝ) / (P.D * P.b)) := OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.H4Prm_facts srR (by intros; rfl) srHY (by intros; rfl) srHDef _hsrHDef_eq thDef (by intros; rfl) xVDef (by intros; rfl) om4_v (by intros; rfl) H4Prm H4Prm.d H4Prm.m H4Prm.r1 H4Prm.r0 H4Prm.e H4Prm.hd H4Prm.hm H4Prm.hmd H4Prm.hr1 H4Prm.hr0 H4Prm.he H4Prm.hr1e H4Prm.hH4 H4Prm.b (fun _ => rfl) H4Prm.b1 (fun _ => rfl) H4Prm.b2 (fun _ => rfl) H4Prm.D (fun _ => rfl) H4Prm.dm1 (fun _ => rfl) H4Prm.p (fun _ => rfl) H4Prm.w (fun _ => rfl) H4Prm.s (fun _ => rfl) H4Prm.y (fun _ => rfl) H4Prm.A0 (fun _ => rfl) H4Prm.v (fun _ => rfl) H4Prm.H0 (fun _ => rfl) H4Prm.H0A (fun _ => rfl) H4Prm.β0 (fun _ => rfl) H4Prm.aD (fun _ => rfl) H4Prm.q (fun _ => rfl) H4Prm.X0 (fun _ => rfl) P
private lemma H4Prm.basics (P : H4Prm) :
    (3 : ℝ) ≤ P.b ∧ 0 < P.D ∧ P.dm1 = P.D + 1 ∧ 0 < P.dm1 ∧
    0 < P.A0 ∧ P.A0 ≤ (P.e : ℝ) ∧ 0 < P.v ∧ P.v ≤ 1 ∧ 0 < P.y ∧ P.y < 1 ∧
    1 - P.p = P.D / P.dm1 ∧ P.q = P.u * (1 - P.y) ∧
    (P.e : ℝ) / (P.D * P.b) = P.q / P.v ∧ P.p = P.s * P.w := OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.P_basics H4Prm H4Prm.d H4Prm.m H4Prm.r1 H4Prm.r0 H4Prm.e H4Prm.hd H4Prm.hmd H4Prm.hr1 H4Prm.hr0 H4Prm.he H4Prm.hr1e H4Prm.hH4 H4Prm.b (fun _ => rfl) H4Prm.D (fun _ => rfl) H4Prm.dm1 (fun _ => rfl) H4Prm.p (fun _ => rfl) H4Prm.w (fun _ => rfl) H4Prm.s (fun _ => rfl) H4Prm.y (fun _ => rfl) H4Prm.A0 (fun _ => rfl) H4Prm.v (fun _ => rfl) H4Prm.q (fun _ => rfl) H4Prm.u (fun _ => rfl) P
private lemma vtable_eval_bounds {a_v b_v v : ℝ} {vt : VTable} (hvt : VTableValid a_v b_v vt) (hva : a_v ≤ v) (hvb : v ≤ b_v) :
    match vt with | VTable.mk vL vR omL omR omdAL omdAR deL deR dAL dAR _ => 0 ≤ a_v ∧ b_v ≤ 1 ∧ toR vL ≤ v ∧ v ≤ toR vR ∧ toR omL ≤ om4_v v ∧ om4_v v ≤ toR omR ∧ toR omdAL ≤ omdA4_v v ∧ omdA4_v v ≤ toR omdAR ∧ toR deL ≤ de4_v v ∧ de4_v v ≤ toR deR ∧ toR dAL ≤ dA4_v v ∧ dA4_v v ≤ toR dAR := by
  cases vt with | mk => exact OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.vtable_eval_bounds om4_v (by intros; rfl) omdA4_v (by intros; rfl) de4_v (by intros; rfl) dA4_v (by intros; rfl) toR VRow _vrr0 _vrr1 _vrr2 _vrr3 _vrr4 _vrr5 _vrr6 VTable VTable.mk VTableValid _hVTableValid_eq hvt hva hvb
private lemma checkPrimalFused_sound (P : H4Prm) {a_v b_v : ℝ} {vt : VTable}
    (hvt : VTableValid a_v b_v vt) (hva : a_v ≤ P.v) (hvb : P.v ≤ b_v)
    {clo chi : Cand} {b0_lo b0_hi M1_hi M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 aD_lo aD_hi : Nat}
    {t23_ok : Bool} {eps : List DmuEp} {α_raw M1 M2 dmuD T23 : ℝ}
    (hM1_nn : 0 ≤ M1) (hM2_nn : 0 ≤ M2) (hT23_nn : 0 ≤ T23)
    (hM1 : M1 ≤ toR M1_hi) (hM2 : M2 / (1 + P.w) ≤ toR M2_adj)
    (hb0L : toR b0_lo ≤ P.β0) (hb0R : P.β0 ≤ toR b0_hi)
    (haDL : toR aD_lo ≤ P.aD) (haDR : P.aD ≤ toR aD_hi)
    (hθ_cand : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → P.aD = (1 - θ) * toR aD_lo + θ * toR aD_hi →
      α_raw * (P.b1 * P.b2) / (P.A0 * P.dm1) ≤
        (1 - θ) * (CandEval P.v clo + 2 * toR aD_lo * (toR b0_lo - P.β0) * om4_v P.v) +
        θ * (CandEval P.v chi + 2 * toR aD_hi * (toR b0_lo - P.β0) * om4_v P.v))
    (hT1 : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → P.aD = (1 - θ) * toR aD_lo + θ * toR aD_hi →
      T23 ≤ toR qc1 + toR Q_om * om4_v P.v + ((1 - θ) * (toR lp1 - toR ln1) + θ * (-toR hn1)) + toR sl1 * dmuD)
    (hT2 : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → P.aD = (1 - θ) * toR aD_lo + θ * toR aD_hi →
      T23 / (1 + P.w) ≤ toR qc2 + toR Q_om2 * om4_v P.v + ((1 - θ) * (toR lp2 - toR ln2) + θ * (-toR hn2)) + toR sl2 * dmuD)
    (heps : ∃ ep ∈ eps, dmuD ≤ DmuEpEval P.v ep)
    (ht23 : t23_ok = true →
      (∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → P.aD = (1 - θ) * toR aD_lo + θ * toR aD_hi →
        0 ≤ (1 - θ) * (CandEval P.v clo + 2 * toR aD_lo * (toR b0_lo - P.β0) * om4_v P.v) +
          θ * (CandEval P.v chi + 2 * toR aD_hi * (toR b0_lo - P.β0) * om4_v P.v)) ∨
      T23 ≤ P.H0A)
    (h_ok : match vt, clo, chi with
      | VTable.mk _ _ _ _ _ _ _ _ _ _ rows,
        Cand.mk l0 l1 l2 l3 l4 l5 l6 l7 l8,
        Cand.mk h0 h1 h2 h3 h4 h5 h6 h7 h8 =>
        checkPrimalFused rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8
          b0_lo b0_hi M1_hi M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 aD_lo aD_hi t23_ok eps = true) :
    max 0 α_raw * (P.b1 * P.b2) / (P.A0 * P.dm1) * M1 + T23 ≤ P.H0A ∧
    max 0 α_raw * (P.b1 * P.b2) / (P.A0 * P.dm1) * M2 + T23 ≤ (1 + P.w) * P.H0A := by
  cases vt with | mk => cases clo with | mk => cases chi with | mk =>
  exact OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.checkPrimalFused_sound srR (by intros; rfl) srHY (by intros; rfl) srHDef _hsrHDef_eq thDef (by intros; rfl) xVDef (by intros; rfl) om4_v (by intros; rfl) omdA4_v (by intros; rfl) de4_v (by intros; rfl) dA4_v S rfl letN (fun v k => by cases v <;> rfl) fN (fun v k => by cases v <;> rfl) toR (by intros; rfl) nmax (by intros; rfl) fmulLo (by intros; rfl) fmulHi (fun a b => by unfold fmulHi S; rw [show Nat.add 65535 (Nat.mul a b) = Nat.add (Nat.mul a b) 65535 from Nat.add_comm _ _]) VRow VRow.mk _vrr0 _vrr1 _vrr2 _vrr3 _vrr4 _vrr5 _vrr6 (fun _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (fun r => by cases r; exact ⟨_, _, _, _, _, _, _, rfl⟩) VTable VTable.mk Cand Cand.mk DmuEp DmuEp.mk (fun e => by cases e; exact ⟨_, _, _, _, _, _, _, rfl⟩) ScaledEp ScaledEp.mk (fun e => by cases e; exact ⟨_, _, _, _, _, _, _, rfl⟩) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) H4Prm H4Prm.d H4Prm.m H4Prm.r1 H4Prm.r0 H4Prm.e H4Prm.hd H4Prm.hm H4Prm.hmd H4Prm.hr1 H4Prm.hr0 H4Prm.he H4Prm.hr1e H4Prm.hH4 H4Prm.b (fun _ => rfl) H4Prm.b1 (fun _ => rfl) H4Prm.b2 (fun _ => rfl) H4Prm.D (fun _ => rfl) H4Prm.dm1 (fun _ => rfl) H4Prm.p (fun _ => rfl) H4Prm.w (fun _ => rfl) H4Prm.s (fun _ => rfl) H4Prm.y (fun _ => rfl) H4Prm.A0 (fun _ => rfl) H4Prm.v (fun _ => rfl) H4Prm.H0 (fun _ => rfl) H4Prm.H0A (fun _ => rfl) H4Prm.β0 (fun _ => rfl) H4Prm.aD (fun _ => rfl) H4Prm.q (fun _ => rfl) H4Prm.X0 (fun _ => rfl) checkPolyLe0Loop (by intros; rfl) (by intros; rfl) VTableValid _hVTableValid_eq CandEval (by intros; rfl) DmuEpEval (by intros; rfl) ScaledEpEval (by intros; rfl) scaleEp1 (by intros; rfl) checkFusedNoEp (by intros; rfl) checkEpsRow (by intros; rfl) checkFusedWithEp (by intros; rfl) scaleEpsK (by intros; rfl) (by intro sl acc k ep rest; cases ep; dsimp only [scaleEpsK, scaleEp1]; have hfN' : ∀ v k, fN v k = k v := (fun v k => by cases v <;> rfl); simp only [hfN']) checkOneEq _hcheckOneEq_elim checkPrimalFused (by intros; rfl) P hvt hva hvb hM1_nn hM2_nn hT23_nn hM1 hM2 hb0L hb0R haDL haDR hθ_cand hT1 hT2 heps ht23 h_ok
private lemma checkPrimalFused_m1_at_ep (P : H4Prm) {a_v b_v : ℝ} {vt : VTable}
    (hvt : VTableValid a_v b_v vt) (hva : a_v ≤ P.v) (hvb : P.v ≤ b_v)
    {clo chi : Cand} {b0_lo b0_hi M1_hi M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 aD_lo aD_hi : Nat}
    {t23_ok : Bool} {eps : List DmuEp} {α_raw θ : ℝ}
    (hα : 0 ≤ α_raw) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hb0L : toR b0_lo ≤ P.β0) (hb0R : P.β0 ≤ toR b0_hi)
    (hC : α_raw * (P.b1 * P.b2) / (P.A0 * P.dm1) ≤
      (1 - θ) * (CandEval P.v clo + 2 * toR aD_lo * (toR b0_lo - P.β0) * om4_v P.v) +
      θ * (CandEval P.v chi + 2 * toR aD_hi * (toR b0_lo - P.β0) * om4_v P.v))
    (h_ok : match vt, clo, chi with
      | VTable.mk _ _ _ _ _ _ _ _ _ _ rows,
        Cand.mk l0 l1 l2 l3 l4 l5 l6 l7 l8,
        Cand.mk h0 h1 h2 h3 h4 h5 h6 h7 h8 =>
        checkPrimalFused rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8
          b0_lo b0_hi M1_hi M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 aD_lo aD_hi t23_ok eps = true)
    (ep : DmuEp) (hep : ep ∈ eps) :
    α_raw * (P.b1 * P.b2) / (P.A0 * P.dm1) * toR M1_hi +
      (toR qc1 + toR Q_om * om4_v P.v + ((1 - θ) * (toR lp1 - toR ln1) + θ * (-toR hn1)) + toR sl1 * DmuEpEval P.v ep) ≤ P.H0A := by
  cases vt with | mk => cases clo with | mk => cases chi with | mk =>
  exact OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.checkPrimalFused_m1_at_ep srR (by intros; rfl) srHY (by intros; rfl) srHDef _hsrHDef_eq thDef (by intros; rfl) xVDef (by intros; rfl) om4_v (by intros; rfl) omdA4_v (by intros; rfl) de4_v (by intros; rfl) dA4_v S rfl letN (fun v k => by cases v <;> rfl) fN (fun v k => by cases v <;> rfl) toR (by intros; rfl) nmax (by intros; rfl) fmulLo (by intros; rfl) fmulHi (fun a b => by unfold fmulHi S; rw [show Nat.add 65535 (Nat.mul a b) = Nat.add (Nat.mul a b) 65535 from Nat.add_comm _ _]) VRow VRow.mk _vrr0 _vrr1 _vrr2 _vrr3 _vrr4 _vrr5 _vrr6 (fun _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (fun r => by cases r; exact ⟨_, _, _, _, _, _, _, rfl⟩) VTable VTable.mk Cand Cand.mk DmuEp DmuEp.mk (fun e => by cases e; exact ⟨_, _, _, _, _, _, _, rfl⟩) ScaledEp ScaledEp.mk (fun e => by cases e; exact ⟨_, _, _, _, _, _, _, rfl⟩) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) H4Prm H4Prm.d H4Prm.m H4Prm.r1 H4Prm.r0 H4Prm.e H4Prm.hd H4Prm.hm H4Prm.hmd H4Prm.hr1 H4Prm.hr0 H4Prm.he H4Prm.hr1e H4Prm.hH4 H4Prm.b (fun _ => rfl) H4Prm.b1 (fun _ => rfl) H4Prm.b2 (fun _ => rfl) H4Prm.D (fun _ => rfl) H4Prm.dm1 (fun _ => rfl) H4Prm.p (fun _ => rfl) H4Prm.w (fun _ => rfl) H4Prm.s (fun _ => rfl) H4Prm.y (fun _ => rfl) H4Prm.A0 (fun _ => rfl) H4Prm.v (fun _ => rfl) H4Prm.H0 (fun _ => rfl) H4Prm.H0A (fun _ => rfl) H4Prm.β0 (fun _ => rfl) H4Prm.aD (fun _ => rfl) H4Prm.q (fun _ => rfl) H4Prm.X0 (fun _ => rfl) checkPolyLe0Loop (by intros; rfl) (by intros; rfl) VTableValid _hVTableValid_eq CandEval (by intros; rfl) DmuEpEval (by intros; rfl) ScaledEpEval (by intros; rfl) scaleEp1 (by intros; rfl) checkFusedNoEp (by intros; rfl) checkEpsRow (by intros; rfl) checkFusedWithEp (by intros; rfl) scaleEpsK (by intros; rfl) (by intro sl acc k ep rest; cases ep; dsimp only [scaleEpsK, scaleEp1]; have hfN' : ∀ v k, fN v k = k v := (fun v k => by cases v <;> rfl); simp only [hfN']) checkOneEq _hcheckOneEq_elim checkPrimalFused (by intros; rfl) P hvt hva hvb hα hθ0 hθ1 hb0L hb0R hC h_ok ep hep
private lemma prepCandBox_apply_sound (P : H4Prm) {a_v b_v : ℝ} {vt : VTable}
    (hvt : VTableValid a_v b_v vt) (hva : a_v ≤ P.v) (hvb : P.v ≤ b_v)
    {b_exact cid wL wR pL pR yL yR ylo_lo yhi_lo yhi_hi bhi_hi H0A_lo qR Ly_hi K_hi b0_lo_i aD_lo_i aD_hi_i : Nat}
    {clo chi : Cand}
    (hwR_lt : wR < 65536) (hpR_lt : pR < 65536) (hyL_le : yL ≤ 65536) (hyR_le : yR ≤ 65536) (hwL_le : wL ≤ wR)
    (haD_le : aD_lo_i ≤ aD_hi_i) (haD_hi1 : aD_hi_i ≤ 65536)
    (hwL : toR wL ≤ P.w) (hwR : P.w ≤ toR wR) (hpL : toR pL ≤ P.p) (hpR : P.p ≤ toR pR)
    (hyL : toR yL ≤ P.y) (hyR : P.y ≤ toR yR)
    (hyloL : toR ylo_lo ≤ P.ylo) (hyhiL : toR yhi_lo ≤ P.yhi) (hyhiR : P.yhi ≤ toR yhi_hi)
    (hbhiR : 16 * P.yhi / (16 * P.yhi + 1) ≤ toR bhi_hi)
    (hH0AL : toR H0A_lo ≤ P.H0A) (hqR : P.q ≤ toR qR)
    (hLy : P.Ly / P.A0 ≤ toR Ly_hi) (hK : P.K ≤ toR K_hi)
    (happly : applyCandBox (prepCandBox vt b_exact cid wL wR pL pR yL yR ylo_lo yhi_lo yhi_hi bhi_hi H0A_lo qR Ly_hi K_hi)
      qR b0_lo_i aD_lo_i aD_hi_i = OCandPair.some clo chi) :
    CandPairOk P (toR b0_lo_i) (toR aD_lo_i) (toR aD_hi_i) clo chi := by
  cases vt with | mk => exact OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.prepCandBox_apply_sound srR (by intros; rfl) dRdA (by intros; rfl) dRde (by intros; rfl) srHY (by intros; rfl) srHDef _hsrHDef_eq thDef (by intros; rfl) xVDef (by intros; rfl) cwY (by intros; rfl) ValidAlpha (by intros; exact Iff.rfl) om4_v (by intros; rfl) omdA4_v (by intros; rfl) de4_v (by intros; rfl) dA4_v (by intros; rfl) S rfl toR (by intros; rfl) nmin (by intros; rfl) nmax (by intros; rfl) band (by intros; rfl) bor nlt (by intros; rfl) ngt (by intros; rfl) fmulLo (by intros; rfl) fmulHi (fun a b => by unfold fmulHi S; rw [show Nat.add 65535 (Nat.mul a b) = Nat.add (Nat.mul a b) 65535 from Nat.add_comm _ _]) fdivLo (fun a b => by unfold fdivLo S; rw [show Nat.mul 65536 a = Nat.mul a 65536 from Nat.mul_comm _ _]) fdivHi (fun a b => by unfold fdivHi S; rw [show Nat.mul 65536 a = Nat.mul a 65536 from Nat.mul_comm _ _]) mulDivHi (by intros; rfl) betaLo (fun y => by dsimp only [betaLo]; rw [show Nat.add 65536 (Nat.mul 16 y) = Nat.add (Nat.mul 16 y) 65536 from Nat.add_comm _ _]) betaHi (fun y => by dsimp only [betaHi]; rw [show Nat.add 65536 (Nat.mul 16 y) = Nat.add (Nat.mul 16 y) 65536 from Nat.add_comm _ _]) c5Lo (by intros; rfl) c5Hi (by intros; rfl) VRow _vrr0 _vrr1 _vrr2 _vrr3 _vrr4 _vrr5 _vrr6 VTable VTable.mk Cand Cand.mk SecBox SecBox.none SecBox.s0 SecBox.p1 SecBox.p2 SecBox.lc4 CandBox CandBox.none CandBox.lq CandBox.q7 CandBox.a1 OCandPair OCandPair.none OCandPair.some (fun _ _ h => by cases h) (fun _ _ _ _ h => by cases h; exact ⟨rfl, rfl⟩) _sbBr (fun Q sb f h0 hs => by cases sb; exact h0; all_goals exact hs) H4Prm H4Prm.d H4Prm.m H4Prm.r1 H4Prm.r0 H4Prm.e H4Prm.hd H4Prm.hm H4Prm.hmd H4Prm.hr1 H4Prm.hr0 H4Prm.he H4Prm.hr1e H4Prm.hH4 H4Prm.b (fun _ => rfl) H4Prm.b1 (fun _ => rfl) H4Prm.b2 (fun _ => rfl) H4Prm.D (fun _ => rfl) H4Prm.dm1 (fun _ => rfl) H4Prm.p (fun _ => rfl) H4Prm.w (fun _ => rfl) H4Prm.y (fun _ => rfl) H4Prm.A0 (fun _ => rfl) H4Prm.v (fun _ => rfl) H4Prm.H0 (fun _ => rfl) H4Prm.H0A (fun _ => rfl) H4Prm.β0 (fun _ => rfl) H4Prm.aD (fun _ => rfl) H4Prm.q (fun _ => rfl) H4Prm.ylo (fun _ => rfl) H4Prm.yhi (fun _ => rfl) H4Prm.Ly (fun _ => rfl) H4Prm.K (fun _ => rfl) VTableValid _hVTableValid_eq CandEval (by intros; rfl) CandPairOk (by intros; exact Iff.rfl) fCand (by intros; rfl) fSB (by intros; rfl) fCB (by intros; rfl) mkCand (by intros; rfl) mkSBp1 (by intros; rfl) mkSBp2 (by intros; rfl) mkSBlc4 (by intros; rfl) mkCBlq (by intros; rfl) mkCBq7 (by intros; rfl) mkCBa1 (by intros; rfl) mkPairWith (by intros; rfl) mkM0t (by intros; rfl) applySecBox (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) applyCandBox (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) prepSecBox (by intro sub _ _ _ _ _ _ _ _ _ _ _ _ _ K_sub; cases sub <;> cases K_sub <;> rfl) prepCandBox (by intros; rfl) P hvt hva hvb hwR_lt hpR_lt hyL_le hyR_le hwL_le haD_le haD_hi1 hwL hwR hpL hpR hyL hyR hyloL hyhiL hyhiR hbhiR hH0AL hqR hLy hK happly
private lemma applyCandBox_c0_ge (cb : CandBox) (qR b0_lo aD_lo aD_hi : Nat)
    {l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 : Nat}
    (h : applyCandBox cb qR b0_lo aD_lo aD_hi = OCandPair.some (Cand.mk l0 l1 l2 l3 l4 l5 l6 l7 l8) (Cand.mk h0 h1 h2 h3 h4 h5 h6 h7 h8)) :
 2 * aD_lo ≤ l0 ∧ 2 * aD_hi ≤ h0 :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.applyCandBox_c0_ge band bor ngt fmulLo fmulHi mulDivHi Cand Cand.mk (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) SecBox SecBox.none SecBox.s0 SecBox.p1 SecBox.p2 SecBox.lc4 (fun Q h0 h1 h2 h3 h4 sb => by cases sb; exact h0; exact h1; exact h2 _ _ _ _ _ _; exact h3 _ _ _ _ _ _; exact h4 _ _ _) CandBox CandBox.none CandBox.lq CandBox.q7 CandBox.a1 (fun Q h0 h1 h2 h3 cb => by cases cb; exact h0; exact h1 _ _ _ _ _; exact h2 _ _ _; exact h3 _) OCandPair OCandPair.none OCandPair.some (fun _ _ h => by cases h) (fun _ _ _ _ h => by cases h; exact ⟨rfl, rfl⟩) fCand (by intros; rfl) mkCand (by intros; rfl) mkPairWith (by intros; rfl) applySecBox (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) applyCandBox (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) cb qR b0_lo aD_lo aD_hi h
private lemma u0_nonneg (P : H4Prm) {yL yW1_hi bWmA mvtA1_hi : Nat} (hy : yL ≤ yW1_hi) :
 let u0c := fmulHi (c5Hi yL) (Nat.add 65536 (fmulHi bWmA mvtA1_hi))
    let u0o := fmulLo (c5Lo yW1_hi) (betaLo yL)
    0 ≤ DmuEpEval P.v (mkDE u0c 0 0 0 u0o 0 0) :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.u0_nonneg om4_v omdA4_v (by intros; rfl) de4_v S rfl toR (by intros; rfl) fmulLo (by intros; rfl) fmulHi (fun a b => by unfold fmulHi S; rw [show Nat.add 65535 (Nat.mul a b) = Nat.add (Nat.mul a b) 65535 from Nat.add_comm _ _]) fdivLo (fun a b => by unfold fdivLo S; rw [show Nat.mul 65536 a = Nat.mul a 65536 from Nat.mul_comm _ _]) fdivHi (fun a b => by unfold fdivHi S; rw [show Nat.mul 65536 a = Nat.mul a 65536 from Nat.mul_comm _ _]) betaLo (fun y => by dsimp only [betaLo]; rw [show Nat.add 65536 (Nat.mul 16 y) = Nat.add (Nat.mul 16 y) 65536 from Nat.add_comm _ _]) c5Lo (by intros; rfl) c5Hi (by intros; rfl) DmuEp DmuEp.mk H4Prm H4Prm.d H4Prm.m H4Prm.r1 H4Prm.r0 H4Prm.e H4Prm.hd H4Prm.hmd H4Prm.hr1 H4Prm.hr0 H4Prm.he H4Prm.hr1e H4Prm.hH4 H4Prm.b (fun _ => rfl) H4Prm.D (fun _ => rfl) H4Prm.dm1 (fun _ => rfl) H4Prm.p (fun _ => rfl) H4Prm.w (fun _ => rfl) H4Prm.s (fun _ => rfl) H4Prm.y (fun _ => rfl) H4Prm.A0 (fun _ => rfl) H4Prm.v (fun _ => rfl) H4Prm.q (fun _ => rfl) H4Prm.u (fun _ => rfl) DmuEpEval (by intros; rfl) fDE (by intros; rfl) mkDE (by intros; rfl) P hy
private lemma u0_u1_le_D_sound (P : H4Prm) {c : ℕ}
    (hc_b : c ≤ P.d - P.m) (hc_D : c ≤ P.d - 2) (hc_e : c ≤ P.e)
    {omdAL deL yL yW1_hi mvtA1_hi mvtE1_hi gW1_lo : Nat}
    (homdL : toR omdAL ≤ omdA4_v P.v) (hdeL : toR deL ≤ de4_v P.v)
    (hyL : toR yL ≤ P.y)
    (hyW_le : P.y + ((c : ℝ) / P.D) / P.b ≤ toR yW1_hi)
    (hmA : min ((1 - (5 + P.y) / (5 + (P.y + ((c : ℝ) / P.D) / P.b))) / 2)
               (12 * P.v ^ 2 * (1 - (5 + P.y) / (5 + (P.y + ((c : ℝ) / P.D) / P.b)))) ≤ toR mvtA1_hi)
    (hmE : min (5 * P.v * (1 - (5 + P.y) / (5 + (P.y + ((c : ℝ) / P.D) / P.b))) / 12)
               (12 * P.v ^ 3 * (1 - (5 + P.y) / (5 + (P.y + ((c : ℝ) / P.D) / P.b)))) ≤ toR mvtE1_hi)
    (hgW : toR gW1_lo ≤
      P.q * ((1 - (16 * (P.y + ((c : ℝ) / P.D) / P.b) / (16 * (P.y + ((c : ℝ) / P.D) / P.b) + 1)) * omdA4_v P.v) / (5 + (P.y + ((c : ℝ) / P.D) / P.b)) +
             16 * om4_v P.v / ((16 * P.y + 1) * (16 * (P.y + ((c : ℝ) / P.D) / P.b) + 1)))) :
 let bWl := betaLo yL
    let bWh := betaHi yW1_hi
    let bWmA := match Nat.ble mvtA1_hi omdAL with | true => bWl | false => bWh
    let bWmE := match Nat.ble mvtE1_hi deL with | true => bWl | false => bWh
    let u0c := fmulHi (c5Hi yL) (Nat.add 65536 (fmulHi bWmA mvtA1_hi))
    let u0o := fmulLo (c5Lo yW1_hi) bWl
    let U0v := DmuEpEval P.v (mkDE u0c 0 0 0 u0o 0 0)
    let U1p := 1 + toR bWmE * toR mvtE1_hi - toR gW1_lo - toR bWl * de4_v P.v
    let τ : ℝ := (c : ℝ) / P.D
    dmuRaw P c / P.D ≤ (1 - τ) * U0v + τ * U1p ∧
    (∀ tm : Nat, tm ≤ 65536 →
      let u1c := Nat.add (Nat.sub (fmulHi tm (Nat.add 65536 (fmulHi bWmE mvtE1_hi))) (fmulLo tm gW1_lo)) (fmulHi (Nat.sub 65536 tm) u0c)
      let u1o := fmulLo (Nat.sub 65536 tm) u0o
      let u1d := fmulLo tm bWl
      (1 - toR tm) * U0v + toR tm * U1p ≤ DmuEpEval P.v (mkDE u1c 0 0 0 u1o u1d 0)) :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.u0_u1_le_D_sound srR (by intros; rfl) dRdA (by intros; rfl) dRde (by intros; rfl) srHY (by intros; rfl) srHDef _hsrHDef_eq om4_v (by intros; rfl) omdA4_v (by intros; rfl) de4_v (by intros; rfl) S rfl toR (by intros; rfl) fmulLo (by intros; rfl) fmulHi (fun a b => by unfold fmulHi S; rw [show Nat.add 65535 (Nat.mul a b) = Nat.add (Nat.mul a b) 65535 from Nat.add_comm _ _]) fdivLo (fun a b => by unfold fdivLo S; rw [show Nat.mul 65536 a = Nat.mul a 65536 from Nat.mul_comm _ _]) fdivHi (fun a b => by unfold fdivHi S; rw [show Nat.mul 65536 a = Nat.mul a 65536 from Nat.mul_comm _ _]) betaLo (fun y => by dsimp only [betaLo]; rw [show Nat.add 65536 (Nat.mul 16 y) = Nat.add (Nat.mul 16 y) 65536 from Nat.add_comm _ _]) betaHi (fun y => by dsimp only [betaHi]; rw [show Nat.add 65536 (Nat.mul 16 y) = Nat.add (Nat.mul 16 y) 65536 from Nat.add_comm _ _]) c5Lo (by intros; rfl) c5Hi (by intros; rfl) DmuEp DmuEp.mk H4Prm H4Prm.d H4Prm.m H4Prm.r1 H4Prm.r0 H4Prm.e H4Prm.hd H4Prm.hmd H4Prm.hr1 H4Prm.hr0 H4Prm.he H4Prm.hr1e H4Prm.hH4 H4Prm.b (fun _ => rfl) H4Prm.D (fun _ => rfl) H4Prm.dm1 (fun _ => rfl) H4Prm.p (fun _ => rfl) H4Prm.w (fun _ => rfl) H4Prm.s (fun _ => rfl) H4Prm.y (fun _ => rfl) H4Prm.A0 (fun _ => rfl) H4Prm.v (fun _ => rfl) H4Prm.H0 (fun _ => rfl) H4Prm.q (fun _ => rfl) H4Prm.u (fun _ => rfl) DmuEpEval (by intros; rfl) dmuRaw (by intros; rfl) fDE (by intros; rfl) mkDE (by intros; rfl) P hc_b hc_D hc_e homdL hdeL hyL hyW_le hmA hmE hgW
set_option maxHeartbeats 800000 in
private lemma computeDmuBox_sound (P : H4Prm) {a_v b_v : ℝ} {vt : VTable}
    (hvt : VTableValid a_v b_v vt) (hvtT : VTableTight a_v b_v vt) (hva : a_v ≤ P.v) (hvb : P.v ≤ b_v)
    {can_Dp1 : Bool} {wL wR pL pR sR_eff yL yR uL uR qL qR H0A_lo : Nat}
    (hdp1 : can_Dp1 = false → P.d - P.m ≤ P.d - 2)
    (hdp1_t : can_Dp1 = true → P.m = 1)
    (hwR_lt : wR < 65536) (hpR_lt : pR < 65536) (hpL_le : pL ≤ pR) (hyL_le : yL ≤ yR) (hyR_le : yR ≤ 65536)
    (hwL : toR wL ≤ P.w) (hwR : P.w ≤ toR wR)
    (hpL : toR pL ≤ P.p) (hpR : P.p ≤ toR pR)
    (hsR : P.s ≤ toR sR_eff)
    (hyL : toR yL ≤ P.y) (hyR : P.y ≤ toR yR)
    (huL : toR uL ≤ P.u)
    (hqL : toR qL ≤ P.q) (hqR : P.q ≤ toR qR)
    (hH0AL : toR H0A_lo ≤ P.H0A) :
    match computeDmuBox vt can_Dp1 wL wR pL pR sR_eff yL yR uL qL qR H0A_lo with
    | DmuBox.mk tau_max mvtA1_hi mvtE1_hi gW1_lo dmuD_hi_box can_U2 u2_eps ep_tan_box =>
      tau_max ≤ 65536 ∧
      (∀ c : ℕ, c ≤ P.d - P.m → c ≤ P.d - 1 → c ≤ P.e →
        (can_U2 = false → c ≤ P.d - 2) ∧
        (c ≤ P.d - 2 → (c : ℝ) / P.D ≤ toR tau_max ∧
          min ((1 - (5 + P.y) / (5 + (P.y + ((c : ℝ) / P.D) / P.b))) / 2)
              (12 * P.v ^ 2 * (1 - (5 + P.y) / (5 + (P.y + ((c : ℝ) / P.D) / P.b)))) ≤ toR mvtA1_hi ∧
          min (5 * P.v * (1 - (5 + P.y) / (5 + (P.y + ((c : ℝ) / P.D) / P.b))) / 12)
              (12 * P.v ^ 3 * (1 - (5 + P.y) / (5 + (P.y + ((c : ℝ) / P.D) / P.b)))) ≤ toR mvtE1_hi ∧
          toR gW1_lo ≤
            P.q * ((1 - (16 * (P.y + ((c : ℝ) / P.D) / P.b) / (16 * (P.y + ((c : ℝ) / P.D) / P.b) + 1)) * omdA4_v P.v) / (5 + (P.y + ((c : ℝ) / P.D) / P.b)) +
                   16 * om4_v P.v / ((16 * P.y + 1) * (16 * (P.y + ((c : ℝ) / P.D) / P.b) + 1)))) ∧
        dmuD P c ≤ toR dmuD_hi_box ∧
        (∃ ep ∈ ep_tan_box, dmuD P c ≤ DmuEpEval P.v ep) ∧
        (c = P.d - 1 → 0 < dmuRaw P c → ∃ ep ∈ u2_eps, dmuD P c ≤ DmuEpEval P.v ep)) := by
  cases vt with | mk =>
  cases hres : computeDmuBox _ can_Dp1 wL wR pL pR sR_eff yL yR uL qL qR H0A_lo with
  | mk => exact OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.computeDmuBox_sound srR (by intros; rfl) dRdA (by intros; rfl) dRde (by intros; rfl) srHY (by intros; rfl) srHDef _hsrHDef_eq om4_v (by intros; rfl) omdA4_v (by intros; rfl) de4_v (by intros; rfl) dA4_v (by intros; rfl) S rfl toR (by intros; rfl) nmin (by intros; rfl) nmax (by intros; rfl) band (by intros; rfl) ngt (by intros; rfl) fmulLo (by intros; rfl) fmulHi (fun a b => by unfold fmulHi S; rw [show Nat.add 65535 (Nat.mul a b) = Nat.add (Nat.mul a b) 65535 from Nat.add_comm _ _]) fdivLo (fun a b => by unfold fdivLo S; rw [show Nat.mul 65536 a = Nat.mul a 65536 from Nat.mul_comm _ _]) fdivHi (fun a b => by unfold fdivHi S; rw [show Nat.mul 65536 a = Nat.mul a 65536 from Nat.mul_comm _ _]) betaLo (fun y => by dsimp only [betaLo]; rw [show Nat.add 65536 (Nat.mul 16 y) = Nat.add (Nat.mul 16 y) 65536 from Nat.add_comm _ _]) betaHi (fun y => by dsimp only [betaHi]; rw [show Nat.add 65536 (Nat.mul 16 y) = Nat.add (Nat.mul 16 y) 65536 from Nat.add_comm _ _]) c5Lo (by intros; rfl) c5Hi (by intros; rfl) VRow _vrr0 _vrr1 _vrr2 _vrr3 _vrr4 _vrr5 _vrr6 VTable VTable.mk DmuEp DmuEp.mk DmuBox DmuBox.mk (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) H4Prm H4Prm.d H4Prm.m H4Prm.r1 H4Prm.r0 H4Prm.e H4Prm.hd H4Prm.hm H4Prm.hmd H4Prm.hr1 H4Prm.hr0 H4Prm.he H4Prm.hr1e H4Prm.hH4 H4Prm.b (fun _ => rfl) H4Prm.D (fun _ => rfl) H4Prm.dm1 (fun _ => rfl) H4Prm.p (fun _ => rfl) H4Prm.w (fun _ => rfl) H4Prm.s (fun _ => rfl) H4Prm.y (fun _ => rfl) H4Prm.A0 (fun _ => rfl) H4Prm.v (fun _ => rfl) H4Prm.H0 (fun _ => rfl) H4Prm.H0A (fun _ => rfl) H4Prm.q (fun _ => rfl) H4Prm.u (fun _ => rfl) VTableValid _hVTableValid_eq VTableTight (by intros; exact Iff.rfl) DmuEpEval (by intros; rfl) dmuRaw (by intros; rfl) dmuD (by intros; rfl) fDE (by intros; rfl) fDmu (by intros; rfl) fDmuB (by intros; rfl) fDmuP (by intros; rfl) fU2 (by intros; rfl) fU2P (by intros; rfl) mkDE (by intros; rfl) mkDmuBox (by intros; rfl) mkU2Ep (by intros; rfl) computeU2 (by intros; rfl) computeDmuBox (by intros; rfl) P hvt hvtT hva hvb (uR := uR) hdp1 hdp1_t hwR_lt hpR_lt hpL_le hyL_le hyR_le hwL hwR hpL hpR hsR hyL hyR huL hqL hqR hH0AL hres
private lemma mkT3Opt_sound (P : H4Prm)
    {oid t3 st t_top wL wR pL T2_c0 t2_c0_extra T2_c0_2 t2_c0_2 cad xL extra_lo aD_lo aD_hi Q_om Q_om2 : Nat}
    {dmuD_v T2 T3 : ℝ}
    (hwL : toR wL ≤ P.w) (hwR : P.w ≤ toR wR) (hpL : toR pL ≤ P.p)
    (hQ2 : toR Q_om / (1 + P.w) ≤ toR Q_om2)
    (hT2c : toR T2_c0 / (1 + P.w) ≤ toR T2_c0_2)
    (ht2e : toR t2_c0_extra / (1 + P.w) ≤ toR t2_c0_2)
    (hdmu_nn : 0 ≤ dmuD_v) (ht_le : (1 - P.p) * dmuD_v ≤ toR t_top)
    (hX0_ge : P.aD + toR extra_lo ≤ P.X0) (hxL : toR xL ≤ P.X0)
    (hT2_le : T2 ≤ toR T2_c0 * dmuD_v + toR t2_c0_extra + toR Q_om * om4_v P.v)
    (hT3_le : T3 ≤ toR t3 - toR st * (toR t_top - (1 - P.p) * dmuD_v) - toR cad * (P.X0 - toR xL))
    (hT3_plain : T3 ≤ toR t3 - toR cad * (P.X0 - toR xL)) :
    match mkT3Opt oid t3 st t_top wL wR pL T2_c0 t2_c0_extra T2_c0_2 t2_c0_2 cad xL extra_lo aD_lo aD_hi with
    | T3Opt.mk sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 =>
      (∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → P.aD = (1 - θ) * toR aD_lo + θ * toR aD_hi →
        T2 + T3 ≤ toR qc1 + toR Q_om * om4_v P.v + ((1 - θ) * (toR lp1 - toR ln1) + θ * (-toR hn1)) + toR sl1 * dmuD_v) ∧
      (∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → P.aD = (1 - θ) * toR aD_lo + θ * toR aD_hi →
        (T2 + T3) / (1 + P.w) ≤ toR qc2 + toR Q_om2 * om4_v P.v + ((1 - θ) * (toR lp2 - toR ln2) + θ * (-toR hn2)) + toR sl2 * dmuD_v) := by
  cases hres : mkT3Opt oid t3 st t_top wL wR pL T2_c0 t2_c0_extra T2_c0_2 t2_c0_2 cad xL extra_lo aD_lo aD_hi with
  | mk => exact OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.mkT3Opt_sound om4_v (by intros; rfl) S rfl toR (by intros; rfl) nmin (by intros; rfl) band (by intros; rfl) ngt (by intros; rfl) fmulLo (by intros; rfl) fmulHi (fun a b => by unfold fmulHi S; rw [show Nat.add 65535 (Nat.mul a b) = Nat.add (Nat.mul a b) 65535 from Nat.add_comm _ _]) fdivLo (fun a b => by unfold fdivLo S; rw [show Nat.mul 65536 a = Nat.mul a 65536 from Nat.mul_comm _ _]) fdivHi (fun a b => by unfold fdivHi S; rw [show Nat.mul 65536 a = Nat.mul a 65536 from Nat.mul_comm _ _]) T3Opt T3Opt.mk (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) H4Prm H4Prm.d H4Prm.m H4Prm.r1 H4Prm.r0 H4Prm.e H4Prm.hd H4Prm.hmd H4Prm.hr1 H4Prm.hr0 H4Prm.he H4Prm.hr1e H4Prm.hH4 H4Prm.b (fun _ => rfl) H4Prm.D (fun _ => rfl) H4Prm.dm1 (fun _ => rfl) H4Prm.p (fun _ => rfl) H4Prm.w (fun _ => rfl) H4Prm.s (fun _ => rfl) H4Prm.y (fun _ => rfl) H4Prm.A0 (fun _ => rfl) H4Prm.v (fun _ => rfl) H4Prm.aD H4Prm.q (fun _ => rfl) H4Prm.u (fun _ => rfl) H4Prm.X0 fT3 (by intros; rfl) fT3B (by intros; rfl) mkT3 (by intros; rfl) mkT3Opt (by intros; rfl) P hwL hwR hpL hQ2 hT2c ht2e hdmu_nn ht_le hX0_ge hxL hT2_le hT3_le hT3_plain hres
private lemma mkDE_eq (a0 a1 a2 a3 a4 a5 a6 : Nat) : mkDE a0 a1 a2 a3 a4 a5 a6 = DmuEp.mk a0 a1 a2 a3 a4 a5 a6 := OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.mkDE_eq_c DmuEp DmuEp.mk fDE (by intros; rfl) mkDE (by intros; rfl) a0 a1 a2 a3 a4 a5 a6
private lemma mobiusExcHi_sound (d m : ℕ) (θ0 θW : ℝ) (hmd : m + 3 ≤ d) (hθ01 : θ0 ≤ 1)
    (hx0_gt1 : 1 < xVDef d m θ0) (hX0_lt1 : xVDef d m θ0 / ↑(d - 1) < 1)
    {wR pL pR gL xL xR t_top a0 ch ce r : Nat}
    (hwR : 1 / ((d - m : ℕ) : ℝ) ≤ toR wR)
    (hpL : toR pL ≤ 1 / ((d - 1 : ℕ) : ℝ)) (hpR : 1 / ((d - 1 : ℕ) : ℝ) ≤ toR pR)
    (hgL : toR gL ≤ (xVDef d m θ0 / ↑(d - 1) - 1 / ↑(d - 1)) / (1 - 1 / ↑(d - 1)))
    (hxL : toR xL ≤ xVDef d m θ0 / ↑(d - 1)) (hxR : xVDef d m θ0 / ↑(d - 1) ≤ toR xR)
    (ht : max 0 (((d - m : ℕ) : ℝ) * (xVDef d m θW / ↑(d - 1) - xVDef d m θ0 / ↑(d - 1))) ≤ toR t_top)
    (ha0 : toR a0 ≤ 1 / (2 * ((d - 1 - m : ℕ) : ℝ))) (ha0_lt1 : toR a0 < 1)
    (hch : 1 - toR a0 ≤ toR ch)
    (hce : (1 / ((d - m : ℕ) : ℝ)) * (1 - 1 / ((d - m : ℕ) : ℝ)) / (1 - 2 * (1 / ((d - m : ℕ) : ℝ))) ≤ toR ce)
    (hres : mobiusExcHi wR pL pR gL xL xR t_top a0 ch ce = Option.some r) :
 let b : ℝ := ↑(d - m); let b1 : ℝ := ↑(d - m - 1); let b2 : ℝ := ↑(d - m - 2)
    let dm1 : ℝ := ↑(d - 1)
    let μ0 := b * xVDef d m θ0; let μW := b * xVDef d m θW; let x1 := xVDef d (m + 1) θ0
    let B1 := ∑ j ∈ Finset.Ico (m + 1) (d - 1), ↑(d - 1 - j) / (xVDef d j θ0 * (xVDef d j θ0 - 1))
    max 0 (max μ0 μW - b1 * x1 - 1) * B1 * dm1 / (b * b1 * b2) ≤ toR r :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1_H3_R1.mobiusExcHi_sound xVDef (by intros; rfl) hFun (by intros; rfl) Phi0 (by intros; rfl) FExp (by intros; rfl) fExp (by intros; rfl) S rfl letNN (fun v k => by cases v <;> rfl) toR (by intros; rfl) nmin (by intros; rfl) bor (by intros; rfl) mkON (fun v => by cases v <;> rfl) fmulLo (by intros; rfl) fmulHi (fun a b => by unfold fmulHi S; rw [show Nat.add 65535 (Nat.mul a b) = Nat.add (Nat.mul a b) 65535 from Nat.add_comm _ _]) fdivLo (fun a b => by unfold fdivLo S; rw [show Nat.mul 65536 a = Nat.mul a 65536 from Nat.mul_comm _ _]) fdivHi (fun a b => by unfold fdivHi S; rw [show Nat.mul 65536 a = Nat.mul a 65536 from Nat.mul_comm _ _]) isqrtFast (by intros; rfl) logLoFast (by intros; rfl) phi0Hi (by intros; rfl) mobiusExcHi (by intros; rfl) d m θ0 θW hmd hθ01 hx0_gt1 hX0_lt1 hwR hpL hpR hgL hxL hxR ht ha0 ha0_lt1 hch hce hres
private lemma mobiusXw1Hi_sound (d m : ℕ) (θ0 θW : ℝ) (hmd : m + 3 ≤ d) (hθ01 : θ0 ≤ 1)
    (hx0_gt1 : 1 < xVDef d m θ0) (hX0_lt1 : xVDef d m θ0 / ↑(d - 1) < 1)
    (hXW_le1 : xVDef d m θW / ↑(d - 1) ≤ 1)
    {wR pR gL xL xR t_top a0 ch r : Nat}
    (hwR : 1 / ((d - m : ℕ) : ℝ) ≤ toR wR)
    (hpR : 1 / ((d - 1 : ℕ) : ℝ) ≤ toR pR)
    (hgL : toR gL ≤ (xVDef d m θ0 / ↑(d - 1) - 1 / ↑(d - 1)) / (1 - 1 / ↑(d - 1)))
    (hxL : toR xL ≤ xVDef d m θ0 / ↑(d - 1)) (hxR : xVDef d m θ0 / ↑(d - 1) ≤ toR xR)
    (ht : max 0 (((d - m : ℕ) : ℝ) * (xVDef d m θW / ↑(d - 1) - xVDef d m θ0 / ↑(d - 1))) ≤ toR t_top)
    (ha0 : toR a0 ≤ 1 / (2 * ((d - 1 - m : ℕ) : ℝ))) (ha0_lt1 : toR a0 < 1)
    (hch : 1 - toR a0 ≤ toR ch)
    (hres : mobiusXw1Hi wR pR gL xL xR t_top a0 ch = Option.some r) :
 let dm1 : ℝ := ↑(d - 1); let b1 : ℝ := ↑(d - 1 - m)
    let B1 := ∑ j ∈ Finset.Ico (m + 1) (d - 1), ↑(d - 1 - j) / (xVDef d j θ0 * (xVDef d j θ0 - 1))
    max (xVDef d m θ0 / dm1) (xVDef d m θW / dm1) * ((dm1 / b1) ^ 2 * B1) ≤ toR r :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1_H3_R1.mobiusXw1Hi_sound xVDef (by intros; rfl) hFun (by intros; rfl) Phi0 (by intros; rfl) FExp (by intros; rfl) fExp (by intros; rfl) S rfl letNN (fun v k => by cases v <;> rfl) toR (by intros; rfl) nmin (by intros; rfl) mkON (fun v => by cases v <;> rfl) fmulLo (by intros; rfl) fmulHi (fun a b => by unfold fmulHi S; rw [show Nat.add 65535 (Nat.mul a b) = Nat.add (Nat.mul a b) 65535 from Nat.add_comm _ _]) fdivLo (fun a b => by unfold fdivLo S; rw [show Nat.mul 65536 a = Nat.mul a 65536 from Nat.mul_comm _ _]) fdivHi (fun a b => by unfold fdivHi S; rw [show Nat.mul 65536 a = Nat.mul a 65536 from Nat.mul_comm _ _]) isqrtFast (by intros; rfl) logLoFast (by intros; rfl) phi0Hi (by intros; rfl) mobiusXw1Hi (by intros; rfl) d m θ0 θW hmd hθ01 hx0_gt1 hX0_lt1 hXW_le1 hwR hpR hgL hxL hxR ht ha0 ha0_lt1 hch hres
private lemma mobiusMcHiCore_sound (d m : ℕ) (θ0 : ℝ) (hmd : m + 5 ≤ d) (hθ01 : θ0 ≤ 1)
    (hx0_gt1 : 1 < xVDef d m θ0) (hX0_lt1 : xVDef d m θ0 / ↑(d - 1) < 1)
    {wL wR sL sR f1L d_f1L gL r : Nat}
    (hwL : toR wL ≤ 1 / ((d - m : ℕ) : ℝ)) (hwR : 1 / ((d - m : ℕ) : ℝ) ≤ toR wR)
    (hw7 : 1 / ((d - m : ℕ) : ℝ) ≤ 1 / 7) (hwR3 : 3 * toR wR < 1)
    (hsL : toR sL ≤ ((d - m : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ))
    (hsR : ((d - m : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ) ≤ toR sR) (hsR1 : toR sR ≤ 1)
    (hgL : toR gL ≤ (xVDef d m θ0 / ↑(d - 1) - 1 / ↑(d - 1)) / (1 - 1 / ↑(d - 1)))
    (hf1L : toR f1L ≤ (1 - 2 * toR wL) * (1 - toR sR * toR wL) / (1 - 5 / 2 * toR wL) ^ 2)
    (hdf1L : toR d_f1L ≤ ((3 - toR sR) + (3 / 2 * toR sR - 5) * toR wL) / (1 - 5 / 2 * toR wL) ^ 3)
    (hres : mobiusMcHiCore wL wR sL sR f1L d_f1L gL = Option.some r) :
 let b : ℝ := ↑(d - m); let b1 : ℝ := ↑(d - m - 1); let b2 : ℝ := ↑(d - m - 2)
    let dm1 : ℝ := ↑(d - 1)
    let Mc := b1 * xVDef d (m + 2) θ0 * ∑ j ∈ Finset.Ico (m + 2) (d - 1), ↑(d - 1 - j) / (xVDef d j θ0 * (xVDef d j θ0 - 1))
    Mc * dm1 / (b * b1 * b2) ≤ toR r :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1_H3_R1.mobiusMcHiCore_sound xVDef (by intros; rfl) hFun (by intros; rfl) Phi0 (by intros; rfl) FExp (by intros; rfl) fExp (by intros; rfl) S rfl letNN (fun v k => by cases v <;> rfl) toR (by intros; rfl) nmin (by intros; rfl) nmax (by intros; rfl) bor (by intros; rfl) mkON (fun v => by cases v <;> rfl) fmulLo (by intros; rfl) fmulHi (fun a b => by unfold fmulHi S; rw [show Nat.add 65535 (Nat.mul a b) = Nat.add (Nat.mul a b) 65535 from Nat.add_comm _ _]) fdivLo (fun a b => by unfold fdivLo S; rw [show Nat.mul 65536 a = Nat.mul a 65536 from Nat.mul_comm _ _]) fdivHi (fun a b => by unfold fdivHi S; rw [show Nat.mul 65536 a = Nat.mul a 65536 from Nat.mul_comm _ _]) isqrtFast (by intros; rfl) logLoFast (by intros; rfl) phi0Hi (by intros; rfl) mobiusMcHiCore (by intros; rfl) d m θ0 hmd hθ01 hx0_gt1 hX0_lt1 hwL hwR hw7 hwR3 hsL hsR hsR1 hgL hf1L hdf1L hres
private lemma contT3St_sound (d m : ℕ) (θ0 θW θtop : ℝ) (hmd : m + 3 ≤ d)
    (hθ0W : θ0 ≤ θW) (hθWtop : θW ≤ θtop) (hθtop1 : θtop ≤ 1)
    (hx0_gt1 : 1 < xVDef d m θ0) (hXtop_lt1 : xVDef d m θtop / ↑(d - 1) < 1)
    {r0A : ℝ} (hr0A_pos : 0 < r0A)
    {pL pR wL wR r_w_hi xL xR t_top r0A_lo r0A_hi T3 : Nat}
    (hpL : toR pL ≤ 1 / ((d - 1 : ℕ) : ℝ)) (hpR : 1 / ((d - 1 : ℕ) : ℝ) ≤ toR pR)
    (hwL : toR wL ≤ 1 / ((d - m : ℕ) : ℝ)) (hwR : 1 / ((d - m : ℕ) : ℝ) ≤ toR wR)
    (hwR1 : toR wR ≤ 1)
    (hrw_hi : (1 / ((d - m : ℕ) : ℝ)) / (1 - 1 / ((d - m : ℕ) : ℝ)) ≤ toR r_w_hi)
    (hxL : toR xL ≤ xVDef d m θ0 / ↑(d - 1)) (hxR : xVDef d m θ0 / ↑(d - 1) ≤ toR xR)
    (ht_top_eq : ((d - m : ℕ) : ℝ) * (xVDef d m θtop / ↑(d - 1) - xVDef d m θ0 / ↑(d - 1)) = toR t_top)
    (hr0A_lo : toR r0A_lo ≤ r0A) (hr0A_hi_pos : 0 < r0A_hi)
    (hU : let D1 : ℝ := ↑(d - 1); let p : ℝ := 1 / D1
          let XW_top := xVDef d m θtop / D1
          let P1_top := ∏ j ∈ Finset.Ico (m + 1) (d - 1),
            xVDef d j θtop * (xVDef d j θ0 - 1) / (xVDef d j θ0 * (xVDef d j θtop - 1))
          XW_top * (1 - P1_top) / p ≤ toR T3 / toR r0A_hi) :
 let D1 : ℝ := ↑(d - 1); let p : ℝ := 1 / D1; let b : ℝ := ↑(d - m)
    let XW := xVDef d m θW / D1; let XW_top := xVDef d m θtop / D1
    let t := b * (XW - xVDef d m θ0 / D1)
    let P1W := ∏ j ∈ Finset.Ico (m + 1) (d - 1),
      xVDef d j θW * (xVDef d j θ0 - 1) / (xVDef d j θ0 * (xVDef d j θW - 1))
    let P1_top := ∏ j ∈ Finset.Ico (m + 1) (d - 1),
      xVDef d j θtop * (xVDef d j θ0 - 1) / (xVDef d j θ0 * (xVDef d j θtop - 1))
    r0A * (XW * (1 - P1W) / p) ≤
      r0A * (XW_top * (1 - P1_top) / p) -
        toR (contT3St pL pR wL wR r_w_hi xL xR t_top r0A_lo r0A_hi T3) * (toR t_top - t) :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1_H3_R1.contT3St_sound xVDef (by intros; rfl) S rfl toR (by intros; rfl) nmin (by intros; rfl) band (by intros; rfl) nlt (by intros; rfl) ngt (by intros; rfl) fmulLo (by intros; rfl) fmulHi (fun a b => by unfold fmulHi S; rw [show Nat.add 65535 (Nat.mul a b) = Nat.add (Nat.mul a b) 65535 from Nat.add_comm _ _]) fdivLo (fun a b => by unfold fdivLo S; rw [show Nat.mul 65536 a = Nat.mul a 65536 from Nat.mul_comm _ _]) fdivHi (fun a b => by unfold fdivHi S; rw [show Nat.mul 65536 a = Nat.mul a 65536 from Nat.mul_comm _ _]) mulDivHi (by intros; rfl) contT3St (by intros; rfl) d m θ0 θW θtop hmd hθ0W hθWtop hθtop1 hx0_gt1 hXtop_lt1 hr0A_pos hpL hpR hwL hwR hwR1 hrw_hi hxL hxR ht_top_eq hr0A_lo hr0A_hi_pos hU
private lemma mobiusT3Hi_sound (d m : ℕ) (θ0 θW r0A : ℝ)
    (hm : 1 ≤ m) (hmd : m + 3 ≤ d) (hθ0W : θ0 ≤ θW) (hθW1 : θW ≤ 1)
    (hx0_gt1 : 1 < xVDef d m θ0) (hXW_lt1 : xVDef d m θW / ↑(d - 1) < 1)
    (hr0A_pos : 0 < r0A)
    {wL wR sL sR gL gR t_top r0A_hi res : Nat}
    (hwL : toR wL ≤ 1 / ((d - m : ℕ) : ℝ)) (hwR : 1 / ((d - m : ℕ) : ℝ) ≤ toR wR)
    (hw7 : 1 / ((d - m : ℕ) : ℝ) ≤ 1 / 7)
    (hsL : toR sL ≤ ((d - m : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ))
    (hsR : ((d - m : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ) ≤ toR sR) (hsR1 : toR sR ≤ 1)
    (hgL : toR gL ≤ (xVDef d m θ0 / ↑(d - 1) - 1 / ↑(d - 1)) / (1 - 1 / ↑(d - 1)))
    (hgR : (xVDef d m θ0 / ↑(d - 1) - 1 / ↑(d - 1)) / (1 - 1 / ↑(d - 1)) ≤ toR gR)
    (ht_eq : ((d - m : ℕ) : ℝ) * (xVDef d m θW / ↑(d - 1) - xVDef d m θ0 / ↑(d - 1)) = toR t_top)
    (hr0A_hi : r0A ≤ toR r0A_hi)
    (hres : mobiusT3Hi wL wR sL sR gL gR t_top r0A_hi = Option.some res) :
 let D1 : ℝ := ↑(d - 1); let p : ℝ := 1 / D1; let XW := xVDef d m θW / D1
    r0A * (XW * (1 - ∏ j ∈ Finset.Ico (m + 1) (d - 1),
      (xVDef d j θW * (xVDef d j θ0 - 1)) / (xVDef d j θ0 * (xVDef d j θW - 1))) / p) ≤ toR res :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1_H3_R1.mobiusT3Hi_sound xVDef (by intros; rfl) hFun (by intros; rfl) Phi0 (by intros; rfl) FExp (by intros; rfl) fExp (by intros; rfl) S rfl letNN (fun v k => by cases v <;> rfl) toR (by intros; rfl) nmin (by intros; rfl) nmax (by intros; rfl) band (by intros; rfl) bor (by intros; rfl) nlt (by intros; rfl) ngt (by intros; rfl) mkON (fun v => by cases v <;> rfl) fmulLo (by intros; rfl) fmulHi (fun a b => by unfold fmulHi S; rw [show Nat.add 65535 (Nat.mul a b) = Nat.add (Nat.mul a b) 65535 from Nat.add_comm _ _]) fdivLo (fun a b => by unfold fdivLo S; rw [show Nat.mul 65536 a = Nat.mul a 65536 from Nat.mul_comm _ _]) fdivHi (fun a b => by unfold fdivHi S; rw [show Nat.mul 65536 a = Nat.mul a 65536 from Nat.mul_comm _ _]) isqrtFast (by intros; rfl) logLoFast (by intros; rfl) phi0Hi (by intros; rfl) invPhi0Lo (by intros; rfl) mobiusT3AtGe (by intros; rfl) mobiusT3Hi (by intros; rfl) d m θ0 θW r0A hm hmd hθ0W hθW1 hx0_gt1 hXW_lt1 hr0A_pos hwL hwR hw7 hsL hsR hsR1 hgL hgR ht_eq hr0A_hi hres
private lemma rprodT3One_sound (d m : ℕ) (θ0 θW r0A : ℝ)
    (hm : 1 ≤ m) (hb5 : m + 5 ≤ d) (hθ0W : θ0 ≤ θW) (hθW1 : θW ≤ 1)
    (hx0_gt1 : 1 < xVDef d m θ0) (hr0A_pos : 0 < r0A)
    {sL_r sR_r pL pR wL wR r_w_lo r_w_hi X0_lo X0_hi gap_lo gL_i t_top r0A_lo r0A_hi out cad : Nat}
    (hsL : toR sL_r ≤ ((d - m : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ))
    (hsR : ((d - m : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ) ≤ toR sR_r)
    (hpL : toR pL ≤ 1 / ((d - 1 : ℕ) : ℝ)) (hpR : 1 / ((d - 1 : ℕ) : ℝ) ≤ toR pR) (hpR1 : toR pR ≤ 1)
    (hwL : toR wL ≤ 1 / ((d - m : ℕ) : ℝ)) (hwR : 1 / ((d - m : ℕ) : ℝ) ≤ toR wR)
    (hrwL_wL : toR r_w_lo ≤ toR wL / (1 - toR wL)) (hrwR : 1 / ((d - 1 - m : ℕ) : ℝ) ≤ toR r_w_hi)
    (hrwR1 : toR r_w_hi ≤ 1)
    (hX0L : toR X0_lo ≤ xVDef d m θ0 / ↑(d - 1)) (hX0R : xVDef d m θ0 / ↑(d - 1) ≤ toR X0_hi)
    (hgapL : toR gap_lo ≤ xVDef d m θ0 / ↑(d - 1) - 1 / ↑(d - 1))
    (hgL : toR gL_i ≤ (xVDef d m θ0 / ↑(d - 1) - 1 / ↑(d - 1)) / (1 - 1 / ↑(d - 1)))
    (ht_eq : ((d - m : ℕ) : ℝ) * (xVDef d m θW / ↑(d - 1) - xVDef d m θ0 / ↑(d - 1)) = toR t_top)
    (ht_le1 : toR t_top ≤ 1)
    (hr0A_lo : toR r0A_lo ≤ r0A) (hr0A_hi : r0A ≤ toR r0A_hi)
    (hres : rprodT3One sL_r sR_r pL pR wL wR r_w_lo r_w_hi X0_lo X0_hi gap_lo gL_i t_top r0A_lo r0A_hi = Option.some (out, cad)) :
 let D1 : ℝ := ↑(d - 1); let p : ℝ := 1 / D1
    let X0 := xVDef d m θ0 / D1; let XW := xVDef d m θW / D1
    r0A * (XW * (1 - ∏ j ∈ Finset.Ico (m + 1) (d - 1),
      (xVDef d j θW * (xVDef d j θ0 - 1)) / (xVDef d j θ0 * (xVDef d j θW - 1))) / p) ≤
      toR out - toR cad * (X0 - toR X0_lo) :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1_H3_R1.rprodT3One_sound xVDef (by intros; rfl) S rfl letNN (fun v k => by cases v <;> rfl) toR (by intros; rfl) nmin (by intros; rfl) nmax (by intros; rfl) band (by intros; rfl) nlt (by intros; rfl) ngt (by intros; rfl) mkON (fun v => by cases v <;> rfl) mkON2 (fun a b => by cases a <;> cases b <;> rfl) fmulLo (by intros; rfl) fmulHi (fun a b => by unfold fmulHi S; rw [show Nat.add 65535 (Nat.mul a b) = Nat.add (Nat.mul a b) 65535 from Nat.add_comm _ _]) fdivLo (fun a b => by unfold fdivLo S; rw [show Nat.mul 65536 a = Nat.mul a 65536 from Nat.mul_comm _ _]) fdivHi (fun a b => by unfold fdivHi S; rw [show Nat.mul 65536 a = Nat.mul a 65536 from Nat.mul_comm _ _]) mulDivHi (by intros; rfl) logLoFast (by intros; rfl) rprodT3NegE (by intros; rfl) rprodT3One (by intros; rfl) d m θ0 θW r0A hm hb5 hθ0W hθW1 hx0_gt1 hr0A_pos hsL hsR hpL hpR hpR1 hwL hwR hrwL_wL hrwR hrwR1 hX0L hX0R hgapL hgL ht_eq ht_le1 hr0A_lo hr0A_hi hres
lemma VTableValid_of_bernstein (a b D_sc : ℝ)
    (vL vR omL omR omdAL omdAR deL deR dAL dAR : Nat)
    (r0 r5 r1 r4 r2 r3 : VRow)
    (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) (hD : 0 < D_sc)
    (hhdr : toR vL ≤ a ∧ b ≤ toR vR ∧ toR omL ≤ om4_v a ∧ om4_v b ≤ toR omR ∧
      toR omdAL ≤ omdA4_v a ∧ omdA4_v b ≤ toR omdAR ∧ toR deL ≤ de4_v a ∧ de4_v b ≤ toR deR ∧
      toR dAL ≤ dA4_v b ∧ dA4_v a ≤ toR dAR)
    (hpoly : ∀ t : ℝ, let v := a + (b - a) * t
      let f (x0 x5 x1 x4 x2 x3 : Nat) : ℝ :=
        (1-t)^5*(x0:ℝ) + t^5*x5 + 5*(1-t)^4*t*x1 + 5*(1-t)*t^4*x4 + 10*(1-t)^3*t^2*x2 + 10*(1-t)^2*t^3*x3
      match r0, r5, r1, r4, r2, r3 with
      | .mk a0 a1 a2 a3 a4 a5 a6, .mk b0 b1 b2 b3 b4 b5 b6, .mk c0 c1 c2 c3 c4 c5 c6,
        .mk d0 d1 d2 d3 d4 d5 d6, .mk e0 e1 e2 e3 e4 e5 e6, .mk f0 f1 f2 f3 f4 f5 f6 =>
        f a0 b0 c0 d0 e0 f0 = D_sc*(v*(v+1)^4) ∧
        f a1 b1 c1 d1 e1 f1 = D_sc*(v^3*(v+2)*(v+1)) ∧
        f a2 b2 c2 d2 e2 f2 = D_sc*(v^3*(v^2+4*v+6)) ∧
        f a3 b3 c3 d3 e3 f3 = D_sc*(v^4*(v+4)) ∧
        f a4 b4 c4 d4 e4 f4 = D_sc*((v+1)^4) ∧
        f a5 b5 c5 d5 e5 f5 = D_sc*(v^2*(v^2+4*v+6)) ∧
        f a6 b6 c6 d6 e6 f6 = D_sc*(v^3*(v+4))) :
    VTableValid a b (VTable.mk vL vR omL omR omdAL omdAR deL deR dAL dAR [r0, r5, r1, r4, r2, r3]) := by
  rcases r0 with ⟨a0,a1,a2,a3,a4,a5,a6⟩; rcases r5 with ⟨b0,b1,b2,b3,b4,b5,b6⟩
  rcases r1 with ⟨c0,c1,c2,c3,c4,c5,c6⟩; rcases r4 with ⟨d0,d1,d2,d3,d4,d5,d6⟩
  rcases r2 with ⟨e0,e1,e2,e3,e4,e5,e6⟩; rcases r3 with ⟨f0,f1,f2,f3,f4,f5,f6⟩
  refine ⟨ha0,hab,hb1,hhdr.1,hhdr.2.1,hhdr.2.2.1,hhdr.2.2.2.1,hhdr.2.2.2.2.1,hhdr.2.2.2.2.2.1,hhdr.2.2.2.2.2.2.1,hhdr.2.2.2.2.2.2.2.1,hhdr.2.2.2.2.2.2.2.2.1,hhdr.2.2.2.2.2.2.2.2.2,D_sc,hD,?_⟩
  intro v hva hvb; set t := (v - a) / (b - a); have hba : 0 < b - a := by linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hba)
  have ht1 : t ≤ 1 := (div_le_one hba).mpr (by linarith)
  have h1t : 0 ≤ 1 - t := by linarith
  have hv : v = a + (b - a) * t := by dsimp [t]; field_simp [ne_of_gt hba]; ring
  have hp := hpoly t; dsimp only at hp
  refine ⟨[(1-t)^5,t^5,5*(1-t)^4*t,5*(1-t)*t^4,10*(1-t)^3*t^2,10*(1-t)^2*t^3],rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro w hw; simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl <;> positivity
  · simp only [List.zipWith_cons_cons,List.zipWith_nil_left,List.sum_cons,List.sum_nil,add_zero,_vrr0]; rw [hv, ← hp.1]; ring
  · simp only [List.zipWith_cons_cons,List.zipWith_nil_left,List.sum_cons,List.sum_nil,add_zero,_vrr1]; rw [hv, ← hp.2.1]; ring
  · simp only [List.zipWith_cons_cons,List.zipWith_nil_left,List.sum_cons,List.sum_nil,add_zero,_vrr2]; rw [hv, ← hp.2.2.1]; ring
  · simp only [List.zipWith_cons_cons,List.zipWith_nil_left,List.sum_cons,List.sum_nil,add_zero,_vrr3]; rw [hv, ← hp.2.2.2.1]; ring
  · simp only [List.zipWith_cons_cons,List.zipWith_nil_left,List.sum_cons,List.sum_nil,add_zero,_vrr4]; rw [hv, ← hp.2.2.2.2.1]; ring
  · simp only [List.zipWith_cons_cons,List.zipWith_nil_left,List.sum_cons,List.sum_nil,add_zero,_vrr5]; rw [hv, ← hp.2.2.2.2.2.1]; ring
  · simp only [List.zipWith_cons_cons,List.zipWith_nil_left,List.sum_cons,List.sum_nil,add_zero,_vrr6]; rw [hv, ← hp.2.2.2.2.2.2]; ring
private lemma max_div_of_nonneg (a b : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    max a b / c = max (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc)]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hc)]
private lemma ble_eq_false_iff (a b : Nat) : Nat.ble a b = false ↔ b < a := by
  rw [← Bool.not_eq_true, Nat.ble_eq]; omega
private lemma beq_eq_true_iff (a b : Nat) : Nat.beq a b = true ↔ a = b := Iff.of_eq Nat.beq_eq
private lemma omdA4_v_eq (A e : ℝ) (hA : 0 < A) (he : 0 < e) :
    1 - dRdA A e = omdA4_v (A / e) := by
  unfold dRdA omdA4_v
  have h1 : A + e ≠ 0 := by positivity
  have h2 : A / e + 1 ≠ 0 := by positivity
  field_simp [ne_of_gt hA, ne_of_gt he, h1, h2]; ring
private lemma om4_v_eq (A e : ℝ) (hA : 0 < A) (he : 0 < e) :
    (A - srR A e) / A = om4_v (A / e) := by
  unfold srR om4_v; rw [if_neg (by positivity)]
  have h1 : A + e ≠ 0 := by positivity
  have h2 : A / e + 1 ≠ 0 := by positivity
  field_simp [ne_of_gt hA, ne_of_gt he, h1, h2]; ring
private lemma H4Prm.x0_identities (P : H4Prm) :
    let θ0 := thDef P.d P.m P.r1 P.r0 P.e
    P.H0A = 1 - P.β0 * om4_v P.v ∧
    5 / 8 ≤ P.H0A ∧ P.H0A ≤ 1 ∧
    P.X0 = P.aD + (1 - P.p) * P.q * P.H0A ∧
    P.X0 = 1 - (1 - P.p) * (1 - P.y) * (1 - P.H0A * P.u) ∧
    (P.X0 - P.p) / (1 - P.p) = P.y + P.q * P.H0A ∧
    (P.X0 - P.p) / (1 - P.p) = 1 - (1 - P.y) * (1 - P.H0A * P.u) ∧
    P.u ≤ P.v ∧
    1 < xVDef P.d P.m θ0 ∧ P.X0 < 1 ∧ θ0 ≤ 1 ∧
    P.r0 / P.A0 = 1 + P.y / 5 := by
  have hB := P.basics
  have hbf := H4_base_facts P.d P.m P.r1 P.r0 P.e P.hd P.hm P.hmd P.hr1 P.hr0 P.he P.hr1e P.hH4
  dsimp only at hbf
  rcases hbf with ⟨hH0_eq, _, hx0_eq, _, _, _, _, hA0_le_e, _, hx0_gt1, _, hθ0_le1, _⟩
  have hb3 := hB.1; have hD0 := hB.2.1; have hdm1 := hB.2.2.1; have hdm10 := hB.2.2.2.1
  have hA0 := hB.2.2.2.2.1; have hv0 := hB.2.2.2.2.2.2.1; have hv1 := hB.2.2.2.2.2.2.2.1
  have hy0 := hB.2.2.2.2.2.2.2.2.1; have hy1 := hB.2.2.2.2.2.2.2.2.2.1
  have h1mp := hB.2.2.2.2.2.2.2.2.2.2.1; have hq_eq := hB.2.2.2.2.2.2.2.2.2.2.2.1
  have he_eq := hB.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb0 : 0 < P.b := by linarith only [hb3]
  have he0 : (0 : ℝ) < (P.e : ℝ) := Nat.cast_pos.mpr P.he
  have hH0A_eq : P.H0A = 1 - P.β0 * om4_v P.v := by
    dsimp only [H4Prm.H0A, H4Prm.H0, H4Prm.v]
    rw [hH0_eq]; dsimp only [srHY]
    change ((1 - P.β0) * min P.A0 (P.e : ℝ) + P.β0 * srR P.A0 (P.e : ℝ)) / P.A0 = 1 - P.β0 * om4_v (P.A0 / (P.e : ℝ))
    rw [min_eq_left hA0_le_e]
    have hsr : srR P.A0 (P.e : ℝ) = P.A0 * (1 - om4_v (P.A0 / (P.e : ℝ))) := by
      have h1 := (div_eq_iff (ne_of_gt hA0)).mp (om4_v_eq P.A0 (P.e : ℝ) hA0 he0)
      linarith only [h1]
    rw [hsr]
    have h1 : ((1 - P.β0) * P.A0 + P.β0 * (P.A0 * (1 - om4_v (P.A0 / (P.e : ℝ))))) / P.A0 =
        P.A0 * (1 - P.β0 * om4_v (P.A0 / (P.e : ℝ))) / P.A0 := by ring
    rw [h1, mul_div_cancel_left₀ _ (ne_of_gt hA0)]
  have hβ0_pos : 0 < P.β0 := div_pos (by linarith only [hy0]) (by linarith only [hy0])
  have hβ0_lt1 : P.β0 < 1 := by dsimp only [H4Prm.β0]; rw [div_lt_one (by linarith only [hy0])]; linarith only [hy0]
  have hom_nn : 0 ≤ om4_v P.v := by unfold om4_v; positivity
  have hom_le : om4_v P.v ≤ 3 / 8 := om4_v_le_3_8 (le_of_lt hv0) hv1
  have hH0A_lo : 5 / 8 ≤ P.H0A := by rw [hH0A_eq]; nlinarith only [hβ0_pos, hβ0_lt1, hom_nn, hom_le]
  have hH0A_hi : P.H0A ≤ 1 := by rw [hH0A_eq]; nlinarith only [hβ0_pos, hom_nn]
  have hr1_eq : (P.r1 : ℝ) = P.b + P.D * P.b * P.y := by
    dsimp only [H4Prm.y]; field_simp [ne_of_gt hD0, ne_of_gt hb0]; ring
  have hX0_aD : P.X0 = P.aD + (1 - P.p) * P.q * P.H0A := by
    dsimp only [H4Prm.X0, H4Prm.aD, H4Prm.q, H4Prm.H0A]
    rw [hx0_eq, hr1_eq, h1mp]; dsimp only [H4Prm.p, H4Prm.H0]
    have hA0ne : P.A0 ≠ 0 := ne_of_gt hA0
    revert hA0ne; generalize P.A0 = A0; intro hA0ne
    field_simp [ne_of_gt hb0, ne_of_gt hdm10, ne_of_gt hD0, hA0ne]
    rw [hdm1]; ring
  have hX0_prod : P.X0 = 1 - (1 - P.p) * (1 - P.y) * (1 - P.H0A * P.u) := by
    rw [hX0_aD, hq_eq]; dsimp only [H4Prm.aD]; ring
  have h1mp_pos : 0 < 1 - P.p := by rw [h1mp]; positivity
  have hg1 : (P.X0 - P.p) / (1 - P.p) = P.y + P.q * P.H0A := by
    rw [hX0_aD]; dsimp only [H4Prm.aD]
    have hnum : P.y + P.p * (1 - P.y) + (1 - P.p) * P.q * P.H0A - P.p = (1 - P.p) * (P.y + P.q * P.H0A) := by ring
    rw [hnum, mul_div_cancel_left₀ _ (ne_of_gt h1mp_pos)]
  have hg2 : (P.X0 - P.p) / (1 - P.p) = 1 - (1 - P.y) * (1 - P.H0A * P.u) := by
    rw [hg1, hq_eq]; ring
  have hu_le_v : P.u ≤ P.v := by
    have hr1e : (P.r1 : ℝ) + (P.e : ℝ) ≤ P.dm1 * P.b := by
      have h : ((P.r1 + P.e : ℕ) : ℝ) ≤ (((P.d - 1) * (P.d - P.m) : ℕ) : ℝ) := Nat.cast_le.mpr P.hr1e
      push_cast at h; exact h
    have h1my : (P.e : ℝ) / (P.D * P.b) ≤ 1 - P.y := by
      rw [div_le_iff₀ (mul_pos hD0 hb0)]; rw [hdm1] at hr1e; linarith only [hr1_eq, hr1e]
    rw [he_eq] at h1my
    dsimp only [H4Prm.u]; rw [div_le_iff₀ (by linarith only [hy1])]
    have := mul_le_mul_of_nonneg_left h1my (le_of_lt hv0)
    have hqv : P.v * (P.q / P.v) = P.q := mul_div_cancel₀ _ (ne_of_gt hv0)
    linarith only [this, hqv]
  have hX0_lt1 : P.X0 < 1 := by
    rw [hX0_prod]
    have hH0A_u_lt1 : P.H0A * P.u < 1 := by
      have hH0A_nn : 0 ≤ P.H0A := le_trans (by norm_num) hH0A_lo
      by_cases hv : P.v < 1
      · calc P.H0A * P.u ≤ P.H0A * P.v := mul_le_mul_of_nonneg_left hu_le_v hH0A_nn
          _ < 1 * 1 := by nlinarith only [hH0A_nn, hH0A_hi, hv, hv0]
          _ = 1 := one_mul 1
      · have hv1e : P.v = 1 := le_antisymm hv1 (not_lt.mp hv)
        have hom_pos : 0 < om4_v P.v := by rw [hv1e]; unfold om4_v; norm_num
        have hH0A_lt1 : P.H0A < 1 := by rw [hH0A_eq]; nlinarith only [hβ0_pos, hom_pos]
        calc P.H0A * P.u ≤ P.H0A * 1 := mul_le_mul_of_nonneg_left (by linarith only [hu_le_v, hv1e]) hH0A_nn
          _ < 1 := by linarith only [hH0A_lt1]
    have : 0 < (1 - P.p) * (1 - P.y) * (1 - P.H0A * P.u) :=
      mul_pos (mul_pos h1mp_pos (by linarith only [hy1])) (by linarith only [hH0A_u_lt1])
    linarith only [this]
  have hr0A : P.r0 / P.A0 = 1 + P.y / 5 := by
    dsimp only [H4Prm.A0]
    have hr0ne : (P.r0 : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr P.hr0)
    field_simp [hr0ne, show 5 + P.y ≠ 0 by linarith only [hy0]]
  exact ⟨hH0A_eq, hH0A_lo, hH0A_hi, hX0_aD, hX0_prod, hg1, hg2, hu_le_v, hx0_gt1, hX0_lt1, hθ0_le1, hr0A⟩
private lemma H4Prm.step_facts (P : H4Prm) {c : ℕ}
    (_hc_b : c ≤ P.d - P.m) (hc_dm1 : c ≤ P.d - 1) (hc_e : c ≤ P.e) :
    let θ0 := thDef P.d P.m P.r1 P.r0 P.e
    let θW := thDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c)
    let μ0 := P.b * xVDef P.d P.m θ0
    let μW := P.b * xVDef P.d P.m θW
    let XW := xVDef P.d P.m θW / P.dm1
    μW = (P.r1 : ℝ) + (c : ℝ) + srHDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c) ∧
    μW - μ0 = dmuRaw P c ∧
    max 0 (μW - μ0) = P.D * dmuD P c ∧
    max 0 (P.b * (XW - P.X0)) = (1 - P.p) * dmuD P c ∧
    P.b * (xVDef P.d P.m (max θ0 θW) / P.dm1 - P.X0) = (1 - P.p) * dmuD P c ∧
    (1 - P.p) * dmuD P c ≤ 1 ∧
    θW ≤ 1 ∧ XW ≤ 1 := by
  have hB := P.basics
  have hbf := H4_base_facts P.d P.m P.r1 P.r0 P.e P.hd P.hm P.hmd P.hr1 P.hr0 P.he P.hr1e P.hH4
  dsimp only at hbf
  rcases hbf with ⟨hH0_eq, hbx0, _, _, _, _, _, hA0_le_e, _, _, _, _, _⟩
  have hb0 : 0 < P.b := by linarith only [hB.1]
  have hD0 := hB.2.1; have hdm1 := hB.2.2.1; have hdm10 := hB.2.2.2.1
  have hA0 := hB.2.2.2.2.1; have hy0 := hB.2.2.2.2.2.2.2.2.1
  have h1mp := hB.2.2.2.2.2.2.2.2.2.2.1
  have hb10 : (0 : ℝ) < ((P.d - 1 - P.m : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := P.hmd; omega)
  have hmd2 : P.m ≤ P.d - 2 := by have := P.hmd; omega
  have hxW_eq : xVDef P.d P.m (thDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c)) =
      ((P.r1 + c : ℕ) + srHDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c)) / P.b := by
    unfold xVDef thDef; rw [if_pos hmd2]
    have hd1 : (P.d : ℝ) - 1 - (P.m : ℝ) = ((P.d - 1 - P.m : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by have := P.hmd; omega), Nat.cast_sub (by have := P.hd; omega), Nat.cast_one]
    rw [hd1]; field_simp [ne_of_gt hb10, ne_of_gt hb0]; ring
  have hμW_eq : P.b * xVDef P.d P.m (thDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c)) =
      (P.r1 : ℝ) + (c : ℝ) + srHDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c) := by
    rw [hxW_eq, mul_div_cancel₀ _ (ne_of_gt hb0)]; push_cast; ring
  have hdiff : P.b * xVDef P.d P.m (thDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c)) -
      P.b * xVDef P.d P.m (thDef P.d P.m P.r1 P.r0 P.e) = dmuRaw P c := by
    rw [hμW_eq, hbx0]; unfold dmuRaw H4Prm.H0; ring
  have hmaxD : max 0 (P.b * xVDef P.d P.m (thDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c)) -
      P.b * xVDef P.d P.m (thDef P.d P.m P.r1 P.r0 P.e)) = P.D * dmuD P c := by
    rw [hdiff]; unfold dmuD; field_simp [ne_of_gt hD0]
  have hmax_bX : max 0 (P.b * (xVDef P.d P.m (thDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c)) / P.dm1 - P.X0)) =
      (1 - P.p) * dmuD P c := by
    have heq : P.b * (xVDef P.d P.m (thDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c)) / P.dm1 - P.X0) =
        (P.b * xVDef P.d P.m (thDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c)) -
          P.b * xVDef P.d P.m (thDef P.d P.m P.r1 P.r0 P.e)) / P.dm1 := by
      dsimp only [H4Prm.X0]; ring
    rw [heq, ← zero_div P.dm1, ← max_div_of_nonneg 0 _ (le_of_lt hdm10), hmaxD, h1mp]; ring
  have hmaxθ : P.b * (xVDef P.d P.m (max (thDef P.d P.m P.r1 P.r0 P.e)
        (thDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c))) / P.dm1 - P.X0) = (1 - P.p) * dmuD P c := by
    have hmono : xVDef P.d P.m (max (thDef P.d P.m P.r1 P.r0 P.e)
        (thDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c))) =
        max (xVDef P.d P.m (thDef P.d P.m P.r1 P.r0 P.e))
            (xVDef P.d P.m (thDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c))) := by
      have hd1 : (0 : ℝ) < (P.d : ℝ) - 1 - (P.m : ℝ) := by
        rw [show (P.d : ℝ) - 1 - (P.m : ℝ) = ((P.d - 1 - P.m : ℕ) : ℝ) by
          rw [Nat.cast_sub (by have := P.hmd; omega), Nat.cast_sub (by have := P.hd; omega), Nat.cast_one]]
        exact hb10
      unfold xVDef
      rcases le_total (thDef P.d P.m P.r1 P.r0 P.e) (thDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c)) with h | h
      · rw [max_eq_right h, max_eq_right (by nlinarith only [h, hd1])]
      · rw [max_eq_left h, max_eq_left (by nlinarith only [h, hd1])]
    rw [hmono, max_div_of_nonneg _ _ (le_of_lt hdm10), ← hmax_bX]
    dsimp only [H4Prm.X0]
    rcases le_total (xVDef P.d P.m (thDef P.d P.m P.r1 P.r0 P.e) / P.dm1)
        (xVDef P.d P.m (thDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c)) / P.dm1) with h | h
    · rw [max_eq_right h, max_eq_right (mul_nonneg (le_of_lt hb0) (sub_nonneg.mpr h))]
    · rw [max_eq_left h, sub_self, mul_zero, max_eq_left (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hb0) (sub_nonpos.mpr h))]
  have hr1c : P.d - P.m < P.r1 + c := by have := P.hr1; omega
  have hHW_eq : srHDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c) =
      srHY (((P.r1 + c : ℕ) - P.b) / (P.D * P.b)) ((P.r0 + P.d - 2 - c : ℕ) : ℝ) ((P.e - c : ℕ) : ℝ) := by
    unfold srHDef; rw [if_neg (by omega)]; rfl
  have hyW_ge : P.y ≤ ((P.r1 + c : ℕ) - P.b) / (P.D * P.b) := by
    dsimp only [H4Prm.y]; refine div_le_div_of_nonneg_right ?_ (mul_nonneg (le_of_lt hD0) (le_of_lt hb0))
    push_cast; linarith only [Nat.cast_nonneg (α := ℝ) c]
  have hHW_le_ec : srHDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c) ≤ ((P.e - c : ℕ) : ℝ) := by
    rw [hHW_eq]
    exact srHY_le_e (le_trans (le_of_lt hy0) hyW_ge) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hXW_le1 : xVDef P.d P.m (thDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c)) / P.dm1 ≤ 1 := by
    rw [div_le_one hdm10, hxW_eq, div_le_iff₀ hb0]
    have h1 : ((P.r1 + c : ℕ) : ℝ) + ((P.e - c : ℕ) : ℝ) ≤ P.dm1 * P.b := by
      have : (P.r1 + c) + (P.e - c) ≤ (P.d - 1) * (P.d - P.m) := by have := P.hr1e; omega
      exact_mod_cast this
    linarith only [hHW_le_ec, h1]
  have hθW_le1 : thDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c) ≤ 1 := by
    have h1 : xVDef P.d P.m (thDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c)) ≤ P.dm1 :=
      (div_le_one hdm10).mp hXW_le1
    unfold xVDef at h1
    have hdm : P.dm1 = (P.d : ℝ) - 1 := by dsimp only [H4Prm.dm1]; rw [Nat.cast_sub (by have := P.hd; omega), Nat.cast_one]
    have hd1 : (0 : ℝ) < (P.d : ℝ) - 1 - (P.m : ℝ) := by
      rw [show (P.d : ℝ) - 1 - (P.m : ℝ) = ((P.d - 1 - P.m : ℕ) : ℝ) by
        rw [Nat.cast_sub (by have := P.hmd; omega), Nat.cast_sub (by have := P.hd; omega), Nat.cast_one]]
      exact hb10
    nlinarith only [h1, hdm, hd1]
  have hdmu_le_dm1 : dmuRaw P c ≤ P.dm1 := by
    unfold dmuRaw H4Prm.H0
    rw [hHW_eq, hH0_eq]
    have hanti := srHY_antitone (le_of_lt hy0) hyW_ge (Nat.cast_nonneg (P.r0 + P.d - 2 - c)) (Nat.cast_nonneg (P.e - c))
    have he_le : ((P.e - c : ℕ) : ℝ) ≤ (P.e : ℝ) := by exact_mod_cast (show P.e - c ≤ P.e by omega)
    have hmono := srHY_mono_r0_e (le_of_lt hy0) (Nat.cast_nonneg (P.r0 + P.d - 2 - c)) (le_refl (((P.r0 + P.d - 2 - c : ℕ) : ℝ))) (Nat.cast_nonneg (P.e - c)) he_le
    have hstep1 : srHY (((P.r1 + c : ℕ) - P.b) / (P.D * P.b)) ((P.r0 + P.d - 2 - c : ℕ) : ℝ) ((P.e - c : ℕ) : ℝ) ≤
        srHY P.y ((P.r0 + P.d - 2 - c : ℕ) : ℝ) (P.e : ℝ) := le_trans hanti hmono
    by_cases hcD : c ≤ P.d - 2
    · set r0W : ℝ := ((P.r0 + P.d - 2 - c : ℕ) : ℝ)
      have hr0W_eq : r0W = (P.r0 : ℝ) + (P.D - (c : ℝ)) := by
        dsimp only [r0W, H4Prm.D]
        have hnat : P.r0 + P.d - 2 - c = P.r0 + (P.d - 2 - c) := by have := P.hd; omega
        rw [hnat, Nat.cast_add, Nat.cast_sub hcD]
      have hA_diff : 5 * r0W / (5 + P.y) - P.A0 = 5 * (P.D - (c : ℝ)) / (5 + P.y) := by
        dsimp only [H4Prm.A0]; rw [hr0W_eq]; ring
      have hA_diff_le : 5 * r0W / (5 + P.y) - P.A0 ≤ P.D - (c : ℝ) := by
        rw [hA_diff, div_le_iff₀ (by linarith only [hy0])]
        have hcD_r : (c : ℝ) ≤ P.D := by exact_mod_cast hcD
        nlinarith only [hcD_r, hy0]
      have hA1_pos : 0 < P.A0 := hA0
      have he_pos : (0 : ℝ) < (P.e : ℝ) := Nat.cast_pos.mpr P.he
      have htan := srR_sub_le_tangent hA1_pos he_pos (le_of_lt (show 0 < 5 * r0W / (5 + P.y) by
        rw [hr0W_eq]; have : (c : ℝ) ≤ P.D := by exact_mod_cast hcD
        have : (0 : ℝ) < (P.r0 : ℝ) := Nat.cast_pos.mpr P.hr0; positivity)) (le_of_lt he_pos)
      have hd1 : dRdA P.A0 (P.e : ℝ) ≤ 1 := dRdA_le_one (le_of_lt hA1_pos) (le_of_lt he_pos) (by linarith only [hA1_pos, he_pos])
      have hd0 : 0 ≤ dRdA P.A0 (P.e : ℝ) := by unfold dRdA; positivity
      have hA_nn : 0 ≤ 5 * r0W / (5 + P.y) - P.A0 := by
        rw [hA_diff]
        have hcD_r : (c : ℝ) ≤ P.D := by exact_mod_cast hcD
        exact div_nonneg (by linarith only [hcD_r]) (by linarith only [hy0])
      have hsr_diff : srR (5 * r0W / (5 + P.y)) (P.e : ℝ) - srR P.A0 (P.e : ℝ) ≤ 5 * r0W / (5 + P.y) - P.A0 := by
        have : srR (5 * r0W / (5 + P.y)) (P.e : ℝ) - srR P.A0 (P.e : ℝ) ≤ dRdA P.A0 (P.e : ℝ) * (5 * r0W / (5 + P.y) - P.A0) := by
          linarith only [htan]
        nlinarith only [this, hd1, hA_nn]
      have hmin_diff : min (5 * r0W / (5 + P.y)) (P.e : ℝ) - min P.A0 (P.e : ℝ) ≤ 5 * r0W / (5 + P.y) - P.A0 := by
        rw [min_eq_left hA0_le_e]; linarith only [min_le_left (5 * r0W / (5 + P.y)) (P.e : ℝ)]
      have hβ0 : 0 ≤ 16 * P.y / (16 * P.y + 1) := div_nonneg (by linarith only [hy0]) (by linarith only [hy0])
      have hβ1 : 16 * P.y / (16 * P.y + 1) ≤ 1 := by rw [div_le_one (by linarith only [hy0])]; linarith only [hy0]
      have hhy_diff : srHY P.y r0W (P.e : ℝ) - srHY P.y (P.r0 : ℝ) (P.e : ℝ) ≤ 5 * r0W / (5 + P.y) - P.A0 := by
        dsimp only [srHY]; nlinarith only [hsr_diff, hmin_diff, hβ0, hβ1]
      linarith only [hstep1, hhy_diff, hA_diff_le, hdm1]
    · have hceq : c = P.d - 1 := by omega
      have hr0_le : ((P.r0 + P.d - 2 - c : ℕ) : ℝ) ≤ (P.r0 : ℝ) := by
        exact_mod_cast (show P.r0 + P.d - 2 - c ≤ P.r0 by omega)
      have hmono2 := srHY_mono_r0_e (le_of_lt hy0) (Nat.cast_nonneg _) hr0_le (Nat.cast_nonneg P.e) (le_refl (P.e : ℝ))
      have hcr : (c : ℝ) = P.dm1 := by dsimp only [H4Prm.dm1]; rw [hceq]
      linarith only [hstep1, hmono2, hcr]
  have hdmu_1mp : (1 - P.p) * dmuD P c ≤ 1 := by
    rw [h1mp]; unfold dmuD
    have heq : P.D / P.dm1 * (max 0 (dmuRaw P c) / P.D) = max 0 (dmuRaw P c) / P.dm1 := by
      field_simp [ne_of_gt hD0, ne_of_gt hdm10]
    rw [heq, div_le_one hdm10]
    exact max_le (le_of_lt hdm10) hdmu_le_dm1
  exact ⟨hμW_eq, hdiff, hmaxD, hmax_bX, hmaxθ, hdmu_1mp, hθW_le1, hXW_le1⟩
private lemma H4Primal_of_norm (P : H4Prm) {α : ℝ}
    (h : ∀ c : ℕ, c ≤ P.d - P.m → c ≤ P.d - 1 → c ≤ P.e →
      let θ0 := thDef P.d P.m P.r1 P.r0 P.e
      let θW := thDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c)
      let μ0 := P.b * xVDef P.d P.m θ0
      let μW := P.b * xVDef P.d P.m θW
      let x1 := xVDef P.d (P.m + 1) θ0
      let X1 := x1 / P.dm1
      let B1 := ∑ j ∈ Finset.Ico (P.m + 1) (P.d - 1), ↑(P.d - 1 - j) / (xVDef P.d j θ0 * (xVDef P.d j θ0 - 1))
      let P1 := ∏ j ∈ Finset.Ico (P.m + 1) (P.d - 1),
        xVDef P.d j (max θ0 θW) * (xVDef P.d j θ0 - 1) / (xVDef P.d j θ0 * (xVDef P.d j (max θ0 θW) - 1))
      let Mc := P.b1 * xVDef P.d (P.m + 2) θ0 *
        ∑ j ∈ Finset.Ico (P.m + 2) (P.d - 1), ↑(P.d - 1 - j) / (xVDef P.d j θ0 * (xVDef P.d j θ0 - 1))
      let exc_r := max 0 (max μ0 μW - P.b1 * x1 - 1) * B1 * P.dm1 / (P.b * P.b1 * P.b2)
      let Mc_r := Mc * P.dm1 / (P.b * P.b1 * P.b2)
      let M1 := exc_r + (P.w / X1 + (1 - P.p / X1) * Mc_r)
      let M2 := exc_r + (P.w / X1 + Mc_r)
      let T2 := ((P.r0 - P.H0) / (P.A0 * P.b)) * max 0 (μW - μ0) / (xVDef P.d P.m θ0 - 1)
      let T3 := (P.r0 / P.A0) * (max P.X0 (xVDef P.d P.m θW / P.dm1) * (1 - P1) / P.p)
      α * (P.b1 * P.b2) / (P.A0 * P.dm1) * M1 + (T2 + T3) ≤ P.H0A ∧
      α * (P.b1 * P.b2) / (P.A0 * P.dm1) * M2 + (T2 + T3) ≤ (1 + P.w) * P.H0A) :
    H4Primal P.d P.m P.r1 P.r0 P.e α := by
  have hB := P.basics
  have hb0 : 0 < P.b := by linarith only [hB.1]
  have hb10 : 0 < P.b1 := by dsimp only [H4Prm.b1]; linarith [hB.1]
  have hb20 : 0 < P.b2 := by dsimp only [H4Prm.b2]; linarith [hB.1]
  have hdm10 := hB.2.2.2.1; have hA0 := hB.2.2.2.2.1
  have hA0b : 0 < P.A0 * P.b := mul_pos hA0 hb0
  have hb1_cast : ((P.d - (P.m + 1) : ℕ) : ℝ) = P.b1 := by
    dsimp only [H4Prm.b1, H4Prm.b]
    rw [show P.d - (P.m + 1) = P.d - P.m - 1 by have := P.hmd; omega, Nat.cast_sub (by have := P.hmd; omega), Nat.cast_one]
  have hb2_cast : ((P.d - 1 - (P.m + 1) : ℕ) : ℝ) = P.b2 := by
    dsimp only [H4Prm.b2, H4Prm.b]
    rw [show P.d - 1 - (P.m + 1) = P.d - P.m - 2 by have := P.hmd; omega, Nat.cast_sub (by have := P.hmd; omega), Nat.cast_ofNat]
  unfold H4Primal; intro c ⟨hc_b, hc_dm1, hc_e⟩
  have ⟨h1, h2⟩ := h c hc_b hc_dm1 hc_e
  dsimp only at h1 h2 ⊢
  set θ0 := thDef P.d P.m P.r1 P.r0 P.e
  set θW := thDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c)
  set μ0 := P.b * xVDef P.d P.m θ0
  set μW := P.b * xVDef P.d P.m θW
  set x1 := xVDef P.d (P.m + 1) θ0
  set X1 := x1 / P.dm1
  set B1 := ∑ j ∈ Finset.Ico (P.m + 1) (P.d - 1), ↑(P.d - 1 - j) / (xVDef P.d j θ0 * (xVDef P.d j θ0 - 1))
  set P1 := ∏ j ∈ Finset.Ico (P.m + 1) (P.d - 1),
    xVDef P.d j (max θ0 θW) * (xVDef P.d j θ0 - 1) / (xVDef P.d j θ0 * (xVDef P.d j (max θ0 θW) - 1))
  set Mc := P.b1 * xVDef P.d (P.m + 2) θ0 *
    ∑ j ∈ Finset.Ico (P.m + 2) (P.d - 1), ↑(P.d - 1 - j) / (xVDef P.d j θ0 * (xVDef P.d j θ0 - 1))
  have hx0_gt1 := P.x0_identities.2.2.2.2.2.2.2.2.1
  have hθ0_le1 := P.x0_identities.2.2.2.2.2.2.2.2.2.2.1
  have hx1_pos : 0 < x1 := by
    have : xVDef P.d P.m θ0 ≤ x1 := by
      dsimp only [x1, xVDef]; push_cast; linarith
    linarith
  have hX1_pos : 0 < X1 := div_pos hx1_pos hdm10
  have h1px1 : 1 - P.p / X1 = 1 - 1 / x1 := by
    dsimp only [H4Prm.p, X1]; field_simp [ne_of_gt hdm10, ne_of_gt hx1_pos]
  have hA0ne : P.A0 ≠ 0 := ne_of_gt hA0
  have hM1_eq : (P.A0 * P.b) * (α * (P.b1 * P.b2) / (P.A0 * P.dm1) *
      (max 0 (max μ0 μW - P.b1 * x1 - 1) * B1 * P.dm1 / (P.b * P.b1 * P.b2) +
        (P.w / X1 + (1 - P.p / X1) * (Mc * P.dm1 / (P.b * P.b1 * P.b2))))) =
      α * ((max 0 (max μ0 μW - P.b1 * x1 - 1) * B1 + P.b1 * P.b2 / x1) + (1 - 1 / x1) * Mc) := by
    rw [h1px1]; dsimp only [H4Prm.w, X1]
    revert hA0ne; generalize P.A0 = A0; intro hA0ne
    field_simp [ne_of_gt hb0, ne_of_gt hb10, ne_of_gt hb20, ne_of_gt hdm10, hA0ne, ne_of_gt hx1_pos]; ring
  have hM2_eq : (P.A0 * P.b) * (α * (P.b1 * P.b2) / (P.A0 * P.dm1) *
      (max 0 (max μ0 μW - P.b1 * x1 - 1) * B1 * P.dm1 / (P.b * P.b1 * P.b2) +
        (P.w / X1 + Mc * P.dm1 / (P.b * P.b1 * P.b2)))) =
      α * ((max 0 (max μ0 μW - P.b1 * x1 - 1) * B1 + P.b1 * P.b2 / x1) + Mc) := by
    dsimp only [H4Prm.w, X1]
    revert hA0ne; generalize P.A0 = A0; intro hA0ne
    field_simp [ne_of_gt hb0, ne_of_gt hb10, ne_of_gt hb20, ne_of_gt hdm10, hA0ne, ne_of_gt hx1_pos]; ring
  have hmax_mu : P.b * P.dm1 * max P.X0 (xVDef P.d P.m θW / P.dm1) = max μ0 μW := by
    dsimp only [H4Prm.X0, μ0, μW]
    rw [← max_div_of_nonneg _ _ (le_of_lt hdm10)]
    have hmul : P.b * max (xVDef P.d P.m θ0) (xVDef P.d P.m θW) = max (P.b * xVDef P.d P.m θ0) (P.b * xVDef P.d P.m θW) := by
      rcases le_total (xVDef P.d P.m θ0) (xVDef P.d P.m θW) with h | h
      · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h (le_of_lt hb0))]
      · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h (le_of_lt hb0))]
    rw [← hmul]; field_simp [ne_of_gt hdm10]; ring
  have hT3_eq : (P.A0 * P.b) * ((P.r0 / P.A0) * (max P.X0 (xVDef P.d P.m θW / P.dm1) * (1 - P1) / P.p)) =
      (P.r0 : ℝ) * max μ0 μW * (1 - P1) := by
    dsimp only [H4Prm.p]
    have h1 : (P.A0 * P.b) * ((P.r0 / P.A0) * (max P.X0 (xVDef P.d P.m θW / P.dm1) * (1 - P1) / (1 / P.dm1))) =
        (P.r0 : ℝ) * (P.b * P.dm1 * max P.X0 (xVDef P.d P.m θW / P.dm1)) * (1 - P1) := by
      revert hA0ne; generalize P.A0 = A0; intro hA0ne
      field_simp [hA0ne, ne_of_gt hdm10]
    rw [h1, hmax_mu]
  have hT2_eq : (P.A0 * P.b) * (((P.r0 - P.H0) / (P.A0 * P.b)) * max 0 (μW - μ0) / (xVDef P.d P.m θ0 - 1)) =
      ((P.r0 : ℝ) - P.H0) * max 0 (μW - μ0) / (xVDef P.d P.m θ0 - 1) := by
    have hxne : xVDef P.d P.m θ0 - 1 ≠ 0 := by linarith only [hx0_gt1]
    revert hA0ne; generalize P.A0 = A0; intro hA0ne
    field_simp [hA0ne, ne_of_gt hb0, hxne]
  have hH0A_eq : (P.A0 * P.b) * P.H0A = P.H0 * P.b := by
    dsimp only [H4Prm.H0A]
    revert hA0ne; generalize P.A0 = A0; intro hA0ne
    field_simp [hA0ne]
  have h1w_eq : (P.A0 * P.b) * ((1 + P.w) * P.H0A) = P.H0 + P.H0 * P.b := by
    dsimp only [H4Prm.w, H4Prm.H0A]
    revert hA0ne; generalize P.A0 = A0; intro hA0ne
    field_simp [hA0ne, ne_of_gt hb0]; ring
  have hm1 : (P.A0 * P.b) * (α * (P.b1 * P.b2) / (P.A0 * P.dm1) *
      (max 0 (max μ0 μW - P.b1 * x1 - 1) * B1 * P.dm1 / (P.b * P.b1 * P.b2) +
        (P.w / X1 + (1 - P.p / X1) * (Mc * P.dm1 / (P.b * P.b1 * P.b2)))) +
      (((P.r0 - P.H0) / (P.A0 * P.b)) * max 0 (μW - μ0) / (xVDef P.d P.m θ0 - 1) +
        (P.r0 / P.A0) * (max P.X0 (xVDef P.d P.m θW / P.dm1) * (1 - P1) / P.p))) ≤ (P.A0 * P.b) * P.H0A :=
    mul_le_mul_of_nonneg_left h1 (le_of_lt hA0b)
  have hm2 : (P.A0 * P.b) * (α * (P.b1 * P.b2) / (P.A0 * P.dm1) *
      (max 0 (max μ0 μW - P.b1 * x1 - 1) * B1 * P.dm1 / (P.b * P.b1 * P.b2) +
        (P.w / X1 + Mc * P.dm1 / (P.b * P.b1 * P.b2))) +
      (((P.r0 - P.H0) / (P.A0 * P.b)) * max 0 (μW - μ0) / (xVDef P.d P.m θ0 - 1) +
        (P.r0 / P.A0) * (max P.X0 (xVDef P.d P.m θW / P.dm1) * (1 - P1) / P.p))) ≤ (P.A0 * P.b) * ((1 + P.w) * P.H0A) :=
    mul_le_mul_of_nonneg_left h2 (le_of_lt hA0b)
  rw [mul_add, mul_add (P.A0 * P.b), hM1_eq, hT2_eq, hT3_eq, hH0A_eq] at hm1
  rw [mul_add, mul_add (P.A0 * P.b), hM2_eq, hT2_eq, hT3_eq, h1w_eq] at hm2
  rw [hb1_cast, hb2_cast]
  exact ⟨by linarith only [hm1], by linarith only [hm2]⟩
set_option maxHeartbeats 600000 in
private lemma T2_real_bound (P : H4Prm) {c : ℕ}
    (hc_b : c ≤ P.d - P.m) (hc_dm1 : c ≤ P.d - 1) (hc_e : c ≤ P.e)
    {wR yL yR qL qR H0A_lo dmuD_hi_box omR : Nat}
    (hwR : P.w ≤ toR wR) (hyL : toR yL ≤ P.y) (hyR : P.y ≤ toR yR)
    (hqL : toR qL ≤ P.q) (hqR : P.q ≤ toR qR) (hH0AL : toR H0A_lo ≤ P.H0A)
    (hdmu : dmuD P c ≤ toR dmuD_hi_box) :
    let θ0 := thDef P.d P.m P.r1 P.r0 P.e
    let θW := thDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c)
    let T2 := ((P.r0 - P.H0) / (P.A0 * P.b)) * max 0 (P.b * xVDef P.d P.m θW - P.b * xVDef P.d P.m θ0) / (xVDef P.d P.m θ0 - 1)
    let y_over_den := (fun y q => match y with | 0 => 0 | _ => match q with | 0 => 65536 | _ => nmin 65536 (fdivHi y (Nat.add y (fmulLo H0A_lo q)))) yR qL
    let fac_T2_y := fmulHi wR y_over_den
    let T2_c0 := fdivHi fac_T2_y 327680
    let T2_om_lin := fmulHi (fmulHi (fdivHi 1048576 (Nat.add (Nat.mul 16 yL) 65536)) fac_T2_y) dmuD_hi_box
    let yq_den := Nat.add yR (fmulLo H0A_lo qR)
    let T2_om_cap := (fun d => match d with | 0 => 0 | _ => fmulHi (fdivHi 2097152 (Nat.mul 5 (Nat.add (Nat.mul 16 yL) 65536))) (mulDivHi yR qR d)) yq_den
    let use_cap := nlt T2_om_cap (fmulLo T2_om_lin omR)
    let t2_c0_extra := match use_cap with | true => T2_om_cap | false => 0
    let Q_extra_om := match use_cap with | true => 0 | false => T2_om_lin
    0 ≤ T2 ∧ T2 ≤ toR T2_c0 * dmuD P c + toR t2_c0_extra + toR Q_extra_om * om4_v P.v := by
  have hB := P.basics; have hX := P.x0_identities; have hS := P.step_facts hc_b hc_dm1 hc_e
  have hb0 : 0 < P.b := by linarith only [hB.1]
  have hD0 := hB.2.1; have hdm10 := hB.2.2.2.1; have hA0 := hB.2.2.2.2.1
  have hv0 := hB.2.2.2.2.2.2.1; have hy0 := hB.2.2.2.2.2.2.2.2.1
  have h1mp := hB.2.2.2.2.2.2.2.2.2.2.1; have he_eq := hB.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hH0A_eq := hX.1; have hH0A_pos : 0 < P.H0A := lt_of_lt_of_le (by norm_num) hX.2.1
  have hg1 := hX.2.2.2.2.2.1; have hx0_gt1 := hX.2.2.2.2.2.2.2.2.1; have hr0A := hX.2.2.2.2.2.2.2.2.2.2.2
  have hq0 : 0 < P.q := div_pos hA0 (mul_pos hD0 hb0)
  have hw0 : 0 < P.w := div_pos one_pos hb0
  have hden_pos : 0 < P.y + P.q * P.H0A := by positivity
  have h16y : 0 < 16 * P.y + 1 := by linarith only [hy0]
  have hom_nn : 0 ≤ om4_v P.v := by unfold om4_v; positivity
  have hdmu_nn : 0 ≤ dmuD P c := div_nonneg (le_max_left _ _) (le_of_lt hD0)
  have hx0m1 : xVDef P.d P.m (thDef P.d P.m P.r1 P.r0 P.e) - 1 = P.D * (P.y + P.q * P.H0A) := by
    have h1 : P.X0 - P.p = (1 - P.p) * (P.y + P.q * P.H0A) := by
      have h1mp0 : 0 < 1 - P.p := by rw [h1mp]; positivity
      have := (div_eq_iff (ne_of_gt h1mp0)).mp hg1
      linarith only [this]
    rw [h1mp] at h1
    dsimp only [H4Prm.X0, H4Prm.p] at h1
    have h2 : (xVDef P.d P.m (thDef P.d P.m P.r1 P.r0 P.e) - 1) / P.dm1 = P.D / P.dm1 * (P.y + P.q * P.H0A) := by
      rw [sub_div]; exact h1
    have h3 : (xVDef P.d P.m (thDef P.d P.m P.r1 P.r0 P.e) - 1) / P.dm1 * P.dm1 = P.D / P.dm1 * (P.y + P.q * P.H0A) * P.dm1 :=
      congrArg (· * P.dm1) h2
    rw [div_mul_cancel₀ _ (ne_of_gt hdm10)] at h3
    have h4 : P.D / P.dm1 * (P.y + P.q * P.H0A) * P.dm1 = P.D * (P.y + P.q * P.H0A) := by
      rw [mul_right_comm, div_mul_cancel₀ _ (ne_of_gt hdm10)]
    exact h3.trans h4
  have hT2_eq : ((P.r0 - P.H0) / (P.A0 * P.b)) * max 0 (P.b * xVDef P.d P.m (thDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c)) -
        P.b * xVDef P.d P.m (thDef P.d P.m P.r1 P.r0 P.e)) / (xVDef P.d P.m (thDef P.d P.m P.r1 P.r0 P.e) - 1) =
      P.w * (P.y / (P.y + P.q * P.H0A)) * (1 / 5 + 16 / (16 * P.y + 1) * om4_v P.v) * dmuD P c := by
    rw [hS.2.2.1, hx0m1]
    have hnum : (P.r0 - P.H0) / P.A0 = P.y * (1 / 5 + 16 / (16 * P.y + 1) * om4_v P.v) := by
      have : (P.r0 - P.H0) / P.A0 = P.r0 / P.A0 - P.H0A := by dsimp only [H4Prm.H0A]; ring
      rw [this, hr0A, hH0A_eq]; dsimp only [H4Prm.β0]; ring
    have h1 : (P.r0 - P.H0) / (P.A0 * P.b) = P.w * ((P.r0 - P.H0) / P.A0) := by dsimp only [H4Prm.w]; ring
    rw [h1, hnum]; field_simp [ne_of_gt hD0, ne_of_gt hden_pos]
  have hT2_nn : 0 ≤ P.w * (P.y / (P.y + P.q * P.H0A)) * (1 / 5 + 16 / (16 * P.y + 1) * om4_v P.v) * dmuD P c := by
    positivity
  let y_over_den := (fun y q => match y with | 0 => 0 | _ => match q with | 0 => 65536 | _ => nmin 65536 (fdivHi y (Nat.add y (fmulLo H0A_lo q)))) yR qL
  let yq_den := Nat.add yR (fmulLo H0A_lo qR)
  let T2_om_cap := (fun d => match d with | 0 => 0 | _ => fmulHi (fdivHi 2097152 (Nat.mul 5 (Nat.add (Nat.mul 16 yL) 65536))) (mulDivHi yR qR d)) yq_den
  have hyR_pos : 0 < yR := by
    by_contra h0; push Not at h0
    have hy0' : yR = 0 := by omega
    rw [hy0', show toR 0 = 0 by norm_num [toR]] at hyR; linarith only [hy0, hyR]
  have hy_den : P.y / (P.y + P.q * P.H0A) ≤ toR y_over_den := by
    dsimp only [y_over_den]
    cases hyR_e : yR with
    | zero => rw [hyR_e] at hyR_pos; omega
    | succ yR' =>
      rw [hyR_e] at hyR
      cases hqL_e : qL with
      | zero =>
        change P.y / (P.y + P.q * P.H0A) ≤ toR 65536
        rw [show toR 65536 = 1 by norm_num [toR], div_le_one hden_pos]; nlinarith only [hq0, hH0A_pos]
      | succ qL' =>
        rw [hqL_e] at hqL
        change P.y / (P.y + P.q * P.H0A) ≤ toR (nmin 65536 (fdivHi (yR' + 1) (Nat.add (yR' + 1) (fmulLo H0A_lo (qL' + 1)))))
        rw [toR_nmin, show toR 65536 = 1 by norm_num [toR]]
        refine le_min (by rw [div_le_one hden_pos]; nlinarith only [hq0, hH0A_pos]) ?_
        have hmul : toR (fmulLo H0A_lo (qL' + 1)) ≤ P.q * P.H0A := by
          have := toR_fmulLo_le H0A_lo (qL' + 1)
          nlinarith only [this, hH0AL, hqL, toR_nonneg H0A_lo, toR_nonneg (qL' + 1)]
        have hmon : P.y / (P.y + P.q * P.H0A) ≤ toR (yR' + 1) / (toR (yR' + 1) + toR (fmulLo H0A_lo (qL' + 1))) := by
          have hd2 : 0 < toR (yR' + 1) + toR (fmulLo H0A_lo (qL' + 1)) := by
            linarith only [hy0, hyR, toR_nonneg (fmulLo H0A_lo (qL' + 1))]
          rw [div_le_div_iff₀ hden_pos hd2]
          have hmul_le := mul_le_mul hyR hmul (toR_nonneg _) (le_trans (le_of_lt hy0) hyR)
          linarith only [hmul_le]
        refine le_trans hmon ?_
        have hden_nat : 0 < Nat.add (yR' + 1) (fmulLo H0A_lo (qL' + 1)) := by
          change 0 < yR' + 1 + fmulLo H0A_lo (qL' + 1); omega
        have := toR_le_fdivHi (yR' + 1) (Nat.add (yR' + 1) (fmulLo H0A_lo (qL' + 1))) hden_nat
        rw [toR_add] at this; exact this
  have hfac : P.w * (P.y / (P.y + P.q * P.H0A)) ≤ toR (fmulHi wR y_over_den) :=
    fmulHi_s (le_of_lt hw0) (div_nonneg (le_of_lt hy0) (le_of_lt hden_pos)) hwR hy_den
  have hT2c0 : P.w * (P.y / (P.y + P.q * P.H0A)) * (1 / 5) ≤ toR (fdivHi (fmulHi wR y_over_den) 327680) := by
    rw [show P.w * (P.y / (P.y + P.q * P.H0A)) * (1 / 5) = (P.w * (P.y / (P.y + P.q * P.H0A))) / 5 by ring]
    exact fdivHi_sound (by positivity) hfac (by norm_num [toR]) (by norm_num)
  have h16_bound : 16 / (16 * P.y + 1) ≤ toR (fdivHi 1048576 (Nat.add (Nat.mul 16 yL) 65536)) := by
    refine fdivHi_sound (by norm_num) (by norm_num [toR]) ?_ (by change 0 < 16 * yL + 65536; omega)
    rw [toR_add, toR_mul_nat, show toR 65536 = 1 by norm_num [toR]]; push_cast; linarith
  have hom_lin_le : P.w * (P.y / (P.y + P.q * P.H0A)) * (16 / (16 * P.y + 1)) * dmuD P c ≤
      toR (fmulHi (fmulHi (fdivHi 1048576 (Nat.add (Nat.mul 16 yL) 65536)) (fmulHi wR y_over_den)) dmuD_hi_box) := by
    have h1 : (16 / (16 * P.y + 1)) * (P.w * (P.y / (P.y + P.q * P.H0A))) ≤
        toR (fmulHi (fdivHi 1048576 (Nat.add (Nat.mul 16 yL) 65536)) (fmulHi wR y_over_den)) :=
      fmulHi_s (by positivity) (by positivity) h16_bound hfac
    have h2 := fmulHi_s (by positivity) hdmu_nn h1 hdmu
    linarith only [h2, show P.w * (P.y / (P.y + P.q * P.H0A)) * (16 / (16 * P.y + 1)) * dmuD P c =
      (16 / (16 * P.y + 1)) * (P.w * (P.y / (P.y + P.q * P.H0A))) * dmuD P c by ring]
  have hom_cap_le : P.w * (P.y / (P.y + P.q * P.H0A)) * (16 / (16 * P.y + 1) * om4_v P.v) * dmuD P c ≤ toR T2_om_cap := by
    dsimp only [T2_om_cap, yq_den]
    have hdmu_e : P.w * dmuD P c ≤ P.q / P.v := by
      have hraw : dmuRaw P c ≤ (P.e : ℝ) := by
        unfold dmuRaw H4Prm.H0
        have hr1c : P.d - P.m < P.r1 + c := by have := P.hr1; omega
        have hHW_eq : srHDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c) =
            srHY (((P.r1 + c : ℕ) - P.b) / (P.D * P.b)) ((P.r0 + P.d - 2 - c : ℕ) : ℝ) ((P.e - c : ℕ) : ℝ) := by
          unfold srHDef; rw [if_neg (by omega)]; rfl
        have hyW0 : 0 ≤ ((P.r1 + c : ℕ) - P.b) / (P.D * P.b) := by
          have : P.b < ((P.r1 + c : ℕ) : ℝ) := by exact_mod_cast hr1c
          exact div_nonneg (by linarith) (mul_nonneg (le_of_lt hD0) (le_of_lt hb0))
        have hle := srHY_le_e hyW0 (Nat.cast_nonneg (P.r0 + P.d - 2 - c)) (Nat.cast_nonneg (P.e - c))
        rw [← hHW_eq] at hle
        have hH0_nn : 0 ≤ P.H0 := by
          have := (H4_base_facts P.d P.m P.r1 P.r0 P.e P.hd P.hm P.hmd P.hr1 P.hr0 P.he P.hr1e P.hH4).2.2.2.2.2.1
          exact this
        have hce : (c : ℝ) + ((P.e - c : ℕ) : ℝ) = (P.e : ℝ) := by
          rw [Nat.cast_sub hc_e]; ring
        linarith
      have hdm : dmuD P c ≤ (P.e : ℝ) / P.D := by
        unfold dmuD; exact div_le_div_of_nonneg_right (max_le (Nat.cast_nonneg _) hraw) (le_of_lt hD0)
      have hmul := mul_le_mul_of_nonneg_left hdm (le_of_lt hw0)
      have hrew : P.w * ((P.e : ℝ) / P.D) = P.q / P.v := by
        rw [← he_eq]; dsimp only [H4Prm.w]; ring
      linarith
    have homv : om4_v P.v / P.v ≤ 2 / 5 := (div_le_iff₀ hv0).mpr (om4_v_div_v_le (le_of_lt hv0))
    have hstep1 : P.w * (P.y / (P.y + P.q * P.H0A)) * (16 / (16 * P.y + 1) * om4_v P.v) * dmuD P c ≤
        (32 / (5 * (16 * P.y + 1))) * (P.y * P.q / (P.y + P.q * P.H0A)) := by
      have hrew : P.w * (P.y / (P.y + P.q * P.H0A)) * (16 / (16 * P.y + 1) * om4_v P.v) * dmuD P c =
          (16 / (16 * P.y + 1)) * (P.y / (P.y + P.q * P.H0A)) * om4_v P.v * (P.w * dmuD P c) := by ring
      rw [hrew]
      have h1 : (16 / (16 * P.y + 1)) * (P.y / (P.y + P.q * P.H0A)) * om4_v P.v * (P.w * dmuD P c) ≤
          (16 / (16 * P.y + 1)) * (P.y / (P.y + P.q * P.H0A)) * om4_v P.v * (P.q / P.v) := by
        exact mul_le_mul_of_nonneg_left hdmu_e (by positivity)
      have h2 : (16 / (16 * P.y + 1)) * (P.y / (P.y + P.q * P.H0A)) * om4_v P.v * (P.q / P.v) =
          (16 / (16 * P.y + 1)) * (P.y * P.q / (P.y + P.q * P.H0A)) * (om4_v P.v / P.v) := by ring
      rw [h2] at h1
      have h3 := mul_le_mul_of_nonneg_left homv (show 0 ≤ (16 / (16 * P.y + 1)) * (P.y * P.q / (P.y + P.q * P.H0A)) by positivity)
      have halg : (16 / (16 * P.y + 1)) * (P.y * P.q / (P.y + P.q * P.H0A)) * (2 / 5) =
          (32 / (5 * (16 * P.y + 1))) * (P.y * P.q / (P.y + P.q * P.H0A)) := by
        rw [mul_right_comm, div_mul_div_comm, mul_comm (16 * P.y + 1) 5]; norm_num
      linarith only [h1, h3, halg]
    have hyq_pos : 0 < Nat.add yR (fmulLo H0A_lo qR) := by change 0 < yR + fmulLo H0A_lo qR; omega
    obtain ⟨d', hyqd⟩ : ∃ d', Nat.add yR (fmulLo H0A_lo qR) = d' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hcap_rw : ∀ (f : Nat → Nat) (x : Nat), x = d' + 1 →
        (match x with | 0 => 0 | _ => f x) = f (d' + 1) := by
      intro f x hx; subst hx; rfl
    rw [hcap_rw (fun d => fmulHi (fdivHi 2097152 (Nat.mul 5 (Nat.add (Nat.mul 16 yL) 65536))) (mulDivHi yR qR d)) (Nat.add yR (fmulLo H0A_lo qR)) hyqd]
    ·
      have hfac1 : 32 / (5 * (16 * P.y + 1)) ≤ toR (fdivHi 2097152 (Nat.mul 5 (Nat.add (Nat.mul 16 yL) 65536))) := by
        refine fdivHi_sound (by norm_num) (by norm_num [toR]) ?_ (by change 0 < 5 * (16 * yL + 65536); omega)
        rw [toR_mul_nat, toR_add, toR_mul_nat, show toR 65536 = 1 by norm_num [toR]]; push_cast; linarith only [hyL]
      have hfac2 : P.y * P.q / (P.y + P.q * P.H0A) ≤ toR (mulDivHi yR qR (d' + 1)) := by
        have hden_r : toR (d' + 1) = toR yR + toR (fmulLo H0A_lo qR) := by rw [← hyqd, toR_add]
        have hden_pos' : 0 < toR (d' + 1) := by rw [hden_r]; linarith only [hy0, hyR, toR_nonneg (fmulLo H0A_lo qR)]
        have hmul_lo : toR (fmulLo H0A_lo qR) ≤ P.H0A * toR qR :=
          le_trans (toR_fmulLo_le H0A_lo qR) (mul_le_mul_of_nonneg_right hH0AL (toR_nonneg qR))
        have hstep_yq : P.y * P.q / (P.y + P.q * P.H0A) ≤ toR yR * toR qR / toR (d' + 1) := by
          rw [div_le_div_iff₀ hden_pos hden_pos', hden_r]
          have h0 : P.y * P.q * toR yR ≤ toR yR * toR qR * P.y := by
            have := mul_le_mul_of_nonneg_right hqR (mul_nonneg (le_of_lt hy0) (toR_nonneg yR))
            linarith only [this, show P.q * (P.y * toR yR) = P.y * P.q * toR yR by ring, show toR qR * (P.y * toR yR) = toR yR * toR qR * P.y by ring]
          have h1 : P.y * P.q * toR (fmulLo H0A_lo qR) ≤ toR yR * toR qR * (P.q * P.H0A) := by
            calc P.y * P.q * toR (fmulLo H0A_lo qR)
                ≤ P.y * P.q * (P.H0A * toR qR) := mul_le_mul_of_nonneg_left hmul_lo (by positivity)
              _ = P.y * (P.q * P.H0A * toR qR) := by ring
              _ ≤ toR yR * (P.q * P.H0A * toR qR) := mul_le_mul_of_nonneg_right hyR (mul_nonneg (mul_nonneg (le_of_lt hq0) (le_of_lt hH0A_pos)) (toR_nonneg qR))
              _ = toR yR * toR qR * (P.q * P.H0A) := by ring
          linarith only [h0, h1]
        exact le_trans hstep_yq (toR_le_mulDivHi yR qR (d' + 1) (Nat.succ_pos d'))
      exact le_trans hstep1 (fmulHi_s (by positivity) (by positivity) hfac1 hfac2)
  dsimp only
  rw [hT2_eq]; refine ⟨hT2_nn, ?_⟩
  have hsplit : P.w * (P.y / (P.y + P.q * P.H0A)) * (1 / 5 + 16 / (16 * P.y + 1) * om4_v P.v) * dmuD P c =
      P.w * (P.y / (P.y + P.q * P.H0A)) * (1 / 5) * dmuD P c +
      P.w * (P.y / (P.y + P.q * P.H0A)) * (16 / (16 * P.y + 1) * om4_v P.v) * dmuD P c := by ring
  rw [hsplit]
  have hc0_mul := mul_le_mul_of_nonneg_right hT2c0 hdmu_nn
  have hbool : ∀ (b : Bool) (lhs : ℝ),
      lhs ≤ toR (fdivHi (fmulHi wR y_over_den) 327680) * dmuD P c +
        toR (fmulHi (fmulHi (fdivHi 1048576 (Nat.add (Nat.mul 16 yL) 65536)) (fmulHi wR y_over_den)) dmuD_hi_box) * om4_v P.v →
      lhs ≤ toR (fdivHi (fmulHi wR y_over_den) 327680) * dmuD P c + toR T2_om_cap →
      lhs ≤ toR (fdivHi (fmulHi wR y_over_den) 327680) * dmuD P c +
        toR (match b with | true => T2_om_cap | false => 0) +
        toR (match b with | true => 0 | false => fmulHi (fmulHi (fdivHi 1048576 (Nat.add (Nat.mul 16 yL) 65536)) (fmulHi wR y_over_den)) dmuD_hi_box) * om4_v P.v := by
    intro b lhs hlin hcap; cases b
    · dsimp only; rw [show toR 0 = 0 by norm_num [toR], add_zero]; exact hlin
    · dsimp only; rw [show toR 0 = 0 by norm_num [toR], zero_mul, add_zero]; exact hcap
  refine hbool _ _ ?_ ?_
  · have hom_mul := mul_le_mul_of_nonneg_right hom_lin_le hom_nn
    have hrew : P.w * (P.y / (P.y + P.q * P.H0A)) * (16 / (16 * P.y + 1) * om4_v P.v) * dmuD P c =
        P.w * (P.y / (P.y + P.q * P.H0A)) * (16 / (16 * P.y + 1)) * dmuD P c * om4_v P.v := by ring
    rw [hrew]; exact add_le_add hc0_mul hom_mul
  · exact add_le_add hc0_mul hom_cap_le
private lemma T3_t3m0_bound (P : H4Prm) {c : ℕ}
    (hc_b : c ≤ P.d - P.m) (hc_dm1 : c ≤ P.d - 1) (hc_e : c ≤ P.e) :
    let θ0 := thDef P.d P.m P.r1 P.r0 P.e
    let θW := thDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c)
    let P1 := ∏ j ∈ Finset.Ico (P.m + 1) (P.d - 1),
      xVDef P.d j (max θ0 θW) * (xVDef P.d j θ0 - 1) / (xVDef P.d j θ0 * (xVDef P.d j (max θ0 θW) - 1))
    let B1 := ∑ j ∈ Finset.Ico (P.m + 1) (P.d - 1), ↑(P.d - 1 - j) / (xVDef P.d j θ0 * (xVDef P.d j θ0 - 1))
    let T3 := (P.r0 / P.A0) * (max P.X0 (xVDef P.d P.m θW / P.dm1) * (1 - P1) / P.p)
    0 ≤ T3 ∧
    T3 ≤ (P.r0 / P.A0) * (1 - P.w) * (1 - P.p) * (max P.X0 (xVDef P.d P.m θW / P.dm1) * ((P.dm1 / P.b1) ^ 2 * B1)) * dmuD P c := by
  have hB := P.basics; have hX := P.x0_identities; have hS := P.step_facts hc_b hc_dm1 hc_e
  have hb0 : 0 < P.b := by linarith only [hB.1]
  have hb10 : 0 < P.b1 := by dsimp only [H4Prm.b1]; linarith [hB.1]
  have hD0 := hB.2.1; have hdm10 := hB.2.2.2.1; have hA0 := hB.2.2.2.2.1
  have hr0 : (0 : ℝ) < (P.r0 : ℝ) := Nat.cast_pos.mpr P.hr0
  have hx0_gt1 := hX.2.2.2.2.2.2.2.2.1; have hθ0_le1 := hX.2.2.2.2.2.2.2.2.2.2.1
  have hθW_le1 := hS.2.2.2.2.2.2.1
  set θ0 := thDef P.d P.m P.r1 P.r0 P.e
  set θW := thDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c)
  set θM := max θ0 θW
  have hθ0M : θ0 ≤ θM := le_max_left _ _
  have hθM1 : θM ≤ 1 := max_le hθ0_le1 hθW_le1
  have hfac : ∀ j ∈ Finset.Ico (P.m + 1) (P.d - 1),
      0 ≤ xVDef P.d j θM * (xVDef P.d j θ0 - 1) / (xVDef P.d j θ0 * (xVDef P.d j θM - 1)) ∧
      xVDef P.d j θM * (xVDef P.d j θ0 - 1) / (xVDef P.d j θ0 * (xVDef P.d j θM - 1)) ≤ 1 ∧
      1 - xVDef P.d j θM * (xVDef P.d j θ0 - 1) / (xVDef P.d j θ0 * (xVDef P.d j θM - 1)) ≤
        ((P.d - 1 - j : ℕ) : ℝ) * (θM - θ0) / (xVDef P.d j θ0 * (xVDef P.d j θ0 - 1)) := by
    intro j hj; simp only [Finset.mem_Ico] at hj
    have hcoeff : (P.d : ℝ) - 1 - (j : ℝ) = ((P.d - 1 - j : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by have := P.hd; omega), Nat.cast_one]
    have hxj0_gt1 : 1 < xVDef P.d j θ0 := by
      have : xVDef P.d P.m θ0 ≤ xVDef P.d j θ0 := by
        unfold xVDef; have : (P.m : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (by omega); nlinarith only [hθ0_le1, this]
      linarith only [hx0_gt1, this]
    have hxj_le : xVDef P.d j θ0 ≤ xVDef P.d j θM := by
      unfold xVDef; rw [hcoeff]; nlinarith only [hθ0M, Nat.cast_nonneg (α := ℝ) (P.d - 1 - j)]
    have hxjM_gt1 : 1 < xVDef P.d j θM := lt_of_lt_of_le hxj0_gt1 hxj_le
    have hdiff : xVDef P.d j θM - xVDef P.d j θ0 = ((P.d - 1 - j : ℕ) : ℝ) * (θM - θ0) := by
      unfold xVDef; rw [hcoeff]; ring
    have heq : 1 - xVDef P.d j θM * (xVDef P.d j θ0 - 1) / (xVDef P.d j θ0 * (xVDef P.d j θM - 1)) =
        (xVDef P.d j θM - xVDef P.d j θ0) / (xVDef P.d j θ0 * (xVDef P.d j θM - 1)) := by
      field_simp [show xVDef P.d j θ0 ≠ 0 by linarith only [hxj0_gt1], show xVDef P.d j θM - 1 ≠ 0 by linarith only [hxjM_gt1]]; ring
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]; nlinarith only [hxj0_gt1, hxj_le]
    · rw [heq, hdiff]
      exact div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hθ0M))
        (by positivity) (by nlinarith only [hxj0_gt1, hxj_le])
  have hP1_le1 : ∏ j ∈ Finset.Ico (P.m + 1) (P.d - 1),
      xVDef P.d j θM * (xVDef P.d j θ0 - 1) / (xVDef P.d j θ0 * (xVDef P.d j θM - 1)) ≤ 1 :=
    Finset.prod_le_one (fun j hj => (hfac j hj).1) (fun j hj => (hfac j hj).2.1)
  have hbern : ∀ (s : Finset ℕ) (f : ℕ → ℝ), (∀ j ∈ s, 0 ≤ f j ∧ f j ≤ 1) →
      1 - ∏ j ∈ s, f j ≤ ∑ j ∈ s, (1 - f j) := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hfa := hf a (Finset.mem_insert_self a s)
      have hfs : ∀ j ∈ s, 0 ≤ f j ∧ f j ≤ 1 := fun j hj => hf j (Finset.mem_insert_of_mem hj)
      have hih := ih hfs
      have hp0 : 0 ≤ ∏ j ∈ s, f j := Finset.prod_nonneg (fun j hj => (hfs j hj).1)
      have hp1 : ∏ j ∈ s, f j ≤ 1 := Finset.prod_le_one (fun j hj => (hfs j hj).1) (fun j hj => (hfs j hj).2)
      nlinarith only [hfa.1, hfa.2, hih, hp0, hp1]
  have h1mP1 : 1 - ∏ j ∈ Finset.Ico (P.m + 1) (P.d - 1),
      xVDef P.d j θM * (xVDef P.d j θ0 - 1) / (xVDef P.d j θ0 * (xVDef P.d j θM - 1)) ≤
      (θM - θ0) * ∑ j ∈ Finset.Ico (P.m + 1) (P.d - 1), ↑(P.d - 1 - j) / (xVDef P.d j θ0 * (xVDef P.d j θ0 - 1)) := by
    have h1 := hbern (Finset.Ico (P.m + 1) (P.d - 1)) _ (fun j hj => ⟨(hfac j hj).1, (hfac j hj).2.1⟩)
    have h2 : ∑ j ∈ Finset.Ico (P.m + 1) (P.d - 1),
        (1 - xVDef P.d j θM * (xVDef P.d j θ0 - 1) / (xVDef P.d j θ0 * (xVDef P.d j θM - 1))) ≤
        ∑ j ∈ Finset.Ico (P.m + 1) (P.d - 1),
          ((P.d - 1 - j : ℕ) : ℝ) * (θM - θ0) / (xVDef P.d j θ0 * (xVDef P.d j θ0 - 1)) :=
      Finset.sum_le_sum (fun j hj => (hfac j hj).2.2)
    have h3 : ∑ j ∈ Finset.Ico (P.m + 1) (P.d - 1),
        ((P.d - 1 - j : ℕ) : ℝ) * (θM - θ0) / (xVDef P.d j θ0 * (xVDef P.d j θ0 - 1)) =
        (θM - θ0) * ∑ j ∈ Finset.Ico (P.m + 1) (P.d - 1),
          ((P.d - 1 - j : ℕ) : ℝ) / (xVDef P.d j θ0 * (xVDef P.d j θ0 - 1)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
    linarith only [h1, h2, h3]
  have hθ_diff : θM - θ0 = (1 - P.w) * (1 - P.p) * (P.dm1 / P.b1 ^ 2) * dmuD P c := by
    have hstep := hS.2.2.2.2.1
    have hxv : xVDef P.d P.m θM - xVDef P.d P.m θ0 = P.b1 * (θM - θ0) := by
      unfold xVDef H4Prm.b1 H4Prm.b
      rw [Nat.cast_sub (by have := P.hmd; omega)]; ring
    have h1 : P.b * (xVDef P.d P.m θM / P.dm1 - P.X0) = P.b * P.b1 / P.dm1 * (θM - θ0) := by
      dsimp only [H4Prm.X0]; rw [← sub_div, hxv]; ring
    rw [h1] at hstep
    have h1mw : 1 - P.w = P.b1 / P.b := by dsimp only [H4Prm.w, H4Prm.b1]; field_simp [ne_of_gt hb0]
    rw [h1mw]
    have h2 : θM - θ0 = (1 - P.p) * dmuD P c * (P.dm1 / (P.b * P.b1)) := by
      rw [← hstep]; field_simp [ne_of_gt hb0, ne_of_gt hb10, ne_of_gt hdm10]
    rw [h2]; field_simp [ne_of_gt hb0, ne_of_gt hb10, ne_of_gt hdm10]
  have hX0_pos : 0 < P.X0 := div_pos (by linarith only [hx0_gt1]) hdm10
  have hmaxX_nn : 0 ≤ max P.X0 (xVDef P.d P.m θW / P.dm1) := le_trans (le_of_lt hX0_pos) (le_max_left _ _)
  have hp_pos : 0 < P.p := div_pos one_pos hdm10
  refine ⟨by positivity, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left h1mP1 (show 0 ≤ (P.r0 / P.A0) * (max P.X0 (xVDef P.d P.m θW / P.dm1) / P.p) by positivity)
  have hlhs : (P.r0 / P.A0) * (max P.X0 (xVDef P.d P.m θW / P.dm1) / P.p) *
      (1 - ∏ j ∈ Finset.Ico (P.m + 1) (P.d - 1),
        xVDef P.d j θM * (xVDef P.d j θ0 - 1) / (xVDef P.d j θ0 * (xVDef P.d j θM - 1))) =
      (P.r0 / P.A0) * (max P.X0 (xVDef P.d P.m θW / P.dm1) *
        (1 - ∏ j ∈ Finset.Ico (P.m + 1) (P.d - 1),
          xVDef P.d j θM * (xVDef P.d j θ0 - 1) / (xVDef P.d j θ0 * (xVDef P.d j θM - 1))) / P.p) := by ring
  rw [hlhs, hθ_diff] at hmul
  have hrhs : (P.r0 / P.A0) * (max P.X0 (xVDef P.d P.m θW / P.dm1) / P.p) *
      ((1 - P.w) * (1 - P.p) * (P.dm1 / P.b1 ^ 2) * dmuD P c *
        ∑ j ∈ Finset.Ico (P.m + 1) (P.d - 1), ↑(P.d - 1 - j) / (xVDef P.d j θ0 * (xVDef P.d j θ0 - 1))) =
      (P.r0 / P.A0) * (1 - P.w) * (1 - P.p) *
        (max P.X0 (xVDef P.d P.m θW / P.dm1) * ((P.dm1 / P.b1) ^ 2 *
          ∑ j ∈ Finset.Ico (P.m + 1) (P.d - 1), ↑(P.d - 1 - j) / (xVDef P.d j θ0 * (xVDef P.d j θ0 - 1)))) * dmuD P c := by
    dsimp only [H4Prm.p]; field_simp [ne_of_gt hdm10, ne_of_gt hb10]
  linarith only [hmul, hrhs]
private lemma cand_nonneg_of_no_neg (P : H4Prm) {c0 c1 c2 c3 c4 c5 c6 c7 c8 aD b0_lo : Nat}
    (hc0 : 2 * aD ≤ c0) (hc1 : c1 = 0) (hc6 : c6 = 0) (hc7 : c7 = 0) (hc8 : c8 = 0)
    (hc3 : c3 ≤ 2 * fmulLo aD b0_lo) :
    0 ≤ CandEval P.v (Cand.mk c0 c1 c2 c3 c4 c5 c6 c7 c8) + 2 * toR aD * (toR b0_lo - P.β0) * om4_v P.v := by
  have hB := P.basics; have hX := P.x0_identities
  have hv0 := hB.2.2.2.2.2.2.1; have hom_nn : 0 ≤ om4_v P.v := by unfold om4_v; positivity
  have homd_nn : 0 ≤ omdA4_v P.v := by unfold omdA4_v; positivity
  have hH0A_nn : 0 ≤ P.H0A := le_trans (by norm_num) hX.2.1
  dsimp only [CandEval]
  rw [hc1, hc6, hc7, hc8, show toR 0 = 0 by norm_num [toR]]
  simp only [sub_zero, zero_mul]
  have h0 : 2 * toR aD ≤ toR c0 := by
    have : ((2 * aD : ℕ) : ℝ) ≤ (c0 : ℝ) := Nat.cast_le.mpr hc0
    unfold toR; push_cast at this; linarith only [this]
  have h3 : toR c3 ≤ 2 * (toR aD * toR b0_lo) := by
    have h1 : toR c3 ≤ 2 * toR (fmulLo aD b0_lo) := by
      have : (c3 : ℝ) ≤ ((2 * fmulLo aD b0_lo : ℕ) : ℝ) := Nat.cast_le.mpr hc3
      unfold toR; push_cast at this; linarith only [this]
    have h2 := toR_fmulLo_le aD b0_lo
    linarith only [h1, h2]
  have h2_nn : 0 ≤ toR c2 * om4_v P.v := mul_nonneg (toR_nonneg c2) hom_nn
  have h4_nn : 0 ≤ toR c4 * omdA4_v P.v := mul_nonneg (toR_nonneg c4) homd_nn
  have h5_nn : 0 ≤ toR c5 / P.v := div_nonneg (toR_nonneg c5) (le_of_lt hv0)
  have hH0A_term : 0 ≤ 2 * toR aD * (1 - P.β0 * om4_v P.v) := by
    rw [← hX.1]; exact mul_nonneg (mul_nonneg (by norm_num) (toR_nonneg aD)) hH0A_nn
  have halg1 : 2 * toR aD * (1 - P.β0 * om4_v P.v) = 2 * toR aD - 2 * toR aD * P.β0 * om4_v P.v := by ring
  have halg2 : 2 * toR aD * (toR b0_lo - P.β0) * om4_v P.v = 2 * toR aD * toR b0_lo * om4_v P.v - 2 * toR aD * P.β0 * om4_v P.v := by ring
  have h3' : toR c3 * om4_v P.v ≤ 2 * toR aD * toR b0_lo * om4_v P.v := by
    linarith only [mul_le_mul_of_nonneg_right h3 hom_nn,
      show 2 * (toR aD * toR b0_lo) * om4_v P.v = 2 * toR aD * toR b0_lo * om4_v P.v by ring]
  linarith only [h0, h3', h2_nn, h4_nn, h5_nn, hH0A_term, halg1, halg2]
private lemma t23_fast_sound (P : H4Prm) {qc1 lp1 ln1 hn1 Q_om b0_hi omR sl1 dmuD_hi aD_lo aD_hi : Nat}
    {T23 dmuD_v : ℝ}
    (hb0R : P.β0 ≤ toR b0_hi) (homR : om4_v P.v ≤ toR omR) (hdmu : dmuD_v ≤ toR dmuD_hi)
    (haDL : toR aD_lo ≤ P.aD) (haDR : P.aD ≤ toR aD_hi)
    (hT1 : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → P.aD = (1 - θ) * toR aD_lo + θ * toR aD_hi →
      T23 ≤ toR qc1 + toR Q_om * om4_v P.v + ((1 - θ) * (toR lp1 - toR ln1) + θ * (-toR hn1)) + toR sl1 * dmuD_v)
    (hle : Nat.ble (Nat.add (Nat.add qc1 lp1) (Nat.add (fmulHi (Nat.add Q_om b0_hi) omR) (fmulHi sl1 dmuD_hi))) 65536 = true) :
    T23 ≤ P.H0A := by
  have hX := P.x0_identities; have hB := P.basics
  have hv0 := hB.2.2.2.2.2.2.1; have hom_nn : 0 ≤ om4_v P.v := by unfold om4_v; positivity
  have hβ0_nn : 0 ≤ P.β0 := by dsimp only [H4Prm.β0]; have := hB.2.2.2.2.2.2.2.2.1; positivity
  set θ : ℝ := if toR aD_lo = toR aD_hi then 0 else (P.aD - toR aD_lo) / (toR aD_hi - toR aD_lo)
  have hθ0 : 0 ≤ θ := by
    dsimp only [θ]; split_ifs with h
    · exact le_refl 0
    · exact div_nonneg (by linarith) (sub_nonneg.mpr (le_trans haDL haDR))
  have hθ1 : θ ≤ 1 := by
    dsimp only [θ]; split_ifs with h
    · norm_num
    · exact (div_le_one (sub_pos.mpr (lt_of_le_of_ne (le_trans haDL haDR) h))).mpr (by linarith)
  have haD_θ : P.aD = (1 - θ) * toR aD_lo + θ * toR aD_hi := by
    dsimp only [θ]; split_ifs with h
    · linarith
    · field_simp [sub_ne_zero.mpr (Ne.symm h)]; ring
  have hT := hT1 θ hθ0 hθ1 haD_θ
  have hble : toR qc1 + toR lp1 + toR (fmulHi (Nat.add Q_om b0_hi) omR) + toR (fmulHi sl1 dmuD_hi) ≤ 1 := by
    have h := Nat.ble_eq.mp hle
    have hcast : ((Nat.add (Nat.add qc1 lp1) (Nat.add (fmulHi (Nat.add Q_om b0_hi) omR) (fmulHi sl1 dmuD_hi)) : ℕ) : ℝ) ≤ 65536 := by
      exact_mod_cast h
    have hdiv : toR (Nat.add (Nat.add qc1 lp1) (Nat.add (fmulHi (Nat.add Q_om b0_hi) omR) (fmulHi sl1 dmuD_hi))) ≤ 1 := by
      unfold toR; linarith
    simp only [toR_add] at hdiv; linarith
  have h1 : (1 - θ) * (toR lp1 - toR ln1) + θ * (-toR hn1) ≤ toR lp1 := by
    nlinarith only [hθ0, hθ1, toR_nonneg lp1, toR_nonneg ln1, toR_nonneg hn1]
  have h2 : (toR Q_om + P.β0) * om4_v P.v ≤ toR (fmulHi (Nat.add Q_om b0_hi) omR) := by
    have ha : toR Q_om + P.β0 ≤ toR (Nat.add Q_om b0_hi) := by rw [toR_add]; linarith only [hb0R]
    exact fmulHi_s (by linarith only [hβ0_nn, toR_nonneg Q_om]) hom_nn ha homR
  have h3 : toR sl1 * dmuD_v ≤ toR (fmulHi sl1 dmuD_hi) := by
    exact le_trans (mul_le_mul_of_nonneg_left hdmu (toR_nonneg sl1)) (toR_le_fmulHi sl1 dmuD_hi)
  rw [hX.1]; linarith only [hT, hble, h1, h2, h3]
private lemma m1_scoup_pt_le {w X1 exc M1 : ℝ}
    {wL exc_n C1_n Mc_n X1_hi sv : Nat}
    (hw0 : 0 ≤ w) (hwL : toR wL ≤ w) (hX1 : 0 < X1) (hX1_hi : X1 ≤ toR X1_hi)
    (hexc : exc ≤ toR exc_n) (hC1 : w / X1 ≤ toR C1_n)
    (hsMc_def : M1 ≤ exc + toR Mc_n + (w / X1) * (1 - toR sv * toR Mc_n)) :
    let sMc := fmulLo sv Mc_n
    let m1_s := Nat.add exc_n (match Nat.ble sMc 65536 with
      | true => Nat.add Mc_n (fmulHi C1_n (Nat.sub 65536 sMc))
      | false => Nat.sub Mc_n (fmulLo (fdivLo wL X1_hi) (Nat.sub sMc 65536)))
    M1 ≤ toR m1_s := by
  intro sMc m1_s
  have hsMc_le : toR sMc ≤ toR sv * toR Mc_n := toR_fmulLo_le sv Mc_n
  have hwX_nn : 0 ≤ w / X1 := div_nonneg hw0 (le_of_lt hX1)
  have hlo : toR (fdivLo wL X1_hi) ≤ w / X1 := fdivLo_sound hwL hX1 hX1_hi
  dsimp only [m1_s]; rw [toR_add]
  cases hbr : Nat.ble sMc 65536
  · have hgt : 65536 < sMc := (ble_eq_false_iff _ _).mp hbr
    have hsub1 : toR (Nat.sub sMc 65536) = toR sMc - 1 := by
      rw [toR_sub_eq (le_of_lt hgt), show toR 65536 = 1 by norm_num [toR]]
    have hprod_le : toR (fmulLo (fdivLo wL X1_hi) (Nat.sub sMc 65536)) ≤ (w / X1) * (toR sv * toR Mc_n - 1) := by
      have h1 : toR (fmulLo (fdivLo wL X1_hi) (Nat.sub sMc 65536)) ≤ toR (fdivLo wL X1_hi) * (toR sMc - 1) := by
        rw [← hsub1]; exact toR_fmulLo_le _ _
      have h2 : 0 ≤ toR sMc - 1 := by rw [← hsub1]; exact toR_nonneg _
      nlinarith only [h1, h2, hsMc_le, hlo, hwX_nn, toR_nonneg (fdivLo wL X1_hi)]
    have hsub_ge : toR Mc_n - toR (fmulLo (fdivLo wL X1_hi) (Nat.sub sMc 65536)) ≤
        toR (Nat.sub Mc_n (fmulLo (fdivLo wL X1_hi) (Nat.sub sMc 65536))) := by
      by_cases hle : fmulLo (fdivLo wL X1_hi) (Nat.sub sMc 65536) ≤ Mc_n
      · rw [toR_sub_eq hle]
      · have hzero : Nat.sub Mc_n (fmulLo (fdivLo wL X1_hi) (Nat.sub sMc 65536)) = 0 := Nat.sub_eq_zero_of_le (by omega)
        have hlt : toR Mc_n ≤ toR (fmulLo (fdivLo wL X1_hi) (Nat.sub sMc 65536)) := by
          unfold toR; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by norm_num)
        rw [hzero, show toR 0 = 0 by norm_num [toR]]; linarith only [hlt]
    linarith only [hexc, hsMc_def, hprod_le, hsub_ge]
  · have hle : sMc ≤ 65536 := Nat.ble_eq.mp hbr
    rw [toR_add]
    have hsub1 : toR (Nat.sub 65536 sMc) = 1 - toR sMc := by
      rw [toR_sub_eq hle, show toR 65536 = 1 by norm_num [toR]]
    have h1 : 1 - toR sv * toR Mc_n ≤ 1 - toR sMc := by linarith
    have h2 : (w / X1) * (1 - toR sv * toR Mc_n) ≤ toR C1_n * (1 - toR sMc) := by
      by_cases hneg : 0 ≤ 1 - toR sv * toR Mc_n
      · nlinarith
      · have : (w / X1) * (1 - toR sv * toR Mc_n) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hwX_nn (by linarith)
        have : 0 ≤ toR C1_n * (1 - toR sMc) := mul_nonneg (toR_nonneg C1_n) (by rw [← hsub1]; exact toR_nonneg _)
        linarith
    have h3 : toR C1_n * (1 - toR sMc) ≤ toR (fmulHi C1_n (Nat.sub 65536 sMc)) := by
      rw [← hsub1]; exact toR_le_fmulHi _ _
    linarith
set_option maxHeartbeats 600000 in
private lemma scoup_sound (P : H4Prm) {a_v b_v : ℝ} {vt : VTable}
    (hvt : VTableValid a_v b_v vt) (hva : a_v ≤ P.v) (hvb : P.v ≤ b_v)
    {c : ℕ} (hc_b : c ≤ P.d - P.m) (hc_D : c ≤ P.d - 2) (hc_e : c ≤ P.e)
    {clo chi : Cand}
    {wL pR sL_eff sR_eff yL_i yW1_hi_i qR_i b0_lo_i b0_hi_i aD_lo_i aD_hi_i
     mvtA1_hi mvtE1_hi gW1_lo exc_n C1_n Mc_n X1_hi M2_adj
     sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 : Nat}
    {t23_ok : Bool} {α_raw exc Mc X1 M1 M2 T23 : ℝ}
    (hpR_lt : pR < 65536) (hy_le : yL_i ≤ yW1_hi_i) (hs_lt : sL_eff < sR_eff)
    (hwL : toR wL ≤ P.w) (hpR : P.p ≤ toR pR)
    (hsL : toR sL_eff ≤ P.s) (hsR : P.s ≤ toR sR_eff)
    (hyL : toR yL_i ≤ P.y) (hyW_le : P.y + ((c : ℝ) / P.D) / P.b ≤ toR yW1_hi_i)
    (hqR : P.q ≤ toR qR_i)
    (hb0L : toR b0_lo_i ≤ P.β0) (hb0R : P.β0 ≤ toR b0_hi_i)
    (haDL : toR aD_lo_i ≤ P.aD) (haDR : P.aD ≤ toR aD_hi_i)
    (hmA : min ((1 - (5 + P.y) / (5 + (P.y + ((c : ℝ) / P.D) / P.b))) / 2)
               (12 * P.v ^ 2 * (1 - (5 + P.y) / (5 + (P.y + ((c : ℝ) / P.D) / P.b)))) ≤ toR mvtA1_hi)
    (hmE : min (5 * P.v * (1 - (5 + P.y) / (5 + (P.y + ((c : ℝ) / P.D) / P.b))) / 12)
               (12 * P.v ^ 3 * (1 - (5 + P.y) / (5 + (P.y + ((c : ℝ) / P.D) / P.b)))) ≤ toR mvtE1_hi)
    (hgW : toR gW1_lo ≤
      P.q * ((1 - (16 * (P.y + ((c : ℝ) / P.D) / P.b) / (16 * (P.y + ((c : ℝ) / P.D) / P.b) + 1)) * omdA4_v P.v) / (5 + (P.y + ((c : ℝ) / P.D) / P.b)) +
             16 * om4_v P.v / ((16 * P.y + 1) * (16 * (P.y + ((c : ℝ) / P.D) / P.b) + 1))))
    (hX1_pos : 0 < X1) (hpX1 : P.p ≤ X1) (hX1_hi : X1 ≤ toR X1_hi)
    (hexc : exc ≤ toR exc_n) (hMc : Mc ≤ toR Mc_n) (hC1 : P.w / X1 ≤ toR C1_n)
    (_hM1_nn : 0 ≤ M1) (hM2_nn : 0 ≤ M2) (hT23_nn : 0 ≤ T23)
    (hM1_eq : M1 = exc + (P.w / X1 + (1 - P.p / X1) * Mc))
    (hM2 : M2 / (1 + P.w) ≤ toR M2_adj)
    (hθ_cand : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → P.aD = (1 - θ) * toR aD_lo_i + θ * toR aD_hi_i →
      α_raw * (P.b1 * P.b2) / (P.A0 * P.dm1) ≤
        (1 - θ) * (CandEval P.v clo + 2 * toR aD_lo_i * (toR b0_lo_i - P.β0) * om4_v P.v) +
        θ * (CandEval P.v chi + 2 * toR aD_hi_i * (toR b0_lo_i - P.β0) * om4_v P.v))
    (hT1 : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → P.aD = (1 - θ) * toR aD_lo_i + θ * toR aD_hi_i →
      T23 ≤ toR qc1 + toR Q_om * om4_v P.v + ((1 - θ) * (toR lp1 - toR ln1) + θ * (-toR hn1)) + toR sl1 * dmuD P c)
    (hT2 : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → P.aD = (1 - θ) * toR aD_lo_i + θ * toR aD_hi_i →
      T23 / (1 + P.w) ≤ toR qc2 + toR Q_om2 * om4_v P.v + ((1 - θ) * (toR lp2 - toR ln2) + θ * (-toR hn2)) + toR sl2 * dmuD P c)
    (ht23 : t23_ok = true →
      (∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → P.aD = (1 - θ) * toR aD_lo_i + θ * toR aD_hi_i →
        0 ≤ (1 - θ) * (CandEval P.v clo + 2 * toR aD_lo_i * (toR b0_lo_i - P.β0) * om4_v P.v) +
          θ * (CandEval P.v chi + 2 * toR aD_hi_i * (toR b0_lo_i - P.β0) * om4_v P.v)) ∨
      T23 ≤ P.H0A)
    (h_ok : match vt, clo, chi with
      | VTable.mk vL _ _ _ omdAL _ deL _ _ _ rows,
        Cand.mk l0 l1 l2 l3 l4 l5 l6 l7 l8,
        Cand.mk h0 h1 h2 h3 h4 h5 h6 h7 h8 =>
        let vwL := fmulLo vL wL
        let bWlS := betaLo yL_i
        let bWhS := betaHi yW1_hi_i
        let bWmA := match Nat.ble mvtA1_hi omdAL with | true => bWlS | false => bWhS
        let bWmE := match Nat.ble mvtE1_hi deL with | true => bWlS | false => bWhS
        let u0cS := fmulHi (c5Hi yL_i) (Nat.add 65536 (fmulHi bWmA mvtA1_hi))
        let u0oS := fmulLo (c5Lo yW1_hi_i) bWlS
        let t_cap := match ngt vwL 0 with | true => nmin 65536 (fdivHi qR_i vwL) | false => 65536
        let tmL := nmin t_cap (fdivHi sL_eff (Nat.sub 65536 pR))
        let tmR := nmin t_cap (fdivHi sR_eff (Nat.sub 65536 pR))
        (match checkScoupPt rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 wL b0_lo_i b0_hi_i aD_lo_i aD_hi_i bWlS bWmE u0cS u0oS mvtE1_hi gW1_lo exc_n C1_n Mc_n X1_hi M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 sL_eff tmL t23_ok with
         | false => false
         | true =>
           match checkScoupPt rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 wL b0_lo_i b0_hi_i aD_lo_i aD_hi_i bWlS bWmE u0cS u0oS mvtE1_hi gW1_lo exc_n C1_n Mc_n X1_hi M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 sR_eff tmR t23_ok with
           | false => false
           | true =>
             let smid_lo := fmulLo t_cap (Nat.sub 65536 pR)
             let smid_hi := fmulHi t_cap (Nat.sub 65536 pR)
             match band (nlt sL_eff smid_hi) (nlt smid_lo sR_eff) with
             | false => true
             | true => checkScoupPt rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 wL b0_lo_i b0_hi_i aD_lo_i aD_hi_i bWlS bWmE u0cS u0oS mvtE1_hi gW1_lo exc_n C1_n Mc_n X1_hi M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 (nmax sL_eff smid_lo) t_cap t23_ok) = true) :
    max 0 α_raw * (P.b1 * P.b2) / (P.A0 * P.dm1) * M1 + T23 ≤ P.H0A ∧
    max 0 α_raw * (P.b1 * P.b2) / (P.A0 * P.dm1) * M2 + T23 ≤ (1 + P.w) * P.H0A := by
  have hB := P.basics; have hF := P.facts
  have hb0 : 0 < P.b := by linarith only [hB.1]
  have hD0 := hB.2.1; have hdm10 := hB.2.2.2.1; have hv0 := hB.2.2.2.2.2.2.1
  have hw0 : 0 < P.w := div_pos one_pos hb0
  have h1mp := hB.2.2.2.2.2.2.2.2.2.2.1; have he_eq := hB.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp_sw := hB.2.2.2.2.2.2.2.2.2.2.2.2.2
  cases vt with
  | mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows =>
  have hvt_ev := vtable_eval_bounds hvt hva hvb
  have hvL : toR vL ≤ P.v := hvt_ev.2.2.1
  have homdL : toR omdAL ≤ omdA4_v P.v := hvt_ev.2.2.2.2.2.2.1
  have hdeL : toR deL ≤ de4_v P.v := hvt_ev.2.2.2.2.2.2.2.2.1
  cases clo with
  | mk l0 l1 l2 l3 l4 l5 l6 l7 l8 =>
  cases chi with
  | mk h0 h1 h2 h3 h4 h5 h6 h7 h8 =>
  dsimp only at h_ok
  let vwL := fmulLo vL wL
  let bWlS := betaLo yL_i
  let bWhS := betaHi yW1_hi_i
  let bWmA := match Nat.ble mvtA1_hi omdAL with | true => bWlS | false => bWhS
  let bWmE := match Nat.ble mvtE1_hi deL with | true => bWlS | false => bWhS
  let u0cS := fmulHi (c5Hi yL_i) (Nat.add 65536 (fmulHi bWmA mvtA1_hi))
  let u0oS := fmulLo (c5Lo yW1_hi_i) bWlS
  let t_cap := match ngt vwL 0 with | true => nmin 65536 (fdivHi qR_i vwL) | false => 65536
  let tmL := nmin t_cap (fdivHi sL_eff (Nat.sub 65536 pR))
  let tmR := nmin t_cap (fdivHi sR_eff (Nat.sub 65536 pR))
  let smid_lo := fmulLo t_cap (Nat.sub 65536 pR)
  let smid_hi := fmulHi t_cap (Nat.sub 65536 pR)
  have hptL : checkScoupPt rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 wL b0_lo_i b0_hi_i aD_lo_i aD_hi_i bWlS bWmE u0cS u0oS mvtE1_hi gW1_lo exc_n C1_n Mc_n X1_hi M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 sL_eff tmL t23_ok = true := by
    cases h : checkScoupPt rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 wL b0_lo_i b0_hi_i aD_lo_i aD_hi_i bWlS bWmE u0cS u0oS mvtE1_hi gW1_lo exc_n C1_n Mc_n X1_hi M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 sL_eff tmL t23_ok
    · rw [h] at h_ok; cases h_ok
    · rfl
  have hptR : checkScoupPt rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 wL b0_lo_i b0_hi_i aD_lo_i aD_hi_i bWlS bWmE u0cS u0oS mvtE1_hi gW1_lo exc_n C1_n Mc_n X1_hi M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 sR_eff tmR t23_ok = true := by
    rw [hptL] at h_ok
    cases h : checkScoupPt rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 wL b0_lo_i b0_hi_i aD_lo_i aD_hi_i bWlS bWmE u0cS u0oS mvtE1_hi gW1_lo exc_n C1_n Mc_n X1_hi M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 sR_eff tmR t23_ok
    · rw [h] at h_ok; cases h_ok
    · rfl
  have hptK : band (nlt sL_eff smid_hi) (nlt smid_lo sR_eff) = true →
      checkScoupPt rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 wL b0_lo_i b0_hi_i aD_lo_i aD_hi_i bWlS bWmE u0cS u0oS mvtE1_hi gW1_lo exc_n C1_n Mc_n X1_hi M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 (nmax sL_eff smid_lo) t_cap t23_ok = true := by
    intro hk; rw [hptL, hptR, hk] at h_ok; exact h_ok
  have htcap_le1 : t_cap ≤ 65536 := by
    dsimp only [t_cap]; cases ngt vwL 0
    · exact le_refl _
    · rw [nmin_eq]; exact min_le_left _ _
  have htmL_le1 : tmL ≤ 65536 := le_trans (by dsimp only [tmL]; rw [nmin_eq]; exact min_le_left _ _) htcap_le1
  have htmR_le1 : tmR ≤ 65536 := le_trans (by dsimp only [tmR]; rw [nmin_eq]; exact min_le_left _ _) htcap_le1
  set τ : ℝ := (c : ℝ) / P.D
  have hτ0 : 0 ≤ τ := div_nonneg (Nat.cast_nonneg c) (le_of_lt hD0)
  have hτ_le1 : τ ≤ 1 := (div_le_one hD0).mpr (by exact_mod_cast hc_D)
  have hτ_le_tcap : τ ≤ toR t_cap := by
    dsimp only [t_cap]; cases hvw : ngt vwL 0
    · rw [show toR 65536 = 1 by norm_num [toR]]; exact hτ_le1
    · rw [toR_nmin, show toR 65536 = 1 by norm_num [toR]]; refine le_min hτ_le1 ?_
      have hvw_pos : 0 < vwL := by unfold ngt at hvw; have := Nat.ble_eq.mp hvw; change 0 + 1 ≤ vwL at this; omega
      have hvw_le : toR vwL ≤ P.v * P.w :=
        le_trans (toR_fmulLo_le vL wL) (mul_le_mul hvL hwL (toR_nonneg wL) (le_of_lt hv0))
      have hτ_e : τ ≤ P.q / (P.v * P.w) := by
        have h1 : τ ≤ (P.e : ℝ) / P.D := div_le_div_of_nonneg_right (Nat.cast_le.mpr hc_e) (le_of_lt hD0)
        have h2 : (P.e : ℝ) / P.D = P.q / (P.v * P.w) := by
          have : (P.e : ℝ) / (P.D * P.b) = P.q / P.v := he_eq
          dsimp only [H4Prm.w]; field_simp [ne_of_gt hD0, ne_of_gt hb0, ne_of_gt hv0] at this ⊢; linarith only [this]
        linarith only [h1, h2]
      have hq0 : 0 ≤ P.q := div_nonneg (le_of_lt hB.2.2.2.2.1) (mul_nonneg (le_of_lt hD0) (le_of_lt hb0))
      exact le_trans hτ_e (fdivHi_sound hq0 hqR hvw_le hvw_pos)
  have h1mpR_pos : 0 < 1 - toR pR := by
    have : toR pR < 1 := by unfold toR; have h1 : (pR : ℝ) < 65536 := Nat.cast_lt.mpr hpR_lt; linarith only [h1]
    linarith only [this]
  have h1mpR_eq : toR (Nat.sub 65536 pR) = 1 - toR pR := by
    rw [toR_sub_eq (le_of_lt hpR_lt), show toR 65536 = 1 by norm_num [toR]]
  have hτ_le_sp : τ ≤ P.s / (1 - toR pR) := by
    have h1 : τ ≤ P.b / P.D := div_le_div_of_nonneg_right (Nat.cast_le.mpr hc_b) (le_of_lt hD0)
    have h2 : P.b / P.D = P.s / (1 - P.p) := by
      rw [h1mp]; dsimp only [H4Prm.s]; field_simp [ne_of_gt hD0, ne_of_gt hdm10]
    have h3 : P.s / (1 - P.p) ≤ P.s / (1 - toR pR) :=
      div_le_div_of_nonneg_left (by dsimp only [H4Prm.s]; positivity) h1mpR_pos (by linarith only [hpR])
    linarith only [h1, h2, h3]
  have hdiv_ge : ∀ sv : Nat, toR sv / (1 - toR pR) ≤ toR (fdivHi sv (Nat.sub 65536 pR)) := fun sv => by
    rw [← h1mpR_eq]; exact toR_le_fdivHi sv (Nat.sub 65536 pR) (by change 0 < 65536 - pR; omega)
  have hτ_le_tmR : τ ≤ toR tmR := by
    dsimp only [tmR]; rw [toR_nmin]
    exact le_min hτ_le_tcap (le_trans hτ_le_sp (le_trans (div_le_div_of_nonneg_right hsR (le_of_lt h1mpR_pos)) (hdiv_ge sR_eff)))
  have hu0_nn := u0_nonneg P (bWmA := bWmA) (mvtA1_hi := mvtA1_hi) hy_le
  have ⟨hdmu_u01, hu1_bound⟩ := u0_u1_le_D_sound P hc_b hc_D hc_e homdL hdeL hyL hyW_le hmA hmE hgW
  set U0v := DmuEpEval P.v (mkDE u0cS 0 0 0 u0oS 0 0)
  set U1p := 1 + toR bWmE * toR mvtE1_hi - toR gW1_lo - toR bWlS * de4_v P.v
  let mkU1 : Nat → DmuEp := fun tm =>
    mkDE (Nat.add (Nat.sub (fmulHi tm (Nat.add 65536 (fmulHi bWmE mvtE1_hi))) (fmulLo tm gW1_lo)) (fmulHi (Nat.sub 65536 tm) u0cS))
      0 0 0 (fmulLo (Nat.sub 65536 tm) u0oS) (fmulLo tm bWlS) 0
  have heps_R : ∃ ep ∈ [mkDE u0cS 0 0 0 u0oS 0 0, mkU1 tmR], dmuD P c ≤ DmuEpEval P.v ep := by
    by_cases hraw : dmuRaw P c ≤ 0
    · refine ⟨mkDE u0cS 0 0 0 u0oS 0 0, by simp, ?_⟩
      unfold dmuD; rw [max_eq_left hraw, zero_div]; exact hu0_nn
    · have hpos : 0 < dmuRaw P c := lt_of_not_ge hraw
      have hdmu_eq : dmuD P c = dmuRaw P c / P.D := by unfold dmuD; rw [max_eq_right (le_of_lt hpos)]
      by_cases hU : U1p ≤ U0v
      · refine ⟨mkDE u0cS 0 0 0 u0oS 0 0, by simp, ?_⟩
        rw [hdmu_eq]; nlinarith only [hdmu_u01, hτ0, hU]
      · refine ⟨mkU1 tmR, by simp, ?_⟩
        have h1 := hu1_bound tmR htmR_le1
        rw [hdmu_eq]; nlinarith only [hdmu_u01, hτ_le_tmR, hU, h1]
  have hM2_and_zero := checkPrimalFused_sound P hvt hva hvb
    (le_refl 0) hM2_nn hT23_nn (toR_nonneg _) hM2 hb0L hb0R haDL haDR
    hθ_cand hT1 hT2 heps_R ht23 hptR
  refine ⟨?_, hM2_and_zero.2⟩
  by_cases hα : 0 ≤ α_raw
  swap
  · have hmax0 : max 0 α_raw = 0 := max_eq_left (le_of_not_ge hα)
    rw [hmax0, zero_mul, zero_div, zero_mul, zero_add] at hM2_and_zero ⊢
    exact hM2_and_zero.1
  rw [max_eq_right hα]
  have hcomb_sub : ∀ (sA sB tmA tmB : Nat),
      toR sA ≤ P.s → P.s ≤ toR sB → tmA ≤ 65536 → tmB ≤ 65536 →
      (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → P.s = (1 - lam) * toR sA + lam * toR sB →
        τ ≤ (1 - lam) * toR tmA + lam * toR tmB) →
      checkScoupPt rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 wL b0_lo_i b0_hi_i aD_lo_i aD_hi_i bWlS bWmE u0cS u0oS mvtE1_hi gW1_lo exc_n C1_n Mc_n X1_hi M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 sA tmA t23_ok = true →
      checkScoupPt rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 wL b0_lo_i b0_hi_i aD_lo_i aD_hi_i bWlS bWmE u0cS u0oS mvtE1_hi gW1_lo exc_n C1_n Mc_n X1_hi M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 sB tmB t23_ok = true →
      α_raw * (P.b1 * P.b2) / (P.A0 * P.dm1) * M1 + T23 ≤ P.H0A := fun sA sB tmA tmB hsA hsB htmA htmB hτ_conv hokA hokB => by
    set lam : ℝ := if toR sA = toR sB then 0 else (P.s - toR sA) / (toR sB - toR sA)
    have hlam0 : 0 ≤ lam := by
      dsimp only [lam]; split_ifs with h
      · exact le_refl 0
      · exact div_nonneg (by linarith only [hsA]) (sub_nonneg.mpr (le_trans hsA hsB))
    have hlam1 : lam ≤ 1 := by
      dsimp only [lam]; split_ifs with h
      · norm_num
      · exact (div_le_one (sub_pos.mpr (lt_of_le_of_ne (le_trans hsA hsB) h))).mpr (by linarith only [hsB])
    have hs_eq : P.s = (1 - lam) * toR sA + lam * toR sB := by
      dsimp only [lam]; split_ifs with h
      · linarith only [hsA, hsB, h]
      · field_simp [sub_ne_zero.mpr (Ne.symm h)]; ring
    set θ : ℝ := if toR aD_lo_i = toR aD_hi_i then 0 else (P.aD - toR aD_lo_i) / (toR aD_hi_i - toR aD_lo_i)
    have hθ0 : 0 ≤ θ := by
      dsimp only [θ]; split_ifs with h
      · exact le_refl 0
      · exact div_nonneg (by linarith only [haDL]) (sub_nonneg.mpr (le_trans haDL haDR))
    have hθ1 : θ ≤ 1 := by
      dsimp only [θ]; split_ifs with h
      · norm_num
      · exact (div_le_one (sub_pos.mpr (lt_of_le_of_ne (le_trans haDL haDR) h))).mpr (by linarith only [haDR])
    have haD_θ : P.aD = (1 - θ) * toR aD_lo_i + θ * toR aD_hi_i := by
      dsimp only [θ]; split_ifs with h
      · linarith only [haDL, haDR, h]
      · field_simp [sub_ne_zero.mpr (Ne.symm h)]; ring
    have hC := hθ_cand θ hθ0 hθ1 haD_θ
    have hM1_can : M1 ≤ exc + toR Mc_n + (P.w / X1) * (1 - P.s * toR Mc_n) := by
      have hcan := cont_M1_cancel (sL := P.s) (le_of_lt hw0) (by linarith only [hp_sw]) hX1_pos hpX1 hMc (toR_nonneg Mc_n)
      linarith only [hM1_eq, hcan]
    have hM1A := m1_scoup_pt_le (le_of_lt hw0) hwL hX1_pos hX1_hi hexc hC1
      (M1 := exc + toR Mc_n + (P.w / X1) * (1 - toR sA * toR Mc_n)) (le_refl _)
    have hM1B := m1_scoup_pt_le (le_of_lt hw0) hwL hX1_pos hX1_hi hexc hC1
      (M1 := exc + toR Mc_n + (P.w / X1) * (1 - toR sB * toR Mc_n)) (le_refl _)
    let m1A := Nat.add exc_n (match Nat.ble (fmulLo sA Mc_n) 65536 with
      | true => Nat.add Mc_n (fmulHi C1_n (Nat.sub 65536 (fmulLo sA Mc_n)))
      | false => Nat.sub Mc_n (fmulLo (fdivLo wL X1_hi) (Nat.sub (fmulLo sA Mc_n) 65536)))
    let m1B := Nat.add exc_n (match Nat.ble (fmulLo sB Mc_n) 65536 with
      | true => Nat.add Mc_n (fmulHi C1_n (Nat.sub 65536 (fmulLo sB Mc_n)))
      | false => Nat.sub Mc_n (fmulLo (fdivLo wL X1_hi) (Nat.sub (fmulLo sB Mc_n) 65536)))
    have hM1_conv : M1 ≤ (1 - lam) * toR m1A + lam * toR m1B := by
      have hid : exc + toR Mc_n + (P.w / X1) * (1 - P.s * toR Mc_n) =
          (1 - lam) * (exc + toR Mc_n + (P.w / X1) * (1 - toR sA * toR Mc_n)) +
          lam * (exc + toR Mc_n + (P.w / X1) * (1 - toR sB * toR Mc_n)) := by
        rw [hs_eq]; ring
      nlinarith only [hM1_can, hM1A, hM1B, hid, hlam0, hlam1]
    have hαn_nn : 0 ≤ α_raw * (P.b1 * P.b2) / (P.A0 * P.dm1) := by
      have := hF.2.1; have := hF.2.2.1; have := hF.2.2.2.2.2.1; have := hF.2.2.2.2.2.2.1; positivity
    have hchoice : ∃ epA epB : DmuEp,
        epA ∈ [mkDE u0cS 0 0 0 u0oS 0 0, mkU1 tmA] ∧
        epB ∈ [mkDE u0cS 0 0 0 u0oS 0 0, mkU1 tmB] ∧
        dmuD P c ≤ (1 - lam) * DmuEpEval P.v epA + lam * DmuEpEval P.v epB := by
      by_cases hraw : dmuRaw P c ≤ 0
      · refine ⟨mkDE u0cS 0 0 0 u0oS 0 0, mkDE u0cS 0 0 0 u0oS 0 0, by simp, by simp, ?_⟩
        unfold dmuD; rw [max_eq_left hraw, zero_div]; nlinarith only [hu0_nn, hlam0, hlam1]
      · have hpos : 0 < dmuRaw P c := lt_of_not_ge hraw
        have hdmu_eq : dmuD P c = dmuRaw P c / P.D := by unfold dmuD; rw [max_eq_right (le_of_lt hpos)]
        by_cases hU : U1p ≤ U0v
        · refine ⟨mkDE u0cS 0 0 0 u0oS 0 0, mkDE u0cS 0 0 0 u0oS 0 0, by simp, by simp, ?_⟩
          rw [hdmu_eq]; nlinarith only [hdmu_u01, hτ0, hU, hlam0, hlam1]
        · refine ⟨mkU1 tmA, mkU1 tmB, by simp, by simp, ?_⟩
          have hτc := hτ_conv lam hlam0 hlam1 hs_eq
          have hA := hu1_bound tmA htmA
          have hB' := hu1_bound tmB htmB
          rw [hdmu_eq]; nlinarith only [hdmu_u01, hτc, hU, hA, hB', hlam0, hlam1]
    obtain ⟨epA, epB, hepA, hepB, hdmu_conv⟩ := hchoice
    have hptA' := checkPrimalFused_m1_at_ep P hvt hva hvb hα hθ0 hθ1 hb0L hb0R hC hokA epA hepA
    have hptB' := checkPrimalFused_m1_at_ep P hvt hva hvb hα hθ0 hθ1 hb0L hb0R hC hokB epB hepB
    have hT := hT1 θ hθ0 hθ1 haD_θ
    have hmul_M1 := mul_le_mul_of_nonneg_left hM1_conv hαn_nn
    have hmul_dm := mul_le_mul_of_nonneg_left hdmu_conv (toR_nonneg sl1)
    nlinarith only [hptA', hptB', hT, hmul_M1, hmul_dm, hlam0, hlam1]
  cases hk : band (nlt sL_eff smid_hi) (nlt smid_lo sR_eff)
  · refine hcomb_sub sL_eff sR_eff tmL tmR hsL hsR htmL_le1 htmR_le1 ?_ hptL hptR
    intro lam hlam0 hlam1 hs_eq
    have hor : smid_hi ≤ sL_eff ∨ sR_eff ≤ smid_lo := by
      unfold band nlt at hk
      cases h1 : Nat.ble (Nat.add sL_eff 1) smid_hi
      · left; have := (ble_eq_false_iff _ _).mp h1; change smid_hi < sL_eff + 1 at this; omega
      · rw [h1] at hk; right; have := (ble_eq_false_iff _ _).mp hk; change sR_eff < smid_lo + 1 at this; omega
    rcases hor with hge | hle
    · have hge_r : toR t_cap * (1 - toR pR) ≤ toR sL_eff := by
        have h1 : toR t_cap * (1 - toR pR) ≤ toR smid_hi := by
          rw [← h1mpR_eq]; exact toR_le_fmulHi _ _
        have h2 : toR smid_hi ≤ toR sL_eff := by
          unfold toR; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hge) (by norm_num)
        linarith only [h1, h2]
      have h1 : toR t_cap ≤ toR (fdivHi sL_eff (Nat.sub 65536 pR)) :=
        le_trans ((le_div_iff₀ h1mpR_pos).mpr hge_r) (hdiv_ge sL_eff)
      have h2 : toR t_cap ≤ toR (fdivHi sR_eff (Nat.sub 65536 pR)) :=
        le_trans ((le_div_iff₀ h1mpR_pos).mpr (le_trans hge_r (le_trans hsL hsR))) (hdiv_ge sR_eff)
      have htmL_eq : toR tmL = toR t_cap := by dsimp only [tmL]; rw [toR_nmin, min_eq_left h1]
      have htmR_eq : toR tmR = toR t_cap := by dsimp only [tmR]; rw [toR_nmin, min_eq_left h2]
      rw [htmL_eq, htmR_eq]; linarith only [hτ_le_tcap]
    · have hle_r : toR sR_eff ≤ toR t_cap * (1 - toR pR) := by
        have h1 : toR sR_eff ≤ toR smid_lo := by
          unfold toR; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (by norm_num)
        have h2 : toR smid_lo ≤ toR t_cap * (1 - toR pR) := by
          rw [← h1mpR_eq]; exact toR_fmulLo_le _ _
        linarith only [h1, h2]
      have h1 : toR sL_eff / (1 - toR pR) ≤ toR tmL := by
        dsimp only [tmL]; rw [toR_nmin]
        exact le_min ((div_le_iff₀ h1mpR_pos).mpr (le_trans (le_trans hsL hsR) hle_r)) (hdiv_ge sL_eff)
      have h2 : toR sR_eff / (1 - toR pR) ≤ toR tmR := by
        dsimp only [tmR]; rw [toR_nmin]
        exact le_min ((div_le_iff₀ h1mpR_pos).mpr hle_r) (hdiv_ge sR_eff)
      have h3 : P.s / (1 - toR pR) = (1 - lam) * (toR sL_eff / (1 - toR pR)) + lam * (toR sR_eff / (1 - toR pR)) := by
        rw [hs_eq]; ring
      nlinarith only [hτ_le_sp, h1, h2, h3, hlam0, hlam1]
  · have hK := hptK hk
    let sk := nmax sL_eff smid_lo
    have hsk_L : sL_eff ≤ sk := by dsimp only [sk]; rw [nmax_eq]; exact le_max_left _ _
    have hsk_R : sk ≤ sR_eff := by
      unfold band nlt at hk
      cases h1 : Nat.ble (Nat.add sL_eff 1) smid_hi
      · rw [h1] at hk; cases hk
      · rw [h1] at hk
        have h2 : smid_lo < sR_eff := by have := Nat.ble_eq.mp hk; change smid_lo + 1 ≤ sR_eff at this; omega
        dsimp only [sk]; rw [nmax_eq]; exact max_le (le_of_lt hs_lt) (le_of_lt h2)
    by_cases hps : P.s ≤ toR sk
    · refine hcomb_sub sL_eff sk tmL t_cap hsL hps htmL_le1 htcap_le1 ?_ hptL hK
      intro lam hlam0 hlam1 hs_eq
      by_cases htm_eq : toR tmL = toR t_cap
      · rw [htm_eq]; linarith only [hτ_le_tcap]
      · have htmL_lt : toR (fdivHi sL_eff (Nat.sub 65536 pR)) < toR t_cap := by
          have h := toR_nmin t_cap (fdivHi sL_eff (Nat.sub 65536 pR))
          by_contra hge; push Not at hge
          apply htm_eq; dsimp only [tmL]; rw [h, min_eq_left hge]
        have h1 : toR sL_eff / (1 - toR pR) ≤ toR tmL := by
          dsimp only [tmL]; rw [toR_nmin]; exact le_min (le_trans (hdiv_ge sL_eff) (le_of_lt htmL_lt)) (hdiv_ge sL_eff)
        have h2 : toR sk / (1 - toR pR) ≤ toR t_cap := by
          rw [div_le_iff₀ h1mpR_pos]
          dsimp only [sk]; rw [toR_nmax]
          refine max_le ?_ (by rw [← h1mpR_eq]; exact toR_fmulLo_le _ _)
          have := hdiv_ge sL_eff
          have : toR sL_eff / (1 - toR pR) ≤ toR t_cap := le_trans this (le_of_lt htmL_lt)
          exact (div_le_iff₀ h1mpR_pos).mp this
        have h3 : P.s / (1 - toR pR) = (1 - lam) * (toR sL_eff / (1 - toR pR)) + lam * (toR sk / (1 - toR pR)) := by
          rw [hs_eq]; ring
        nlinarith only [hτ_le_sp, h1, h2, h3, hlam0, hlam1]
    · have hps_ge : toR sk ≤ P.s := le_of_not_ge hps
      refine hcomb_sub sk sR_eff t_cap tmR hps_ge hsR htcap_le1 htmR_le1 ?_ hK hptR
      intro lam hlam0 hlam1 hs_eq
      by_cases htm_eq : toR tmR = toR t_cap
      · rw [htm_eq]; linarith only [hτ_le_tcap]
      · have htmR_lt : toR (fdivHi sR_eff (Nat.sub 65536 pR)) < toR t_cap := by
          have h := toR_nmin t_cap (fdivHi sR_eff (Nat.sub 65536 pR))
          by_contra hge; push Not at hge
          apply htm_eq; dsimp only [tmR]; rw [h, min_eq_left hge]
        have hR_lt : toR sR_eff / (1 - toR pR) ≤ toR tmR := by
          dsimp only [tmR]; rw [toR_nmin]; exact le_min (le_trans (hdiv_ge sR_eff) (le_of_lt htmR_lt)) (hdiv_ge sR_eff)
        have hK_le : toR sk / (1 - toR pR) ≤ toR t_cap := by
          have hsk_le_sR : toR sk ≤ toR sR_eff := by
            unfold toR; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hsk_R) (by norm_num)
          exact le_trans (div_le_div_of_nonneg_right hsk_le_sR (le_of_lt h1mpR_pos)) (le_trans (hdiv_ge sR_eff) (le_of_lt htmR_lt))
        have h3 : P.s / (1 - toR pR) = (1 - lam) * (toR sk / (1 - toR pR)) + lam * (toR sR_eff / (1 - toR pR)) := by
          rw [hs_eq]; ring
        nlinarith only [hτ_le_sp, hR_lt, hK_le, h3, hlam0, hlam1]
set_option maxHeartbeats 600000 in
private lemma checkOneBin_fin_sound (P : H4Prm) {a_v b_v : ℝ} {vt : VTable}
    (hvt : VTableValid a_v b_v vt) (hva : a_v ≤ P.v) (hvb : P.v ≤ b_v)
    {c : ℕ} (hc_b : c ≤ P.d - P.m) (_hc_dm1 : c ≤ P.d - 1) (hc_e : c ≤ P.e)
    {can_Dp1 tightY : Bool}
    {t3m disc wL pR sL_eff sR_eff yL_i yW1_hi_i qR_i b0_lo_i b0_hi_i aD_lo_i aD_hi_i
     mvtA1_hi mvtE1_hi gW1_lo tau_max_i u0c u0o u1c bWl dmuD_hi_i
     M1_n M2_adj exc_n C1_n Mc_n X1_hi
     sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 : Nat}
    {u2_eps ep_tan_box : List DmuEp}
    {l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 : Nat}
    {α_raw exc Mc X1 M1 M2 T23 : ℝ}
    (hdp1 : can_Dp1 = false → P.d - P.m ≤ P.d - 2)
    (hpR_lt : pR < 65536) (hy_le : yL_i ≤ yW1_hi_i)
    (hwL : toR wL ≤ P.w) (hpR : P.p ≤ toR pR)
    (hsL : can_Dp1 = false → toR sL_eff ≤ P.s) (hsR : can_Dp1 = false → P.s ≤ toR sR_eff)
    (hyL : toR yL_i ≤ P.y)
    (hyW_le : c ≤ P.d - 2 → P.y + ((c : ℝ) / P.D) / P.b ≤ toR yW1_hi_i)
    (hqR : P.q ≤ toR qR_i)
    (hb0L : toR b0_lo_i ≤ P.β0) (hb0R : P.β0 ≤ toR b0_hi_i)
    (haDL : toR aD_lo_i ≤ P.aD) (haDR : P.aD ≤ toR aD_hi_i)
    (hc0L : 2 * aD_lo_i ≤ l0) (hc0H : 2 * aD_hi_i ≤ h0)
    (hmA : c ≤ P.d - 2 → min ((1 - (5 + P.y) / (5 + (P.y + ((c : ℝ) / P.D) / P.b))) / 2)
               (12 * P.v ^ 2 * (1 - (5 + P.y) / (5 + (P.y + ((c : ℝ) / P.D) / P.b)))) ≤ toR mvtA1_hi)
    (hmE : c ≤ P.d - 2 → min (5 * P.v * (1 - (5 + P.y) / (5 + (P.y + ((c : ℝ) / P.D) / P.b))) / 12)
               (12 * P.v ^ 3 * (1 - (5 + P.y) / (5 + (P.y + ((c : ℝ) / P.D) / P.b)))) ≤ toR mvtE1_hi)
    (hgW : c ≤ P.d - 2 → toR gW1_lo ≤
      P.q * ((1 - (16 * (P.y + ((c : ℝ) / P.D) / P.b) / (16 * (P.y + ((c : ℝ) / P.D) / P.b) + 1)) * omdA4_v P.v) / (5 + (P.y + ((c : ℝ) / P.D) / P.b)) +
             16 * om4_v P.v / ((16 * P.y + 1) * (16 * (P.y + ((c : ℝ) / P.D) / P.b) + 1))))
    (hdmu_hi : dmuD P c ≤ toR dmuD_hi_i)
    (heps_box : ∃ ep ∈ ep_tan_box, dmuD P c ≤ DmuEpEval P.v ep)
    (heps_tight : tightY = true → ∃ ep ∈ (mkDE u0c 0 0 0 u0o 0 0 ::
        mkDE u1c 0 0 0 (fmulLo (Nat.sub 65536 tau_max_i) u0o) (fmulLo tau_max_i bWl) 0 :: u2_eps),
      dmuD P c ≤ DmuEpEval P.v ep)
    (hX1_pos : 0 < X1) (hpX1 : P.p ≤ X1) (hX1_hi : X1 ≤ toR X1_hi)
    (hexc : exc ≤ toR exc_n) (hMc : Mc ≤ toR Mc_n) (hC1 : P.w / X1 ≤ toR C1_n)
    (hM1_nn : 0 ≤ M1) (hM2_nn : 0 ≤ M2) (hT23_nn : 0 ≤ T23)
    (hM1_eq : M1 = exc + (P.w / X1 + (1 - P.p / X1) * Mc))
    (hM1_le : M1 ≤ toR M1_n) (hM2_le : M2 / (1 + P.w) ≤ toR M2_adj)
    (hθ_cand : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → P.aD = (1 - θ) * toR aD_lo_i + θ * toR aD_hi_i →
      α_raw * (P.b1 * P.b2) / (P.A0 * P.dm1) ≤
        (1 - θ) * (CandEval P.v (Cand.mk l0 l1 l2 l3 l4 l5 l6 l7 l8) + 2 * toR aD_lo_i * (toR b0_lo_i - P.β0) * om4_v P.v) +
        θ * (CandEval P.v (Cand.mk h0 h1 h2 h3 h4 h5 h6 h7 h8) + 2 * toR aD_hi_i * (toR b0_lo_i - P.β0) * om4_v P.v))
    (hT1 : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → P.aD = (1 - θ) * toR aD_lo_i + θ * toR aD_hi_i →
      T23 ≤ toR qc1 + toR Q_om * om4_v P.v + ((1 - θ) * (toR lp1 - toR ln1) + θ * (-toR hn1)) + toR sl1 * dmuD P c)
    (hT2 : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → P.aD = (1 - θ) * toR aD_lo_i + θ * toR aD_hi_i →
      T23 / (1 + P.w) ≤ toR qc2 + toR Q_om2 * om4_v P.v + ((1 - θ) * (toR lp2 - toR ln2) + θ * (-toR hn2)) + toR sl2 * dmuD P c)
    (h_ok : match vt with
      | VTable.mk vL _ _ omR omdAL _ deL _ _ _ rows =>
        let vwL := fmulLo vL wL
        let mayNeg := bor (bor (ngt l1 0) (ngt h1 0)) (bor (bor (ngt l6 0) (ngt h6 0)) (bor (bor (ngt l7 0) (ngt h7 0))
          (bor (bor (ngt l8 0) (ngt h8 0)) (bor (ngt l3 (Nat.mul 2 (fmulLo aD_lo_i b0_lo_i))) (ngt h3 (Nat.mul 2 (fmulLo aD_hi_i b0_lo_i)))))))
        let t23_ok := match (generalizing := false) mayNeg with
          | false => true
          | true => Nat.ble (Nat.add (Nat.add qc1 lp1) (Nat.add (fmulHi (Nat.add Q_om b0_hi_i) omR) (fmulHi sl1 dmuD_hi_i))) 65536
        (match (generalizing := false) disc with
        | 0 => checkPrimalFused rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 b0_lo_i b0_hi_i M1_n M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 aD_lo_i aD_hi_i t23_ok [mkDE dmuD_hi_i 0 0 0 0 0 0]
        | 1 => match (generalizing := false) tightY with
          | false => checkPrimalFused rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 b0_lo_i b0_hi_i M1_n M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 aD_lo_i aD_hi_i t23_ok ep_tan_box
          | true =>
            let u1o := fmulLo (Nat.sub 65536 tau_max_i) u0o
            let u1d := fmulLo tau_max_i bWl
            checkPrimalFused rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 b0_lo_i b0_hi_i M1_n M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 aD_lo_i aD_hi_i t23_ok
              (mkDE u0c 0 0 0 u0o 0 0 :: mkDE u1c 0 0 0 u1o u1d 0 :: u2_eps)
        | 2 => match (generalizing := false) ngt wL 0 with
          | false => false
          | true =>
            let qw := fdivHi qR_i wL
            let qwb := fmulHi qw b0_hi_i
            checkPrimalFused rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 b0_lo_i b0_hi_i M1_n M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 aD_lo_i aD_hi_i t23_ok [mkDE 0 qw qwb 0 0 0 qw]
        | _ =>
          match (generalizing := false) band (band (ngt t3m 0) (match (generalizing := false) can_Dp1 with | true => false | false => true)) (nlt sL_eff sR_eff) with
          | false => false
          | true =>
            let bWlS := betaLo yL_i
            let bWhS := betaHi yW1_hi_i
            let bWmA := match (generalizing := false) Nat.ble mvtA1_hi omdAL with | true => bWlS | false => bWhS
            let bWmE := match (generalizing := false) Nat.ble mvtE1_hi deL with | true => bWlS | false => bWhS
            let u0cS := fmulHi (c5Hi yL_i) (Nat.add 65536 (fmulHi bWmA mvtA1_hi))
            let u0oS := fmulLo (c5Lo yW1_hi_i) bWlS
            let t_cap := match (generalizing := false) ngt vwL 0 with | true => nmin 65536 (fdivHi qR_i vwL) | false => 65536
            let tmL := nmin t_cap (fdivHi sL_eff (Nat.sub 65536 pR))
            let tmR := nmin t_cap (fdivHi sR_eff (Nat.sub 65536 pR))
            match (generalizing := false) checkScoupPt rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 wL b0_lo_i b0_hi_i aD_lo_i aD_hi_i bWlS bWmE u0cS u0oS mvtE1_hi gW1_lo exc_n C1_n Mc_n X1_hi M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 sL_eff tmL t23_ok with
            | false => false
            | true =>
              match (generalizing := false) checkScoupPt rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 wL b0_lo_i b0_hi_i aD_lo_i aD_hi_i bWlS bWmE u0cS u0oS mvtE1_hi gW1_lo exc_n C1_n Mc_n X1_hi M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 sR_eff tmR t23_ok with
              | false => false
              | true =>
                let smid_lo := fmulLo t_cap (Nat.sub 65536 pR)
                let smid_hi := fmulHi t_cap (Nat.sub 65536 pR)
                match (generalizing := false) band (nlt sL_eff smid_hi) (nlt smid_lo sR_eff) with
                | false => true
                | true => checkScoupPt rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 wL b0_lo_i b0_hi_i aD_lo_i aD_hi_i bWlS bWmE u0cS u0oS mvtE1_hi gW1_lo exc_n C1_n Mc_n X1_hi M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 (nmax sL_eff smid_lo) t_cap t23_ok) = true) :
    max 0 α_raw * (P.b1 * P.b2) / (P.A0 * P.dm1) * M1 + T23 ≤ P.H0A ∧
    max 0 α_raw * (P.b1 * P.b2) / (P.A0 * P.dm1) * M2 + T23 ≤ (1 + P.w) * P.H0A := by
  have hB := P.basics; have hX := P.x0_identities
  cases vt with
  | mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows =>
  have hvt_ev := vtable_eval_bounds hvt hva hvb
  have homR : om4_v P.v ≤ toR omR := hvt_ev.2.2.2.2.2.1
  dsimp only at h_ok
  let mayNeg := bor (bor (ngt l1 0) (ngt h1 0)) (bor (bor (ngt l6 0) (ngt h6 0)) (bor (bor (ngt l7 0) (ngt h7 0))
    (bor (bor (ngt l8 0) (ngt h8 0)) (bor (ngt l3 (Nat.mul 2 (fmulLo aD_lo_i b0_lo_i))) (ngt h3 (Nat.mul 2 (fmulLo aD_hi_i b0_lo_i)))))))
  let t23_ok := match mayNeg with
    | false => true
    | true => Nat.ble (Nat.add (Nat.add qc1 lp1) (Nat.add (fmulHi (Nat.add Q_om b0_hi_i) omR) (fmulHi sl1 dmuD_hi_i))) 65536
  have ht23 : t23_ok = true →
      (∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → P.aD = (1 - θ) * toR aD_lo_i + θ * toR aD_hi_i →
        0 ≤ (1 - θ) * (CandEval P.v (Cand.mk l0 l1 l2 l3 l4 l5 l6 l7 l8) + 2 * toR aD_lo_i * (toR b0_lo_i - P.β0) * om4_v P.v) +
          θ * (CandEval P.v (Cand.mk h0 h1 h2 h3 h4 h5 h6 h7 h8) + 2 * toR aD_hi_i * (toR b0_lo_i - P.β0) * om4_v P.v)) ∨
      T23 ≤ P.H0A := by
    intro htok
    dsimp only [t23_ok] at htok
    cases hmn : mayNeg
    · left
      have hbor_f : ∀ a b : Bool, bor a b = false → a = false ∧ b = false := fun a b h => by
        cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h
      have hngt_f : ∀ a b : Nat, ngt a b = false → a ≤ b := fun a b h => by
        unfold ngt at h; have := (ble_eq_false_iff _ _).mp h; change a < b + 1 at this; omega
      dsimp only [mayNeg] at hmn
      have ⟨hA, hB1⟩ := hbor_f _ _ hmn
      have ⟨hl1, hh1⟩ := hbor_f _ _ hA
      have ⟨hC, hD1⟩ := hbor_f _ _ hB1
      have ⟨hl6, hh6⟩ := hbor_f _ _ hC
      have ⟨hE, hF1⟩ := hbor_f _ _ hD1
      have ⟨hl7, hh7⟩ := hbor_f _ _ hE
      have ⟨hG, hH1⟩ := hbor_f _ _ hF1
      have ⟨hl8, hh8⟩ := hbor_f _ _ hG
      have ⟨hl3, hh3⟩ := hbor_f _ _ hH1
      have hnnL := cand_nonneg_of_no_neg P (c2 := l2) (c4 := l4) (c5 := l5) hc0L (Nat.eq_zero_of_le_zero (hngt_f _ _ hl1))
        (Nat.eq_zero_of_le_zero (hngt_f _ _ hl6)) (Nat.eq_zero_of_le_zero (hngt_f _ _ hl7))
        (Nat.eq_zero_of_le_zero (hngt_f _ _ hl8)) (hngt_f _ _ hl3)
      have hnnH := cand_nonneg_of_no_neg P (c2 := h2) (c4 := h4) (c5 := h5) hc0H (Nat.eq_zero_of_le_zero (hngt_f _ _ hh1))
        (Nat.eq_zero_of_le_zero (hngt_f _ _ hh6)) (Nat.eq_zero_of_le_zero (hngt_f _ _ hh7))
        (Nat.eq_zero_of_le_zero (hngt_f _ _ hh8)) (hngt_f _ _ hh3)
      intro θ hθ0 hθ1 _; nlinarith only [hθ0, hθ1, hnnL, hnnH]
    · right; rw [hmn] at htok
      exact t23_fast_sound P hb0R homR hdmu_hi haDL haDR hT1 htok
  cases hdisc : disc with
  | zero =>
    rw [hdisc] at h_ok
    refine checkPrimalFused_sound P hvt hva hvb hM1_nn hM2_nn hT23_nn hM1_le hM2_le hb0L hb0R haDL haDR hθ_cand hT1 hT2 ?_ ht23 h_ok
    refine ⟨mkDE dmuD_hi_i 0 0 0 0 0 0, List.mem_cons_self, ?_⟩
    rw [mkDE_eq]; dsimp only [DmuEpEval]; rw [show toR 0 = 0 by norm_num [toR]]
    simp only [sub_zero, zero_mul, zero_div, add_zero]; exact hdmu_hi
  | succ disc1 => cases disc1 with
    | zero =>
      rw [hdisc] at h_ok
      cases hty : tightY
      · rw [hty] at h_ok
        exact checkPrimalFused_sound P hvt hva hvb hM1_nn hM2_nn hT23_nn hM1_le hM2_le hb0L hb0R haDL haDR hθ_cand hT1 hT2 heps_box ht23 h_ok
      · rw [hty] at h_ok
        exact checkPrimalFused_sound P hvt hva hvb hM1_nn hM2_nn hT23_nn hM1_le hM2_le hb0L hb0R haDL haDR hθ_cand hT1 hT2 (heps_tight hty) ht23 h_ok
    | succ disc2 => cases disc2 with
      | zero =>
        rw [hdisc] at h_ok
        cases hw_pos : ngt wL 0
        · rw [hw_pos] at h_ok; cases h_ok
        · rw [hw_pos] at h_ok
          have hwL_pos : 0 < wL := by unfold ngt at hw_pos; have := Nat.ble_eq.mp hw_pos; change 0 + 1 ≤ wL at this; omega
          refine checkPrimalFused_sound P hvt hva hvb hM1_nn hM2_nn hT23_nn hM1_le hM2_le hb0L hb0R haDL haDR hθ_cand hT1 hT2 ?_ ht23 h_ok
          let qw := fdivHi qR_i wL
          let qwb := fmulHi qw b0_hi_i
          refine ⟨mkDE 0 qw qwb 0 0 0 qw, List.mem_cons_self, ?_⟩
          rw [mkDE_eq]; dsimp only [DmuEpEval]; rw [show toR 0 = 0 by norm_num [toR]]
          simp only [zero_sub, sub_self, zero_mul, add_zero, sub_zero]
          have hv0 := hB.2.2.2.2.2.2.1; have hv1 := hB.2.2.2.2.2.2.2.1
          have hom_nn : 0 ≤ om4_v P.v := by unfold om4_v; positivity
          have hq_nn : 0 ≤ P.q := div_nonneg (le_of_lt hB.2.2.2.2.1) (mul_nonneg (le_of_lt hB.2.1) (by linarith only [hB.1]))
          have hqw_ge : P.q / P.w ≤ toR qw := fdivHi_sound hq_nn hqR hwL hwL_pos
          have hqwb_ge : toR qw * P.β0 ≤ toR qwb := fmulHi_s (toR_nonneg qw) (by dsimp only [H4Prm.β0]; have := hB.2.2.2.2.2.2.2.2.1; positivity) (le_refl _) hb0R
          have h1v_nn : 0 ≤ 1 / P.v - 1 := by rw [sub_nonneg, le_div_iff₀ hv0]; linarith only [hv1]
          have heval_ge : (P.q / P.w) * (1 / P.v - P.H0A) ≤ -toR qw + toR qwb * om4_v P.v + toR qw / P.v := by
            have h1 : toR qw * (1 / P.v - 1) + toR qwb * om4_v P.v = -toR qw + toR qwb * om4_v P.v + toR qw / P.v := by ring
            rw [← h1, hX.1]
            have h2 : (P.q / P.w) * (1 / P.v - 1) ≤ toR qw * (1 / P.v - 1) := mul_le_mul_of_nonneg_right hqw_ge h1v_nn
            have h3 : (P.q / P.w) * P.β0 ≤ toR qwb := le_trans (mul_le_mul_of_nonneg_right hqw_ge (by dsimp only [H4Prm.β0]; have := hB.2.2.2.2.2.2.2.2.1; positivity)) hqwb_ge
            have h4 : (P.q / P.w) * (P.β0 * om4_v P.v) ≤ toR qwb * om4_v P.v := by
              rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h3 hom_nn
            nlinarith only [h2, h4]
          have hdmu_e : dmuD P c ≤ (P.q / P.w) * (1 / P.v - P.H0A) := by
            have hD0 := hB.2.1
            have hb0 : 0 < P.b := by linarith only [hB.1]
            have hA0 := hB.2.2.2.2.1
            have he0 : (0 : ℝ) < (P.e : ℝ) := Nat.cast_pos.mpr P.he
            have hrhs_nn : 0 ≤ (P.q / P.w) * (1 / P.v - P.H0A) := by
              have hle_inv : P.H0A ≤ 1 / P.v := le_trans hX.2.2.1 (by rw [le_div_iff₀ hv0]; linarith only [hv1])
              have hqw_nn : 0 ≤ P.q / P.w := div_nonneg hq_nn (div_nonneg zero_le_one (le_of_lt hb0))
              exact mul_nonneg hqw_nn (by linarith only [hle_inv])
            have hraw : dmuRaw P c / P.D ≤ (P.q / P.w) * (1 / P.v - P.H0A) := by
              have hHW_le : srHDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c) ≤ ((P.e - c : ℕ) : ℝ) := by
                have hr1c : P.d - P.m < P.r1 + c := by have := P.hr1; omega
                unfold srHDef; rw [if_neg (by omega)]
                have hyW0 : 0 ≤ (((P.r1 + c : ℕ) : ℝ) - P.b) / (P.D * P.b) := by
                  have : P.b < ((P.r1 + c : ℕ) : ℝ) := by exact_mod_cast hr1c
                  exact div_nonneg (by linarith only [this]) (mul_nonneg (le_of_lt hD0) (le_of_lt hb0))
                exact srHY_le_e hyW0 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              have hraw_le : dmuRaw P c ≤ (P.e : ℝ) - P.H0 := by
                unfold dmuRaw; have hce : (c : ℝ) + ((P.e - c : ℕ) : ℝ) = (P.e : ℝ) := by rw [Nat.cast_sub hc_e]; ring
                linarith only [hHW_le, hce]
              have hid : ((P.e : ℝ) - P.H0) / P.D = (P.q / P.w) * (1 / P.v - P.H0A) := by
                dsimp only [H4Prm.q, H4Prm.w, H4Prm.v, H4Prm.H0A]
                have hA0ne : P.A0 ≠ 0 := ne_of_gt hA0
                revert hA0ne; generalize P.A0 = A0; intro hA0ne
                field_simp [ne_of_gt hD0, ne_of_gt hb0, hA0ne, ne_of_gt he0]
              rw [← hid]; exact div_le_div_of_nonneg_right hraw_le (le_of_lt hD0)
            unfold dmuD; rw [max_div_of_nonneg 0 _ (le_of_lt hD0), zero_div]; exact max_le hrhs_nn hraw
          exact le_trans hdmu_e heval_ge
      | succ _ =>
        rw [hdisc] at h_ok
        cases hguard : band (band (ngt t3m 0) (match (generalizing := false) can_Dp1 with | true => false | false => true)) (nlt sL_eff sR_eff)
        · rw [hguard] at h_ok; cases h_ok
        · rw [hguard] at h_ok
          have hdp1_f : can_Dp1 = false := by
            cases hc : can_Dp1 with
            | false => rfl
            | true => rw [hc] at hguard; cases hnt : ngt t3m 0 <;> simp [band, hnt] at hguard
          have hs_lt : sL_eff < sR_eff := by
            rw [hdp1_f] at hguard
            cases hnt : ngt t3m 0 <;> simp only [band, hnt] at hguard
            · cases hguard
            · unfold nlt at hguard; have := Nat.ble_eq.mp hguard; change sL_eff + 1 ≤ sR_eff at this; omega
          have hc_D : c ≤ P.d - 2 := le_trans hc_b (hdp1 hdp1_f)
          exact scoup_sound P hvt hva hvb hc_b hc_D hc_e hpR_lt hy_le hs_lt hwL hpR (hsL hdp1_f) (hsR hdp1_f)
            hyL (hyW_le hc_D) hqR hb0L hb0R haDL haDR (hmA hc_D) (hmE hc_D) (hgW hc_D)
            hX1_pos hpX1 hX1_hi hexc hMc hC1 hM1_nn hM2_nn hT23_nn hM1_eq hM2_le
            hθ_cand hT1 hT2 ht23 h_ok
set_option maxHeartbeats 1200000 in
private lemma checkOneBin_b0_sound (P : H4Prm) {a_v b_v : ℝ} {vt : VTable}
    (hvt : VTableValid a_v b_v vt) (hva : a_v ≤ P.v) (hvb : P.v ≤ b_v)
    {can_Dp1 tightY : Bool}
    {t3m oid disc wL wR sL_eff sR_eff pL pR yL_i yW1_hi_i qR_i b0_lo_i b0_hi_i aD_lo_i aD_hi_i
     gap_lo extra_lo r_w_lo r_w_hi r0A_lo r0A_hi T2_c0 t2_c0_extra Q_om T2_c0_2 t2_c0_2 Q_om2
     a0 ch ce mc_ok f1L d_f1L
     mvtA1_hi mvtE1_hi gW1_lo tau_max_i u0c u0o u1c bWl dmuD_hi_i t_top gL_i gR_i xL xR : Nat}
    {mc_box : Option Nat} {u2_eps ep_tan_box : List DmuEp}
    {l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 : Nat}
    {α_raw : ℝ}
    (hb7 : 7 ≤ P.d - P.m)
    (hdp1 : can_Dp1 = false → P.d - P.m ≤ P.d - 2) (hdp1_t : can_Dp1 = true → P.m = 1)
    (hwR3 : 3 * wR < 65536) (hpR_lt : pR < 65536) (hsR1 : sR_eff ≤ 65536) (hy_le : yL_i ≤ yW1_hi_i)
    (hX0L_pos : 0 < xL) (hxR_le1 : xR ≤ 65536)
    (hwL : toR wL ≤ P.w) (hwR : P.w ≤ toR wR) (hpL : toR pL ≤ P.p) (hpR : P.p ≤ toR pR)
    (hsL : toR sL_eff ≤ P.s) (hsR : P.s ≤ toR sR_eff)
    (hyL : toR yL_i ≤ P.y) (hqR : P.q ≤ toR qR_i)
    (hb0L : toR b0_lo_i ≤ P.β0) (hb0R : P.β0 ≤ toR b0_hi_i)
    (haDL : toR aD_lo_i ≤ P.aD) (haDR : P.aD ≤ toR aD_hi_i)
    (hxL : toR xL ≤ P.X0) (hxR : P.X0 ≤ toR xR)
    (hgL : toR gL_i ≤ (P.X0 - P.p) / (1 - P.p)) (hgR : (P.X0 - P.p) / (1 - P.p) ≤ toR gR_i)
    (hgapL : toR gap_lo ≤ P.X0 - P.p) (hextraL : P.aD + toR extra_lo ≤ P.X0)
    (hrwL : toR r_w_lo ≤ toR wL / (1 - toR wL))
    (hrwR : P.w / (1 - P.w) ≤ toR r_w_hi) (hrwR1 : toR r_w_hi ≤ 1)
    (hr0AL : toR r0A_lo ≤ P.r0 / P.A0) (hr0AR : P.r0 / P.A0 ≤ toR r0A_hi) (hr0AR_pos : 0 < r0A_hi)
    (hQ2 : toR Q_om / (1 + P.w) ≤ toR Q_om2) (hT2c : toR T2_c0 / (1 + P.w) ≤ toR T2_c0_2)
    (ht2e : toR t2_c0_extra / (1 + P.w) ≤ toR t2_c0_2)
    (ha0 : toR a0 ≤ 1 / (2 * ((P.d - 1 - P.m : ℕ) : ℝ))) (ha0_lt1 : toR a0 < 1)
    (hch : 1 - toR a0 ≤ toR ch) (hce : P.w * (1 - P.w) / (1 - 2 * P.w) ≤ toR ce)
    (hf1L : toR f1L ≤ (1 - 2 * toR wL) * (1 - toR sR_eff * toR wL) / (1 - 5 / 2 * toR wL) ^ 2)
    (hdf1L : toR d_f1L ≤ ((3 - toR sR_eff) + (3 / 2 * toR sR_eff - 5) * toR wL) / (1 - 5 / 2 * toR wL) ^ 3)
    (hc0L : 2 * aD_lo_i ≤ l0) (hc0H : 2 * aD_hi_i ≤ h0)
    (ht_top_eq : t_top = nmin 65536 (fmulHi (Nat.sub 65536 pL) dmuD_hi_i))
    (hc_facts : ∀ c : ℕ, c ≤ P.d - P.m → c ≤ P.d - 1 → c ≤ P.e →
      dmuD P c ≤ toR dmuD_hi_i ∧
      (∃ ep ∈ ep_tan_box, dmuD P c ≤ DmuEpEval P.v ep) ∧
      (tightY = true → ∃ ep ∈ (mkDE u0c 0 0 0 u0o 0 0 ::
        mkDE u1c 0 0 0 (fmulLo (Nat.sub 65536 tau_max_i) u0o) (fmulLo tau_max_i bWl) 0 :: u2_eps),
        dmuD P c ≤ DmuEpEval P.v ep) ∧
      (c ≤ P.d - 2 →
        P.y + ((c : ℝ) / P.D) / P.b ≤ toR yW1_hi_i ∧
        min ((1 - (5 + P.y) / (5 + (P.y + ((c : ℝ) / P.D) / P.b))) / 2)
            (12 * P.v ^ 2 * (1 - (5 + P.y) / (5 + (P.y + ((c : ℝ) / P.D) / P.b)))) ≤ toR mvtA1_hi ∧
        min (5 * P.v * (1 - (5 + P.y) / (5 + (P.y + ((c : ℝ) / P.D) / P.b))) / 12)
            (12 * P.v ^ 3 * (1 - (5 + P.y) / (5 + (P.y + ((c : ℝ) / P.D) / P.b)))) ≤ toR mvtE1_hi ∧
        toR gW1_lo ≤
          P.q * ((1 - (16 * (P.y + ((c : ℝ) / P.D) / P.b) / (16 * (P.y + ((c : ℝ) / P.D) / P.b) + 1)) * omdA4_v P.v) / (5 + (P.y + ((c : ℝ) / P.D) / P.b)) +
                 16 * om4_v P.v / ((16 * P.y + 1) * (16 * (P.y + ((c : ℝ) / P.D) / P.b) + 1)))) ∧
      ((P.r0 - P.H0) / (P.A0 * P.b)) * max 0 (P.b * xVDef P.d P.m (thDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c)) -
        P.b * xVDef P.d P.m (thDef P.d P.m P.r1 P.r0 P.e)) / (xVDef P.d P.m (thDef P.d P.m P.r1 P.r0 P.e) - 1) ≤
        toR T2_c0 * dmuD P c + toR t2_c0_extra + toR Q_om * om4_v P.v)
    (hθ_cand : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → P.aD = (1 - θ) * toR aD_lo_i + θ * toR aD_hi_i →
      α_raw * (P.b1 * P.b2) / (P.A0 * P.dm1) ≤
        (1 - θ) * (CandEval P.v (Cand.mk l0 l1 l2 l3 l4 l5 l6 l7 l8) + 2 * toR aD_lo_i * (toR b0_lo_i - P.β0) * om4_v P.v) +
        θ * (CandEval P.v (Cand.mk h0 h1 h2 h3 h4 h5 h6 h7 h8) + 2 * toR aD_hi_i * (toR b0_lo_i - P.β0) * om4_v P.v))
    (h_mc_val : ∀ Mc_n : Nat, mobiusMcHiCore wL wR sL_eff sR_eff f1L d_f1L gL_i = Option.some Mc_n →
      match vt with
      | VTable.mk vL _ _ omR omdAL _ deL _ _ _ rows =>
        let vwL := fmulLo vL wL
        let needSt := band (ngt t3m 0) (ngt oid 0)
        let mayNeg := bor (bor (ngt l1 0) (ngt h1 0)) (bor (bor (ngt l6 0) (ngt h6 0)) (bor (bor (ngt l7 0) (ngt h7 0))
          (bor (bor (ngt l8 0) (ngt h8 0)) (bor (ngt l3 (Nat.mul 2 (fmulLo aD_lo_i b0_lo_i))) (ngt h3 (Nat.mul 2 (fmulLo aD_hi_i b0_lo_i)))))))
        let fin (M1 M2_adj exc_n C1_n Mc_n X1_hi sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 : Nat) : Bool :=
          let t23_ok := match (generalizing := false) mayNeg with
            | false => true
            | true => Nat.ble (Nat.add (Nat.add qc1 lp1) (Nat.add (fmulHi (Nat.add Q_om b0_hi_i) omR) (fmulHi sl1 dmuD_hi_i))) 65536
          match (generalizing := false) disc with
          | 0 => checkPrimalFused rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 b0_lo_i b0_hi_i M1 M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 aD_lo_i aD_hi_i t23_ok [mkDE dmuD_hi_i 0 0 0 0 0 0]
          | 1 => match (generalizing := false) tightY with
            | false => checkPrimalFused rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 b0_lo_i b0_hi_i M1 M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 aD_lo_i aD_hi_i t23_ok ep_tan_box
            | true =>
              let u1o := fmulLo (Nat.sub 65536 tau_max_i) u0o
              let u1d := fmulLo tau_max_i bWl
              checkPrimalFused rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 b0_lo_i b0_hi_i M1 M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 aD_lo_i aD_hi_i t23_ok
                (mkDE u0c 0 0 0 u0o 0 0 :: mkDE u1c 0 0 0 u1o u1d 0 :: u2_eps)
          | 2 => match (generalizing := false) ngt wL 0 with
            | false => false
            | true =>
              let qw := fdivHi qR_i wL
              let qwb := fmulHi qw b0_hi_i
              checkPrimalFused rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 b0_lo_i b0_hi_i M1 M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 aD_lo_i aD_hi_i t23_ok [mkDE 0 qw qwb 0 0 0 qw]
          | _ =>
            match (generalizing := false) band (band (ngt t3m 0) (match (generalizing := false) can_Dp1 with | true => false | false => true)) (nlt sL_eff sR_eff) with
            | false => false
            | true =>
              let bWlS := betaLo yL_i
              let bWhS := betaHi yW1_hi_i
              let bWmA := match (generalizing := false) Nat.ble mvtA1_hi omdAL with | true => bWlS | false => bWhS
              let bWmE := match (generalizing := false) Nat.ble mvtE1_hi deL with | true => bWlS | false => bWhS
              let u0cS := fmulHi (c5Hi yL_i) (Nat.add 65536 (fmulHi bWmA mvtA1_hi))
              let u0oS := fmulLo (c5Lo yW1_hi_i) bWlS
              let t_cap := match (generalizing := false) ngt vwL 0 with | true => nmin 65536 (fdivHi qR_i vwL) | false => 65536
              let tmL := nmin t_cap (fdivHi sL_eff (Nat.sub 65536 pR))
              let tmR := nmin t_cap (fdivHi sR_eff (Nat.sub 65536 pR))
              match (generalizing := false) checkScoupPt rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 wL b0_lo_i b0_hi_i aD_lo_i aD_hi_i bWlS bWmE u0cS u0oS mvtE1_hi gW1_lo exc_n C1_n Mc_n X1_hi M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 sL_eff tmL t23_ok with
              | false => false
              | true =>
                match (generalizing := false) checkScoupPt rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 wL b0_lo_i b0_hi_i aD_lo_i aD_hi_i bWlS bWmE u0cS u0oS mvtE1_hi gW1_lo exc_n C1_n Mc_n X1_hi M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 sR_eff tmR t23_ok with
                | false => false
                | true =>
                  let smid_lo := fmulLo t_cap (Nat.sub 65536 pR)
                  let smid_hi := fmulHi t_cap (Nat.sub 65536 pR)
                  match (generalizing := false) band (nlt sL_eff smid_hi) (nlt smid_lo sR_eff) with
                  | false => true
                  | true => checkScoupPt rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 wL b0_lo_i b0_hi_i aD_lo_i aD_hi_i bWlS bWmE u0cS u0oS mvtE1_hi gW1_lo exc_n C1_n Mc_n X1_hi M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 (nmax sL_eff smid_lo) t_cap t23_ok
        (match (generalizing := false) mobiusExcHi wR pL pR gL_i xL xR t_top a0 ch ce with
        | Option.none => false
        | Option.some exc_n =>
          let X1_lo := Nat.add xL (fmulLo r_w_lo (Nat.sub 65536 xL))
          let X1_hi := nmin 65536 (Nat.add xR (fmulHi r_w_hi (Nat.sub 65536 xR)))
          let C1_n := let c0 := fdivHi wR X1_lo
                let c1 := match (generalizing := false) ngt wR 0 with
                  | false => c0
                  | true => let iden := Nat.add (fdivLo xL wR) (fdivLo (Nat.sub 65536 xR) (Nat.sub 65536 wL))
                            match (generalizing := false) ngt iden 0 with | true => nmin c0 (fdivHi 65536 iden) | false => c0
                match (generalizing := false) nlt xR 65536 with | true => nmin c1 (fdivHi (Nat.sub 65536 wL) (Nat.sub 65536 xR)) | false => c1
          let ompX1 := Nat.sub 65536 (fdivLo pL X1_hi)
          let m1_c0 := Nat.add C1_n (fmulHi ompX1 Mc_n)
          let sMc := fmulLo (match (generalizing := false) can_Dp1 with | true => 65536 | false => sL_eff) Mc_n
          let m1_can := match (generalizing := false) Nat.ble sMc 65536 with
            | true => Nat.add Mc_n (fmulHi C1_n (Nat.sub 65536 sMc))
            | false => Nat.sub Mc_n (fmulLo (fdivLo wL X1_hi) (Nat.sub sMc 65536))
          let M1 := Nat.add exc_n (nmin m1_c0 m1_can)
          let M2_adj := fdivHi (Nat.add exc_n (Nat.add C1_n Mc_n)) (Nat.add 65536 wL)
          match (generalizing := false) t3m with
          | 0 =>
            match (generalizing := false) mobiusXw1Hi wR pR gL_i xL xR t_top a0 ch with
            | Option.none => false
            | Option.some xw1 =>
              let exp_sl := fmulHi r0A_hi (fmulHi (fmulHi (Nat.sub 65536 wL) (Nat.sub 65536 pL)) xw1)
              let sl1 := Nat.add T2_c0 exp_sl
              let sl2 := Nat.add T2_c0_2 (fdivHi exp_sl (Nat.add 65536 wL))
              fin M1 M2_adj exc_n C1_n Mc_n X1_hi sl1 t2_c0_extra sl2 t2_c0_2 0 0 0 0 0 0
          | _ =>
            let t3_opt : Option (Nat × Nat) := match (generalizing := false) t3m with
              | 1 => match (generalizing := false) mobiusT3Hi wL wR sL_eff sR_eff gL_i gR_i t_top r0A_hi with | Option.none => (Option.none : Option (Nat × Nat)) | Option.some v => Option.some (v, 0)
              | _ => rprodT3One (match (generalizing := false) can_Dp1 with | true => 65536 | false => sL_eff) (match (generalizing := false) can_Dp1 with | true => 65536 | false => sR_eff) pL pR wL wR r_w_lo r_w_hi xL xR (nmax gap_lo (Nat.sub xL pR)) gL_i t_top r0A_lo r0A_hi
            match (generalizing := false) t3_opt with
            | Option.none => false
            | Option.some (t3, cad_v) =>
              let st := match (generalizing := false) needSt with | false => 0 | true => contT3St pL pR wL wR r_w_hi xL xR t_top r0A_lo r0A_hi t3
              match (generalizing := false) mkT3Opt oid t3 st t_top wL wR pL T2_c0 t2_c0_extra T2_c0_2 t2_c0_2 cad_v xL extra_lo aD_lo_i aD_hi_i with
              | T3Opt.mk sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 => fin M1 M2_adj exc_n C1_n Mc_n X1_hi sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2) = true)
    (hmc_some : ∃ Mc_n : Nat, mobiusMcHiCore wL wR sL_eff sR_eff f1L d_f1L gL_i = Option.some Mc_n) :
    H4Primal P.d P.m P.r1 P.r0 P.e (max 0 α_raw) := by
  have _ := mc_ok; have _ := mc_box
  obtain ⟨Mc_n, hmc_eq⟩ := hmc_some
  have hok := h_mc_val Mc_n hmc_eq
  have hB := P.basics; have hX := P.x0_identities
  have hb0 : 0 < P.b := by linarith only [hB.1]
  have hb10 : 0 < P.b1 := by dsimp only [H4Prm.b1]; linarith [hB.1]
  have hb20 : 0 < P.b2 := by dsimp only [H4Prm.b2]; linarith [hB.1]
  have hdm10 := hB.2.2.2.1; have hA0 := hB.2.2.2.2.1; have hD0 := hB.2.1
  have hr0 : (0 : ℝ) < (P.r0 : ℝ) := Nat.cast_pos.mpr P.hr0
  have hw0 : 0 < P.w := div_pos one_pos hb0
  have hp0 : 0 < P.p := div_pos one_pos hdm10
  have hp_sw := hB.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hx0_gt1 := hX.2.2.2.2.2.2.2.2.1; have hX0_lt1 := hX.2.2.2.2.2.2.2.2.2.1; have hθ0_le1 := hX.2.2.2.2.2.2.2.2.2.2.1
  have hb5 : P.m + 5 ≤ P.d := by omega
  have hw7 : 1 / ((P.d - P.m : ℕ) : ℝ) ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hb7)
  have hwR3_r : 3 * toR wR < 1 := by unfold toR; have h1 : (3 * wR : ℝ) < 65536 := (by exact_mod_cast hwR3); linarith only [h1]
  have hwR_lt1 : toR wR < 1 := by linarith only [hwR3_r, toR_nonneg wR]
  have hsR1_r : toR sR_eff ≤ 1 := by unfold toR; have h1 : (sR_eff : ℝ) ≤ 65536 := Nat.cast_le.mpr hsR1; linarith only [h1]
  have hxR_le1_r : toR xR ≤ 1 := by unfold toR; have h1 : (xR : ℝ) ≤ 65536 := Nat.cast_le.mpr hxR_le1; linarith only [h1]
  have hMc_le := mobiusMcHiCore_sound P.d P.m (thDef P.d P.m P.r1 P.r0 P.e) hb5 hθ0_le1 hx0_gt1 hX0_lt1
    hwL hwR hw7 hwR3_r hsL hsR hsR1_r hgL hf1L hdf1L hmc_eq
  dsimp only at hMc_le
  cases vt with
  | mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows =>
  dsimp only at hok
  cases hexc_opt : mobiusExcHi wR pL pR gL_i xL xR t_top a0 ch ce with
  | none => rw [hexc_opt] at hok; cases hok
  | some exc_n =>
  rw [hexc_opt] at hok; dsimp only at hok
  set θ0 := thDef P.d P.m P.r1 P.r0 P.e
  set X1 := xVDef P.d (P.m + 1) θ0 / P.dm1
  have hX1_eq : X1 = P.X0 + (P.w / (1 - P.w)) * (1 - P.X0) := by
    have hbf := H4_base_facts P.d P.m P.r1 P.r0 P.e P.hd P.hm P.hmd P.hr1 P.hr0 P.he P.hr1e P.hH4
    have hx1 := hbf.2.2.2.1
    have hb1_c : ((P.d - P.m - 1 : ℕ) : ℝ) = P.b1 := by
      dsimp only [H4Prm.b1, H4Prm.b]; rw [Nat.cast_sub (by have := P.hmd; omega), Nat.cast_one]
    have hb2_c : ((P.d - P.m - 2 : ℕ) : ℝ) = P.b2 := by
      dsimp only [H4Prm.b2, H4Prm.b]; rw [Nat.cast_sub (by have := P.hmd; omega), Nat.cast_ofNat]
    dsimp only [X1, H4Prm.X0, H4Prm.w]; rw [hx1, hb1_c, hb2_c, ← hB.2.2.1]
    dsimp only [H4Prm.b1, H4Prm.b2]
    field_simp [ne_of_gt hb0, ne_of_gt hb10, ne_of_gt hdm10, show 1 - 1 / P.b ≠ 0 by
      have : 1 / P.b < 1 := (div_lt_one hb0).mpr (by linarith [hB.1]); linarith]; ring
  have hX0_pos : 0 < P.X0 := div_pos (by linarith only [hx0_gt1]) hdm10
  have h1mw_pos : 0 < 1 - P.w := by linarith only [hwR, hwR_lt1]
  have hX1_pos : 0 < X1 := by
    rw [hX1_eq]; positivity
  have hpX1 : P.p ≤ X1 := by
    have hpx : P.p < P.X0 := div_lt_div_of_pos_right hx0_gt1 hdm10
    rw [hX1_eq]; nlinarith only [hpx, hX0_lt1, div_nonneg (le_of_lt hw0) (le_of_lt h1mw_pos)]
  have hX1_le1 : X1 ≤ 1 := by
    rw [hX1_eq]; have h1 : P.w / (1 - P.w) ≤ 1 := by
      rw [div_le_one h1mw_pos]; linarith only [hwR, hwR3_r]
    nlinarith only [h1, hX0_lt1]
  let X1_lo := Nat.add xL (fmulLo r_w_lo (Nat.sub 65536 xL))
  let X1_hi := nmin 65536 (Nat.add xR (fmulHi r_w_hi (Nat.sub 65536 xR)))
  have hX1_lo_le : toR X1_lo ≤ X1 := by
    have hxL_le1 : xL ≤ 65536 := by
      have : toR xL ≤ 1 := le_trans hxL (le_of_lt hX0_lt1)
      unfold toR at this; exact_mod_cast (show (xL : ℝ) ≤ 65536 by linarith only [this])
    have h1 : toR r_w_lo ≤ P.w / (1 - P.w) := by
      refine le_trans hrwL ?_
      have h1wL : 0 < 1 - toR wL := by linarith only [hwL, hwR, hwR_lt1]
      rw [div_le_div_iff₀ h1wL h1mw_pos]; nlinarith only [hwL]
    have h2 : toR (fmulLo r_w_lo (Nat.sub 65536 xL)) ≤ (P.w / (1 - P.w)) * (1 - toR xL) := by
      have hs : toR (Nat.sub 65536 xL) = 1 - toR xL := by rw [toR_sub_eq hxL_le1, show toR 65536 = 1 by norm_num [toR]]
      rw [← hs]; exact fmulLo_sound h1 (le_refl _)
    have h3 : toR xL + (P.w / (1 - P.w)) * (1 - toR xL) ≤ X1 := by
      rw [hX1_eq]
      have hrw1 : P.w / (1 - P.w) ≤ 1 := by rw [div_le_one h1mw_pos]; linarith only [hwR, hwR3_r]
      nlinarith only [hxL, hrw1]
    dsimp only [X1_lo]; rw [toR_add]; linarith only [h2, h3]
  have hX1_hi_ge : X1 ≤ toR X1_hi := by
    dsimp only [X1_hi]; rw [toR_nmin, show toR 65536 = 1 by norm_num [toR]]
    refine le_min hX1_le1 ?_
    rw [toR_add]
    have hs : toR (Nat.sub 65536 xR) = 1 - toR xR := by rw [toR_sub_eq hxR_le1, show toR 65536 = 1 by norm_num [toR]]
    have h1 : (P.w / (1 - P.w)) * (1 - toR xR) ≤ toR (fmulHi r_w_hi (Nat.sub 65536 xR)) := by
      rw [← hs]; exact fmulHi_s (by positivity) (by rw [hs]; linarith only [hxR_le1_r]) hrwR (le_refl _)
    have h2 : X1 ≤ toR xR + (P.w / (1 - P.w)) * (1 - toR xR) := by
      rw [hX1_eq]
      have hrw1 : P.w / (1 - P.w) ≤ 1 := by rw [div_le_one h1mw_pos]; linarith only [hwR, hwR3_r]
      nlinarith only [hxR, hrw1]
    linarith only [h1, h2]
  let c0 := fdivHi wR X1_lo
  let c1 := match ngt wR 0 with
    | false => c0
    | true => let iden := Nat.add (fdivLo xL wR) (fdivLo (Nat.sub 65536 xR) (Nat.sub 65536 wL))
              match ngt iden 0 with | true => nmin c0 (fdivHi 65536 iden) | false => c0
  let C1_n := match nlt xR 65536 with | true => nmin c1 (fdivHi (Nat.sub 65536 wL) (Nat.sub 65536 xR)) | false => c1
  have hX1_lo_pos : 0 < X1_lo := by dsimp only [X1_lo]; change 0 < xL + fmulLo r_w_lo (65536 - xL); omega
  have hC1_c0 : P.w / X1 ≤ toR c0 := fdivHi_sound (le_of_lt hw0) hwR hX1_lo_le hX1_lo_pos
  have hC1_c1 : P.w / X1 ≤ toR c1 := by
    dsimp only [c1]; cases hwR_gt : ngt wR 0
    · exact hC1_c0
    · set iden := Nat.add (fdivLo xL wR) (fdivLo (Nat.sub 65536 xR) (Nat.sub 65536 wL))
      cases hi_gt : ngt iden 0
      · exact hC1_c0
      · rw [toR_nmin]; refine le_min hC1_c0 ?_
        have hi_pos : 0 < iden := by unfold ngt at hi_gt; have := Nat.ble_eq.mp hi_gt; change 0 + 1 ≤ iden at this; omega
        have hwR_pos : 0 < toR wR := lt_of_lt_of_le hw0 hwR
        have h1wL : 0 < 1 - toR wL := by linarith only [hwL, hwR, hwR_lt1]
        have h1 : toR (fdivLo xL wR) ≤ toR xL / toR wR := toR_fdivLo_le xL wR
        have h2 : toR (fdivLo (Nat.sub 65536 xR) (Nat.sub 65536 wL)) ≤ (1 - toR xR) / (1 - toR wL) := by
          have hs1 : toR (Nat.sub 65536 xR) = 1 - toR xR := by rw [toR_sub_eq hxR_le1, show toR 65536 = 1 by norm_num [toR]]
          have hs2 : toR (Nat.sub 65536 wL) = 1 - toR wL := by
            have : wL ≤ 65536 := by have : toR wL ≤ 1 := le_trans hwL (le_trans hwR (le_of_lt hwR_lt1)); unfold toR at this; exact_mod_cast (show (wL : ℝ) ≤ 65536 by linarith only [this])
            rw [toR_sub_eq this, show toR 65536 = 1 by norm_num [toR]]
          rw [← hs1, ← hs2]; exact toR_fdivLo_le _ _
        have hiden_le : toR iden ≤ toR xL / toR wR + (1 - toR xR) / (1 - toR wL) := by
          dsimp only [iden]; rw [toR_add]; linarith only [h1, h2]
        have hiden_pos : 0 < toR iden := by unfold toR; exact div_pos (Nat.cast_pos.mpr hi_pos) (by norm_num)
        have hwdiv := w_div_X1_le_inv hw0 hwL hwR hwR_lt1 hX0_pos (toR_nonneg xL) hxL hxR hxR_le1_r (lt_of_lt_of_le hiden_pos hiden_le)
        rw [← hX1_eq] at hwdiv
        exact le_trans hwdiv (fdivHi_sound zero_le_one (by norm_num [toR]) hiden_le hi_pos)
  have hC1_le : P.w / X1 ≤ toR C1_n := by
    dsimp only [C1_n]; cases hxR_lt : nlt xR 65536
    · exact hC1_c1
    · rw [toR_nmin]; refine le_min hC1_c1 ?_
      have hxR_lt' : xR < 65536 := by unfold nlt at hxR_lt; have := Nat.ble_eq.mp hxR_lt; change xR + 1 ≤ 65536 at this; omega
      have h1w : 0 < 1 - P.w := h1mw_pos
      have hX1_ge : (P.w / (1 - P.w)) * (1 - P.X0) ≤ X1 := by rw [hX1_eq]; linarith only [hX0_pos]
      have h1 : P.w / X1 ≤ (1 - P.w) / (1 - P.X0) := by
        rw [div_le_div_iff₀ hX1_pos (by linarith only [hX0_lt1])]
        have hmul := mul_le_mul_of_nonneg_left hX1_ge (le_of_lt h1w)
        have heq : (1 - P.w) * (P.w / (1 - P.w) * (1 - P.X0)) = P.w * (1 - P.X0) := by field_simp [ne_of_gt h1w]
        linarith only [hmul, heq]
      have hwL_le : wL ≤ 65536 := by
        have : toR wL ≤ 1 := le_trans hwL (le_trans hwR (le_of_lt hwR_lt1))
        unfold toR at this; exact_mod_cast (show (wL : ℝ) ≤ 65536 by linarith only [this])
      have hs1 : 1 - P.w ≤ toR (Nat.sub 65536 wL) := by rw [toR_sub_eq hwL_le, show toR 65536 = 1 by norm_num [toR]]; linarith only [hwL]
      have hs2 : toR (Nat.sub 65536 xR) ≤ 1 - P.X0 := by rw [toR_sub_eq (le_of_lt hxR_lt'), show toR 65536 = 1 by norm_num [toR]]; linarith only [hxR]
      exact le_trans h1 (fdivHi_sound (le_of_lt h1w) hs1 hs2 (by change 0 < 65536 - xR; omega))
  refine H4Primal_of_norm P fun c hc_b hc_dm1 hc_e => ?_
  have hS := P.step_facts hc_b hc_dm1 hc_e
  have hcf := hc_facts c hc_b hc_dm1 hc_e
  have hdmu_hi := hcf.1
  have ht_le : (1 - P.p) * dmuD P c ≤ toR t_top := by
    rw [ht_top_eq, toR_nmin, show toR 65536 = 1 by norm_num [toR]]
    refine le_min hS.2.2.2.2.2.1 ?_
    have hpL_le : pL ≤ 65536 := by
      have : toR pL ≤ 1 := le_trans hpL (le_trans hpR (by unfold toR; have : (pR : ℝ) < 65536 := Nat.cast_lt.mpr hpR_lt; linarith))
      unfold toR at this; exact_mod_cast (show (pL : ℝ) ≤ 65536 by linarith)
    have h1mp_le : 1 - P.p ≤ toR (Nat.sub 65536 pL) := by
      rw [toR_sub_eq hpL_le, show toR 65536 = 1 by norm_num [toR]]; linarith
    exact fmulHi_s (by rw [hB.2.2.2.2.2.2.2.2.2.2.1]; positivity) (div_nonneg (le_max_left _ _) (le_of_lt hD0)) h1mp_le hdmu_hi
  have hexc_le := mobiusExcHi_sound P.d P.m θ0 (thDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c))
    P.hmd hθ0_le1 hx0_gt1 hX0_lt1 hwR hpL hpR hgL hxL hxR (by rw [hS.2.2.2.1]; exact ht_le)
    ha0 ha0_lt1 hch hce hexc_opt
  dsimp only at hexc_le
  set θW := thDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c)
  set μ0 := P.b * xVDef P.d P.m θ0
  set μW := P.b * xVDef P.d P.m θW
  set x1 := xVDef P.d (P.m + 1) θ0
  set B1 := ∑ j ∈ Finset.Ico (P.m + 1) (P.d - 1), ↑(P.d - 1 - j) / (xVDef P.d j θ0 * (xVDef P.d j θ0 - 1))
  set P1 := ∏ j ∈ Finset.Ico (P.m + 1) (P.d - 1),
    xVDef P.d j (max θ0 θW) * (xVDef P.d j θ0 - 1) / (xVDef P.d j θ0 * (xVDef P.d j (max θ0 θW) - 1))
  set Mc := P.b1 * xVDef P.d (P.m + 2) θ0 *
    ∑ j ∈ Finset.Ico (P.m + 2) (P.d - 1), ↑(P.d - 1 - j) / (xVDef P.d j θ0 * (xVDef P.d j θ0 - 1))
  set exc_r := max 0 (max μ0 μW - P.b1 * x1 - 1) * B1 * P.dm1 / (P.b * P.b1 * P.b2)
  set Mc_r := Mc * P.dm1 / (P.b * P.b1 * P.b2)
  set M1 := exc_r + (P.w / X1 + (1 - P.p / X1) * Mc_r)
  set M2 := exc_r + (P.w / X1 + Mc_r)
  set T2 := ((P.r0 - P.H0) / (P.A0 * P.b)) * max 0 (μW - μ0) / (xVDef P.d P.m θ0 - 1)
  set T3 := (P.r0 / P.A0) * (max P.X0 (xVDef P.d P.m θW / P.dm1) * (1 - P1) / P.p)
  have hb1_c : ((P.d - P.m - 1 : ℕ) : ℝ) = P.b1 := by dsimp only [H4Prm.b1, H4Prm.b]; rw [Nat.cast_sub (by have := P.hmd; omega), Nat.cast_one]
  have hb2_c : ((P.d - P.m - 2 : ℕ) : ℝ) = P.b2 := by dsimp only [H4Prm.b2, H4Prm.b]; rw [Nat.cast_sub (by have := P.hmd; omega), Nat.cast_ofNat]
  rw [hb1_c, hb2_c] at hexc_le hMc_le
  have hB1_nn : 0 ≤ B1 := Finset.sum_nonneg fun j hj => by
    simp only [Finset.mem_Ico] at hj
    have hj1 : 1 < xVDef P.d j θ0 := lt_of_lt_of_le hx0_gt1 (by unfold xVDef; have : (P.m : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (by omega); nlinarith only [hθ0_le1, this])
    exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith only [hj1]) (by linarith only [hj1]))
  have hMc_nn : 0 ≤ Mc_r := by
    have hsum : 0 ≤ ∑ j ∈ Finset.Ico (P.m + 2) (P.d - 1), ↑(P.d - 1 - j) / (xVDef P.d j θ0 * (xVDef P.d j θ0 - 1)) :=
      Finset.sum_nonneg fun j hj => by
        simp only [Finset.mem_Ico] at hj
        have hj1 : 1 < xVDef P.d j θ0 := lt_of_lt_of_le hx0_gt1 (by unfold xVDef; have : (P.m : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (by omega); nlinarith only [hθ0_le1, this])
        exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith only [hj1]) (by linarith only [hj1]))
    have hx2 : 0 < xVDef P.d (P.m + 2) θ0 := lt_trans zero_lt_one (lt_of_lt_of_le hx0_gt1 (by
      unfold xVDef; have : (P.m : ℝ) ≤ ((P.m + 2 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega); nlinarith only [hθ0_le1, this]))
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hb10) (le_of_lt hx2)) hsum) (le_of_lt hdm10))
      (mul_nonneg (mul_nonneg (le_of_lt hb0) (le_of_lt hb10)) (le_of_lt hb20))
  have hexc_nn : 0 ≤ exc_r :=
    div_nonneg (mul_nonneg (mul_nonneg (le_max_left _ _) hB1_nn) (le_of_lt hdm10))
      (mul_nonneg (mul_nonneg (le_of_lt hb0) (le_of_lt hb10)) (le_of_lt hb20))
  have hM1_nn : 0 ≤ M1 := by
    have h1 : 0 ≤ 1 - P.p / X1 := by rw [sub_nonneg, div_le_one hX1_pos]; exact hpX1
    exact add_nonneg hexc_nn (add_nonneg (div_nonneg (le_of_lt hw0) (le_of_lt hX1_pos)) (mul_nonneg h1 hMc_nn))
  have hM2_nn : 0 ≤ M2 := add_nonneg hexc_nn (add_nonneg (div_nonneg (le_of_lt hw0) (le_of_lt hX1_pos)) hMc_nn)
  have hT2_nn : 0 ≤ T2 := by
    have hbf := H4_base_facts P.d P.m P.r1 P.r0 P.e P.hd P.hm P.hmd P.hr1 P.hr0 P.he P.hr1e P.hH4
    have hle := hbf.2.2.2.2.2.2.2.2.1
    dsimp only [T2]; exact div_nonneg (mul_nonneg (div_nonneg (by linarith only [hle]) (mul_nonneg (le_of_lt hA0) (le_of_lt hb0))) (le_max_left _ _)) (by linarith only [hx0_gt1])
  have hT3_t0 := T3_t3m0_bound P hc_b hc_dm1 hc_e
  have hT23_nn : 0 ≤ T2 + T3 := add_nonneg hT2_nn hT3_t0.1
  let ompX1 := Nat.sub 65536 (fdivLo pL X1_hi)
  let m1_c0 := Nat.add C1_n (fmulHi ompX1 Mc_n)
  let sL_use := match can_Dp1 with | true => 65536 | false => sL_eff
  let sMc := fmulLo sL_use Mc_n
  let m1_can := match Nat.ble sMc 65536 with
    | true => Nat.add Mc_n (fmulHi C1_n (Nat.sub 65536 sMc))
    | false => Nat.sub Mc_n (fmulLo (fdivLo wL X1_hi) (Nat.sub sMc 65536))
  let M1_n := Nat.add exc_n (nmin m1_c0 m1_can)
  let M2_adj := fdivHi (Nat.add exc_n (Nat.add C1_n Mc_n)) (Nat.add 65536 wL)
  have hM1_c0 : M1 ≤ toR (Nat.add exc_n m1_c0) := by
    have hdiv : toR (fdivLo pL X1_hi) ≤ P.p / X1 := fdivLo_sound hpL hX1_pos hX1_hi_ge
    have hle65 : fdivLo pL X1_hi ≤ 65536 := by
      have : toR (fdivLo pL X1_hi) ≤ 1 := le_trans hdiv ((div_le_one hX1_pos).mpr hpX1)
      unfold toR at this; exact_mod_cast (show (fdivLo pL X1_hi : ℝ) ≤ 65536 by linarith only [this])
    have homp : 1 - P.p / X1 ≤ toR ompX1 := by
      dsimp only [ompX1]; rw [toR_sub_eq hle65, show toR 65536 = 1 by norm_num [toR]]; linarith only [hdiv]
    have hmul : (1 - P.p / X1) * Mc_r ≤ toR (fmulHi ompX1 Mc_n) :=
      fmulHi_s (by rw [sub_nonneg, div_le_one hX1_pos]; exact hpX1) hMc_nn homp hMc_le
    dsimp only [M1, m1_c0]; simp only [toR_add]; linarith only [hexc_le, hC1_le, hmul]
  have hsL_use_le : toR sL_use ≤ P.s := by
    dsimp only [sL_use]; cases hdp : can_Dp1
    · exact hsL
    · rw [show toR 65536 = 1 by norm_num [toR]]; dsimp only [H4Prm.s, H4Prm.b, H4Prm.dm1]
      rw [hdp1_t hdp, div_self (ne_of_gt hdm10)]
  have hM1_can : M1 ≤ toR (Nat.add exc_n m1_can) := by
    have hcan := cont_M1_cancel (sL := toR sL_use) (le_of_lt hw0)
      (by have : toR sL_use * P.w ≤ P.s * P.w := mul_le_mul_of_nonneg_right hsL_use_le (le_of_lt hw0); linarith only [this, hp_sw])
      hX1_pos hpX1 hMc_le (toR_nonneg Mc_n)
    exact m1_scoup_pt_le (le_of_lt hw0) hwL hX1_pos hX1_hi_ge hexc_le hC1_le (by dsimp only [M1]; linarith only [hcan])
  have hM1_le : M1 ≤ toR M1_n := by
    dsimp only [M1_n]; rw [toR_add, toR_nmin]
    rw [toR_add] at hM1_c0 hM1_can
    have : M1 - toR exc_n ≤ min (toR m1_c0) (toR m1_can) := le_min (by linarith only [hM1_c0]) (by linarith only [hM1_can])
    linarith only [this]
  have hM2_le : M2 / (1 + P.w) ≤ toR M2_adj := by
    have hnum : M2 ≤ toR (Nat.add exc_n (Nat.add C1_n Mc_n)) := by simp only [toR_add]; dsimp only [M2]; linarith only [hexc_le, hC1_le, hMc_le]
    have hden : toR (Nat.add 65536 wL) ≤ 1 + P.w := by rw [toR_add, show toR 65536 = 1 by norm_num [toR]]; linarith only [hwL]
    exact fdivHi_sound hM2_nn hnum hden (by change 0 < 65536 + wL; omega)
  cases ht3m : t3m with
  | zero =>
    rw [ht3m] at hok; simp only at hok
    cases hxw : mobiusXw1Hi wR pR gL_i xL xR t_top a0 ch with
    | none => rw [hxw] at hok; cases hok
    | some xw1 =>
      rw [hxw] at hok; dsimp only at hok
      have hxw_le := mobiusXw1Hi_sound P.d P.m θ0 θW P.hmd hθ0_le1 hx0_gt1 hX0_lt1 hS.2.2.2.2.2.2.2
        hwR hpR hgL hxL hxR (by rw [hS.2.2.2.1]; exact ht_le) ha0 ha0_lt1 hch hxw
      dsimp only at hxw_le
      have hb1_eq' : ((P.d - 1 - P.m : ℕ) : ℝ) = P.b1 := by
        dsimp only [H4Prm.b1, H4Prm.b]; rw [show P.d - 1 - P.m = P.d - P.m - 1 by have := P.hmd; omega, Nat.cast_sub (by have := P.hmd; omega), Nat.cast_one]
      rw [hb1_eq'] at hxw_le
      let exp_sl := fmulHi r0A_hi (fmulHi (fmulHi (Nat.sub 65536 wL) (Nat.sub 65536 pL)) xw1)
      let sl1 := Nat.add T2_c0 exp_sl
      let sl2 := Nat.add T2_c0_2 (fdivHi exp_sl (Nat.add 65536 wL))
      have hexp_ge : (P.r0 / P.A0) * (1 - P.w) * (1 - P.p) * (max P.X0 (xVDef P.d P.m θW / P.dm1) * ((P.dm1 / P.b1) ^ 2 * B1)) ≤ toR exp_sl := by
        have hwL_le : wL ≤ 65536 := by
          have : toR wL ≤ 1 := le_trans hwL (le_trans hwR (le_of_lt hwR_lt1)); unfold toR at this; exact_mod_cast (show (wL : ℝ) ≤ 65536 by linarith)
        have hpL_le : pL ≤ 65536 := by
          have : toR pL ≤ 1 := le_trans hpL (le_trans hpR (by unfold toR; have : (pR : ℝ) < 65536 := Nat.cast_lt.mpr hpR_lt; linarith)); unfold toR at this; exact_mod_cast (show (pL : ℝ) ≤ 65536 by linarith)
        have h1mw : 1 - P.w ≤ toR (Nat.sub 65536 wL) := by rw [toR_sub_eq hwL_le, show toR 65536 = 1 by norm_num [toR]]; linarith
        have h1mp_le : 1 - P.p ≤ toR (Nat.sub 65536 pL) := by rw [toR_sub_eq hpL_le, show toR 65536 = 1 by norm_num [toR]]; linarith
        have h1 := fmulHi_s (le_of_lt h1mw_pos) (by rw [hB.2.2.2.2.2.2.2.2.2.2.1]; positivity) h1mw h1mp_le
        have h12_nn : 0 ≤ ((1 - P.w) * (1 - P.p)) * (max P.X0 (xVDef P.d P.m θW / P.dm1) * ((P.dm1 / P.b1) ^ 2 * B1)) :=
          mul_nonneg (mul_nonneg (le_of_lt h1mw_pos) (by rw [hB.2.2.2.2.2.2.2.2.2.2.1]; positivity))
            (mul_nonneg (le_trans (le_of_lt hX0_pos) (le_max_left _ _)) (mul_nonneg (sq_nonneg _) hB1_nn))
        have h2 := fmulHi_s (mul_nonneg (le_of_lt h1mw_pos) (by rw [hB.2.2.2.2.2.2.2.2.2.2.1]; positivity))
          (mul_nonneg (le_trans (le_of_lt hX0_pos) (le_max_left _ _)) (mul_nonneg (sq_nonneg _) hB1_nn)) h1 hxw_le
        have h3 := fmulHi_s (div_nonneg (le_of_lt hr0) (le_of_lt hA0)) h12_nn hr0AR h2
        linarith only [h3, show (P.r0 / P.A0) * (1 - P.w) * (1 - P.p) * (max P.X0 (xVDef P.d P.m θW / P.dm1) * ((P.dm1 / P.b1) ^ 2 * B1)) =
          (P.r0 / P.A0) * (((1 - P.w) * (1 - P.p)) * (max P.X0 (xVDef P.d P.m θW / P.dm1) * ((P.dm1 / P.b1) ^ 2 * B1))) by ring]
      have hT3_le : T3 ≤ toR exp_sl * dmuD P c := le_trans hT3_t0.2 (mul_le_mul_of_nonneg_right hexp_ge (div_nonneg (le_max_left _ _) (le_of_lt hD0)))
      have hT1_all : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → P.aD = (1 - θ) * toR aD_lo_i + θ * toR aD_hi_i →
          T2 + T3 ≤ toR t2_c0_extra + toR Q_om * om4_v P.v + ((1 - θ) * (toR 0 - toR 0) + θ * (-toR 0)) + toR sl1 * dmuD P c := fun θ _ _ _ => by
        rw [show toR 0 = 0 by norm_num [toR]]; simp only [sub_self, neg_zero, mul_zero, add_zero]
        dsimp only [sl1]; rw [toR_add]; linarith only [hcf.2.2.2.2, hT3_le]
      have hT2_all : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → P.aD = (1 - θ) * toR aD_lo_i + θ * toR aD_hi_i →
          (T2 + T3) / (1 + P.w) ≤ toR t2_c0_2 + toR Q_om2 * om4_v P.v + ((1 - θ) * (toR 0 - toR 0) + θ * (-toR 0)) + toR sl2 * dmuD P c := fun θ _ _ _ => by
        rw [show toR 0 = 0 by norm_num [toR]]; simp only [sub_self, neg_zero, mul_zero, add_zero]
        have hw1 : 0 < 1 + P.w := by linarith only [hw0]
        have h1 : (T2 + T3) / (1 + P.w) ≤ toR T2_c0 / (1 + P.w) * dmuD P c + toR t2_c0_extra / (1 + P.w) +
            toR Q_om / (1 + P.w) * om4_v P.v + toR exp_sl / (1 + P.w) * dmuD P c := by
          have hdiv := div_le_div_of_nonneg_right (add_le_add hcf.2.2.2.2 hT3_le) (le_of_lt hw1)
          linarith only [hdiv, show (toR T2_c0 * dmuD P c + toR t2_c0_extra + toR Q_om * om4_v P.v + toR exp_sl * dmuD P c) / (1 + P.w) =
            toR T2_c0 / (1 + P.w) * dmuD P c + toR t2_c0_extra / (1 + P.w) + toR Q_om / (1 + P.w) * om4_v P.v + toR exp_sl / (1 + P.w) * dmuD P c by ring]
        have hexp2 : toR exp_sl / (1 + P.w) ≤ toR (fdivHi exp_sl (Nat.add 65536 wL)) :=
          fdivHi_sound (toR_nonneg exp_sl) (le_refl _) (by rw [toR_add, show toR 65536 = 1 by norm_num [toR]]; linarith only [hwL]) (by change 0 < 65536 + wL; omega)
        have hom_nn : 0 ≤ om4_v P.v := by unfold om4_v; positivity
        have hdmu_nn : 0 ≤ dmuD P c := div_nonneg (le_max_left _ _) (le_of_lt hD0)
        dsimp only [sl2]; rw [toR_add]
        nlinarith only [h1, mul_le_mul_of_nonneg_right hT2c hdmu_nn, mul_le_mul_of_nonneg_right hexp2 hdmu_nn, mul_le_mul_of_nonneg_right hQ2 hom_nn, ht2e]
      exact checkOneBin_fin_sound P hvt hva hvb hc_b hc_dm1 hc_e (t3m := 0) hdp1 hpR_lt hy_le hwL hpR
        (fun _ => hsL) (fun _ => hsR) hyL (fun hcD => (hcf.2.2.2.1 hcD).1) hqR hb0L hb0R haDL haDR hc0L hc0H
        (fun hcD => (hcf.2.2.2.1 hcD).2.1) (fun hcD => (hcf.2.2.2.1 hcD).2.2.1) (fun hcD => (hcf.2.2.2.1 hcD).2.2.2)
        hdmu_hi hcf.2.1 hcf.2.2.1 hX1_pos hpX1 hX1_hi_ge hexc_le hMc_le hC1_le hM1_nn hM2_nn hT23_nn rfl hM1_le hM2_le
        hθ_cand hT1_all hT2_all hok
  | succ t3m' =>
    rw [ht3m] at hok; simp only at hok
    let t3_opt : Option (Nat × Nat) := match (generalizing := false) Nat.succ t3m' with
      | 1 => match (generalizing := false) mobiusT3Hi wL wR sL_eff sR_eff gL_i gR_i t_top r0A_hi with | Option.none => (Option.none : Option (Nat × Nat)) | Option.some v => Option.some (v, 0)
      | _ => rprodT3One (match (generalizing := false) can_Dp1 with | true => 65536 | false => sL_eff) (match (generalizing := false) can_Dp1 with | true => 65536 | false => sR_eff) pL pR wL wR r_w_lo r_w_hi xL xR (nmax gap_lo (Nat.sub xL pR)) gL_i t_top r0A_lo r0A_hi
    rcases ht3o : t3_opt with _ | ⟨t3, cad_v⟩
    · have ht3o' := ht3o; dsimp only [t3_opt] at ht3o'; rw [ht3o'] at hok; cases hok
    · have ht3o' := ht3o; dsimp only [t3_opt] at ht3o'; rw [ht3o'] at hok; dsimp only at hok
      set θM := max θ0 θW
      set θtop := θ0 + toR t_top * P.dm1 / (P.b * P.b1)
      have hb1_eq : (P.d : ℝ) - 1 - (P.m : ℝ) = P.b1 := by
        dsimp only [H4Prm.b1, H4Prm.b]; rw [Nat.cast_sub (by have := P.hmd; omega)]; ring
      have hXW_top_eq : xVDef P.d P.m θtop / P.dm1 = P.X0 + toR t_top / P.b := by
        dsimp only [H4Prm.X0, xVDef, θtop]; rw [hb1_eq]
        field_simp [ne_of_gt hdm10, ne_of_gt hb0, ne_of_gt hb10]; ring
      have ht_top_ident : ((P.d - P.m : ℕ) : ℝ) * (xVDef P.d P.m θtop / ↑(P.d - 1) - xVDef P.d P.m θ0 / ↑(P.d - 1)) = toR t_top := by
        change P.b * (xVDef P.d P.m θtop / P.dm1 - P.X0) = toR t_top
        rw [hXW_top_eq]; field_simp [ne_of_gt hb0]; ring
      have hθ0M : θ0 ≤ θM := le_max_left _ _
      have hθM_le_top : θM ≤ θtop := by
        have h1 := hS.2.2.2.2.1
        have h2 : P.b * (xVDef P.d P.m θM / P.dm1 - P.X0) ≤ P.b * (xVDef P.d P.m θtop / P.dm1 - P.X0) := by
          rw [ht_top_ident]; linarith
        have h3 : xVDef P.d P.m θM ≤ xVDef P.d P.m θtop :=
          (div_le_div_iff_of_pos_right hdm10).mp (by linarith [(mul_le_mul_iff_of_pos_left hb0).mp h2])
        unfold xVDef at h3; rw [hb1_eq] at h3; nlinarith only [h3, hb10]
      have hr0A_hi_pos_r : 0 < toR r0A_hi := by unfold toR; exact div_pos (Nat.cast_pos.mpr hr0AR_pos) (by norm_num)
      have htop_lt1_and_bound :
          xVDef P.d P.m θtop / P.dm1 < 1 ∧ θtop ≤ 1 ∧
          (P.r0 / P.A0) * (xVDef P.d P.m θtop / P.dm1 * (1 - ∏ j ∈ Finset.Ico (P.m + 1) (P.d - 1),
            xVDef P.d j θtop * (xVDef P.d j θ0 - 1) / (xVDef P.d j θ0 * (xVDef P.d j θtop - 1))) / P.p) ≤
            toR t3 - toR cad_v * (P.X0 - toR xL) ∧
          xVDef P.d P.m θtop / P.dm1 * (1 - ∏ j ∈ Finset.Ico (P.m + 1) (P.d - 1),
            xVDef P.d j θtop * (xVDef P.d j θ0 - 1) / (xVDef P.d j θ0 * (xVDef P.d j θtop - 1))) / P.p ≤
            toR t3 / toR r0A_hi := by
        cases t3m' with
        | zero =>
          dsimp only [t3_opt] at ht3o
          cases hm3 : mobiusT3Hi wL wR sL_eff sR_eff gL_i gR_i t_top r0A_hi with
          | none => rw [hm3] at ht3o; cases ht3o
          | some v =>
            rw [hm3] at ht3o; dsimp only at ht3o; cases ht3o
            have hXtop_lt1 : xVDef P.d P.m θtop / P.dm1 < 1 := by
              cases ht0 : t_top with
              | zero =>
                rw [hXW_top_eq, ht0, show toR 0 = 0 by norm_num [toR], zero_div, add_zero]; exact hX0_lt1
              | succ t' =>
                unfold mobiusT3Hi at hm3; rw [ht0] at hm3
                have hraw_lt : Nat.add gR_i (fmulHi (Nat.add (fmulHi sR_eff (Nat.sub 65536 gR_i)) (t' + 1)) wR) < 65536 := by
                  by_contra hge; push Not at hge
                  have hble : Nat.ble 65536 (Nat.add gR_i (fmulHi (Nat.add (fmulHi sR_eff (Nat.sub 65536 gR_i)) (t' + 1)) wR)) = true := Nat.ble_eq.mpr hge
                  cases h1 : bor (bor (Nat.ble 65536 (Nat.mul 3 wR)) (Nat.ble 65536 gR_i)) (ngt gL_i gR_i)
                  · rw [h1] at hm3; simp only at hm3
                    cases hd0 : Nat.sub 65536 (Nat.div (Nat.mul 3 wL) 2)
                    · rw [hd0] at hm3; simp only at hm3; cases hm3
                    · rw [hd0] at hm3; simp only at hm3; rw [hble] at hm3
                      have hbt : ∀ b : Bool, bor b true = true := fun b => by cases b <;> rfl
                      rw [hbt] at hm3; simp only at hm3; cases hm3
                  · rw [h1] at hm3; simp only at hm3; cases hm3
                have hgR_lt : gR_i < 65536 := by change gR_i + _ < 65536 at hraw_lt; omega
                have hX0_g : P.X0 = (P.X0 - P.p) / (1 - P.p) + P.s * (1 - (P.X0 - P.p) / (1 - P.p)) * P.w := by
                  have h1mp0 : 0 < 1 - P.p := by rw [hB.2.2.2.2.2.2.2.2.2.2.1]; positivity
                  have hsw : P.s * (1 - (P.X0 - P.p) / (1 - P.p)) * P.w = P.p * (1 - (P.X0 - P.p) / (1 - P.p)) := by rw [hp_sw]; ring
                  rw [hsw]; generalize P.X0 = X0; generalize P.p = p at h1mp0 ⊢; field_simp [ne_of_gt h1mp0]; ring
                have hmon : (P.X0 - P.p) / (1 - P.p) + P.s * (1 - (P.X0 - P.p) / (1 - P.p)) * P.w ≤
                    toR gR_i + toR sR_eff * (1 - toR gR_i) * P.w := by
                  have hg_le1 : toR gR_i ≤ 1 := by unfold toR; have : (gR_i : ℝ) < 65536 := Nat.cast_lt.mpr hgR_lt; linarith
                  have h1 : (P.X0 - P.p) / (1 - P.p) + P.s * (1 - (P.X0 - P.p) / (1 - P.p)) * P.w ≤
                      (P.X0 - P.p) / (1 - P.p) + toR sR_eff * (1 - (P.X0 - P.p) / (1 - P.p)) * P.w := by
                    have h1le : (P.X0 - P.p) / (1 - P.p) ≤ 1 := by
                      have h1mp0 : 0 < 1 - P.p := by rw [hB.2.2.2.2.2.2.2.2.2.2.1]; positivity
                      rw [div_le_one h1mp0]; linarith only [hX0_lt1]
                    have h1m : 0 ≤ (1 - (P.X0 - P.p) / (1 - P.p)) * P.w := mul_nonneg (by linarith only [h1le]) (le_of_lt hw0)
                    nlinarith only [hsR, h1m]
                  have h2 : 0 ≤ 1 - toR sR_eff * P.w := by nlinarith only [hw0, hwR, hwR_lt1, hsR1_r, toR_nonneg sR_eff]
                  nlinarith only [h1, h2, hgR]
                have hstep : P.X0 + toR (t' + 1) / P.b ≤
                    toR (Nat.add gR_i (fmulHi (Nat.add (fmulHi sR_eff (Nat.sub 65536 gR_i)) (t' + 1)) wR)) := by
                  have h1 : P.X0 + toR (t' + 1) / P.b ≤ toR gR_i + (toR sR_eff * (1 - toR gR_i) + toR (t' + 1)) * P.w := by
                    have hw_b : toR (t' + 1) / P.b = toR (t' + 1) * P.w := by dsimp only [H4Prm.w]; ring
                    linarith only [hX0_g, hmon, hw_b]
                  have hs_g : toR (Nat.sub 65536 gR_i) = 1 - toR gR_i := by
                    rw [toR_sub_eq (le_of_lt hgR_lt), show toR 65536 = 1 by norm_num [toR]]
                  have hm1 : toR sR_eff * (1 - toR gR_i) ≤ toR (fmulHi sR_eff (Nat.sub 65536 gR_i)) := by
                    rw [← hs_g]; exact toR_le_fmulHi _ _
                  have hm2 : (toR sR_eff * (1 - toR gR_i) + toR (t' + 1)) * P.w ≤
                      toR (fmulHi (Nat.add (fmulHi sR_eff (Nat.sub 65536 gR_i)) (t' + 1)) wR) := by
                    have hg_le1' : toR gR_i ≤ 1 := by unfold toR; have : (gR_i : ℝ) < 65536 := Nat.cast_lt.mpr hgR_lt; linarith
                    exact fmulHi_s (by nlinarith only [toR_nonneg sR_eff, toR_nonneg (t' + 1), hg_le1'])
                      (le_of_lt hw0) (by rw [toR_add]; linarith only [hm1]) hwR
                  rw [toR_add]; linarith only [h1, hm2]
                rw [hXW_top_eq, ht0]
                have hlt1 : toR (Nat.add gR_i (fmulHi (Nat.add (fmulHi sR_eff (Nat.sub 65536 gR_i)) (t' + 1)) wR)) < 1 := by
                  unfold toR; have : ((Nat.add gR_i (fmulHi (Nat.add (fmulHi sR_eff (Nat.sub 65536 gR_i)) (t' + 1)) wR) : ℕ) : ℝ) < 65536 := Nat.cast_lt.mpr hraw_lt; linarith
                exact lt_of_le_of_lt hstep hlt1
            have hθtop1 : θtop ≤ 1 := by
              have h1 : xVDef P.d P.m θtop ≤ P.dm1 := le_of_lt ((div_lt_one hdm10).mp hXtop_lt1)
              have hdm : P.dm1 = (P.d : ℝ) - 1 := by dsimp only [H4Prm.dm1]; rw [Nat.cast_sub (by have := P.hd; omega), Nat.cast_one]
              unfold xVDef at h1; rw [hb1_eq] at h1; nlinarith only [h1, hdm, hb1_eq, hb10]
            have hm3s := mobiusT3Hi_sound P.d P.m θ0 θtop (P.r0 / P.A0) P.hm P.hmd (le_trans hθ0M hθM_le_top) hθtop1
              hx0_gt1 hXtop_lt1 (div_pos hr0 hA0) hwL hwR hw7 hsL hsR hsR1_r hgL hgR ht_top_ident hr0AR hm3
            have hm3s_hi := mobiusT3Hi_sound P.d P.m θ0 θtop (toR r0A_hi) P.hm P.hmd (le_trans hθ0M hθM_le_top) hθtop1
              hx0_gt1 hXtop_lt1 hr0A_hi_pos_r hwL hwR hw7 hsL hsR hsR1_r hgL hgR ht_top_ident (le_refl _) hm3
            dsimp only at hm3s hm3s_hi
            refine ⟨hXtop_lt1, hθtop1, ?_, (le_div_iff₀ hr0A_hi_pos_r).mpr (by linarith)⟩
            rw [show toR 0 = 0 by norm_num [toR], zero_mul, sub_zero]; exact hm3s
        | succ _ =>
          simp only [t3_opt] at ht3o
          have hXW_hi_lt : Nat.add xR (fmulHi wR t_top) < 65536 := by
            unfold rprodT3One at ht3o; dsimp only at ht3o
            cases h1 : band (band (nlt (Nat.add xR (fmulHi wR t_top)) 65536) (nlt xR 65536)) (nlt (Nat.mul 3 wR) 65536)
            · rw [h1] at ht3o; cases ht3o
            · unfold band nlt at h1
              cases h2 : Nat.ble (Nat.add (Nat.add xR (fmulHi wR t_top)) 1) 65536
              · rw [h2] at h1; simp only at h1; cases h1
              · have := Nat.ble_eq.mp h2; change (xR + fmulHi wR t_top) + 1 ≤ 65536 at this; change xR + fmulHi wR t_top < 65536; omega
          have hXtop_lt1 : xVDef P.d P.m θtop / P.dm1 < 1 := by
            rw [hXW_top_eq]
            have h1 : toR t_top / P.b = P.w * toR t_top := by dsimp only [H4Prm.w]; ring
            have h2 : P.w * toR t_top ≤ toR (fmulHi wR t_top) := fmulHi_s (le_of_lt hw0) (toR_nonneg t_top) hwR (le_refl _)
            have h3 : toR (Nat.add xR (fmulHi wR t_top)) < 1 := by
              unfold toR; have : ((Nat.add xR (fmulHi wR t_top) : ℕ) : ℝ) < 65536 := Nat.cast_lt.mpr hXW_hi_lt; linarith
            rw [toR_add] at h3; linarith
          have hθtop1 : θtop ≤ 1 := by
            have h1 : xVDef P.d P.m θtop ≤ P.dm1 := le_of_lt ((div_lt_one hdm10).mp hXtop_lt1)
            have hdm : P.dm1 = (P.d : ℝ) - 1 := by dsimp only [H4Prm.dm1]; rw [Nat.cast_sub (by have := P.hd; omega), Nat.cast_one]
            unfold xVDef at h1; rw [hb1_eq] at h1; nlinarith only [h1, hdm, hb1_eq, hb10]
          have hsR_use : P.s ≤ toR (match (generalizing := false) can_Dp1 with | true => 65536 | false => sR_eff) := by
            cases hdp : can_Dp1
            · exact hsR
            · rw [show toR 65536 = 1 by norm_num [toR]]; dsimp only [H4Prm.s, H4Prm.b, H4Prm.dm1]
              rw [hdp1_t hdp, div_self (ne_of_gt hdm10)]
          have hgap_eff : toR (nmax gap_lo (Nat.sub xL pR)) ≤ P.X0 - P.p := by
            rw [toR_nmax]; refine max_le hgapL ?_
            by_cases hle : pR ≤ xL
            · rw [toR_sub_eq hle]; linarith
            · have hz : Nat.sub xL pR = 0 := Nat.sub_eq_zero_of_le (by omega)
              rw [hz, show toR 0 = 0 by norm_num [toR]]; linarith only [div_lt_div_of_pos_right hx0_gt1 hdm10]
          have ht_le1 : toR t_top ≤ 1 := by
            rw [ht_top_eq, toR_nmin, show toR 65536 = 1 by norm_num [toR]]; exact min_le_left _ _
          have hrwR' : 1 / ((P.d - 1 - P.m : ℕ) : ℝ) ≤ toR r_w_hi := by
            have : P.w / (1 - P.w) = 1 / ((P.d - 1 - P.m : ℕ) : ℝ) := by
              have h1 : ((P.d - 1 - P.m : ℕ) : ℝ) = P.b1 := by
                dsimp only [H4Prm.b1, H4Prm.b]; rw [show P.d - 1 - P.m = P.d - P.m - 1 by have := P.hmd; omega, Nat.cast_sub (by have := P.hmd; omega), Nat.cast_one]
              rw [h1]; dsimp only [H4Prm.w, H4Prm.b1]; field_simp [ne_of_gt hb0, ne_of_gt hb10]
            rwa [← this]
          have hrp := rprodT3One_sound P.d P.m θ0 θtop (P.r0 / P.A0) P.hm hb5 (le_trans hθ0M hθM_le_top) hθtop1
            hx0_gt1 (div_pos hr0 hA0) hsL_use_le hsR_use hpL hpR (by unfold toR; have : (pR : ℝ) < 65536 := Nat.cast_lt.mpr hpR_lt; linarith)
            hwL hwR hrwL hrwR' hrwR1 hxL hxR hgap_eff hgL ht_top_ident ht_le1 hr0AL hr0AR ht3o
          have hrp_hi := rprodT3One_sound P.d P.m θ0 θtop (toR r0A_hi) P.hm hb5 (le_trans hθ0M hθM_le_top) hθtop1
            hx0_gt1 hr0A_hi_pos_r hsL_use_le hsR_use hpL hpR (by unfold toR; have : (pR : ℝ) < 65536 := Nat.cast_lt.mpr hpR_lt; linarith)
            hwL hwR hrwL hrwR' hrwR1 hxL hxR hgap_eff hgL ht_top_ident ht_le1 (le_trans hr0AL hr0AR) (le_refl _) ht3o
          dsimp only at hrp hrp_hi
          have hcad_nn : 0 ≤ toR cad_v * (P.X0 - toR xL) := mul_nonneg (toR_nonneg cad_v) (by linarith)
          exact ⟨hXtop_lt1, hθtop1, hrp, (le_div_iff₀ hr0A_hi_pos_r).mpr (by linarith)⟩
      obtain ⟨hXtop_lt1, hθtop1, hT3_top_bound, hU⟩ := htop_lt1_and_bound
      have hT3_mono : T3 ≤ (P.r0 / P.A0) * (xVDef P.d P.m θtop / P.dm1 * (1 - ∏ j ∈ Finset.Ico (P.m + 1) (P.d - 1),
          xVDef P.d j θtop * (xVDef P.d j θ0 - 1) / (xVDef P.d j θ0 * (xVDef P.d j θtop - 1))) / P.p) := by
        have hXWM_eq : xVDef P.d P.m θM / P.dm1 = max P.X0 (xVDef P.d P.m θW / P.dm1) := by
          dsimp only [H4Prm.X0, xVDef, θM]; rw [hb1_eq]
          rcases le_total θ0 θW with h | h
          · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right (by nlinarith only [h, hb10]) (le_of_lt hdm10))]
          · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right (by nlinarith only [h, hb10]) (le_of_lt hdm10))]
        have hXWM_le_top : xVDef P.d P.m θM / P.dm1 ≤ xVDef P.d P.m θtop / P.dm1 := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hdm10); unfold xVDef; rw [hb1_eq]; nlinarith only [hθM_le_top, hb10]
        have hP1_le : ∏ j ∈ Finset.Ico (P.m + 1) (P.d - 1),
            xVDef P.d j θtop * (xVDef P.d j θ0 - 1) / (xVDef P.d j θ0 * (xVDef P.d j θtop - 1)) ≤ P1 := by
          refine Finset.prod_le_prod (fun j hj => ?_) (fun j hj => ?_)
          · simp only [Finset.mem_Ico] at hj
            have h1 : 1 < xVDef P.d j θ0 := lt_of_lt_of_le hx0_gt1 (by unfold xVDef; have hmj : (P.m : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (by omega); nlinarith only [hθ0_le1, hmj])
            have h2 : xVDef P.d j θ0 ≤ xVDef P.d j θtop := by
              unfold xVDef; have hdj : (0 : ℝ) ≤ (P.d : ℝ) - 1 - (j : ℝ) := by
                have : (j : ℝ) ≤ ((P.d - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
                rw [Nat.cast_sub (by have := P.hd; omega), Nat.cast_one] at this; linarith
              nlinarith only [hθ0M, hθM_le_top, hdj]
            exact div_nonneg (mul_nonneg (by linarith only [h1, h2]) (by linarith only [h1])) (mul_nonneg (by linarith only [h1]) (by linarith only [h1, h2]))
          · simp only [Finset.mem_Ico] at hj
            have h1 : 1 < xVDef P.d j θ0 := lt_of_lt_of_le hx0_gt1 (by unfold xVDef; have hmj : (P.m : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (by omega); nlinarith only [hθ0_le1, hmj])
            have hdj : (0 : ℝ) ≤ (P.d : ℝ) - 1 - (j : ℝ) := by
              have : (j : ℝ) ≤ ((P.d - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
              rw [Nat.cast_sub (by have := P.hd; omega), Nat.cast_one] at this; linarith
            have h2 : xVDef P.d j θ0 ≤ xVDef P.d j θM := by unfold xVDef; nlinarith only [hθ0M, hdj]
            have h3 : xVDef P.d j θM ≤ xVDef P.d j θtop := by unfold xVDef; nlinarith only [hθM_le_top, hdj]
            rw [div_le_div_iff₀ (mul_pos (by linarith only [h1]) (by linarith only [h1, h2, h3])) (mul_pos (by linarith only [h1]) (by linarith only [h1, h2]))]
            have hd : xVDef P.d j θM * (xVDef P.d j θ0 - 1) * (xVDef P.d j θ0 * (xVDef P.d j θtop - 1)) -
                xVDef P.d j θtop * (xVDef P.d j θ0 - 1) * (xVDef P.d j θ0 * (xVDef P.d j θM - 1)) =
                xVDef P.d j θ0 * (xVDef P.d j θ0 - 1) * (xVDef P.d j θtop - xVDef P.d j θM) := by ring
            have hnn : 0 ≤ xVDef P.d j θ0 * (xVDef P.d j θ0 - 1) * (xVDef P.d j θtop - xVDef P.d j θM) :=
              mul_nonneg (mul_nonneg (by linarith only [h1]) (by linarith only [h1])) (by linarith only [h3])
            linarith only [hd, hnn]
        have hP1_le1 : P1 ≤ 1 := by
          have h1 := hT3_t0.1
          have hXpos : 0 < max P.X0 (xVDef P.d P.m θW / P.dm1) := lt_of_lt_of_le hX0_pos (le_max_left _ _)
          by_contra hgt; push Not at hgt
          have : (P.r0 / P.A0) * (max P.X0 (xVDef P.d P.m θW / P.dm1) * (1 - P1) / P.p) < 0 :=
            mul_neg_of_pos_of_neg (div_pos hr0 hA0) (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hXpos (by linarith)) hp0)
          linarith
        dsimp only [T3]; rw [← hXWM_eq]
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (le_of_lt hp0)) (div_nonneg (le_of_lt hr0) (le_of_lt hA0))
        exact mul_le_mul hXWM_le_top (by linarith) (by linarith) (le_trans (le_trans (le_of_lt hX0_pos) (by rw [hXWM_eq]; exact le_max_left _ _)) hXWM_le_top)
      have hT3_plain : T3 ≤ toR t3 - toR cad_v * (P.X0 - toR xL) := le_trans hT3_mono hT3_top_bound
      let needSt := band (ngt (Nat.succ t3m') 0) (ngt oid 0)
      let st := match needSt with | false => 0 | true => contT3St pL pR wL wR r_w_hi xL xR t_top r0A_lo r0A_hi t3
      have hT3_st : T3 ≤ toR t3 - toR st * (toR t_top - (1 - P.p) * dmuD P c) - toR cad_v * (P.X0 - toR xL) := by
        dsimp only [st]; cases needSt
        · rw [show toR 0 = 0 by norm_num [toR], zero_mul, sub_zero]; exact hT3_plain
        · have hst_c := contT3St_sound P.d P.m θ0 θM θtop P.hmd hθ0M hθM_le_top hθtop1 hx0_gt1 hXtop_lt1
            (div_pos hr0 hA0) hpL hpR hwL hwR (le_of_lt hwR_lt1) hrwR hxL hxR ht_top_ident hr0AL hr0AR_pos hU
          dsimp only at hst_c
          have hXWM_eq : xVDef P.d P.m θM / P.dm1 = max P.X0 (xVDef P.d P.m θW / P.dm1) := by
            dsimp only [H4Prm.X0, xVDef, θM]; rw [hb1_eq]
            rcases le_total θ0 θW with h | h
            · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right (by nlinarith only [h, hb10]) (le_of_lt hdm10))]
            · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right (by nlinarith only [h, hb10]) (le_of_lt hdm10))]
          change (P.r0 / P.A0) * (xVDef P.d P.m θM / P.dm1 * (1 - P1) / P.p) ≤
            (P.r0 / P.A0) * (xVDef P.d P.m θtop / P.dm1 * (1 - ∏ j ∈ Finset.Ico (P.m + 1) (P.d - 1),
              xVDef P.d j θtop * (xVDef P.d j θ0 - 1) / (xVDef P.d j θ0 * (xVDef P.d j θtop - 1))) / P.p) -
            toR (contT3St pL pR wL wR r_w_hi xL xR t_top r0A_lo r0A_hi t3) *
              (toR t_top - P.b * (xVDef P.d P.m θM / P.dm1 - P.X0)) at hst_c
          rw [hS.2.2.2.2.1, hXWM_eq] at hst_c
          dsimp only [T3]
          linarith only [hst_c, hT3_top_bound]
      have hmk := mkT3Opt_sound P (oid := oid) (t3 := t3) (st := st) (t_top := t_top) (wL := wL) (wR := wR) (pL := pL)
        (T2_c0 := T2_c0) (t2_c0_extra := t2_c0_extra) (T2_c0_2 := T2_c0_2) (t2_c0_2 := t2_c0_2)
        (cad := cad_v) (xL := xL) (extra_lo := extra_lo) (aD_lo := aD_lo_i) (aD_hi := aD_hi_i)
        (Q_om := Q_om) (Q_om2 := Q_om2) (dmuD_v := dmuD P c) (T2 := T2) (T3 := T3)
        hwL hwR hpL hQ2 hT2c ht2e (div_nonneg (le_max_left _ _) (le_of_lt hD0)) ht_le hextraL hxL hcf.2.2.2.2 hT3_st hT3_plain
      cases hmkt : mkT3Opt oid t3 st t_top wL wR pL T2_c0 t2_c0_extra T2_c0_2 t2_c0_2 cad_v xL extra_lo aD_lo_i aD_hi_i with
      | mk sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 =>
        rw [hmkt] at hmk hok
        exact checkOneBin_fin_sound P hvt hva hvb hc_b hc_dm1 hc_e hdp1 hpR_lt hy_le hwL hpR
          (fun _ => hsL) (fun _ => hsR) hyL (fun hcD => (hcf.2.2.2.1 hcD).1) hqR hb0L hb0R haDL haDR hc0L hc0H
          (fun hcD => (hcf.2.2.2.1 hcD).2.1) (fun hcD => (hcf.2.2.2.1 hcD).2.2.1) (fun hcD => (hcf.2.2.2.1 hcD).2.2.2)
          hdmu_hi hcf.2.1 hcf.2.2.1 hX1_pos hpX1 hX1_hi_ge hexc_le hMc_le hC1_le hM1_nn hM2_nn hT23_nn rfl hM1_le hM2_le
          hθ_cand hmk.1 hmk.2 hok
private lemma dmuD_le_cap_e (P : H4Prm) {c : ℕ} (hc_b : c ≤ P.d - P.m) (hc_dm1 : c ≤ P.d - 1) (hc_e : c ≤ P.e) :
    dmuD P c ≤ (P.q / P.w) * (1 / P.v - P.H0A) := by
  have hB := P.basics
  have hb0 : 0 < P.b := by linarith only [hB.1]
  have hD0 := hB.2.1; have hA0 := hB.2.2.2.2.1
  have he0 : (0 : ℝ) < (P.e : ℝ) := Nat.cast_pos.mpr P.he
  have h1 : dmuD P c ≤ ((P.e : ℝ) - P.H0) / P.D := by
    rcases le_or_gt c (P.d - 2) with hcD | hcgt
    · exact div_le_div_of_nonneg_right (dmu_bound_H4_le_D P.d P.m P.r1 P.r0 P.e c P.hd P.hmd P.hr1 P.hr0 P.he P.hr1e hc_b hcD hc_e P.hH4).2.1 (le_of_lt hD0)
    · have hceq : c = P.d - 1 := by omega
      rw [hceq]
      exact div_le_div_of_nonneg_right (dmu_bound_H4_eq_Dp1 P.d P.m P.r1 P.r0 P.e P.hd P.hm P.hmd P.hr1 P.hr0 P.he P.hr1e (by omega) (by omega) P.hH4).2.2.1 (le_of_lt hD0)
  have heq : ((P.e : ℝ) - P.H0) / P.D = (P.q / P.w) * (1 / P.v - P.H0A) := by
    dsimp only [H4Prm.q, H4Prm.w, H4Prm.v, H4Prm.H0A]
    have hA0ne : P.A0 ≠ 0 := ne_of_gt hA0
    revert hA0ne; generalize P.A0 = A0; intro hA0ne
    field_simp [ne_of_gt hb0, ne_of_gt hD0, hA0ne, ne_of_gt he0]
  linarith only [h1, heq]
set_option maxHeartbeats 1200000 in
private lemma checkOneBin_sound (P : H4Prm) {a_v b_v : ℝ} {vt : VTable}
    (hvt : VTableValid a_v b_v vt) (hvtT : VTableTight a_v b_v vt) (hva : a_v ≤ P.v) (hvb : P.v ≤ b_v)
    {b_exact : Nat} {can_Dp1 can_U2 : Bool}
    {t3m oid disc wL wR sL_eff sR_eff pL pR yL yR qL qR H0A_lo H0A_1mp_lo g_lo_box g_hi_box gap_lo
     aD_lo aD_hi extra_lo extra_hi r_w_lo r_w_hi
     r0A_lo r0A_hi T2_c0 t2_c0_extra Q_om T2_c0_2 t2_c0_2 Q_om2 a0 ch ce
     mc_ok f1L d_f1L tau_max mvtA1_hi mvtE1_hi gW1_lo dmuD_hi_box xL xR : Nat}
    {mc_box : Option Nat} {cb : CandBox} {u2_eps ep_tan_box : List DmuEp}
    (hb_spec : (b_exact = 0 → 7 ≤ P.d - P.m ∧ 3 * wR < 65536 ∧
      toR a0 ≤ 1 / (2 * ((P.d - 1 - P.m : ℕ) : ℝ)) ∧ toR a0 < 1 ∧ 1 - toR a0 ≤ toR ch ∧
      P.w * (1 - P.w) / (1 - 2 * P.w) ≤ toR ce ∧ toR r_w_hi ≤ 1 ∧
      toR f1L ≤ (1 - 2 * toR wL) * (1 - toR sR_eff * toR wL) / (1 - 5 / 2 * toR wL) ^ 2 ∧
      toR d_f1L ≤ ((3 - toR sR_eff) + (3 / 2 * toR sR_eff - 5) * toR wL) / (1 - 5 / 2 * toR wL) ^ 3 ∧
      mc_box = mobiusMcHiCore wL wR sL_eff sR_eff f1L d_f1L g_lo_box) ∧
      (0 < b_exact → P.d - P.m = b_exact ∧ b_exact ≤ 65536))
    (hdp1 : can_Dp1 = false → P.d - P.m ≤ P.d - 2) (hdp1_t : can_Dp1 = true → P.m = 1)
    (hpR_lt : pR < 65536) (hpL_le : pL ≤ pR) (hsR1 : sR_eff ≤ 65536) (hyL_le : yL ≤ yR) (hyR_le : yR ≤ 65536)
    (haD_hi1 : aD_hi ≤ 65536) (hX0L_pos : 0 < xL) (hxR_le1 : xR ≤ 65536)
    (hwL : toR wL ≤ P.w) (hwR : P.w ≤ toR wR) (hpL : toR pL ≤ P.p) (hpR : P.p ≤ toR pR)
    (hsL : toR sL_eff ≤ P.s) (hsR : P.s ≤ toR sR_eff)
    (hyL : toR yL ≤ P.y) (hyR : P.y ≤ toR yR)
    (hqL : toR qL ≤ P.q) (hqR : P.q ≤ toR qR)
    (hH0AL : toR H0A_lo ≤ P.H0A) (hH0A1mp : toR H0A_1mp_lo ≤ (1 - P.p) * P.H0A)
    (hgL_box : toR g_lo_box ≤ (P.X0 - P.p) / (1 - P.p)) (hgR_box : (P.X0 - P.p) / (1 - P.p) ≤ toR g_hi_box)
    (hgapL : toR gap_lo ≤ P.X0 - P.p)
    (haDL : toR aD_lo ≤ P.aD) (haDR : P.aD ≤ toR aD_hi)
    (hextraL : toR extra_lo ≤ P.X0 - P.aD) (hextraR : P.X0 - P.aD ≤ toR extra_hi)
    (hrwL : toR r_w_lo ≤ toR wL / (1 - toR wL)) (hrwR : P.w / (1 - P.w) ≤ toR r_w_hi)
    (hr0AL : toR r0A_lo ≤ P.r0 / P.A0) (hr0AR : P.r0 / P.A0 ≤ toR r0A_hi) (hr0AR_pos : 0 < r0A_hi)
    (hQ2 : toR Q_om / (1 + P.w) ≤ toR Q_om2) (hT2c : toR T2_c0 / (1 + P.w) ≤ toR T2_c0_2)
    (ht2e : toR t2_c0_extra / (1 + P.w) ≤ toR t2_c0_2)
    (hcb : ∀ b0_lo_i aD_lo_i aD_hi_i clo chi, aD_lo_i ≤ aD_hi_i → aD_hi_i ≤ 65536 →
      applyCandBox cb qR b0_lo_i aD_lo_i aD_hi_i = OCandPair.some clo chi →
      CandPairOk P (toR b0_lo_i) (toR aD_lo_i) (toR aD_hi_i) clo chi)
    (htm_le : tau_max ≤ 65536)
    (hdmu_box : ∀ c : ℕ, c ≤ P.d - P.m → c ≤ P.d - 1 → c ≤ P.e →
      (can_U2 = false → c ≤ P.d - 2) ∧
      (c ≤ P.d - 2 → (c : ℝ) / P.D ≤ toR tau_max ∧
        min ((1 - (5 + P.y) / (5 + (P.y + ((c : ℝ) / P.D) / P.b))) / 2)
            (12 * P.v ^ 2 * (1 - (5 + P.y) / (5 + (P.y + ((c : ℝ) / P.D) / P.b)))) ≤ toR mvtA1_hi ∧
        min (5 * P.v * (1 - (5 + P.y) / (5 + (P.y + ((c : ℝ) / P.D) / P.b))) / 12)
            (12 * P.v ^ 3 * (1 - (5 + P.y) / (5 + (P.y + ((c : ℝ) / P.D) / P.b)))) ≤ toR mvtE1_hi ∧
        toR gW1_lo ≤
          P.q * ((1 - (16 * (P.y + ((c : ℝ) / P.D) / P.b) / (16 * (P.y + ((c : ℝ) / P.D) / P.b) + 1)) * omdA4_v P.v) / (5 + (P.y + ((c : ℝ) / P.D) / P.b)) +
                 16 * om4_v P.v / ((16 * P.y + 1) * (16 * (P.y + ((c : ℝ) / P.D) / P.b) + 1)))) ∧
      dmuD P c ≤ toR dmuD_hi_box ∧
      (∃ ep ∈ ep_tan_box, dmuD P c ≤ DmuEpEval P.v ep) ∧
      (c = P.d - 1 → 0 < dmuRaw P c → ∃ ep ∈ u2_eps, dmuD P c ≤ DmuEpEval P.v ep))
    (hT2_box : ∀ c : ℕ, c ≤ P.d - P.m → c ≤ P.d - 1 → c ≤ P.e →
      ((P.r0 - P.H0) / (P.A0 * P.b)) * max 0 (P.b * xVDef P.d P.m (thDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c)) -
        P.b * xVDef P.d P.m (thDef P.d P.m P.r1 P.r0 P.e)) / (xVDef P.d P.m (thDef P.d P.m P.r1 P.r0 P.e) - 1) ≤
        toR T2_c0 * dmuD P c + toR t2_c0_extra + toR Q_om * om4_v P.v)
    (hxL : toR xL ≤ P.X0) (hxR : P.X0 ≤ toR xR)
    (hok : checkOneBin vt b_exact can_Dp1 t3m oid disc
      wL wR sL_eff sR_eff pL pR yL yR qL qR H0A_lo H0A_1mp_lo g_lo_box g_hi_box gap_lo
      aD_lo aD_hi extra_lo extra_hi r_w_lo r_w_hi
      r0A_lo r0A_hi T2_c0 t2_c0_extra Q_om T2_c0_2 t2_c0_2 Q_om2 a0 ch ce
      mc_ok f1L d_f1L mc_box cb tau_max mvtA1_hi mvtE1_hi gW1_lo dmuD_hi_box can_U2 u2_eps ep_tan_box xL xR = true) :
    ∃ α : ℝ, ValidAlpha P.d P.m P.r1 P.r0 P.e α ∧ H4Primal P.d P.m P.r1 P.r0 P.e α := by
  have _ := hyL_le; have _ := hsR1; have _ := hX0L_pos; have _ := hrwL; have _ := hrwR; have _ := hr0AR_pos
  have hB := P.basics; have hX := P.x0_identities
  have hb0 : 0 < P.b := by linarith only [hB.1]
  have hD0 := hB.2.1; have hA0 := hB.2.2.2.2.1; have hv0 := hB.2.2.2.2.2.2.1
  have hy0 := hB.2.2.2.2.2.2.2.2.1; have hy1 := hB.2.2.2.2.2.2.2.2.2.1
  have h1p := hB.2.2.2.2.2.2.2.2.2.2.1
  have hw0 : 0 < P.w := div_pos one_pos hb0
  have hq0 : 0 ≤ P.q := div_nonneg (le_of_lt hA0) (mul_nonneg (le_of_lt hD0) (le_of_lt hb0))
  have hp0 : 0 < P.p := div_pos one_pos hB.2.2.2.1
  have h1mp0 : 0 < 1 - P.p := by rw [h1p]; exact div_pos hD0 hB.2.2.2.1
  have hX0_lt1 := hX.2.2.2.2.2.2.2.2.2.1
  have haD_eq : P.aD = P.y + P.p * (1 - P.y) := rfl
  have hX0_extra : P.X0 - P.aD = (1 - P.p) * P.q * P.H0A := by linarith [hX.2.2.2.1]
  have hvtb := vtable_eval_bounds hvt hva hvb
  cases vt with
  | mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows =>
  dsimp only at hvtb
  have hvL_le : toR vL ≤ P.v := hvtb.2.2.1
  have homdAL_le : toR omdAL ≤ omdA4_v P.v := hvtb.2.2.2.2.2.2.1
  have hdeL_le : toR deL ≤ de4_v P.v := hvtb.2.2.2.2.2.2.2.2.1
  unfold checkOneBin at hok; dsimp only at hok
  let aD_lo_i := nmax aD_lo (Nat.sub xL extra_hi)
  let aD_hi_i := nmin aD_hi (Nat.sub xR extra_lo)
  have haDL_i : toR aD_lo_i ≤ P.aD := by
    dsimp only [aD_lo_i]; rw [toR_nmax]; refine max_le haDL ?_
    by_cases hle : extra_hi ≤ xL
    · rw [toR_sub_eq hle]; linarith only [hxL, hextraR]
    · have hz : Nat.sub xL extra_hi = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [hz, show toR 0 = 0 by norm_num [toR], haD_eq]; nlinarith only [hy0, hy1, hp0]
  have haDR_i : P.aD ≤ toR aD_hi_i := by
    dsimp only [aD_hi_i]; rw [toR_nmin]; refine le_min haDR ?_
    have hle : extra_lo ≤ xR := by
      have : toR extra_lo ≤ toR xR := by
        have haD_nn : 0 ≤ P.aD := by rw [haD_eq]; nlinarith only [hy0, hy1, hp0]
        linarith only [haD_nn, hextraL, hxR]
      unfold toR at this; exact_mod_cast (show (extra_lo : ℝ) ≤ (xR : ℝ) by linarith only [this])
    rw [toR_sub_eq hle]; linarith only [hextraL, hxR]
  have haD_i_le : aD_lo_i ≤ aD_hi_i := by
    have : toR aD_lo_i ≤ toR aD_hi_i := le_trans haDL_i haDR_i
    unfold toR at this; exact_mod_cast (show (aD_lo_i : ℝ) ≤ (aD_hi_i : ℝ) by linarith only [this])
  have haD_hi_i_1 : aD_hi_i ≤ 65536 := le_trans (by dsimp only [aD_hi_i]; rw [nmin_eq]; exact min_le_left _ _) haD_hi1
  have hngt_aD : ngt aD_lo_i aD_hi_i = false := by
    unfold ngt; exact (ble_eq_false_iff _ _).mpr (by change aD_lo_i < aD_hi_i + 1; omega)
  rw [hngt_aD] at hok; dsimp only at hok
  let yR_i := nmin yR aD_hi_i
  let yL_i := match ngt aD_lo_i pR with | true => nmax yL (fdivLo (Nat.sub aD_lo_i pR) (Nat.sub 65536 pL)) | false => yL
  have hyR_i : P.y ≤ toR yR_i := by
    dsimp only [yR_i]; rw [toR_nmin]; refine le_min hyR ?_
    have : P.y ≤ P.aD := by rw [haD_eq]; nlinarith only [hy1, hp0]
    linarith only [this, haDR_i]
  have hyL_i : toR yL_i ≤ P.y := by
    dsimp only [yL_i]; cases hgt : ngt aD_lo_i pR
    · exact hyL
    · rw [toR_nmax]; refine max_le hyL ?_
      have hgt' : pR < aD_lo_i := by unfold ngt at hgt; have := Nat.ble_eq.mp hgt; change pR + 1 ≤ aD_lo_i at this; omega
      have hsub1 : toR (Nat.sub aD_lo_i pR) ≤ P.aD - P.p := by rw [toR_sub_eq (le_of_lt hgt')]; linarith only [haDL_i, hpR]
      have hsub2 : 1 - P.p ≤ toR (Nat.sub 65536 pL) := by
        rw [toR_sub_eq (le_trans hpL_le (le_of_lt hpR_lt)), show toR 65536 = 1 by norm_num [toR]]; linarith only [hpL]
      have hy_eq : P.y = (P.aD - P.p) / (1 - P.p) := by rw [haD_eq]; field_simp [ne_of_gt h1mp0]; ring
      rw [hy_eq]; exact fdivLo_sound hsub1 h1mp0 hsub2
  have hy_i_le : yL_i ≤ yR_i := by
    have : toR yL_i ≤ toR yR_i := le_trans hyL_i hyR_i
    unfold toR at this; exact_mod_cast (show (yL_i : ℝ) ≤ (yR_i : ℝ) by linarith only [this])
  have hngt_y : ngt yL_i yR_i = false := by unfold ngt; exact (ble_eq_false_iff _ _).mpr (by change yL_i < yR_i + 1; omega)
  rw [hngt_y] at hok; dsimp only at hok
  let qR_i := match ngt H0A_1mp_lo 0 with | true => nmin qR (fdivHi (Nat.sub xR aD_lo_i) H0A_1mp_lo) | false => qR
  have hqR_i : P.q ≤ toR qR_i := by
    dsimp only [qR_i]; cases hgt : ngt H0A_1mp_lo 0
    · exact hqR
    · rw [toR_nmin]; refine le_min hqR ?_
      have hpos : 0 < H0A_1mp_lo := by unfold ngt at hgt; have := Nat.ble_eq.mp hgt; change 0 + 1 ≤ H0A_1mp_lo at this; omega
      have hpos_r : 0 < toR H0A_1mp_lo := by unfold toR; exact div_pos (Nat.cast_pos.mpr hpos) (by norm_num)
      have hH0A_nn : 0 ≤ P.H0A := le_trans (by norm_num) hX.2.1
      have haD_xR : aD_lo_i ≤ xR := by
        have : toR aD_lo_i ≤ toR xR := by
          have : P.aD ≤ P.X0 := by rw [← sub_nonneg, hX0_extra]; positivity
          linarith only [haDL_i, this, hxR]
        unfold toR at this; exact_mod_cast (show (aD_lo_i : ℝ) ≤ (xR : ℝ) by linarith only [this])
      have h1 : P.q ≤ (P.X0 - P.aD) / toR H0A_1mp_lo := by
        rw [le_div_iff₀ hpos_r, hX0_extra]; nlinarith only [hq0, hH0A1mp]
      have h2 : (P.X0 - P.aD) / toR H0A_1mp_lo ≤ toR (fdivHi (Nat.sub xR aD_lo_i) H0A_1mp_lo) := by
        refine fdivHi_sound (by rw [hX0_extra]; positivity) ?_ (le_refl _) hpos
        rw [toR_sub_eq haD_xR]; linarith only [haDL_i, hxR]
      exact le_trans h1 h2
  have hq_i_le : qL ≤ qR_i := by
    have : toR qL ≤ toR qR_i := le_trans hqL hqR_i
    unfold toR at this; exact_mod_cast (show (qL : ℝ) ≤ (qR_i : ℝ) by linarith only [this])
  have hnlt_q : nlt qR_i qL = false := by unfold nlt; exact (ble_eq_false_iff _ _).mpr (by change qL < qR_i + 1; omega)
  rw [hnlt_q] at hok; simp only [fN_eq] at hok
  let b0_lo_i := betaLo yL_i
  let b0_hi_i := betaHi yR_i
  have hb0L_i : toR b0_lo_i ≤ P.β0 := betaLo_le hyL_i
  have hb0R_i : P.β0 ≤ toR b0_hi_i := le_betaHi (le_of_lt hy0) hyR_i
  cases hcb_res : applyCandBox cb qR b0_lo_i aD_lo_i aD_hi_i with
  | none => rw [hcb_res] at hok; cases hok
  | some clo chi =>
  cases clo with | mk l0 l1 l2 l3 l4 l5 l6 l7 l8 =>
  cases chi with | mk h0 h1 h2 h3 h4 h5 h6 h7 h8 =>
  rw [hcb_res] at hok; dsimp only at hok
  obtain ⟨α_raw, hval, hθ_cand⟩ := hcb b0_lo_i aD_lo_i aD_hi_i _ _ haD_i_le haD_hi_i_1 hcb_res
  obtain ⟨hc0L, hc0H⟩ := applyCandBox_c0_ge cb qR b0_lo_i aD_lo_i aD_hi_i hcb_res
  let tightQ := band (nlt qR_i qR) (band (ngt wL 0) (ngt vL 0))
  let vwL := fmulLo vL wL
  let tau_max_i := match (generalizing := false) band tightQ (ngt vwL 0) with | true => nmin tau_max (fdivHi qR_i vwL) | false => tau_max
  let dmuD_0 := match (generalizing := false) tightQ with | true => nmin dmuD_hi_box (fmulHi (fdivHi qR_i wL) (Nat.sub (fdivHi 65536 vL) H0A_lo)) | false => dmuD_hi_box
  let tightY := bor (bor (ngt yL_i yL) (nlt yR_i yR)) (nlt tau_max_i tau_max)
  let tw1_i := let t0 := fmulHi tau_max_i wR; match (generalizing := false) ngt vL 0 with | true => nmin t0 (fdivHi qR_i vL) | false => t0
  let yW1_hi_i := nmin 65536 (Nat.add yR_i tw1_i)
  let bW1_hi_i := match (generalizing := false) tightY with | true => betaHi yW1_hi_i | false => 0
  let bWl := match (generalizing := false) tightY with | true => betaLo yL_i | false => 0
  let bWl_mA := match (generalizing := false) Nat.ble mvtA1_hi omdAL with | true => bWl | false => bW1_hi_i
  let bWl_mE := match (generalizing := false) Nat.ble mvtE1_hi deL with | true => bWl | false => bW1_hi_i
  let u0c := match (generalizing := false) tightY with | true => fmulHi (c5Hi yL_i) (Nat.add 65536 (fmulHi bWl_mA mvtA1_hi)) | false => 0
  let u0o := match (generalizing := false) tightY with | true => fmulLo (c5Lo yW1_hi_i) bWl | false => 0
  let u1c := match (generalizing := false) tightY with | true => Nat.add (Nat.sub (fmulHi tau_max_i (Nat.add 65536 (fmulHi bWl_mE mvtE1_hi))) (fmulLo tau_max_i gW1_lo)) (fmulHi (Nat.sub 65536 tau_max_i) u0c) | false => 0
  let u0sc := Nat.sub u0c (fmulLo u0o omdAL)
  let u1sc := Nat.sub (Nat.sub u1c (fmulLo (fmulLo (Nat.sub 65536 tau_max_i) u0o) omdAL)) (fmulLo (fmulLo tau_max_i bWl) deL)
  let dmuD_hi_i := match (generalizing := false) band tightY (match (generalizing := false) can_U2 with | true => false | false => true) with
    | false => dmuD_0
    | true => nmin dmuD_0 (nmax u0sc u1sc)
  let t_top := nmin 65536 (fmulHi (Nat.sub 65536 pL) dmuD_hi_i)
  let gL_i := nmax g_lo_box (match (generalizing := false) ngt xL pR with | true => fdivLo (Nat.sub xL pR) (Nat.sub 65536 pR) | false => 0)
  let gR_i := nmax gL_i (nmin g_hi_box (match (generalizing := false) ngt xR pL with | true => nmin 65536 (fdivHi (Nat.sub xR pL) (Nat.sub 65536 pL)) | false => 0))
  have htm_i_le65 : tau_max_i ≤ 65536 := by
    dsimp only [tau_max_i]; cases band tightQ (ngt vwL 0)
    · exact htm_le
    · rw [nmin_eq]; exact le_trans (min_le_left _ _) htm_le
  have hy_i_le_yW : yL_i ≤ yW1_hi_i := by
    have hyR_le65 : yR_i ≤ 65536 := le_trans (by dsimp only [yR_i]; rw [nmin_eq]; exact min_le_left _ _) hyR_le
    dsimp only [yW1_hi_i]; rw [nmin_eq]; exact le_min (le_trans hy_i_le hyR_le65) (by change yL_i ≤ yR_i + tw1_i; omega)
  have hc_facts : ∀ c : ℕ, c ≤ P.d - P.m → c ≤ P.d - 1 → c ≤ P.e →
      dmuD P c ≤ toR dmuD_hi_i ∧
      (∃ ep ∈ ep_tan_box, dmuD P c ≤ DmuEpEval P.v ep) ∧
      (tightY = true → ∃ ep ∈ (mkDE u0c 0 0 0 u0o 0 0 ::
        mkDE u1c 0 0 0 (fmulLo (Nat.sub 65536 tau_max_i) u0o) (fmulLo tau_max_i bWl) 0 :: u2_eps),
        dmuD P c ≤ DmuEpEval P.v ep) ∧
      (c ≤ P.d - 2 →
        P.y + ((c : ℝ) / P.D) / P.b ≤ toR yW1_hi_i ∧
        min ((1 - (5 + P.y) / (5 + (P.y + ((c : ℝ) / P.D) / P.b))) / 2)
            (12 * P.v ^ 2 * (1 - (5 + P.y) / (5 + (P.y + ((c : ℝ) / P.D) / P.b)))) ≤ toR mvtA1_hi ∧
        min (5 * P.v * (1 - (5 + P.y) / (5 + (P.y + ((c : ℝ) / P.D) / P.b))) / 12)
            (12 * P.v ^ 3 * (1 - (5 + P.y) / (5 + (P.y + ((c : ℝ) / P.D) / P.b)))) ≤ toR mvtE1_hi ∧
        toR gW1_lo ≤
          P.q * ((1 - (16 * (P.y + ((c : ℝ) / P.D) / P.b) / (16 * (P.y + ((c : ℝ) / P.D) / P.b) + 1)) * omdA4_v P.v) / (5 + (P.y + ((c : ℝ) / P.D) / P.b)) +
                 16 * om4_v P.v / ((16 * P.y + 1) * (16 * (P.y + ((c : ℝ) / P.D) / P.b) + 1)))) ∧
      ((P.r0 - P.H0) / (P.A0 * P.b)) * max 0 (P.b * xVDef P.d P.m (thDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c)) -
        P.b * xVDef P.d P.m (thDef P.d P.m P.r1 P.r0 P.e)) / (xVDef P.d P.m (thDef P.d P.m P.r1 P.r0 P.e) - 1) ≤
        toR T2_c0 * dmuD P c + toR t2_c0_extra + toR Q_om * om4_v P.v := fun c hc_b hc_dm1 hc_e => by
    have hdb := hdmu_box c hc_b hc_dm1 hc_e
    have hdmu0_le : dmuD P c ≤ toR dmuD_0 := by
      dsimp only [dmuD_0]; cases htq : tightQ
      · exact hdb.2.2.1
      · rw [toR_nmin]; refine le_min hdb.2.2.1 ?_
        have hwv : ngt wL 0 = true ∧ ngt vL 0 = true := by
          dsimp only [tightQ] at htq; unfold band at htq
          cases h1 : nlt qR_i qR <;> rw [h1] at htq
          · cases htq
          · cases h2 : ngt wL 0 <;> rw [h2] at htq
            · cases htq
            · exact ⟨rfl, htq⟩
        have hwLp : 0 < wL := by unfold ngt at hwv; have := Nat.ble_eq.mp hwv.1; change 0 + 1 ≤ wL at this; omega
        have hvLp : 0 < vL := by unfold ngt at hwv; have := Nat.ble_eq.mp hwv.2; change 0 + 1 ≤ vL at this; omega
        have hce := dmuD_le_cap_e P hc_b hc_dm1 hc_e
        have hnn_rhs : 0 ≤ 1 / P.v - P.H0A := by
          have hnn0 : 0 ≤ dmuD P c := div_nonneg (le_max_left _ _) (le_of_lt hD0)
          have hqw0 : 0 < P.q / P.w := div_pos (div_pos hA0 (mul_pos hD0 hb0)) hw0
          nlinarith only [hnn0, hce, hqw0]
        refine le_trans hce (fmulHi_s (div_nonneg hq0 (le_of_lt hw0)) hnn_rhs (fdivHi_sound hq0 hqR_i hwL hwLp) ?_)
        have hinv : 1 / P.v ≤ toR (fdivHi 65536 vL) := fdivHi_sound zero_le_one (by norm_num [toR]) hvL_le hvLp
        by_cases hle : H0A_lo ≤ fdivHi 65536 vL
        · rw [toR_sub_eq hle]; exact sub_le_sub hinv hH0AL
        · have hz : Nat.sub (fdivHi 65536 vL) H0A_lo = 0 := Nat.sub_eq_zero_of_le (by omega)
          have hlt : toR (fdivHi 65536 vL) < toR H0A_lo := by unfold toR; exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (Nat.lt_of_not_ge hle)) (by norm_num)
          rw [hz, show toR 0 = 0 by norm_num [toR]]; linarith only [sub_le_sub hinv hH0AL, hlt]
    have htau_i : c ≤ P.d - 2 → (c : ℝ) / P.D ≤ toR tau_max_i := fun hcD => by
      have ht0 := (hdb.2.1 hcD).1
      dsimp only [tau_max_i]; cases hbt : band tightQ (ngt vwL 0)
      · exact ht0
      · rw [toR_nmin]; refine le_min ht0 ?_
        have hvw_gt : ngt vwL 0 = true := by
          unfold band at hbt
          cases h1 : tightQ
          · rw [h1] at hbt; cases hbt
          · rw [h1] at hbt; exact hbt
        have hvw_pos : 0 < vwL := by unfold ngt at hvw_gt; have := Nat.ble_eq.mp hvw_gt; change 0 + 1 ≤ vwL at this; omega
        have h1 : (c : ℝ) / P.D ≤ P.q / (P.v * P.w) := by
          have heq : P.q / (P.v * P.w) = (P.e : ℝ) / P.D := by
            dsimp only [H4Prm.q, H4Prm.v, H4Prm.w]
            have he0 : (0 : ℝ) < (P.e : ℝ) := Nat.cast_pos.mpr P.he
            have hA0ne : P.A0 ≠ 0 := ne_of_gt hA0
            revert hA0ne; generalize P.A0 = A0; intro hA0ne
            field_simp [ne_of_gt hb0, ne_of_gt hD0, hA0ne, ne_of_gt he0]
          rw [heq]; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hc_e) (le_of_lt hD0)
        have hvw_le : toR vwL ≤ P.v * P.w := fmulLo_sound hvL_le hwL
        exact le_trans h1 (fdivHi_sound hq0 hqR_i hvw_le hvw_pos)
    have hyW_i : c ≤ P.d - 2 → P.y + ((c : ℝ) / P.D) / P.b ≤ toR yW1_hi_i := fun hcD => by
      dsimp only [yW1_hi_i]; rw [toR_nmin, show toR 65536 = 1 by norm_num [toR]]
      refine le_min ?_ ?_
      · have hle_Db : (P.r1 : ℝ) - P.b + (c : ℝ) ≤ P.D * P.b := by
          have hrb : ((P.r1 + P.e : ℕ) : ℝ) ≤ (((P.d - 1) * (P.d - P.m) : ℕ) : ℝ) := Nat.cast_le.mpr P.hr1e
          push_cast at hrb
          have hce_r : (c : ℝ) ≤ (P.e : ℝ) := Nat.cast_le.mpr hc_e
          have hdm1_eq : ((P.d - 1 : ℕ) : ℝ) = P.D + 1 := hB.2.2.1
          have hb_eq : ((P.d - P.m : ℕ) : ℝ) = P.b := rfl
          rw [hdm1_eq, hb_eq] at hrb; nlinarith only [hrb, hce_r]
        have hy_eq : P.y + ((c : ℝ) / P.D) / P.b = ((P.r1 : ℝ) - P.b + (c : ℝ)) / (P.D * P.b) := by
          dsimp only [H4Prm.y]; field_simp [ne_of_gt hD0, ne_of_gt hb0]
        rw [hy_eq, div_le_one (mul_pos hD0 hb0)]; exact hle_Db
      · rw [toR_add]
        have htw : ((c : ℝ) / P.D) / P.b ≤ toR tw1_i := by
          have h1 : ((c : ℝ) / P.D) / P.b ≤ toR (fmulHi tau_max_i wR) := by
            rw [div_eq_mul_inv, show P.b⁻¹ = P.w by dsimp only [H4Prm.w]; rw [one_div]]
            exact fmulHi_s (div_nonneg (Nat.cast_nonneg c) (le_of_lt hD0)) (le_of_lt hw0) (htau_i hcD) hwR
          dsimp only [tw1_i]; cases hvgt : ngt vL 0
          · exact h1
          · rw [toR_nmin]; refine le_min h1 ?_
            have hvLp : 0 < vL := by unfold ngt at hvgt; have := Nat.ble_eq.mp hvgt; change 0 + 1 ≤ vL at this; omega
            have h2 : ((c : ℝ) / P.D) / P.b ≤ P.q / P.v := by
              rw [← hB.2.2.2.2.2.2.2.2.2.2.2.2.1, div_div]
              exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hc_e) (mul_nonneg (le_of_lt hD0) (le_of_lt hb0))
            exact le_trans h2 (fdivHi_sound hq0 hqR_i hvL_le hvLp)
        linarith only [hyR_i, htw]
    have htightY_eps : tightY = true →
        ∃ ep ∈ (mkDE u0c 0 0 0 u0o 0 0 :: mkDE u1c 0 0 0 (fmulLo (Nat.sub 65536 tau_max_i) u0o) (fmulLo tau_max_i bWl) 0 :: u2_eps),
          dmuD P c ≤ DmuEpEval P.v ep := fun htY => by
      have hu0c_eq : u0c = fmulHi (c5Hi yL_i) (Nat.add 65536 (fmulHi (match Nat.ble mvtA1_hi omdAL with | true => betaLo yL_i | false => betaHi yW1_hi_i) mvtA1_hi)) := by
        dsimp only [u0c, bWl_mA, bWl, bW1_hi_i]; rw [htY]
      have hu0o_eq : u0o = fmulLo (c5Lo yW1_hi_i) (betaLo yL_i) := by dsimp only [u0o, bWl]; rw [htY]
      have hbWl_eq : bWl = betaLo yL_i := by dsimp only [bWl]; rw [htY]
      have hu1c_eq : u1c = Nat.add (Nat.sub (fmulHi tau_max_i (Nat.add 65536 (fmulHi (match Nat.ble mvtE1_hi deL with | true => betaLo yL_i | false => betaHi yW1_hi_i) mvtE1_hi))) (fmulLo tau_max_i gW1_lo)) (fmulHi (Nat.sub 65536 tau_max_i) u0c) := by
        dsimp only [u1c, bWl_mE, bWl, bW1_hi_i]; rw [htY]
      have h0_nn : 0 ≤ DmuEpEval P.v (mkDE u0c 0 0 0 u0o 0 0) := by
        rw [hu0c_eq, hu0o_eq]
        exact u0_nonneg P (bWmA := match Nat.ble mvtA1_hi omdAL with | true => betaLo yL_i | false => betaHi yW1_hi_i) (mvtA1_hi := mvtA1_hi) hy_i_le_yW
      by_cases hraw : dmuRaw P c ≤ 0
      · refine ⟨mkDE u0c 0 0 0 u0o 0 0, List.mem_cons_self, ?_⟩
        unfold dmuD; rw [max_eq_left hraw, zero_div]; exact h0_nn
      · have hpos : 0 < dmuRaw P c := lt_of_not_ge hraw
        have hdmu_eq : dmuD P c = dmuRaw P c / P.D := by unfold dmuD; rw [max_eq_right (le_of_lt hpos)]
        rcases le_or_gt c (P.d - 2) with hcD | hcgt
        · have hu := u0_u1_le_D_sound P hc_b hcD hc_e homdAL_le hdeL_le hyL_i (hyW_i hcD) (hdb.2.1 hcD).2.1 (hdb.2.1 hcD).2.2.1 (hdb.2.1 hcD).2.2.2
          dsimp only at hu
          have hτ0 : 0 ≤ (c : ℝ) / P.D := div_nonneg (Nat.cast_nonneg c) (le_of_lt hD0)
          have hτ_le := htau_i hcD
          have hu1_r := hu.2 tau_max_i htm_i_le65
          rw [← hu0c_eq] at hu hu1_r
          rw [← hu1c_eq] at hu1_r
          rw [← hu0o_eq, ← hbWl_eq] at hu hu1_r
          have hlin : ∀ a b : ℝ, dmuRaw P c / P.D ≤ (1 - (c : ℝ) / P.D) * a + ((c : ℝ) / P.D) * b →
              (1 - toR tau_max_i) * a + toR tau_max_i * b ≤
                DmuEpEval P.v (mkDE u1c 0 0 0 (fmulLo (Nat.sub 65536 tau_max_i) u0o) (fmulLo tau_max_i bWl) 0) →
              dmuRaw P c / P.D ≤ a ∨ dmuRaw P c / P.D ≤ DmuEpEval P.v (mkDE u1c 0 0 0 (fmulLo (Nat.sub 65536 tau_max_i) u0o) (fmulLo tau_max_i bWl) 0) :=
            fun a b h1 h2 => by
              rcases le_total b a with hle | hle
              · left; nlinarith only [h1, hτ0, hle]
              · right; nlinarith only [h1, h2, hτ_le, hle]
          rcases hlin _ _ hu.1 hu1_r with h0 | h1
          · exact ⟨mkDE u0c 0 0 0 u0o 0 0, List.mem_cons_self, by rw [hdmu_eq]; exact h0⟩
          · exact ⟨mkDE u1c 0 0 0 (fmulLo (Nat.sub 65536 tau_max_i) u0o) (fmulLo tau_max_i bWl) 0,
              List.mem_cons_of_mem _ List.mem_cons_self, by rw [hdmu_eq]; exact h1⟩
        · have hceq : c = P.d - 1 := by omega
          obtain ⟨ep, hep_m, hep_le⟩ := hdb.2.2.2.2 hceq hpos
          exact ⟨ep, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hep_m), hep_le⟩
    have hdmu_i_le : dmuD P c ≤ toR dmuD_hi_i := by
      have hbody : tightY = true → can_U2 = false → dmuD P c ≤ toR (nmax u0sc u1sc) := fun htY hcu2 => by
          have hcD : c ≤ P.d - 2 := hdb.1 hcu2
          have hu := u0_u1_le_D_sound P hc_b hcD hc_e homdAL_le hdeL_le hyL_i (hyW_i hcD) (hdb.2.1 hcD).2.1 (hdb.2.1 hcD).2.2.1 (hdb.2.1 hcD).2.2.2
          dsimp only at hu
          have hu0c_eq : u0c = fmulHi (c5Hi yL_i) (Nat.add 65536 (fmulHi (match Nat.ble mvtA1_hi omdAL with | true => betaLo yL_i | false => betaHi yW1_hi_i) mvtA1_hi)) := by
            dsimp only [u0c, bWl_mA, bWl, bW1_hi_i]; rw [htY]
          have hu0o_eq : u0o = fmulLo (c5Lo yW1_hi_i) (betaLo yL_i) := by dsimp only [u0o, bWl]; rw [htY]
          have hbWl_eq : bWl = betaLo yL_i := by dsimp only [bWl]; rw [htY]
          have hu1c_eq : u1c = Nat.add (Nat.sub (fmulHi tau_max_i (Nat.add 65536 (fmulHi (match Nat.ble mvtE1_hi deL with | true => betaLo yL_i | false => betaHi yW1_hi_i) mvtE1_hi))) (fmulLo tau_max_i gW1_lo)) (fmulHi (Nat.sub 65536 tau_max_i) u0c) := by
            dsimp only [u1c, bWl_mE, bWl, bW1_hi_i]; rw [htY]
          have hmax : dmuRaw P c / P.D ≤ max (DmuEpEval P.v (mkDE u0c 0 0 0 u0o 0 0)) (DmuEpEval P.v (mkDE u1c 0 0 0 (fmulLo (Nat.sub 65536 tau_max_i) u0o) (fmulLo tau_max_i bWl) 0)) := by
            have hτ0 : 0 ≤ (c : ℝ) / P.D := div_nonneg (Nat.cast_nonneg c) (le_of_lt hD0)
            have hτ_le := htau_i hcD
            have hu1_r := hu.2 tau_max_i htm_i_le65
            rw [← hu0c_eq] at hu hu1_r
            rw [← hu1c_eq] at hu1_r
            rw [← hu0o_eq, ← hbWl_eq] at hu hu1_r
            have hlin : ∀ a b : ℝ, dmuRaw P c / P.D ≤ (1 - (c : ℝ) / P.D) * a + ((c : ℝ) / P.D) * b →
                (1 - toR tau_max_i) * a + toR tau_max_i * b ≤
                  DmuEpEval P.v (mkDE u1c 0 0 0 (fmulLo (Nat.sub 65536 tau_max_i) u0o) (fmulLo tau_max_i bWl) 0) →
                dmuRaw P c / P.D ≤ max a (DmuEpEval P.v (mkDE u1c 0 0 0 (fmulLo (Nat.sub 65536 tau_max_i) u0o) (fmulLo tau_max_i bWl) 0)) :=
              fun a b h1 h2 => by
                rcases le_total b a with hle | hle
                · exact le_trans (by nlinarith only [h1, hτ0, hle]) (le_max_left _ _)
                · exact le_trans (by nlinarith only [h1, h2, hτ_le, hle]) (le_max_right _ _)
            exact hlin _ _ hu.1 hu1_r
          have h0_sc : DmuEpEval P.v (mkDE u0c 0 0 0 u0o 0 0) ≤ toR (Nat.sub u0c (fmulLo u0o omdAL)) := by
            rw [mkDE_eq]; dsimp only [DmuEpEval]; simp only [show toR 0 = 0 by norm_num [toR], sub_zero, zero_mul, add_zero, zero_div]
            have h1 : toR (fmulLo u0o omdAL) ≤ toR u0o * omdA4_v P.v := fmulLo_sound (le_refl _) homdAL_le
            by_cases hle : fmulLo u0o omdAL ≤ u0c
            · rw [toR_sub_eq hle]; linarith only [h1]
            · have hz : Nat.sub u0c (fmulLo u0o omdAL) = 0 := Nat.sub_eq_zero_of_le (by omega)
              have hlt : toR u0c < toR (fmulLo u0o omdAL) := by unfold toR; exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (Nat.lt_of_not_ge hle)) (by norm_num)
              rw [hz, show toR 0 = 0 by norm_num [toR]]; linarith only [h1, hlt]
          have h1_sc : DmuEpEval P.v (mkDE u1c 0 0 0 (fmulLo (Nat.sub 65536 tau_max_i) u0o) (fmulLo tau_max_i bWl) 0) ≤
              toR (Nat.sub (Nat.sub u1c (fmulLo (fmulLo (Nat.sub 65536 tau_max_i) u0o) omdAL)) (fmulLo (fmulLo tau_max_i bWl) deL)) := by
            rw [mkDE_eq]; dsimp only [DmuEpEval]; simp only [show toR 0 = 0 by norm_num [toR], sub_zero, zero_mul, add_zero, zero_div]
            have h1 : toR (fmulLo (fmulLo (Nat.sub 65536 tau_max_i) u0o) omdAL) ≤ toR (fmulLo (Nat.sub 65536 tau_max_i) u0o) * omdA4_v P.v := fmulLo_sound (le_refl _) homdAL_le
            have h2 : toR (fmulLo (fmulLo tau_max_i bWl) deL) ≤ toR (fmulLo tau_max_i bWl) * de4_v P.v := fmulLo_sound (le_refl _) hdeL_le
            have hsub_ge : ∀ a b : Nat, toR a - toR b ≤ toR (Nat.sub a b) := fun a b => by
              by_cases hle : b ≤ a
              · rw [toR_sub_eq hle]
              · have hz : Nat.sub a b = 0 := Nat.sub_eq_zero_of_le (by omega)
                have hlt : toR a < toR b := by unfold toR; exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (Nat.lt_of_not_ge hle)) (by norm_num)
                rw [hz, show toR 0 = 0 by norm_num [toR]]; linarith only [hlt]
            linarith only [h1, h2, hsub_ge (Nat.sub u1c (fmulLo (fmulLo (Nat.sub 65536 tau_max_i) u0o) omdAL)) (fmulLo (fmulLo tau_max_i bWl) deL),
                      hsub_ge u1c (fmulLo (fmulLo (Nat.sub 65536 tau_max_i) u0o) omdAL)]
          have hdmu_eq : dmuD P c = max 0 (dmuRaw P c / P.D) := by
            dsimp only [dmuD, dmuRaw]; rw [max_div_of_nonneg 0 _ (le_of_lt hD0), zero_div]
          rw [hdmu_eq, toR_nmax]
          exact max_le (le_trans (toR_nonneg _) (le_max_left _ _)) (le_trans hmax (max_le_max h0_sc h1_sc))
      have hsel : ∀ (b1 b2 : Bool) (d0 usc : Nat), dmuD P c ≤ toR d0 → (b1 = true → b2 = false → dmuD P c ≤ toR usc) →
          dmuD P c ≤ toR (match (generalizing := false) band b1 (match (generalizing := false) b2 with | true => false | false => true) with | false => d0 | true => nmin d0 usc) := by
        intro b1 b2 d0 usc hd0 hb
        cases b1 with
        | false => exact hd0
        | true => cases b2 with
          | true => exact hd0
          | false => dsimp only [band]; rw [toR_nmin]; exact le_min hd0 (hb rfl rfl)
      dsimp only [dmuD_hi_i]
      exact hsel tightY can_U2 dmuD_0 (nmax u0sc u1sc) hdmu0_le hbody
    exact ⟨hdmu_i_le, hdb.2.2.2.1, htightY_eps,
      fun hcD => ⟨hyW_i hcD, (hdb.2.1 hcD).2.1, (hdb.2.1 hcD).2.2.1, (hdb.2.1 hcD).2.2.2⟩,
      hT2_box c hc_b hc_dm1 hc_e⟩
  have hgL_i : toR gL_i ≤ (P.X0 - P.p) / (1 - P.p) := by
    dsimp only [gL_i]; rw [toR_nmax]; refine max_le hgL_box ?_
    cases hgt : ngt xL pR
    · rw [show toR 0 = 0 by norm_num [toR]]
      exact div_nonneg (by linarith [div_lt_div_of_pos_right hX.2.2.2.2.2.2.2.2.1 hB.2.2.2.1]) (le_of_lt h1mp0)
    · have hgt' : pR < xL := by unfold ngt at hgt; have := Nat.ble_eq.mp hgt; change pR + 1 ≤ xL at this; omega
      have h1mpR0 : 0 < 1 - toR pR := by unfold toR; have h1 : (pR : ℝ) < 65536 := Nat.cast_lt.mpr hpR_lt; linarith only [h1]
      have hdec : (toR xL - toR pR) / (1 - toR pR) ≤ (P.X0 - P.p) / (1 - P.p) := by
        rw [div_le_div_iff₀ h1mpR0 h1mp0]
        have hxL_le1 : toR xL ≤ 1 := le_trans hxL (le_of_lt hX0_lt1)
        nlinarith only [hxL, hpR, hxL_le1, hX0_lt1, h1mp0, h1mpR0]
      have hfd : toR (fdivLo (Nat.sub xL pR) (Nat.sub 65536 pR)) ≤ (toR xL - toR pR) / (1 - toR pR) := by
        rw [← toR_sub_eq (le_of_lt hgt'), ← show toR (Nat.sub 65536 pR) = 1 - toR pR by rw [toR_sub_eq (le_of_lt hpR_lt), show toR 65536 = 1 by norm_num [toR]]]
        exact toR_fdivLo_le _ _
      exact le_trans hfd hdec
  have hgR_i : (P.X0 - P.p) / (1 - P.p) ≤ toR gR_i := by
    dsimp only [gR_i]; rw [toR_nmax]; refine le_trans ?_ (le_max_right _ _)
    rw [toR_nmin]; refine le_min hgR_box ?_
    have hgt_t : ngt xR pL = true := by
      have : toR pL < toR xR := lt_of_le_of_lt hpL (lt_of_lt_of_le (div_lt_div_of_pos_right hX.2.2.2.2.2.2.2.2.1 hB.2.2.2.1) hxR)
      unfold toR at this; unfold ngt; exact Nat.ble_eq.mpr (by
        have hlt : pL < xR := by exact_mod_cast (show (pL : ℝ) < (xR : ℝ) by linarith only [this])
        change pL + 1 ≤ xR; omega)
    rw [hgt_t, toR_nmin, show toR 65536 = 1 by norm_num [toR]]
    refine le_min ((div_le_one h1mp0).mpr (by linarith only [hX0_lt1])) ?_
    have hgt' : pL < xR := by unfold ngt at hgt_t; have := Nat.ble_eq.mp hgt_t; change pL + 1 ≤ xR at this; omega
    have h1mpL0 : 0 < 1 - toR pL := by linarith only [hpL, h1mp0]
    have hinc : (P.X0 - P.p) / (1 - P.p) ≤ (toR xR - toR pL) / (1 - toR pL) := by
      rw [div_le_div_iff₀ h1mp0 h1mpL0]
      have hxR1 : toR xR ≤ 1 := by unfold toR; have h1 : (xR : ℝ) ≤ 65536 := Nat.cast_le.mpr hxR_le1; linarith only [h1]
      nlinarith only [hxR, hpL, hxR1, hX0_lt1, h1mp0, h1mpL0]
    have hfd : (toR xR - toR pL) / (1 - toR pL) ≤ toR (fdivHi (Nat.sub xR pL) (Nat.sub 65536 pL)) := by
      refine fdivHi_sound (by linarith [toR_sub_eq (le_of_lt hgt'), show 0 ≤ toR (Nat.sub xR pL) from toR_nonneg _])
        (le_of_eq (toR_sub_eq (le_of_lt hgt')).symm)
        (le_of_eq (by rw [toR_sub_eq (le_trans hpL_le (le_of_lt hpR_lt)), show toR 65536 = 1 by norm_num [toR]]))
        (by change 0 < 65536 - pL; omega)
    exact le_trans hinc hfd
  refine ⟨max 0 α_raw, hval, ?_⟩
  cases hbex : b_exact with
  | zero =>
    rw [hbex] at hok; simp only at hok
    have ⟨hb7, hwR3, ha0, ha0_lt1, hch, hce, hrwR1, hf1L, hdf1L, hmc_eq_box⟩ := hb_spec.1 hbex
    cases hmcok : mc_ok with
    | zero => rw [hmcok] at hok; cases hok
    | succ mc_ok' =>
      rw [hmcok] at hok; simp only at hok
      have hmc_red : (match Nat.beq gL_i g_lo_box with | true => mc_box | false => mobiusMcHiCore wL wR sL_eff sR_eff f1L d_f1L gL_i) =
          mobiusMcHiCore wL wR sL_eff sR_eff f1L d_f1L gL_i := by
        cases hbeq : Nat.beq gL_i g_lo_box
        · rfl
        · have heq : gL_i = g_lo_box := (beq_eq_true_iff _ _).mp hbeq
          rw [heq, hmc_eq_box]
      rw [hmc_red] at hok
      cases hmc_v : mobiusMcHiCore wL wR sL_eff sR_eff f1L d_f1L gL_i with
      | none => rw [hmc_v] at hok; cases hok
      | some Mc_n =>
        refine checkOneBin_b0_sound P (vt := VTable.mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows)
          (extra_lo := extra_lo) (mc_box := mc_box) (mc_ok := Nat.succ mc_ok')
          hvt hva hvb hb7 hdp1 hdp1_t hwR3 hpR_lt hsR1 hy_i_le_yW hX0L_pos hxR_le1
          hwL hwR hpL hpR hsL hsR hyL_i hqR_i hb0L_i hb0R_i haDL_i haDR_i hxL hxR hgL_i hgR_i
          hgapL (by linarith only [hextraL]) hrwL hrwR hrwR1 hr0AL hr0AR hr0AR_pos hQ2 hT2c ht2e
          ha0 ha0_lt1 hch hce hf1L hdf1L hc0L hc0H rfl hc_facts hθ_cand
          (fun Mc_n' hmc' => by
            have heq : Mc_n' = Mc_n := by rw [hmc_v] at hmc'; injection hmc' with h; exact h.symm
            subst heq; rw [hmc_v] at hok; dsimp only at hok; exact hok)
          ⟨Mc_n, hmc_v⟩
  | succ b_ex' => rw [hbex] at hok; cases hok
private lemma checkBinsAux_sound {chk : Nat → Nat → Bool} {X0_lo dX0 Nx : Nat} {x : ℝ}
    (hNx : 0 < Nx) (hxR : x ≤ toR (Nat.add X0_lo dX0)) :
    ∀ rem xi : Nat, xi + rem = Nx → 0 < rem →
      toR (Nat.add X0_lo (Nat.div (Nat.mul dX0 xi) Nx)) ≤ x →
      checkBinsAux chk X0_lo dX0 Nx rem xi = true →
      ∃ xL xR : Nat, X0_lo ≤ xL ∧ xR ≤ Nat.add X0_lo dX0 ∧ toR xL ≤ x ∧ x ≤ toR xR ∧ chk xL xR = true := by
  intro rem
  induction rem with
  | zero => intro _ _ hpos; omega
  | succ rem ih =>
    intro xi hsum _ hle hok
    unfold checkBinsAux at hok; simp only [fN_eq] at hok
    let xL := Nat.add X0_lo (Nat.div (Nat.mul dX0 xi) Nx)
    let xR := Nat.add X0_lo (Nat.div (Nat.mul dX0 (Nat.add xi 1)) Nx)
    cases hc : chk xL xR
    · rw [hc] at hok; cases hok
    · rw [hc] at hok
      have hxL_ge : X0_lo ≤ xL := Nat.le_add_right X0_lo _
      have hxR_le : xR ≤ Nat.add X0_lo dX0 := by
        dsimp only [xR]; change X0_lo + (dX0 * (xi + 1)) / Nx ≤ X0_lo + dX0
        have h1 : (dX0 * (xi + 1)) / Nx ≤ dX0 := Nat.div_le_of_le_mul (by rw [mul_comm Nx dX0]; exact Nat.mul_le_mul_left dX0 (by omega))
        omega
      cases rem with
      | zero =>
        have hxi1 : Nat.add xi 1 = Nx := by change xi + 1 = Nx; omega
        have hxR_eq : xR = Nat.add X0_lo dX0 := by
          dsimp only [xR]; rw [hxi1]; congr 1; exact Nat.mul_div_cancel dX0 hNx
        exact ⟨xL, xR, hxL_ge, hxR_le, hle, by rw [hxR_eq]; exact hxR, hc⟩
      | succ rem' =>
        rcases le_or_gt x (toR xR) with hleR | hgtR
        · exact ⟨xL, xR, hxL_ge, hxR_le, hle, hleR, hc⟩
        · exact ih (Nat.add xi 1) (by change xi + 1 + (rem' + 1) = Nx; omega) (Nat.succ_pos rem') (le_of_lt hgtR) hok
set_option maxHeartbeats 1200000 in
private lemma evalTagCore_sound (P : H4Prm) {a_v b_v : ℝ} {vt : VTable}
    (hvt : VTableValid a_v b_v vt) (hvtT : VTableTight a_v b_v vt) (hva : a_v ≤ P.v) (hvb : P.v ≤ b_v)
    {t b_exact : Nat} {can_Dp1 : Bool}
    {wL wR sL_eff sR_eff pL pR yL yR uL uR H0A_lo H0A_hi qL qR X0_lo X0_hi : Nat}
    (hb_spec : (b_exact = 0 → 7 ≤ P.d - P.m) ∧ (0 < b_exact → P.d - P.m = b_exact ∧ b_exact ≤ 65536))
    (hdp1 : can_Dp1 = false → P.d - P.m ≤ P.d - 2) (hdp1_t : can_Dp1 = true → P.m = 1)
    (hwR_lt : wR < 65536) (hwL_le : wL ≤ wR) (hpR_lt : pR < 65536) (hpL_le : pL ≤ pR)
    (hsR1 : sR_eff ≤ 65536) (hyL_le : yL ≤ yR) (hyR_le : yR ≤ 65536)
    (hX0_pos : 0 < X0_lo) (hX0_le : X0_lo ≤ X0_hi) (hX0_hi1 : X0_hi ≤ 65536)
    (hX0_gt64 : 1 / 1024 < P.X0)
    (hwL : toR wL ≤ P.w) (hwR : P.w ≤ toR wR)
    (hsL : toR sL_eff ≤ P.s) (hsR : P.s ≤ toR sR_eff)
    (hpL : toR pL ≤ P.p) (hpR : P.p ≤ toR pR)
    (hyL : toR yL ≤ P.y) (hyR : P.y ≤ toR yR)
    (huL : toR uL ≤ P.u) (huR : P.u ≤ toR uR)
    (hH0AL : toR H0A_lo ≤ P.H0A) (hH0AR : P.H0A ≤ toR H0A_hi)
    (hqL : toR qL ≤ P.q) (hqR : P.q ≤ toR qR)
    (hX0L : toR X0_lo ≤ P.X0) (hX0R : P.X0 ≤ toR X0_hi)
    (hok : evalTagCore t vt b_exact can_Dp1 wL wR sL_eff sR_eff pL pR yL yR uL uR H0A_lo H0A_hi qL qR X0_lo X0_hi = true) :
    ∃ α : ℝ, ValidAlpha P.d P.m P.r1 P.r0 P.e α ∧ H4Primal P.d P.m P.r1 P.r0 P.e α := by
  have hB := P.basics; have hX := P.x0_identities
  have hb0 : 0 < P.b := by linarith only [hB.1]
  have hb10 : 0 < P.b1 := by dsimp only [H4Prm.b1]; linarith [hB.1]
  have hD0 := hB.2.1; have hA0 := hB.2.2.2.2.1; have hv0 := hB.2.2.2.2.2.2.1
  have hy0 := hB.2.2.2.2.2.2.2.2.1; have hy1 := hB.2.2.2.2.2.2.2.2.2.1
  have h1p := hB.2.2.2.2.2.2.2.2.2.2.1
  have hw0 : 0 < P.w := div_pos one_pos hb0
  have h1w0 : 0 < 1 - P.w := by dsimp only [H4Prm.w]; rw [sub_pos, div_lt_one hb0]; linarith [hB.1]
  have hp0 : 0 < P.p := div_pos one_pos hB.2.2.2.1
  have h1mp0 : 0 < 1 - P.p := by rw [h1p]; exact div_pos hD0 hB.2.2.2.1
  have hq0 : 0 ≤ P.q := div_nonneg (le_of_lt hA0) (mul_nonneg (le_of_lt hD0) (le_of_lt hb0))
  have hu0 : 0 ≤ P.u := div_nonneg hq0 (by linarith)
  have hH0A0 : 0 ≤ P.H0A := by
    have := (H4_base_facts P.d P.m P.r1 P.r0 P.e P.hd P.hm P.hmd P.hr1 P.hr0 P.he P.hr1e P.hH4).2.2.2.2.2.1
    exact div_nonneg this (le_of_lt hA0)
  have hH0A_le1 : P.H0A ≤ 1 := by
    have h1 : P.H0 ≤ P.A0 := by
      have := (H4_base_facts P.d P.m P.r1 P.r0 P.e P.hd P.hm P.hmd P.hr1 P.hr0 P.he P.hr1e P.hH4).2.2.2.2.2.2.1
      linarith
    exact (div_le_one hA0).mpr h1
  have hvtb := vtable_eval_bounds hvt hva hvb
  cases vt with
  | mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows =>
  dsimp only at hvtb
  have homR_ge : om4_v P.v ≤ toR omR := hvtb.2.2.2.2.2.1
  have homdAL_le : toR omdAL ≤ omdA4_v P.v := hvtb.2.2.2.2.2.2.1
  unfold evalTagCore at hok; dsimp only at hok
  let sm := Nat.mod t 4
  let t3m := Nat.mod (Nat.div t 4) 4
  let oid := Nat.mod (Nat.div t 16) 8
  let disc := Nat.mod (Nat.div t 128) 4
  let cid := Nat.div t 512
  let aD_lo := Nat.add yL (fmulLo pL (Nat.sub 65536 yL))
  let aD_hi := nmin 65536 (Nat.add yR (fmulHi pR (Nat.sub 65536 yR)))
  let ylo_lo := match Nat.ble yL wR with | true => 0 | false => fdivLo (Nat.sub yL wR) (Nat.sub 65536 wL)
  let r_w_lo := fdivLo wL (Nat.sub 65536 wL)
  let r_w_hi := fdivHi wR (Nat.sub 65536 wR)
  let yhi_lo := nmin 65536 (Nat.add yL (fmulLo (Nat.sub 65536 yL) r_w_lo))
  let yhi_hi := nmin 65536 (Nat.add yR (fmulHi (Nat.sub 65536 yR) r_w_hi))
  let blo_lo := betaLo ylo_lo
  let bhi_hi := betaHi yhi_hi
  let Ly_hi := Nat.add (fdivHi (Nat.sub 65536 (fmulLo blo_lo omdAL)) (Nat.add 327680 ylo_lo))
                (fdivHi (Nat.mul 16 omR) (fmulLo (Nat.add (Nat.mul 16 yL) 65536) (Nat.add (Nat.mul 16 ylo_lo) 65536)))
  let K_hi := fdivHi (fmulHi Ly_hi qR) (Nat.sub 65536 wR)
  have hwL_le65 : wL ≤ 65536 := le_trans hwL_le (le_of_lt hwR_lt)
  have haDL : toR aD_lo ≤ P.aD := by
    dsimp only [aD_lo, H4Prm.aD]; rw [toR_add]
    have h1 : toR (fmulLo pL (Nat.sub 65536 yL)) ≤ P.p * (1 - toR yL) := by
      rw [← show toR (Nat.sub 65536 yL) = 1 - toR yL by rw [toR_sub_eq (le_trans hyL_le hyR_le), show toR 65536 = 1 by norm_num [toR]]]
      exact fmulLo_sound hpL (le_refl _)
    nlinarith only [h1, hyL, h1mp0]
  have haDR : P.aD ≤ toR aD_hi := by
    dsimp only [aD_hi]; rw [toR_nmin, show toR 65536 = 1 by norm_num [toR]]
    refine le_min (by dsimp only [H4Prm.aD]; nlinarith only [hy1, hp0, h1mp0]) ?_
    dsimp only [H4Prm.aD]; rw [toR_add]
    have hyR1 : toR yR ≤ 1 := by unfold toR; have h1 : (yR : ℝ) ≤ 65536 := Nat.cast_le.mpr hyR_le; linarith only [h1]
    have h1 : P.p * (1 - toR yR) ≤ toR (fmulHi pR (Nat.sub 65536 yR)) := by
      rw [← show toR (Nat.sub 65536 yR) = 1 - toR yR by rw [toR_sub_eq hyR_le, show toR 65536 = 1 by norm_num [toR]]]
      exact fmulHi_s (le_of_lt hp0) (by rw [toR_sub_eq hyR_le, show toR 65536 = 1 by norm_num [toR]]; linarith only [hyR1]) hpR (le_refl _)
    nlinarith only [h1, hyR, h1mp0]
  have haD_hi1 : aD_hi ≤ 65536 := by dsimp only [aD_hi]; rw [nmin_eq]; exact min_le_left _ _
  have hyloL : toR ylo_lo ≤ P.ylo := by
    dsimp only [ylo_lo, H4Prm.ylo]; cases hle : Nat.ble yL wR
    · refine le_trans ?_ (le_max_right _ _)
      have hgt : wR < yL := (ble_eq_false_iff _ _).mp hle
      have hsub1 : toR (Nat.sub yL wR) ≤ P.y - P.w := by rw [toR_sub_eq (le_of_lt hgt)]; linarith only [hyL, hwR]
      have hsub2 : 1 - P.w ≤ toR (Nat.sub 65536 wL) := by rw [toR_sub_eq hwL_le65, show toR 65536 = 1 by norm_num [toR]]; linarith only [hwL]
      exact fdivLo_sound hsub1 h1w0 hsub2
    · rw [show toR 0 = 0 by norm_num [toR]]; exact le_max_left _ _
  have hrwL : toR r_w_lo ≤ toR wL / (1 - toR wL) := by
    dsimp only [r_w_lo]
    rw [← show toR (Nat.sub 65536 wL) = 1 - toR wL by rw [toR_sub_eq hwL_le65, show toR 65536 = 1 by norm_num [toR]]]
    exact toR_fdivLo_le _ _
  have hrwL_le : toR r_w_lo ≤ P.w / (1 - P.w) := by
    refine le_trans hrwL ?_
    have h1wL : 0 < 1 - toR wL := by linarith only [hwL, h1w0]
    rw [div_le_div_iff₀ h1wL h1w0]; nlinarith only [hwL]
  have hrwR : P.w / (1 - P.w) ≤ toR r_w_hi := by
    dsimp only [r_w_hi]
    refine fdivHi_sound (le_of_lt hw0) hwR ?_ (by change 0 < 65536 - wR; omega)
    rw [toR_sub_eq (le_of_lt hwR_lt), show toR 65536 = 1 by norm_num [toR]]; linarith only [hwR]
  have hwb1 : P.w / (1 - P.w) = 1 / P.b1 := by dsimp only [H4Prm.w, H4Prm.b1]; field_simp [ne_of_gt hb0, ne_of_gt hb10]
  have hyhiL : toR yhi_lo ≤ P.yhi := by
    dsimp only [yhi_lo, H4Prm.yhi]; rw [toR_nmin]; refine le_trans (min_le_right _ _) ?_
    rw [toR_add, div_eq_mul_one_div, ← hwb1]
    have h1 : toR (fmulLo (Nat.sub 65536 yL) r_w_lo) ≤ (1 - toR yL) * (P.w / (1 - P.w)) := by
      rw [← show toR (Nat.sub 65536 yL) = 1 - toR yL by rw [toR_sub_eq (le_trans hyL_le hyR_le), show toR 65536 = 1 by norm_num [toR]]]
      exact fmulLo_sound (le_refl _) hrwL_le
    have hle1 : P.w / (1 - P.w) ≤ 1 := by rw [hwb1, div_le_one hb10]; dsimp only [H4Prm.b1]; linarith only [hB.1]
    nlinarith only [h1, hyL, hle1]
  have hyhiR : P.yhi ≤ toR yhi_hi := by
    dsimp only [yhi_hi, H4Prm.yhi]; rw [toR_nmin, show toR 65536 = 1 by norm_num [toR]]
    have hle1 : 1 / P.b1 ≤ 1 := (div_le_one hb10).mpr (by dsimp only [H4Prm.b1]; linarith only [hB.1])
    refine le_min (by rw [div_eq_mul_one_div]; nlinarith only [hy0, hy1, hle1]) ?_
    rw [toR_add, div_eq_mul_one_div, ← hwb1]
    have hyR1 : toR yR ≤ 1 := by unfold toR; have h1 : (yR : ℝ) ≤ 65536 := Nat.cast_le.mpr hyR_le; linarith only [h1]
    have h1 : (1 - toR yR) * (P.w / (1 - P.w)) ≤ toR (fmulHi (Nat.sub 65536 yR) r_w_hi) := by
      rw [← show toR (Nat.sub 65536 yR) = 1 - toR yR by rw [toR_sub_eq hyR_le, show toR 65536 = 1 by norm_num [toR]]]
      exact fmulHi_s (by rw [toR_sub_eq hyR_le, show toR 65536 = 1 by norm_num [toR]]; linarith only [hyR1]) (by positivity) (le_refl _) hrwR
    nlinarith only [h1, hyR, hwb1, hle1]
  have hbhiR : 16 * P.yhi / (16 * P.yhi + 1) ≤ toR bhi_hi :=
    le_betaHi (by dsimp only [H4Prm.yhi]; positivity) hyhiR
  have hLy : P.Ly / P.A0 ≤ toR Ly_hi := by
    have hylo0 : 0 ≤ P.ylo := le_max_left _ _
    have hblo : toR blo_lo ≤ 16 * P.ylo / (16 * P.ylo + 1) := betaLo_le hyloL
    have homd_eq : 1 - dRdA P.A0 (P.e : ℝ) = omdA4_v P.v := by
      have := omdA4_v_eq P.A0 (P.e : ℝ) hA0 (Nat.cast_pos.mpr P.he); linarith
    have hom_eq : (P.A0 - srR P.A0 (P.e : ℝ)) / P.A0 = om4_v P.v := by
      have := om4_v_eq P.A0 (P.e : ℝ) hA0 (Nat.cast_pos.mpr P.he); linarith
    have hrew : P.Ly / P.A0 = (1 - (16 * P.ylo / (16 * P.ylo + 1)) * omdA4_v P.v) / (5 + P.ylo) +
        16 * om4_v P.v / ((16 * P.y + 1) * (16 * P.ylo + 1)) := by
      dsimp only [H4Prm.Ly]; rw [add_div, ← homd_eq, ← hom_eq]
      have hA0ne : P.A0 ≠ 0 := ne_of_gt hA0
      revert hA0ne; generalize P.A0 = A0; intro hA0ne
      field_simp [hA0ne]
    rw [hrew]; dsimp only [Ly_hi]; rw [toR_add]
    have ht1 : (1 - (16 * P.ylo / (16 * P.ylo + 1)) * omdA4_v P.v) / (5 + P.ylo) ≤
        toR (fdivHi (Nat.sub 65536 (fmulLo blo_lo omdAL)) (Nat.add 327680 ylo_lo)) := by
      have hnum_nn : 0 ≤ 1 - (16 * P.ylo / (16 * P.ylo + 1)) * omdA4_v P.v := by
        have hβ1 : 16 * P.ylo / (16 * P.ylo + 1) ≤ 1 := (div_le_one (by linarith only [hylo0])).mpr (by linarith only [hylo0])
        have hβ0 : 0 ≤ 16 * P.ylo / (16 * P.ylo + 1) := div_nonneg (by linarith only [hylo0]) (by linarith only [hylo0])
        nlinarith only [hβ0, hβ1, omdA4_v_nonneg (le_of_lt hv0), omdA4_v_le_one (le_of_lt hv0)]
      have hfm : toR (fmulLo blo_lo omdAL) ≤ (16 * P.ylo / (16 * P.ylo + 1)) * omdA4_v P.v := fmulLo_sound hblo homdAL_le
      have hfm_le : fmulLo blo_lo omdAL ≤ 65536 := by
        have : toR (fmulLo blo_lo omdAL) ≤ 1 := by linarith only [hnum_nn, hfm]
        unfold toR at this; exact_mod_cast (show (fmulLo blo_lo omdAL : ℝ) ≤ 65536 by linarith only [this])
      refine fdivHi_sound hnum_nn ?_ ?_ (by change 0 < 327680 + ylo_lo; omega)
      · rw [toR_sub_eq hfm_le, show toR 65536 = 1 by norm_num [toR]]; linarith only [hfm]
      · rw [toR_add, show toR 327680 = 5 by norm_num [toR]]; linarith only [hyloL]
    have ht2 : 16 * om4_v P.v / ((16 * P.y + 1) * (16 * P.ylo + 1)) ≤
        toR (fdivHi (Nat.mul 16 omR) (fmulLo (Nat.add (Nat.mul 16 yL) 65536) (Nat.add (Nat.mul 16 ylo_lo) 65536))) := by
      have hom_nn : 0 ≤ om4_v P.v := by unfold om4_v; positivity
      have hd1 : toR (Nat.add (Nat.mul 16 yL) 65536) ≤ 16 * P.y + 1 := by
        rw [toR_add, toR_mul_nat, show toR 65536 = 1 by norm_num [toR]]; push_cast; linarith only [hyL]
      have hd2 : toR (Nat.add (Nat.mul 16 ylo_lo) 65536) ≤ 16 * P.ylo + 1 := by
        rw [toR_add, toR_mul_nat, show toR 65536 = 1 by norm_num [toR]]; push_cast; linarith only [hyloL]
      have hd_pos : 0 < fmulLo (Nat.add (Nat.mul 16 yL) 65536) (Nat.add (Nat.mul 16 ylo_lo) 65536) := by
        unfold fmulLo
        have h1 : 65536 ≤ Nat.add (Nat.mul 16 yL) 65536 := by change 65536 ≤ 16 * yL + 65536; omega
        have h2 : 65536 ≤ Nat.add (Nat.mul 16 ylo_lo) 65536 := by change 65536 ≤ 16 * ylo_lo + 65536; omega
        exact Nat.div_pos (le_trans (by norm_num) (Nat.mul_le_mul h1 h2)) (by norm_num)
      refine fdivHi_sound (by positivity) ?_ (fmulLo_sound hd1 hd2) hd_pos
      rw [toR_mul_nat]; push_cast; linarith only [homR_ge]
    linarith only [ht1, ht2]
  have hK : P.K ≤ toR K_hi := by
    have hK_eq : P.K = (P.Ly / P.A0) * P.q / (1 - P.w) := by
      dsimp only [H4Prm.K, H4Prm.q, H4Prm.w, H4Prm.b1]
      have hA0ne : P.A0 ≠ 0 := ne_of_gt hA0
      revert hA0ne; generalize P.A0 = A0; intro hA0ne
      field_simp [ne_of_gt hb0, ne_of_gt hb10, ne_of_gt hD0, hA0ne]
    rw [hK_eq]; dsimp only [K_hi]
    have hLy_nn : 0 ≤ P.Ly / P.A0 := by
      have hylo0 : 0 ≤ P.ylo := le_max_left _ _
      have homd_eq : 1 - dRdA P.A0 (P.e : ℝ) = omdA4_v P.v := by have := omdA4_v_eq P.A0 (P.e : ℝ) hA0 (Nat.cast_pos.mpr P.he); linarith only [this]
      have hom_eq : (P.A0 - srR P.A0 (P.e : ℝ)) / P.A0 = om4_v P.v := by have := om4_v_eq P.A0 (P.e : ℝ) hA0 (Nat.cast_pos.mpr P.he); linarith only [this]
      have hβ1 : 16 * P.ylo / (16 * P.ylo + 1) ≤ 1 := (div_le_one (by linarith only [hylo0])).mpr (by linarith only [hylo0])
      have hβ0 : 0 ≤ 16 * P.ylo / (16 * P.ylo + 1) := div_nonneg (by linarith only [hylo0]) (by linarith only [hylo0])
      have hrew : P.Ly / P.A0 = (1 - (16 * P.ylo / (16 * P.ylo + 1)) * omdA4_v P.v) / (5 + P.ylo) +
          16 * om4_v P.v / ((16 * P.y + 1) * (16 * P.ylo + 1)) := by
        dsimp only [H4Prm.Ly]; rw [add_div, ← homd_eq, ← hom_eq]
        have hA0ne : P.A0 ≠ 0 := ne_of_gt hA0
        revert hA0ne; generalize P.A0 = A0; intro hA0ne
        field_simp [hA0ne]
      rw [hrew]; have : 0 ≤ 1 - (16 * P.ylo / (16 * P.ylo + 1)) * omdA4_v P.v := by nlinarith only [hβ0, hβ1, omdA4_v_nonneg (le_of_lt hv0), omdA4_v_le_one (le_of_lt hv0)]
      have : 0 ≤ om4_v P.v := by unfold om4_v; positivity
      positivity
    refine fdivHi_sound (mul_nonneg hLy_nn hq0) (fmulHi_s hLy_nn hq0 hLy hqR) ?_ (by change 0 < 65536 - wR; omega)
    rw [toR_sub_eq (le_of_lt hwR_lt), show toR 65536 = 1 by norm_num [toR]]; linarith only [hwR]
  set cb := prepCandBox (VTable.mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows) b_exact cid wL wR pL pR yL yR ylo_lo yhi_lo yhi_hi bhi_hi H0A_lo qR Ly_hi K_hi
  replace hok := _cbBr_true hok
  have hcb_sound : ∀ b0_lo_i aD_lo_i aD_hi_i clo chi, aD_lo_i ≤ aD_hi_i → aD_hi_i ≤ 65536 →
      applyCandBox cb qR b0_lo_i aD_lo_i aD_hi_i = OCandPair.some clo chi →
      CandPairOk P (toR b0_lo_i) (toR aD_lo_i) (toR aD_hi_i) clo chi := fun b0_lo_i aD_lo_i aD_hi_i clo chi ha1 ha2 happ =>
    prepCandBox_apply_sound P hvt hva hvb hwR_lt hpR_lt (le_trans hyL_le hyR_le) hyR_le hwL_le ha1 ha2
      hwL hwR hpL hpR hyL hyR hyloL hyhiL hyhiR hbhiR hH0AL hqR hLy hK happ
  let g_lo_box := Nat.sub 65536 (fmulHi (Nat.sub 65536 yL) (Nat.sub 65536 (fmulLo H0A_lo uL)))
  let g_hi_box := Nat.sub 65536 (fmulLo (Nat.sub 65536 yR) (Nat.sub 65536 (fmulHi H0A_hi uR)))
  let gap_lo := nmax (fmulLo (Nat.sub 65536 pR) g_lo_box) (Nat.sub 64 pR)
  let extra_lo := fmulLo (Nat.sub 65536 pR) (fmulLo qL H0A_lo)
  let extra_hi := fmulHi (Nat.sub 65536 pL) (fmulHi qR H0A_hi)
  have hg_eq : (P.X0 - P.p) / (1 - P.p) = 1 - (1 - P.y) * (1 - P.H0A * P.u) :=
    hX.2.2.2.2.2.2.1
  have hH0Au_le1 : P.H0A * P.u ≤ 1 := by
    have hu1 : P.u ≤ 1 := le_trans hX.2.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.1
    nlinarith only [hH0A0, hH0A_le1, hu0, hu1]
  have hgL_box : toR g_lo_box ≤ (P.X0 - P.p) / (1 - P.p) := by
    rw [hg_eq]; dsimp only [g_lo_box]
    by_cases hle : fmulHi (Nat.sub 65536 yL) (Nat.sub 65536 (fmulLo H0A_lo uL)) ≤ 65536
    · rw [toR_sub_eq hle, show toR 65536 = 1 by norm_num [toR]]
      have h1 : 1 - P.y ≤ toR (Nat.sub 65536 yL) := by rw [toR_sub_eq (le_trans hyL_le hyR_le), show toR 65536 = 1 by norm_num [toR]]; linarith only [hyL]
      have hfm_le : fmulLo H0A_lo uL ≤ 65536 := by
        have h1' : toR (fmulLo H0A_lo uL) ≤ 1 := le_trans (fmulLo_sound hH0AL huL) hH0Au_le1
        unfold toR at h1'; exact_mod_cast (show (fmulLo H0A_lo uL : ℝ) ≤ 65536 by linarith only [h1'])
      have h2 : 1 - P.H0A * P.u ≤ toR (Nat.sub 65536 (fmulLo H0A_lo uL)) := by
        rw [toR_sub_eq hfm_le, show toR 65536 = 1 by norm_num [toR]]; linarith only [fmulLo_sound hH0AL huL]
      linarith only [fmulHi_s (by linarith only [hy1]) (by linarith only [hH0Au_le1]) h1 h2]
    · have hz : Nat.sub 65536 (fmulHi (Nat.sub 65536 yL) (Nat.sub 65536 (fmulLo H0A_lo uL))) = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [hz, show toR 0 = 0 by norm_num [toR]]; nlinarith only [hy0, hy1, hH0A0, hu0, hH0Au_le1]
  have hgR_box : (P.X0 - P.p) / (1 - P.p) ≤ toR g_hi_box := by
    rw [hg_eq]; dsimp only [g_hi_box]
    have h1 : toR (Nat.sub 65536 yR) ≤ 1 - P.y := by rw [toR_sub_eq hyR_le, show toR 65536 = 1 by norm_num [toR]]; linarith only [hyR]
    have h2 : toR (Nat.sub 65536 (fmulHi H0A_hi uR)) ≤ 1 - P.H0A * P.u := by
      by_cases hle : fmulHi H0A_hi uR ≤ 65536
      · rw [toR_sub_eq hle, show toR 65536 = 1 by norm_num [toR]]; linarith only [fmulHi_s hH0A0 hu0 hH0AR huR]
      · have hz : Nat.sub 65536 (fmulHi H0A_hi uR) = 0 := Nat.sub_eq_zero_of_le (by omega)
        rw [hz, show toR 0 = 0 by norm_num [toR]]; linarith only [hH0Au_le1]
    have hfm : toR (fmulLo (Nat.sub 65536 yR) (Nat.sub 65536 (fmulHi H0A_hi uR))) ≤ (1 - P.y) * (1 - P.H0A * P.u) := fmulLo_sound h1 h2
    have hfm_le : fmulLo (Nat.sub 65536 yR) (Nat.sub 65536 (fmulHi H0A_hi uR)) ≤ 65536 := by
      have : toR (fmulLo (Nat.sub 65536 yR) (Nat.sub 65536 (fmulHi H0A_hi uR))) ≤ 1 := by nlinarith only [hfm, hy0, hy1, hH0A0, hu0, hH0Au_le1]
      unfold toR at this; exact_mod_cast (show (fmulLo (Nat.sub 65536 yR) (Nat.sub 65536 (fmulHi H0A_hi uR)) : ℝ) ≤ 65536 by linarith only [this])
    rw [toR_sub_eq hfm_le, show toR 65536 = 1 by norm_num [toR]]; linarith only [hfm]
  have hgapL : toR gap_lo ≤ P.X0 - P.p := by
    dsimp only [gap_lo]; rw [toR_nmax]; refine max_le ?_ ?_
    · have h1 : toR (Nat.sub 65536 pR) ≤ 1 - P.p := by rw [toR_sub_eq (le_of_lt hpR_lt), show toR 65536 = 1 by norm_num [toR]]; linarith only [hpR]
      have h2 := fmulLo_sound h1 hgL_box
      have hrew : (1 - P.p) * ((P.X0 - P.p) / (1 - P.p)) = P.X0 - P.p := mul_div_cancel₀ _ (ne_of_gt h1mp0)
      linarith only [h2, hrew]
    · by_cases hle : pR ≤ 64
      · rw [toR_sub_eq hle, show toR 64 = 1 / 1024 by norm_num [toR]]; linarith only [hX0_gt64, hpR]
      · have hz : Nat.sub 64 pR = 0 := Nat.sub_eq_zero_of_le (by omega)
        rw [hz, show toR 0 = 0 by norm_num [toR]]; linarith only [div_lt_div_of_pos_right hX.2.2.2.2.2.2.2.2.1 hB.2.2.2.1]
  have hextraL : toR extra_lo ≤ P.X0 - P.aD := by
    dsimp only [extra_lo]; rw [show P.X0 - P.aD = (1 - P.p) * (P.q * P.H0A) by linarith only [hX.2.2.2.1]]
    have h1 : toR (Nat.sub 65536 pR) ≤ 1 - P.p := by rw [toR_sub_eq (le_of_lt hpR_lt), show toR 65536 = 1 by norm_num [toR]]; linarith only [hpR]
    exact fmulLo_sound h1 (fmulLo_sound hqL hH0AL)
  have hextraR : P.X0 - P.aD ≤ toR extra_hi := by
    dsimp only [extra_hi]; rw [show P.X0 - P.aD = (1 - P.p) * (P.q * P.H0A) by linarith only [hX.2.2.2.1]]
    have h1 : 1 - P.p ≤ toR (Nat.sub 65536 pL) := by rw [toR_sub_eq (le_trans hpL_le (le_of_lt hpR_lt)), show toR 65536 = 1 by norm_num [toR]]; linarith only [hpL]
    exact fmulHi_s (le_of_lt h1mp0) (mul_nonneg hq0 hH0A0) h1 (fmulHi_s hq0 hH0A0 hqR hH0AR)
  have hH0A1mp : toR (fmulLo (Nat.sub 65536 pR) H0A_lo) ≤ (1 - P.p) * P.H0A := by
    have h1 : toR (Nat.sub 65536 pR) ≤ 1 - P.p := by rw [toR_sub_eq (le_of_lt hpR_lt), show toR 65536 = 1 by norm_num [toR]]; linarith only [hpR]
    exact fmulLo_sound h1 hH0AL
  have hdmub := computeDmuBox_sound P (vt := VTable.mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows) (uR := uR)
    hvt hvtT hva hvb hdp1 hdp1_t hwR_lt hpR_lt hpL_le hyL_le hyR_le hwL hwR hpL hpR hsR hyL hyR huL hqL hqR hH0AL
  cases hdm_eq : computeDmuBox (VTable.mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows) can_Dp1 wL wR pL pR sR_eff yL yR uL qL qR H0A_lo with
  | mk tau_max mvtA1_hi mvtE1_hi gW1_lo dmuD_hi_box can_U2 u2_eps ep_tan_box =>
  rw [hdm_eq] at hdmub hok; dsimp only at hdmub hok
  let y_over_den := (fun y q => match y with | 0 => 0 | _ => match q with | 0 => 65536 | _ => nmin 65536 (fdivHi y (Nat.add y (fmulLo H0A_lo q)))) yR qL
  let fac_T2_y := fmulHi wR y_over_den
  let T2_c0 := fdivHi fac_T2_y 327680
  let T2_om_lin := fmulHi (fmulHi (fdivHi 1048576 (Nat.add (Nat.mul 16 yL) 65536)) fac_T2_y) dmuD_hi_box
  let yq_den := Nat.add yR (fmulLo H0A_lo qR)
  let T2_om_cap := (fun d => match d with | 0 => 0 | _ => fmulHi (fdivHi 2097152 (Nat.mul 5 (Nat.add (Nat.mul 16 yL) 65536))) (mulDivHi yR qR d)) yq_den
  let use_cap := nlt T2_om_cap (fmulLo T2_om_lin omR)
  let t2_c0_extra := match use_cap with | true => T2_om_cap | false => 0
  let Q_extra_om := match use_cap with | true => 0 | false => T2_om_lin
  let t2_c0_2 := fdivHi t2_c0_extra (Nat.add 65536 wL)
  let Q_extra_om2 := fdivHi Q_extra_om (Nat.add 65536 wL)
  let T2_c0_2 := fdivHi T2_c0 (Nat.add 65536 wL)
  have hQ2 : toR Q_extra_om / (1 + P.w) ≤ toR Q_extra_om2 :=
    fdivHi_sound (toR_nonneg _) (le_refl _) (by rw [toR_add, show toR 65536 = 1 by norm_num [toR]]; linarith only [hwL]) (by change 0 < 65536 + wL; omega)
  have hT2c : toR T2_c0 / (1 + P.w) ≤ toR T2_c0_2 :=
    fdivHi_sound (toR_nonneg _) (le_refl _) (by rw [toR_add, show toR 65536 = 1 by norm_num [toR]]; linarith only [hwL]) (by change 0 < 65536 + wL; omega)
  have ht2e : toR t2_c0_extra / (1 + P.w) ≤ toR t2_c0_2 :=
    fdivHi_sound (toR_nonneg _) (le_refl _) (by rw [toR_add, show toR 65536 = 1 by norm_num [toR]]; linarith only [hwL]) (by change 0 < 65536 + wL; omega)
  have hT2_box : ∀ c : ℕ, c ≤ P.d - P.m → c ≤ P.d - 1 → c ≤ P.e →
      ((P.r0 - P.H0) / (P.A0 * P.b)) * max 0 (P.b * xVDef P.d P.m (thDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c)) -
        P.b * xVDef P.d P.m (thDef P.d P.m P.r1 P.r0 P.e)) / (xVDef P.d P.m (thDef P.d P.m P.r1 P.r0 P.e) - 1) ≤
        toR T2_c0 * dmuD P c + toR t2_c0_extra + toR Q_extra_om * om4_v P.v := fun c hc_b hc_dm1 hc_e =>
    (T2_real_bound P hc_b hc_dm1 hc_e hwR hyL hyR hqL hqR hH0AL (hdmub.2 c hc_b hc_dm1 hc_e).2.2.1).2
  let r0A_hi := Nat.add 65536 (fdivHi yR 327680)
  let r0A_lo := Nat.add 65536 (fdivLo yL 327680)
  have hr0A_eq : P.r0 / P.A0 = 1 + P.y / 5 := hX.2.2.2.2.2.2.2.2.2.2.2
  have hr0AL : toR r0A_lo ≤ P.r0 / P.A0 := by
    rw [hr0A_eq]; dsimp only [r0A_lo]; rw [toR_add, show toR 65536 = 1 by norm_num [toR]]
    have h1 : toR (fdivLo yL 327680) ≤ toR yL / 5 := by
      rw [← show toR 327680 = 5 by norm_num [toR]]; exact toR_fdivLo_le yL 327680
    linarith only [h1, hyL]
  have hr0AR : P.r0 / P.A0 ≤ toR r0A_hi := by
    rw [hr0A_eq]; dsimp only [r0A_hi]; rw [toR_add, show toR 65536 = 1 by norm_num [toR]]
    have h1 : P.y / 5 ≤ toR (fdivHi yR 327680) := fdivHi_sound (le_of_lt hy0) hyR (by norm_num [toR]) (by norm_num)
    linarith only [h1]
  have hr0AR_pos : 0 < r0A_hi := by dsimp only [r0A_hi]; change 0 < 65536 + _; omega
  let Nx := match Nat.ble X0_hi (Nat.add X0_lo 16) with | true => 1 | false => match sm with | 0 => 1 | 1 => 2 | 2 => 4 | _ => 8
  let dX0 := Nat.sub X0_hi X0_lo
  have hNx_pos : 0 < Nx := by
    dsimp only [Nx]; cases Nat.ble X0_hi (Nat.add X0_lo 16)
    · cases sm with
      | zero => simp only; omega
      | succ n => cases n with | zero => simp only; omega | succ n => cases n <;> simp only <;> omega
    · simp only; omega
  have hX0_add : Nat.add X0_lo dX0 = X0_hi := by dsimp only [dX0]; change X0_lo + (X0_hi - X0_lo) = X0_hi; omega
  cases hbex : b_exact with
  | zero =>
    rw [hbex] at hok; simp only at hok
    cases h3w : Nat.ble 65536 (Nat.mul 3 wR)
    · rw [h3w] at hok; dsimp only at hok
      have hwR3 : 3 * wR < 65536 := by have := (ble_eq_false_iff _ _).mp h3w; change 3 * wR < 65536 at this; omega
      have hwR3_r : 3 * toR wR < 1 := by unfold toR; have h1 : (3 * wR : ℝ) < 65536 := (by exact_mod_cast hwR3); linarith only [h1]
      let d1L := Nat.sub 65536 (Nat.div (Nat.mul 5 wL) 2)
      cases hd1 : Nat.sub 65536 (Nat.div (Nat.mul 5 wL) 2) with
      | zero => rw [hd1] at hok; cases hok
      | succ d1' =>
        rw [hd1] at hok; simp only [fN_eq] at hok
        obtain ⟨xL, xR, hxL_ge, hxR_le, hxL_r, hxR_r, hbin⟩ := checkBinsAux_sound (x := P.X0) hNx_pos (by rw [hX0_add]; exact hX0R)
          Nx 0 (by omega) hNx_pos (by change toR (X0_lo + (dX0 * 0) / Nx) ≤ P.X0; simp only [Nat.mul_zero, Nat.zero_div, Nat.add_zero]; exact hX0L) hok
        rw [hX0_add] at hxR_le
        have hrwR1 : toR r_w_hi ≤ 1 := by
          have h1 : wR ≤ 21845 := by omega
          have h2 : fdivHi wR (Nat.sub 65536 wR) ≤ 65536 := by
            unfold fdivHi; change (65536 * wR + (65536 - wR) - 1) / (65536 - wR) ≤ 65536
            exact Nat.div_le_of_le_mul (by omega)
          unfold toR; have : (fdivHi wR (Nat.sub 65536 wR) : ℝ) ≤ 65536 := Nat.cast_le.mpr h2; linarith only [this]
        have ha0 : toR (fdivLo wL (Nat.mul 2 (Nat.sub 65536 wL))) ≤ 1 / (2 * ((P.d - 1 - P.m : ℕ) : ℝ)) := by
          have h1 : 1 / (2 * ((P.d - 1 - P.m : ℕ) : ℝ)) = P.w / (2 * (1 - P.w)) := by
            have hb1e : ((P.d - 1 - P.m : ℕ) : ℝ) = P.b1 := by
              dsimp only [H4Prm.b1, H4Prm.b]; rw [show P.d - 1 - P.m = P.d - P.m - 1 by have := P.hmd; omega, Nat.cast_sub (by have := P.hmd; omega), Nat.cast_one]
            rw [hb1e, mul_comm 2 P.b1, ← div_div, ← hwb1, div_div, mul_comm (1 - P.w) 2]
          rw [h1]; refine fdivLo_sound hwL (by linarith only [h1w0]) ?_
          rw [toR_mul_nat, toR_sub_eq hwL_le65, show toR 65536 = 1 by norm_num [toR]]; push_cast; linarith only [hwL]
        have ha0_lt1 : toR (fdivLo wL (Nat.mul 2 (Nat.sub 65536 wL))) < 1 := by
          refine lt_of_le_of_lt ha0 ?_
          have : (1 : ℝ) ≤ ((P.d - 1 - P.m : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ P.d - 1 - P.m by have := P.hmd; omega)
          rw [div_lt_one (by linarith only [this])]; linarith only [this]
        have hch : 1 - toR (fdivLo wL (Nat.mul 2 (Nat.sub 65536 wL))) ≤ toR (Nat.sub 65536 (fdivLo wL (Nat.mul 2 (Nat.sub 65536 wL)))) := by
          have hle : fdivLo wL (Nat.mul 2 (Nat.sub 65536 wL)) ≤ 65536 := by
            unfold toR at ha0_lt1; exact_mod_cast (show (fdivLo wL (Nat.mul 2 (Nat.sub 65536 wL)) : ℝ) ≤ 65536 by linarith only [ha0_lt1])
          rw [toR_sub_eq hle, show toR 65536 = 1 by norm_num [toR]]
        have hce : P.w * (1 - P.w) / (1 - 2 * P.w) ≤ toR (fdivHi (fmulHi wR (Nat.sub 65536 wR)) (Nat.sub 65536 (Nat.mul 2 wR))) := by
          have hw2 : 0 < 1 - 2 * P.w := by linarith only [hwR, hwR3_r]
          have hnum : P.w * (1 - P.w) ≤ toR wR * (1 - toR wR) := by nlinarith only [hwR, hwR3_r, hw0]
          have hnum2 : P.w * (1 - P.w) ≤ toR (fmulHi wR (Nat.sub 65536 wR)) := by
            refine le_trans hnum ?_
            rw [← show toR (Nat.sub 65536 wR) = 1 - toR wR by rw [toR_sub_eq (le_of_lt hwR_lt), show toR 65536 = 1 by norm_num [toR]]]
            exact toR_le_fmulHi _ _
          have hden : toR (Nat.sub 65536 (Nat.mul 2 wR)) ≤ 1 - 2 * P.w := by
            rw [toR_sub_eq (by change 2 * wR ≤ 65536; omega), toR_mul_nat, show toR 65536 = 1 by norm_num [toR]]; push_cast; linarith only [hwR]
          exact fdivHi_sound (mul_nonneg (le_of_lt hw0) (le_of_lt h1w0)) hnum2 hden (by change 0 < 65536 - 2 * wR; omega)
        have hd1_ge : 1 - 5 / 2 * toR wL ≤ toR d1L := by
          dsimp only [d1L]
          have h52 : Nat.div (Nat.mul 5 wL) 2 ≤ 65536 := by change (5 * wL) / 2 ≤ 65536; omega
          rw [toR_sub_eq h52, show toR 65536 = 1 by norm_num [toR]]
          have hdiv : toR (Nat.div (Nat.mul 5 wL) 2) ≤ 5 / 2 * toR wL := by
            have : 2 * Nat.div (Nat.mul 5 wL) 2 ≤ 5 * wL := by change 2 * ((5 * wL) / 2) ≤ 5 * wL; omega
            have hcast : (2 : ℝ) * (Nat.div (Nat.mul 5 wL) 2 : ℝ) ≤ 5 * (wL : ℝ) := by exact_mod_cast this
            unfold toR; linarith only [hcast]
          linarith only [hdiv]
        have hd1_pos : 0 < 1 - 5 / 2 * toR wL := by linarith only [hwL, hwR, hwR3_r]
        have hd1sq_ge : (1 - 5 / 2 * toR wL) ^ 2 ≤ toR (fmulHi d1L d1L) := by
          have := fmulHi_s (le_of_lt hd1_pos) (le_of_lt hd1_pos) hd1_ge hd1_ge; linarith only [this, sq (1 - 5 / 2 * toR wL)]
        have hf1L : toR (fdivLo (fmulLo (Nat.sub 65536 (Nat.mul 2 wL)) (Nat.sub 65536 (fmulHi sR_eff wL))) (fmulHi d1L d1L)) ≤
            (1 - 2 * toR wL) * (1 - toR sR_eff * toR wL) / (1 - 5 / 2 * toR wL) ^ 2 := by
          have h2w : Nat.mul 2 wL ≤ 65536 := by change 2 * wL ≤ 65536; omega
          have hsw : fmulHi sR_eff wL ≤ 65536 := by
            unfold fmulHi; change (65535 + sR_eff * wL) / 65536 ≤ 65536
            have hwL_lt : wL ≤ 65535 := by omega
            exact Nat.div_le_of_le_mul (by nlinarith only [hsR1, hwL_lt])
          have hnum : toR (fmulLo (Nat.sub 65536 (Nat.mul 2 wL)) (Nat.sub 65536 (fmulHi sR_eff wL))) ≤ (1 - 2 * toR wL) * (1 - toR sR_eff * toR wL) := by
            refine fmulLo_sound ?_ ?_
            · rw [toR_sub_eq h2w, toR_mul_nat, show toR 65536 = 1 by norm_num [toR]]; push_cast; linarith only []
            · rw [toR_sub_eq hsw, show toR 65536 = 1 by norm_num [toR]]; linarith only [toR_le_fmulHi sR_eff wL]
          exact fdivLo_sound hnum (sq_pos_of_pos hd1_pos) hd1sq_ge
        have hdf1L : toR (match (generalizing := false) fmulHi (fmulHi d1L d1L) d1L with | 0 => 0 | _ => fdivLo (Nat.sub (Nat.sub 196608 sR_eff) (fmulHi (Nat.sub 327680 (Nat.div (Nat.mul 3 sR_eff) 2)) wL)) (fmulHi (fmulHi d1L d1L) d1L)) ≤
            ((3 - toR sR_eff) + (3 / 2 * toR sR_eff - 5) * toR wL) / (1 - 5 / 2 * toR wL) ^ 3 := by
          have hnum_nn : 0 ≤ (3 - toR sR_eff) + (3 / 2 * toR sR_eff - 5) * toR wL := by
            have hs1 : toR sR_eff ≤ 1 := by unfold toR; have : (sR_eff : ℝ) ≤ 65536 := Nat.cast_le.mpr hsR1; linarith only [this]
            nlinarith only [toR_nonneg sR_eff, toR_nonneg wL, hwL, hwR, hwR3_r, hs1]
          cases hcu : fmulHi (fmulHi d1L d1L) d1L with
          | zero => simp only; rw [show toR 0 = 0 by norm_num [toR]]; exact div_nonneg hnum_nn (le_of_lt (pow_pos hd1_pos 3))
          | succ cu' =>
            simp only
            have hcu_ge : (1 - 5 / 2 * toR wL) ^ 3 ≤ toR (cu' + 1) := by
              rw [← hcu]; have := fmulHi_s (sq_nonneg _) (le_of_lt hd1_pos) hd1sq_ge hd1_ge
              linarith only [this, pow_succ (1 - 5 / 2 * toR wL) 2]
            have hnum_le : toR (Nat.sub (Nat.sub 196608 sR_eff) (fmulHi (Nat.sub 327680 (Nat.div (Nat.mul 3 sR_eff) 2)) wL)) ≤
                (3 - toR sR_eff) + (3 / 2 * toR sR_eff - 5) * toR wL := by
              by_cases hle : fmulHi (Nat.sub 327680 (Nat.div (Nat.mul 3 sR_eff) 2)) wL ≤ Nat.sub 196608 sR_eff
              · rw [toR_sub_eq hle, toR_sub_eq (by omega : sR_eff ≤ 196608), show toR 196608 = 3 by norm_num [toR]]
                have h3s : toR (Nat.div (Nat.mul 3 sR_eff) 2) ≤ 3 / 2 * toR sR_eff := by
                  have : 2 * Nat.div (Nat.mul 3 sR_eff) 2 ≤ 3 * sR_eff := by change 2 * ((3 * sR_eff) / 2) ≤ 3 * sR_eff; omega
                  have hcast : (2 : ℝ) * (Nat.div (Nat.mul 3 sR_eff) 2 : ℝ) ≤ 3 * (sR_eff : ℝ) := by exact_mod_cast this
                  unfold toR; linarith only [hcast]
                have hsub5 : 5 - 3 / 2 * toR sR_eff ≤ toR (Nat.sub 327680 (Nat.div (Nat.mul 3 sR_eff) 2)) := by
                  rw [toR_sub_eq (by change (3 * sR_eff) / 2 ≤ 327680; omega), show toR 327680 = 5 by norm_num [toR]]; linarith only [h3s]
                have hs1 : toR sR_eff ≤ 1 := by unfold toR; have h1 : (sR_eff : ℝ) ≤ 65536 := Nat.cast_le.mpr hsR1; linarith only [h1]
                have hfm := fmulHi_s (by linarith only [hs1])
                  (toR_nonneg wL) hsub5 (le_refl _)
                linarith only [hfm]
              · have hz : Nat.sub (Nat.sub 196608 sR_eff) (fmulHi (Nat.sub 327680 (Nat.div (Nat.mul 3 sR_eff) 2)) wL) = 0 := Nat.sub_eq_zero_of_le (by omega)
                rw [hz, show toR 0 = 0 by norm_num [toR]]; exact hnum_nn
            exact fdivLo_sound hnum_le (pow_pos hd1_pos 3) hcu_ge
        have hd1_eq : d1L = d1' + 1 := hd1
        rw [hd1_eq] at hf1L hdf1L
        exact checkOneBin_sound P hvt hvtT hva hvb
          ⟨fun _ => ⟨hb_spec.1 hbex, hwR3, ha0, ha0_lt1, hch, hce, hrwR1, hf1L, hdf1L, rfl⟩, fun h => (by omega)⟩
          hdp1 hdp1_t hpR_lt hpL_le hsR1 hyL_le hyR_le haD_hi1 (lt_of_lt_of_le hX0_pos hxL_ge) (le_trans hxR_le hX0_hi1)
          hwL hwR hpL hpR hsL hsR hyL hyR hqL hqR hH0AL hH0A1mp hgL_box hgR_box hgapL haDL haDR hextraL hextraR
          hrwL hrwR hr0AL hr0AR hr0AR_pos hQ2 hT2c ht2e hcb_sound hdmub.1 hdmub.2 hT2_box hxL_r hxR_r hbin
    · rw [h3w] at hok; cases hok
  | succ b_ex' =>
    rw [hbex] at hok; cases hok
private lemma evalTagCont_sound (P : H4Prm) {a_v b_v : ℝ} {vt : VTable}
    (hvt : VTableValid a_v b_v vt) (hvtT : VTableTight a_v b_v vt) (hva : a_v ≤ P.v) (hvb : P.v ≤ b_v)
    {tag b_exact : Nat} {can_Dp1 : Bool}
    {wL wR sL_eff sR_eff pL pR yL yR uL uR : Nat}
    (hb_spec : (b_exact = 0 → 7 ≤ P.d - P.m) ∧ (0 < b_exact → P.d - P.m = b_exact ∧ b_exact ≤ 65536))
    (hdp1 : can_Dp1 = false → P.d - P.m ≤ P.d - 2) (hdp1_t : can_Dp1 = true → P.m = 1)
    (hwR_lt : wR < 65536) (hwL_le : wL ≤ wR) (hpR_lt : pR < 65536) (hsR1 : sR_eff ≤ 65536) (hyR_le : yR ≤ 65536)
    (hX0_gt64 : 1 / 1024 < P.X0)
    (hwL : toR wL ≤ P.w) (hwR : P.w ≤ toR wR)
    (hsL : toR sL_eff ≤ P.s) (hsR : P.s ≤ toR sR_eff)
    (hpL : toR pL ≤ P.p) (hpR : P.p ≤ toR pR)
    (hyL : toR yL ≤ P.y) (hyR : P.y ≤ toR yR)
    (huL : toR uL ≤ P.u) (huR : P.u ≤ toR uR)
    (hok : evalTagCont tag vt b_exact can_Dp1 wL wR sL_eff sR_eff pL pR yL yR uL uR = true) :
    ∃ α : ℝ, ValidAlpha P.d P.m P.r1 P.r0 P.e α ∧ H4Primal P.d P.m P.r1 P.r0 P.e α := by
  have hB := P.basics; have hX := P.x0_identities
  have hy0 := hB.2.2.2.2.2.2.2.2.1; have hy1 := hB.2.2.2.2.2.2.2.2.2.1
  have h1p := hB.2.2.2.2.2.2.2.2.2.2.1
  have h1mp0 : 0 < 1 - P.p := by rw [h1p]; exact div_pos hB.2.1 hB.2.2.2.1
  have hH0A_eq : P.H0A = 1 - P.β0 * om4_v P.v := hX.1
  have hH0A0 : 0 ≤ P.H0A := by
    have := (H4_base_facts P.d P.m P.r1 P.r0 P.e P.hd P.hm P.hmd P.hr1 P.hr0 P.he P.hr1e P.hH4).2.2.2.2.2.1
    exact div_nonneg this (le_of_lt hB.2.2.2.2.1)
  have hH0A_le1 : P.H0A ≤ 1 := by
    have := (H4_base_facts P.d P.m P.r1 P.r0 P.e P.hd P.hm P.hmd P.hr1 P.hr0 P.he P.hr1e P.hH4).2.2.2.2.2.2.1
    exact (div_le_one hB.2.2.2.2.1).mpr (by linarith)
  have hu0 : 0 ≤ P.u := div_nonneg (div_nonneg (le_of_lt hB.2.2.2.2.1) (mul_nonneg (le_of_lt hB.2.1) (by linarith [hB.1]))) (by linarith)
  have hH0Au_le1 : P.H0A * P.u ≤ 1 := by
    have hu1 : P.u ≤ 1 := le_trans hX.2.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.1
    nlinarith only [hH0A0, hH0A_le1, hu0, hu1]
  have hpL_le : pL ≤ pR := by have : toR pL ≤ toR pR := le_trans hpL hpR; unfold toR at this; exact_mod_cast (show (pL : ℝ) ≤ (pR : ℝ) by linarith only [this])
  have huL_le : uL ≤ uR := by have : toR uL ≤ toR uR := le_trans huL huR; unfold toR at this; exact_mod_cast (show (uL : ℝ) ≤ (uR : ℝ) by linarith only [this])
  have hyL_le : yL ≤ yR := by have : toR yL ≤ toR yR := le_trans hyL hyR; unfold toR at this; exact_mod_cast (show (yL : ℝ) ≤ (yR : ℝ) by linarith only [this])
  unfold evalTagCont at hok
  have hbor_f : bor (bor (ngt pL pR) (ngt uL uR)) (ngt yL yR) = false := by
    have h1 : ngt pL pR = false := by unfold ngt; exact (ble_eq_false_iff _ _).mpr (by change pL < pR + 1; omega)
    have h2 : ngt uL uR = false := by unfold ngt; exact (ble_eq_false_iff _ _).mpr (by change uL < uR + 1; omega)
    have h3 : ngt yL yR = false := by unfold ngt; exact (ble_eq_false_iff _ _).mpr (by change yL < yR + 1; omega)
    rw [h1, h2, h3]; rfl
  rw [hbor_f] at hok; dsimp only at hok
  have hvtb := vtable_eval_bounds hvt hva hvb
  cases vt with
  | mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows =>
  dsimp only at hvtb
  have homL_le : toR omL ≤ om4_v P.v := hvtb.2.2.2.2.1
  have homR_ge : om4_v P.v ≤ toR omR := hvtb.2.2.2.2.2.1
  let b0_lo := betaLo yL; let b0_hi := betaHi yR
  let H0A_lo := Nat.sub 65536 (fmulHi b0_hi omR)
  let H0A_hi := Nat.sub 65536 (fmulLo b0_lo omL)
  let X0_hi := Nat.sub 65536 (fmulLo (fmulLo (Nat.sub 65536 pR) (Nat.sub 65536 yR)) (Nat.sub 65536 (fmulHi H0A_hi uR)))
  have hH0AL : toR H0A_lo ≤ P.H0A := by
    rw [hH0A_eq]; dsimp only [H0A_lo]
    by_cases hle : fmulHi b0_hi omR ≤ 65536
    · rw [toR_sub_eq hle, show toR 65536 = 1 by norm_num [toR]]
      have hβ0_nn : 0 ≤ P.β0 := by dsimp only [H4Prm.β0]; positivity
      have hom_nn : 0 ≤ om4_v P.v := by unfold om4_v; positivity
      linarith only [fmulHi_s hβ0_nn hom_nn (le_betaHi (le_of_lt hy0) hyR) homR_ge]
    · have hz : Nat.sub 65536 (fmulHi b0_hi omR) = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [hz, show toR 0 = 0 by norm_num [toR]]; linarith only [hH0A_eq, hH0A0]
  have hH0AR : P.H0A ≤ toR H0A_hi := by
    rw [hH0A_eq]; dsimp only [H0A_hi]
    have hfm : toR (fmulLo b0_lo omL) ≤ P.β0 * om4_v P.v := fmulLo_sound (betaLo_le hyL) homL_le
    have hfm_le : fmulLo b0_lo omL ≤ 65536 := by
      have : toR (fmulLo b0_lo omL) ≤ 1 := by linarith [hH0A_eq, hH0A0]
      unfold toR at this; exact_mod_cast (show (fmulLo b0_lo omL : ℝ) ≤ 65536 by linarith)
    rw [toR_sub_eq hfm_le, show toR 65536 = 1 by norm_num [toR]]; linarith
  have hX0R : P.X0 ≤ toR X0_hi := by
    rw [hX.2.2.2.2.1]; dsimp only [X0_hi]
    have h1 : toR (Nat.sub 65536 pR) ≤ 1 - P.p := by rw [toR_sub_eq (le_of_lt hpR_lt), show toR 65536 = 1 by norm_num [toR]]; linarith
    have h2 : toR (Nat.sub 65536 yR) ≤ 1 - P.y := by rw [toR_sub_eq hyR_le, show toR 65536 = 1 by norm_num [toR]]; linarith
    have h3 : toR (Nat.sub 65536 (fmulHi H0A_hi uR)) ≤ 1 - P.H0A * P.u := by
      by_cases hle : fmulHi H0A_hi uR ≤ 65536
      · rw [toR_sub_eq hle, show toR 65536 = 1 by norm_num [toR]]; linarith [fmulHi_s hH0A0 hu0 hH0AR huR]
      · have hz : Nat.sub 65536 (fmulHi H0A_hi uR) = 0 := Nat.sub_eq_zero_of_le (by omega)
        rw [hz, show toR 0 = 0 by norm_num [toR]]; linarith only [hH0Au_le1]
    have hfm : toR (fmulLo (fmulLo (Nat.sub 65536 pR) (Nat.sub 65536 yR)) (Nat.sub 65536 (fmulHi H0A_hi uR))) ≤
        (1 - P.p) * (1 - P.y) * (1 - P.H0A * P.u) := fmulLo_sound (fmulLo_sound h1 h2) h3
    have hfm_le : fmulLo (fmulLo (Nat.sub 65536 pR) (Nat.sub 65536 yR)) (Nat.sub 65536 (fmulHi H0A_hi uR)) ≤ 65536 := by
      have : toR (fmulLo (fmulLo (Nat.sub 65536 pR) (Nat.sub 65536 yR)) (Nat.sub 65536 (fmulHi H0A_hi uR))) ≤ 1 := by
        have := hX.2.2.2.2.2.2.2.2.1; have : 0 < P.X0 := div_pos (by linarith) hB.2.2.2.1; linarith [hX.2.2.2.2.1]
      unfold toR at this; exact_mod_cast (show (fmulLo (fmulLo (Nat.sub 65536 pR) (Nat.sub 65536 yR)) (Nat.sub 65536 (fmulHi H0A_hi uR)) : ℝ) ≤ 65536 by linarith)
    rw [toR_sub_eq hfm_le, show toR 65536 = 1 by norm_num [toR]]; linarith
  have hX0hi_gt64 : 64 < X0_hi := by
    have : (1 / 1024 : ℝ) < toR X0_hi := lt_of_lt_of_le hX0_gt64 hX0R
    unfold toR at this; exact_mod_cast (show (64 : ℝ) < (X0_hi : ℝ) by linarith)
  have hble64 : Nat.ble X0_hi 64 = false := (ble_eq_false_iff _ _).mpr hX0hi_gt64
  rw [hble64] at hok; dsimp only at hok
  cases htag : tag with
  | zero => rw [htag] at hok; cases hok
  | succ t =>
    rw [htag] at hok
    let X0_lo := nmax 64 (Nat.sub 65536 (fmulHi (fmulHi (Nat.sub 65536 pL) (Nat.sub 65536 yL)) (Nat.sub 65536 (fmulLo H0A_lo uL))))
    cases hbad : bor (Nat.ble 65536 X0_lo) (ngt X0_lo X0_hi)
    · rw [hbad] at hok
      have hX0_le : X0_lo ≤ X0_hi := by
        have hngt_f : ngt X0_lo X0_hi = false := by
          unfold bor at hbad
          cases h1 : Nat.ble 65536 X0_lo
          · rw [h1] at hbad; exact hbad
          · rw [h1] at hbad; cases hbad
        unfold ngt at hngt_f; have := (ble_eq_false_iff _ _).mp hngt_f; change X0_lo < X0_hi + 1 at this; omega
      have hX0_pos : 0 < X0_lo := by dsimp only [X0_lo]; rw [nmax_eq]; exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hX0_hi1 : X0_hi ≤ 65536 := by dsimp only [X0_hi]; change 65536 - _ ≤ 65536; omega
      have hX0L : toR X0_lo ≤ P.X0 := by
        dsimp only [X0_lo]; rw [toR_nmax, show toR 64 = 1 / 1024 by norm_num [toR]]
        refine max_le (le_of_lt hX0_gt64) ?_
        rw [hX.2.2.2.2.1]
        by_cases hle : fmulHi (fmulHi (Nat.sub 65536 pL) (Nat.sub 65536 yL)) (Nat.sub 65536 (fmulLo H0A_lo uL)) ≤ 65536
        · rw [toR_sub_eq hle, show toR 65536 = 1 by norm_num [toR]]
          have h1 : 1 - P.p ≤ toR (Nat.sub 65536 pL) := by rw [toR_sub_eq (le_trans hpL_le (le_of_lt hpR_lt)), show toR 65536 = 1 by norm_num [toR]]; linarith
          have h2 : 1 - P.y ≤ toR (Nat.sub 65536 yL) := by rw [toR_sub_eq (le_trans hyL_le hyR_le), show toR 65536 = 1 by norm_num [toR]]; linarith
          have hfm_le : fmulLo H0A_lo uL ≤ 65536 := by
            have : toR (fmulLo H0A_lo uL) ≤ 1 := le_trans (fmulLo_sound hH0AL huL) hH0Au_le1
            unfold toR at this; exact_mod_cast (show (fmulLo H0A_lo uL : ℝ) ≤ 65536 by linarith)
          have h3 : 1 - P.H0A * P.u ≤ toR (Nat.sub 65536 (fmulLo H0A_lo uL)) := by
            rw [toR_sub_eq hfm_le, show toR 65536 = 1 by norm_num [toR]]; linarith [fmulLo_sound hH0AL huL]
          linarith [fmulHi_s (mul_nonneg (le_of_lt h1mp0) (by linarith)) (by linarith) (fmulHi_s (le_of_lt h1mp0) (by linarith) h1 h2) h3]
        · have hz : Nat.sub 65536 (fmulHi (fmulHi (Nat.sub 65536 pL) (Nat.sub 65536 yL)) (Nat.sub 65536 (fmulLo H0A_lo uL))) = 0 := Nat.sub_eq_zero_of_le (by omega)
          rw [hz, show toR 0 = 0 by norm_num [toR]]; linarith only [hX.2.2.2.2.1, hX0_gt64]
      have hqL : toR (fmulLo uL (Nat.sub 65536 yR)) ≤ P.q := by
        rw [hB.2.2.2.2.2.2.2.2.2.2.2.1]
        have h1 : toR (Nat.sub 65536 yR) ≤ 1 - P.y := by rw [toR_sub_eq hyR_le, show toR 65536 = 1 by norm_num [toR]]; linarith
        exact fmulLo_sound huL h1
      have hqR : P.q ≤ toR (fmulHi uR (Nat.sub 65536 yL)) := by
        rw [hB.2.2.2.2.2.2.2.2.2.2.2.1]
        have h1 : 1 - P.y ≤ toR (Nat.sub 65536 yL) := by rw [toR_sub_eq (le_trans hyL_le hyR_le), show toR 65536 = 1 by norm_num [toR]]; linarith
        exact fmulHi_s hu0 (by linarith) huR h1
      exact evalTagCore_sound P hvt hvtT hva hvb hb_spec hdp1 hdp1_t hwR_lt hwL_le hpR_lt hpL_le hsR1 hyL_le hyR_le
        hX0_pos hX0_le hX0_hi1 hX0_gt64 hwL hwR hsL hsR hpL hpR hyL hyR huL huR hH0AL hH0AR hqL hqR hX0L hX0R hok
    · rw [hbad] at hok; cases hok
private def InBox (P : H4Prm) (b_exact : Nat) (can_Dp1 : Bool) (wL wR sL sR yL yR uL uR : Nat) : Prop :=
  yL ≤ yR ∧ yR ≤ 65536 ∧ toR yL ≤ P.y ∧ P.y ≤ toR yR ∧
  uL ≤ uR ∧ uR ≤ 65536 ∧ toR uL ≤ P.u ∧ P.u ≤ toR uR ∧
  (match b_exact with
  | 0 => 7 ≤ P.d - P.m ∧ wL ≤ wR ∧ wR < 65536 ∧ toR wL ≤ P.w ∧ P.w ≤ toR wR ∧
      (match can_Dp1 with
      | true => P.m = 1
      | false => 2 ≤ P.m ∧ sL ≤ sR ∧ sR ≤ 65536 ∧ toR sL ≤ P.s ∧ P.s ≤ toR sR)
  | _ => P.d - P.m = b_exact ∧ 3 ≤ b_exact ∧ b_exact ≤ 65536 ∧
      (match can_Dp1 with
      | true => P.m = 1
      | false => 2 ≤ P.m ∧ sL ≤ sR ∧ sR ≤ 65536 ∧ toR sL ≤ P.p ∧ P.p ≤ toR sR))
private lemma evalTag_sound (P : H4Prm) {a_v b_v : ℝ} {vt : VTable}
    (hvt : VTableValid a_v b_v vt) (hvtT : VTableTight a_v b_v vt) (hva : a_v ≤ P.v) (hvb : P.v ≤ b_v)
    {tag b_exact : Nat} {can_Dp1 : Bool} {wL0 wR0 sL0 sR0 yL yR uL uR : Nat}
    (hX0_gt64 : 1 / 1024 < P.X0)
    (hIn : InBox P b_exact can_Dp1 wL0 wR0 sL0 sR0 yL yR uL uR)
    (hok : evalTag tag vt b_exact can_Dp1 wL0 wR0 sL0 sR0 yL yR uL uR = true) :
    ∃ α : ℝ, ValidAlpha P.d P.m P.r1 P.r0 P.e α ∧ H4Primal P.d P.m P.r1 P.r0 P.e α := by
  have hB := P.basics
  have hb0 : 0 < P.b := by linarith only [hB.1]
  have hdm10 := hB.2.2.2.1
  have hp0 : 0 < P.p := div_pos one_pos hdm10
  have hw0 : 0 < P.w := div_pos one_pos hb0
  have hp_sw := hB.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hp_le9363 : P.p ≤ toR 9363 := by
    have h7 : (7 : ℝ) ≤ P.dm1 := by exact_mod_cast (show 7 ≤ P.d - 1 by have := P.hd; omega)
    have h1 : P.p ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) h7
    have h2 : (1 / 7 : ℝ) ≤ toR 9363 := by norm_num [toR]
    linarith
  rcases hIn with ⟨_, hyR_le, hyL, hyR, _, _, huL, huR, hrest⟩
  unfold evalTag at hok
  cases hbex : b_exact with
  | zero =>
    rw [hbex] at hrest hok
    rcases hrest with ⟨hb7, hwL_le, hwR_lt, hwL, hwR, hdp⟩
    have hw_le9363 : P.w ≤ toR 9363 := by
      have h7 : (7 : ℝ) ≤ P.b := by exact_mod_cast hb7
      have h1 : P.w ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) h7
      have h2 : (1 / 7 : ℝ) ≤ toR 9363 := by norm_num [toR]
      linarith
    cases hcan : can_Dp1 with
    | true =>
      rw [hcan] at hdp hok; dsimp only at hok
      let wR := nmin wR0 9363
      have hwR' : P.w ≤ toR wR := by dsimp only [wR]; rw [toR_nmin]; exact le_min hwR hw_le9363
      have hwL_le' : wL0 ≤ wR := by have : toR wL0 ≤ toR wR := le_trans hwL hwR'; unfold toR at this; exact_mod_cast (show (wL0 : ℝ) ≤ (wR : ℝ) by linarith)
      have hngt : ngt wL0 wR = false := by unfold ngt; exact (ble_eq_false_iff _ _).mpr (by change wL0 < wR + 1; omega)
      rw [hngt] at hok; dsimp only at hok
      have hs1 : P.s = 1 := by dsimp only [H4Prm.s, H4Prm.b, H4Prm.dm1]; rw [hdp, div_self (ne_of_gt hdm10)]
      have hpw : P.p = P.w := by dsimp only [H4Prm.p, H4Prm.w, H4Prm.b, H4Prm.dm1]; rw [hdp]
      have hwR_le9363 : wR ≤ 9363 := by dsimp only [wR]; rw [nmin_eq]; exact min_le_right _ _
      have hwR_lt' : wR < 65536 := lt_of_le_of_lt hwR_le9363 (by norm_num)
      exact evalTagCont_sound P hvt hvtT hva hvb ⟨fun _ => hb7, fun h => by omega⟩ (fun h => by cases h) (fun _ => hdp)
        hwR_lt' hwL_le' hwR_lt' (le_refl 65536) hyR_le hX0_gt64 hwL hwR'
        (by rw [hs1, show toR 65536 = 1 by norm_num [toR]]) (by rw [hs1, show toR 65536 = 1 by norm_num [toR]])
        (by rw [hpw]; exact hwL) (by rw [hpw]; exact hwR') hyL hyR huL huR hok
    | false =>
      rw [hcan] at hdp hok; dsimp only at hok
      rcases hdp with ⟨hm2, _, hsR0_le, hsL, hsR0⟩
      let sR_eff := match ngt wL0 0 with
        | true => nmin (nmin sR0 (fdivHi 9363 wL0)) (fdivHi 65536 (Nat.add 65536 wL0))
        | false => sR0
      have hsR_eff_le : sR_eff ≤ 65536 := by
        dsimp only [sR_eff]; cases ngt wL0 0
        · exact hsR0_le
        · rw [nmin_eq, nmin_eq]; exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) hsR0_le)
      have hs_le_inv : P.s ≤ 1 / (1 + P.w) := by
        have hdm1_ge : P.b + 1 ≤ P.dm1 := by
          dsimp only [H4Prm.b, H4Prm.dm1]; exact_mod_cast (show P.d - P.m + 1 ≤ P.d - 1 by omega)
        dsimp only [H4Prm.s, H4Prm.w]
        rw [div_le_div_iff₀ hdm10 (by positivity)]
        have : P.b * (1 + 1 / P.b) = P.b + 1 := by field_simp [ne_of_gt hb0]
        linarith only [this, hdm1_ge]
      have hsR' : P.s ≤ toR sR_eff := by
        dsimp only [sR_eff]; cases hwgt : ngt wL0 0
        · exact hsR0
        · have hwLp : 0 < wL0 := by unfold ngt at hwgt; have := Nat.ble_eq.mp hwgt; change 0 + 1 ≤ wL0 at this; omega
          rw [toR_nmin, toR_nmin]; refine le_min (le_min hsR0 ?_) ?_
          · have h1 : P.s ≤ toR 9363 / P.w := by rw [le_div_iff₀ hw0, ← hp_sw]; exact hp_le9363
            exact le_trans h1 (fdivHi_sound (toR_nonneg 9363) (le_refl _) hwL hwLp)
          · exact le_trans hs_le_inv (fdivHi_sound zero_le_one (by norm_num [toR])
              (by rw [toR_add, show toR 65536 = 1 by norm_num [toR]]; linarith) (by change 0 < 65536 + wL0; omega))
      have hsL_le' : sL0 ≤ sR_eff := by have : toR sL0 ≤ toR sR_eff := le_trans hsL hsR'; unfold toR at this; exact_mod_cast (show (sL0 : ℝ) ≤ (sR_eff : ℝ) by linarith)
      have hngt : ngt sL0 sR_eff = false := by unfold ngt; exact (ble_eq_false_iff _ _).mpr (by change sL0 < sR_eff + 1; omega)
      rw [hngt] at hok; dsimp only at hok
      let pL := fmulLo sL0 wL0
      let pR := nmin 9363 (nmin (fmulHi sR_eff wR0) (fdivHi wR0 (Nat.add 65536 wR0)))
      have hpL' : toR pL ≤ P.p := by rw [hp_sw]; exact fmulLo_sound hsL hwL
      have hpR' : P.p ≤ toR pR := by
        dsimp only [pR]; rw [toR_nmin, toR_nmin]; refine le_min hp_le9363 (le_min ?_ ?_)
        · rw [hp_sw]; exact fmulHi_s (by dsimp only [H4Prm.s]; positivity) (le_of_lt hw0) hsR' hwR
        · have h1 : P.p ≤ P.w / (1 + P.w) := by rw [hp_sw]; have := mul_le_mul_of_nonneg_right hs_le_inv (le_of_lt hw0); linarith [show 1 / (1 + P.w) * P.w = P.w / (1 + P.w) by ring]
          have h2 : P.w / (1 + P.w) ≤ toR wR0 / (1 + toR wR0) := by
            rw [div_le_div_iff₀ (by linarith) (by linarith [toR_nonneg wR0])]; nlinarith
          exact le_trans (le_trans h1 h2) (fdivHi_sound (toR_nonneg wR0) (le_refl _)
            (le_of_eq (by rw [toR_add, show toR 65536 = 1 by norm_num [toR]])) (by change 0 < 65536 + wR0; omega))
      have hpR_le9363 : pR ≤ 9363 := by dsimp only [pR]; rw [nmin_eq]; exact min_le_left _ _
      have hpR_lt' : pR < 65536 := lt_of_le_of_lt hpR_le9363 (by norm_num)
      exact evalTagCont_sound P hvt hvtT hva hvb ⟨fun _ => hb7, fun h => by omega⟩
        (fun _ => by omega) (fun h => by cases h)
        hwR_lt hwL_le hpR_lt' hsR_eff_le hyR_le hX0_gt64 hwL hwR hsL hsR' hpL' hpR' hyL hyR huL huR hok
  | succ b_ex' =>
    rw [hbex] at hok; cases hok
private lemma checkAutoTry_sound (P : H4Prm) {a_v b_v : ℝ} {vt : VTable}
    (hvt : VTableValid a_v b_v vt) (hvtT : VTableTight a_v b_v vt) (hva : a_v ≤ P.v) (hvb : P.v ≤ b_v)
    {b_exact t1 t2 t3 : Nat} {can_Dp1 : Bool} {wL wR sL sR yL yR uL uR : Nat}
    (hX0_gt64 : 1 / 1024 < P.X0)
    (hIn : InBox P b_exact can_Dp1 wL wR sL sR yL yR uL uR)
    (hok : checkAutoTry vt b_exact can_Dp1 t1 t2 t3 wL wR sL sR yL yR uL uR = true) :
    ∃ α : ℝ, ValidAlpha P.d P.m P.r1 P.r0 P.e α ∧ H4Primal P.d P.m P.r1 P.r0 P.e α := by
  unfold checkAutoTry at hok
  cases h1 : evalTag t1 vt b_exact can_Dp1 wL wR sL sR yL yR uL uR
  · rw [h1] at hok; cases t2 with
    | zero => cases hok
    | succ t2' =>
      cases h2 : evalTag (Nat.succ t2') vt b_exact can_Dp1 wL wR sL sR yL yR uL uR
      · rw [h2] at hok; cases t3 with
        | zero => cases hok
        | succ t3' => exact evalTag_sound P hvt hvtT hva hvb hX0_gt64 hIn hok
      · exact evalTag_sound P hvt hvtT hva hvb hX0_gt64 hIn h2
  · exact evalTag_sound P hvt hvtT hva hvb hX0_gt64 hIn h1
private lemma inBox_split (P : H4Prm) {b_exact : Nat} {can_Dp1 : Bool} {wL wR sL sR yL yR uL uR : Nat}
    (hIn : InBox P b_exact can_Dp1 wL wR sL sR yL yR uL uR) :
    (b_exact = 0 → ∀ m, wL ≤ m → m ≤ wR → InBox P b_exact can_Dp1 wL m sL sR yL yR uL uR ∨ InBox P b_exact can_Dp1 m wR sL sR yL yR uL uR) ∧
    (can_Dp1 = false → ∀ m, sL ≤ m → m ≤ sR → InBox P b_exact can_Dp1 wL wR sL m yL yR uL uR ∨ InBox P b_exact can_Dp1 wL wR m sR yL yR uL uR) ∧
    (∀ m, yL ≤ m → m ≤ yR → InBox P b_exact can_Dp1 wL wR sL sR yL m uL uR ∨ InBox P b_exact can_Dp1 wL wR sL sR m yR uL uR) ∧
    (∀ m, uL ≤ m → m ≤ uR → InBox P b_exact can_Dp1 wL wR sL sR yL yR uL m ∨ InBox P b_exact can_Dp1 wL wR sL sR yL yR m uR) := by
  rcases hIn with ⟨hy_le, hyR1, hyL, hyR, hu_le, huR1, huL, huR, hrest⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hb0 m hm1 hm2; subst hb0
    rcases hrest with ⟨hb7, hw_le, hwR1, hwL, hwR, hdp⟩
    rcases le_total P.w (toR m) with h | h
    · left; exact ⟨hy_le, hyR1, hyL, hyR, hu_le, huR1, huL, huR, hb7, hm1, lt_of_le_of_lt hm2 hwR1, hwL, h, hdp⟩
    · right; exact ⟨hy_le, hyR1, hyL, hyR, hu_le, huR1, huL, huR, hb7, hm2, hwR1, h, hwR, hdp⟩
  · intro hcan m hm1 hm2; subst hcan
    cases hbex : b_exact with
    | zero =>
      rw [hbex] at hrest
      rcases hrest with ⟨hb7, hw_le, hwR1, hwL, hwR, hm2', hs_le, hsR1, hsL, hsR⟩
      rcases le_total P.s (toR m) with h | h
      · left; exact ⟨hy_le, hyR1, hyL, hyR, hu_le, huR1, huL, huR, hb7, hw_le, hwR1, hwL, hwR, hm2', hm1, le_trans hm2 hsR1, hsL, h⟩
      · right; exact ⟨hy_le, hyR1, hyL, hyR, hu_le, huR1, huL, huR, hb7, hw_le, hwR1, hwL, hwR, hm2', hm2, hsR1, h, hsR⟩
    | succ b' =>
      rw [hbex] at hrest
      rcases hrest with ⟨hb_eq, hb3, hb_le, hm2', hs_le, hsR1, hpL, hpR⟩
      rcases le_total P.p (toR m) with h | h
      · left; exact ⟨hy_le, hyR1, hyL, hyR, hu_le, huR1, huL, huR, hb_eq, hb3, hb_le, hm2', hm1, le_trans hm2 hsR1, hpL, h⟩
      · right; exact ⟨hy_le, hyR1, hyL, hyR, hu_le, huR1, huL, huR, hb_eq, hb3, hb_le, hm2', hm2, hsR1, h, hpR⟩
  · intro m hm1 hm2
    rcases le_total P.y (toR m) with h | h
    · left; exact ⟨hm1, le_trans hm2 hyR1, hyL, h, hu_le, huR1, huL, huR, hrest⟩
    · right; exact ⟨hm2, hyR1, h, hyR, hu_le, huR1, huL, huR, hrest⟩
  · intro m hm1 hm2
    rcases le_total P.u (toR m) with h | h
    · left; exact ⟨hy_le, hyR1, hyL, hyR, hm1, le_trans hm2 huR1, huL, h, hrest⟩
    · right; exact ⟨hy_le, hyR1, hyL, hyR, hm2, huR1, h, huR, hrest⟩
private lemma chooseAxis_guards (b_exact : Nat) (can_Dp1 : Bool) (vR wL wR sL sR yL yR uL uR : Nat) :
    (chooseAxis b_exact can_Dp1 vR wL wR sL sR yL yR uL uR = 0 → b_exact = 0 ∧ wL ≤ wR) ∧
    (chooseAxis b_exact can_Dp1 vR wL wR sL sR yL yR uL uR = 1 → can_Dp1 = false ∧ sL ≤ sR) ∧
    (chooseAxis b_exact can_Dp1 vR wL wR sL sR yL yR uL uR = 2 → yL ≤ yR) ∧
    (chooseAxis b_exact can_Dp1 vR wL wR sL sR yL yR uL uR = 3 → uL ≤ uR) := by
  have hcore : ∀ (c0 c1 c2 c3 : Bool) (sc0 sc1 sc2 sc3 : Nat),
      let upd (ba bs : Nat) (can : Bool) (ax sc : Nat) (k : Nat → Nat → Nat) : Nat :=
        match can with
        | false => k ba bs
        | true => match bor (Nat.beq ba 4) (ngt sc bs) with | true => k ax sc | false => k ba bs
      let res := upd 4 0 c0 0 sc0 fun a0 s0 => upd a0 s0 c1 1 sc1 fun a1 s1 =>
        upd a1 s1 c2 2 sc2 fun a2 s2 => upd a2 s2 c3 3 sc3 fun a3 _ => a3
      (res = 0 → c0 = true) ∧ (res = 1 → c1 = true) ∧ (res = 2 → c2 = true) ∧ (res = 3 → c3 = true) := by
    intro c0 c1 c2 c3 sc0 sc1 sc2 sc3
    cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;>
      dsimp only [bor, Nat.beq] <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      repeat (first | exact fun _ => rfl | (intro h; cases h) | split)
  have h01 : (chooseAxis b_exact can_Dp1 vR wL wR sL sR yL yR uL uR = 0 → band (Nat.beq b_exact 0) (ngt (Nat.sub wR wL) 1) = true) ∧
      (chooseAxis b_exact can_Dp1 vR wL wR sL sR yL yR uL uR = 1 → band (match can_Dp1 with | true => false | false => true) (ngt (Nat.sub sR sL) 1) = true) ∧
      (chooseAxis b_exact can_Dp1 vR wL wR sL sR yL yR uL uR = 2 → ngt (Nat.sub yR yL) 1 = true) ∧
      (chooseAxis b_exact can_Dp1 vR wL wR sL sR yL yR uL uR = 3 → ngt (Nat.sub uR uL) 1 = true) := by
    unfold chooseAxis
    exact hcore _ _ _ _ _ _ _ _
  have hngt_le : ∀ a b : Nat, ngt (Nat.sub b a) 1 = true → a ≤ b := fun a b h => by
    unfold ngt at h; have := Nat.ble_eq.mp h; change 1 + 1 ≤ b - a at this; omega
  refine ⟨fun h => ?_, fun h => ?_, fun h => hngt_le _ _ (h01.2.2.1 h), fun h => hngt_le _ _ (h01.2.2.2 h)⟩
  · have hc := h01.1 h
    cases hb : Nat.beq b_exact 0 with
    | false => rw [hb] at hc; cases hc
    | true => rw [hb] at hc; exact ⟨Nat.beq_eq.mp hb, hngt_le _ _ hc⟩
  · have hc := h01.2.1 h
    cases hcan : can_Dp1 with
    | true => rw [hcan] at hc; cases hc
    | false => rw [hcan] at hc; exact ⟨rfl, hngt_le _ _ hc⟩
private lemma mid_between {a b : Nat} (h : a ≤ b) : a ≤ Nat.div (Nat.add a b) 2 ∧ Nat.div (Nat.add a b) 2 ≤ b := by
  change a ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ b; omega
private lemma checkAuto_sound (P : H4Prm) {a_v b_v : ℝ} {vt : VTable}
    (hvt : VTableValid a_v b_v vt) (hvtT : VTableTight a_v b_v vt) (hva : a_v ≤ P.v) (hvb : P.v ≤ b_v)
    {b_exact t1 t2 t3 : Nat} {can_Dp1 : Bool} (hX0_gt64 : 1 / 1024 < P.X0) :
    ∀ f wL wR sL sR yL yR uL uR,
      InBox P b_exact can_Dp1 wL wR sL sR yL yR uL uR →
      checkAuto vt b_exact can_Dp1 t1 t2 t3 f wL wR sL sR yL yR uL uR = true →
      ∃ α : ℝ, ValidAlpha P.d P.m P.r1 P.r0 P.e α ∧ H4Primal P.d P.m P.r1 P.r0 P.e α := by
  intro f
  induction f with
  | zero =>
    intro wL wR sL sR yL yR uL uR hIn hok
    exact checkAutoTry_sound P hvt hvtT hva hvb hX0_gt64 hIn hok
  | succ f ih =>
    intro wL wR sL sR yL yR uL uR hIn hok
    unfold checkAuto at hok
    cases htry : checkAutoTry vt b_exact can_Dp1 t1 t2 t3 wL wR sL sR yL yR uL uR
    · rw [htry] at hok; dsimp only at hok
      let vR := match vt with | VTable.mk _ vR _ _ _ _ _ _ _ _ _ => vR
      have hg := chooseAxis_guards b_exact can_Dp1 vR wL wR sL sR yL yR uL uR
      have hsp := inBox_split P hIn
      cases hax : chooseAxis b_exact can_Dp1 vR wL wR sL sR yL yR uL uR with
      | zero =>
        rw [hax] at hok; simp only [fN_eq] at hok
        cases hl : checkAuto vt b_exact can_Dp1 t1 t2 t3 f wL (Nat.div (Nat.add wL wR) 2) sL sR yL yR uL uR
        · rw [hl] at hok; cases hok
        · rw [hl] at hok
          have ⟨hb0, hle⟩ := hg.1 hax; have ⟨hm1, hm2⟩ := mid_between hle
          rcases hsp.1 hb0 _ hm1 hm2 with hL | hR
          · exact ih _ _ _ _ _ _ _ _ hL hl
          · exact ih _ _ _ _ _ _ _ _ hR hok
      | succ n => cases n with
        | zero =>
          rw [hax] at hok; simp only [fN_eq] at hok
          cases hl : checkAuto vt b_exact can_Dp1 t1 t2 t3 f wL wR sL (Nat.div (Nat.add sL sR) 2) yL yR uL uR
          · rw [hl] at hok; cases hok
          · rw [hl] at hok
            have ⟨hcan, hle⟩ := hg.2.1 hax; have ⟨hm1, hm2⟩ := mid_between hle
            rcases hsp.2.1 hcan _ hm1 hm2 with hL | hR
            · exact ih _ _ _ _ _ _ _ _ hL hl
            · exact ih _ _ _ _ _ _ _ _ hR hok
        | succ n => cases n with
          | zero =>
            rw [hax] at hok; simp only [fN_eq] at hok
            cases hl : checkAuto vt b_exact can_Dp1 t1 t2 t3 f wL wR sL sR yL (Nat.div (Nat.add yL yR) 2) uL uR
            · rw [hl] at hok; cases hok
            · rw [hl] at hok
              have ⟨hm1, hm2⟩ := mid_between (hg.2.2.1 hax)
              rcases hsp.2.2.1 _ hm1 hm2 with hL | hR
              · exact ih _ _ _ _ _ _ _ _ hL hl
              · exact ih _ _ _ _ _ _ _ _ hR hok
          | succ n => cases n with
            | zero =>
              rw [hax] at hok; simp only [fN_eq] at hok
              cases hl : checkAuto vt b_exact can_Dp1 t1 t2 t3 f wL wR sL sR yL yR uL (Nat.div (Nat.add uL uR) 2)
              · rw [hl] at hok; cases hok
              · rw [hl] at hok
                have ⟨hm1, hm2⟩ := mid_between (hg.2.2.2 hax)
                rcases hsp.2.2.2 _ hm1 hm2 with hL | hR
                · exact ih _ _ _ _ _ _ _ _ hL hl
                · exact ih _ _ _ _ _ _ _ _ hR hok
            | succ _ => rw [hax] at hok; cases hok
    · exact checkAutoTry_sound P hvt hvtT hva hvb hX0_gt64 hIn htry
private lemma checkRep_sound (P : H4Prm) {vt : VTable} {b_exact : Nat} {can_Dp1 : Bool}
    {go : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool}
    (hgo : ∀ wL wR sL sR yL yR uL uR, InBox P b_exact can_Dp1 wL wR sL sR yL yR uL uR →
      go wL wR sL sR yL yR uL uR = true → ∃ α : ℝ, ValidAlpha P.d P.m P.r1 P.r0 P.e α ∧ H4Primal P.d P.m P.r1 P.r0 P.e α) :
    ∀ d wL wR sL sR yL yR uL uR,
      InBox P b_exact can_Dp1 wL wR sL sR yL yR uL uR →
      checkRep vt b_exact can_Dp1 go d wL wR sL sR yL yR uL uR = true →
      ∃ α : ℝ, ValidAlpha P.d P.m P.r1 P.r0 P.e α ∧ H4Primal P.d P.m P.r1 P.r0 P.e α := by
  intro d
  induction d with
  | zero => exact hgo
  | succ d ih =>
    intro wL wR sL sR yL yR uL uR hIn hok
    unfold checkRep at hok; dsimp only at hok
    let vR := match vt with | VTable.mk _ vR _ _ _ _ _ _ _ _ _ => vR
    have hg := chooseAxis_guards b_exact can_Dp1 vR wL wR sL sR yL yR uL uR
    have hsp := inBox_split P hIn
    cases hax : chooseAxis b_exact can_Dp1 vR wL wR sL sR yL yR uL uR with
    | zero =>
      rw [hax] at hok; simp only [fN_eq] at hok
      cases hl : checkRep vt b_exact can_Dp1 go d wL (Nat.div (Nat.add wL wR) 2) sL sR yL yR uL uR
      · rw [hl] at hok; cases hok
      · rw [hl] at hok
        have ⟨hb0, hle⟩ := hg.1 hax; have ⟨hm1, hm2⟩ := mid_between hle
        rcases hsp.1 hb0 _ hm1 hm2 with hL | hR
        · exact ih _ _ _ _ _ _ _ _ hL hl
        · exact ih _ _ _ _ _ _ _ _ hR hok
    | succ n => cases n with
      | zero =>
        rw [hax] at hok; simp only [fN_eq] at hok
        cases hl : checkRep vt b_exact can_Dp1 go d wL wR sL (Nat.div (Nat.add sL sR) 2) yL yR uL uR
        · rw [hl] at hok; cases hok
        · rw [hl] at hok
          have ⟨hcan, hle⟩ := hg.2.1 hax; have ⟨hm1, hm2⟩ := mid_between hle
          rcases hsp.2.1 hcan _ hm1 hm2 with hL | hR
          · exact ih _ _ _ _ _ _ _ _ hL hl
          · exact ih _ _ _ _ _ _ _ _ hR hok
      | succ n => cases n with
        | zero =>
          rw [hax] at hok; simp only [fN_eq] at hok
          cases hl : checkRep vt b_exact can_Dp1 go d wL wR sL sR yL (Nat.div (Nat.add yL yR) 2) uL uR
          · rw [hl] at hok; cases hok
          · rw [hl] at hok
            have ⟨hm1, hm2⟩ := mid_between (hg.2.2.1 hax)
            rcases hsp.2.2.1 _ hm1 hm2 with hL | hR
            · exact ih _ _ _ _ _ _ _ _ hL hl
            · exact ih _ _ _ _ _ _ _ _ hR hok
        | succ n => cases n with
          | zero =>
            rw [hax] at hok; simp only [fN_eq] at hok
            cases hl : checkRep vt b_exact can_Dp1 go d wL wR sL sR yL yR uL (Nat.div (Nat.add uL uR) 2)
            · rw [hl] at hok; cases hok
            · rw [hl] at hok
              have ⟨hm1, hm2⟩ := mid_between (hg.2.2.2 hax)
              rcases hsp.2.2.2 _ hm1 hm2 with hL | hR
              · exact ih _ _ _ _ _ _ _ _ hL hl
              · exact ih _ _ _ _ _ _ _ _ hR hok
          | succ _ => rw [hax] at hok; cases hok
private lemma checkTree_sound (P : H4Prm) {a_v b_v : ℝ} {vt : VTable}
    (hvt : VTableValid a_v b_v vt) (hvtT : VTableTight a_v b_v vt) (hva : a_v ≤ P.v) (hvb : P.v ≤ b_v)
    {b_exact : Nat} {can_Dp1 : Bool} (hX0_gt64 : 1 / 1024 < P.X0) :
    ∀ tr wL wR sL sR yL yR uL uR,
      InBox P b_exact can_Dp1 wL wR sL sR yL yR uL uR →
      checkTree vt b_exact can_Dp1 tr wL wR sL sR yL yR uL uR = true →
      ∃ α : ℝ, ValidAlpha P.d P.m P.r1 P.r0 P.e α ∧ H4Primal P.d P.m P.r1 P.r0 P.e α := by
  intro tr
  induction tr with
  | leaf t =>
    intro wL wR sL sR yL yR uL uR hIn hok
    exact evalTag_sound P hvt hvtT hva hvb hX0_gt64 hIn hok
  | auto1 f t1 =>
    intro wL wR sL sR yL yR uL uR hIn hok
    exact checkAuto_sound P hvt hvtT hva hvb hX0_gt64 f _ _ _ _ _ _ _ _ hIn hok
  | auto2 f t1 t2 =>
    intro wL wR sL sR yL yR uL uR hIn hok
    exact checkAuto_sound P hvt hvtT hva hvb hX0_gt64 f _ _ _ _ _ _ _ _ hIn hok
  | auto3 f t1 t2 t3 =>
    intro wL wR sL sR yL yR uL uR hIn hok
    exact checkAuto_sound P hvt hvtT hva hvb hX0_gt64 f _ _ _ _ _ _ _ _ hIn hok
  | rep d sub ih =>
    intro wL wR sL sR yL yR uL uR hIn hok
    exact checkRep_sound P ih d _ _ _ _ _ _ _ _ hIn hok
  | step l r ihl ihr =>
    intro wL wR sL sR yL yR uL uR hIn hok
    unfold checkTree at hok; dsimp only at hok
    let vR := match vt with | VTable.mk _ vR _ _ _ _ _ _ _ _ _ => vR
    have hg := chooseAxis_guards b_exact can_Dp1 vR wL wR sL sR yL yR uL uR
    have hsp := inBox_split P hIn
    cases hax : chooseAxis b_exact can_Dp1 vR wL wR sL sR yL yR uL uR with
    | zero =>
      rw [hax] at hok; simp only [fN_eq] at hok
      cases hl : checkTree vt b_exact can_Dp1 l wL (Nat.div (Nat.add wL wR) 2) sL sR yL yR uL uR
      · rw [hl] at hok; cases hok
      · rw [hl] at hok
        have ⟨hb0, hle⟩ := hg.1 hax; have ⟨hm1, hm2⟩ := mid_between hle
        rcases hsp.1 hb0 _ hm1 hm2 with hL | hR
        · exact ihl _ _ _ _ _ _ _ _ hL hl
        · exact ihr _ _ _ _ _ _ _ _ hR hok
    | succ n => cases n with
      | zero =>
        rw [hax] at hok; simp only [fN_eq] at hok
        cases hl : checkTree vt b_exact can_Dp1 l wL wR sL (Nat.div (Nat.add sL sR) 2) yL yR uL uR
        · rw [hl] at hok; cases hok
        · rw [hl] at hok
          have ⟨hcan, hle⟩ := hg.2.1 hax; have ⟨hm1, hm2⟩ := mid_between hle
          rcases hsp.2.1 hcan _ hm1 hm2 with hL | hR
          · exact ihl _ _ _ _ _ _ _ _ hL hl
          · exact ihr _ _ _ _ _ _ _ _ hR hok
      | succ n => cases n with
        | zero =>
          rw [hax] at hok; simp only [fN_eq] at hok
          cases hl : checkTree vt b_exact can_Dp1 l wL wR sL sR yL (Nat.div (Nat.add yL yR) 2) uL uR
          · rw [hl] at hok; cases hok
          · rw [hl] at hok
            have ⟨hm1, hm2⟩ := mid_between (hg.2.2.1 hax)
            rcases hsp.2.2.1 _ hm1 hm2 with hL | hR
            · exact ihl _ _ _ _ _ _ _ _ hL hl
            · exact ihr _ _ _ _ _ _ _ _ hR hok
        | succ n => cases n with
          | zero =>
            rw [hax] at hok; simp only [fN_eq] at hok
            cases hl : checkTree vt b_exact can_Dp1 l wL wR sL sR yL yR uL (Nat.div (Nat.add uL uR) 2)
            · rw [hl] at hok; cases hok
            · rw [hl] at hok
              have ⟨hm1, hm2⟩ := mid_between (hg.2.2.2 hax)
              rcases hsp.2.2.2 _ hm1 hm2 with hL | hR
              · exact ihl _ _ _ _ _ _ _ _ hL hl
              · exact ihr _ _ _ _ _ _ _ _ hR hok
          | succ _ => rw [hax] at hok; cases hok
private lemma checkBatch_mem {tws : List Nat} : ∀ {xs : List ShardSpec},
    checkBatch tws xs = true →
    ∀ sp ∈ xs, match sp with
      | ShardSpec.mk vt b d ws wL wR sL sR yL yR uL uR =>
        checkTree vt b d (decodeTreeW tws ws) wL wR sL sR yL yR uL uR = true := by
  intro xs
  induction xs with
  | nil => intro _ _ hm; cases hm
  | cons sp rest ih =>
    intro hok sp' hm
    cases sp with
    | mk vt b d ws wL wR sL sR yL yR uL uR =>
      unfold checkBatch at hok
      cases ht : checkTree vt b d (decodeTreeW tws ws) wL wR sL sR yL yR uL uR
      · rw [ht] at hok; cases hok
      · rw [ht] at hok
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ht
        · exact ih hok sp' hm'
private lemma checkBatch_sound (P : H4Prm) {a_v b_v : ℝ} {tws : List Nat} {xs : List ShardSpec}
    (hbatch : checkBatch tws xs = true)
    {vt : VTable} {b_ex : Nat} {dp1 : Bool} {ws : List Nat} {wL wR sL sR yL yR uL uR : Nat}
    (hmem : ShardSpec.mk vt b_ex dp1 ws wL wR sL sR yL yR uL uR ∈ xs)
    (hvt : VTableValid a_v b_v vt) (hvtT : VTableTight a_v b_v vt) (hva : a_v ≤ P.v) (hvb : P.v ≤ b_v)
    (hX0_gt64 : 1 / 1024 < P.X0)
    (hIn : InBox P b_ex dp1 wL wR sL sR yL yR uL uR) :
    ∃ α : ℝ, ValidAlpha P.d P.m P.r1 P.r0 P.e α ∧ H4Primal P.d P.m P.r1 P.r0 P.e α :=
  checkTree_sound P hvt hvtT hva hvb hX0_gt64 (decodeTreeW tws ws) wL wR sL sR yL yR uL uR hIn
    (checkBatch_mem hbatch _ hmem)
private lemma vt_v14_11_v : VTableValid (3 / 4) (7 / 8) vt_v14_11 := VTableValid_of_bernstein (3 / 4) (7 / 8) (163840) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [toR,om4_v,omdA4_v,de4_v,dA4_v]) (fun _ => by refine ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩)
private lemma vt_v14_11_t : VTableTight (3 / 4) (7 / 8) vt_v14_11 := by norm_num [VTableTight, vt_v14_11, toR, omdA4_v, de4_v]
private lemma vt_v8_5_v : VTableValid (5 / 8) (3 / 4) vt_v8_5 := VTableValid_of_bernstein (5 / 8) (3 / 4) (163840) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [toR,om4_v,omdA4_v,de4_v,dA4_v]) (fun _ => by refine ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩)
private lemma vt_v8_5_t : VTableTight (5 / 8) (3 / 4) vt_v8_5 := by norm_num [VTableTight, vt_v8_5, toR, omdA4_v, de4_v]
private lemma vt_v8_7_v : VTableValid (7 / 8) (1) vt_v8_7 := VTableValid_of_bernstein (7 / 8) (1) (163840) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [toR,om4_v,omdA4_v,de4_v,dA4_v]) (fun _ => by refine ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩)
private lemma vt_v8_7_t : VTableTight (7 / 8) (1) vt_v8_7 := by norm_num [VTableTight, vt_v8_7, toR, omdA4_v, de4_v]
private abbrev M0 {α : Type} {a : α} {l : List α} : a ∈ a :: l := List.mem_cons_self
private abbrev Ms {α : Type} {a b : α} {l : List α} (h : a ∈ l) : a ∈ b :: l := List.mem_cons_of_mem b h
private abbrev Goal (P : H4Prm) : Prop := ∃ α : ℝ, ValidAlpha P.d P.m P.r1 P.r0 P.e α ∧ H4Primal P.d P.m P.r1 P.r0 P.e α
private lemma SpW {P : H4Prm} {can : Bool} {wL m wR sL sR yL yR uL uR : Nat}
    (hL : InBox P 0 can wL m sL sR yL yR uL uR → Goal P)
    (hR : InBox P 0 can m wR sL sR yL yR uL uR → Goal P)
    (h1 : Nat.ble wL m = true := by rfl) (h2 : Nat.ble m wR = true := by rfl) :
    InBox P 0 can wL wR sL sR yL yR uL uR → Goal P :=
  fun hIn => ((inBox_split P hIn).1 rfl m (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2)).elim hL hR
private lemma SpS {P : H4Prm} {b : Nat} {wL wR sL m sR yL yR uL uR : Nat}
    (hL : InBox P b false wL wR sL m yL yR uL uR → Goal P)
    (hR : InBox P b false wL wR m sR yL yR uL uR → Goal P)
    (h1 : Nat.ble sL m = true := by rfl) (h2 : Nat.ble m sR = true := by rfl) :
    InBox P b false wL wR sL sR yL yR uL uR → Goal P :=
  fun hIn => ((inBox_split P hIn).2.1 rfl m (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2)).elim hL hR
private lemma SpY {P : H4Prm} {b : Nat} {can : Bool} {wL wR sL sR yL m yR uL uR : Nat}
    (hL : InBox P b can wL wR sL sR yL m uL uR → Goal P)
    (hR : InBox P b can wL wR sL sR m yR uL uR → Goal P)
    (h1 : Nat.ble yL m = true := by rfl) (h2 : Nat.ble m yR = true := by rfl) :
    InBox P b can wL wR sL sR yL yR uL uR → Goal P :=
  fun hIn => ((inBox_split P hIn).2.2.1 m (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2)).elim hL hR
private lemma SpU {P : H4Prm} {b : Nat} {can : Bool} {wL wR sL sR yL yR uL m uR : Nat}
    (hL : InBox P b can wL wR sL sR yL yR uL m → Goal P)
    (hR : InBox P b can wL wR sL sR yL yR m uR → Goal P)
    (h1 : Nat.ble uL m = true := by rfl) (h2 : Nat.ble m uR = true := by rfl) :
    InBox P b can wL wR sL sR yL yR uL uR → Goal P :=
  fun hIn => ((inBox_split P hIn).2.2.2 m (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2)).elim hL hR
private lemma goLeaf (P : H4Prm) {a_v b_v : ℝ} {vt : VTable} {b_ex : Nat} {dp1 : Bool}
    (hX0 : 1 / 1024 < P.X0) (hvt : VTableValid a_v b_v vt) (ht : VTableTight a_v b_v vt)
    (hva : a_v ≤ P.v) (hvb : P.v ≤ b_v)
    ⦃xs : List ShardSpec⦄ ⦃code : List Nat⦄ ⦃wL wR sL sR yL yR uL uR : Nat⦄
    (hcb : PLift (checkBatch twAll xs = true))
    (hmem : ShardSpec.mk vt b_ex dp1 code wL wR sL sR yL yR uL uR ∈ xs)
    (hIn : InBox P b_ex dp1 wL wR sL sR yL yR uL uR) : Goal P :=
  checkBatch_sound P hcb.down hmem hvt ht hva hvb hX0 hIn
private lemma u_le_v (P : H4Prm) : P.u ≤ P.v := by
 have hB := P.basics
 have hb0 : 0 < P.b := by linarith [hB.1]
 have hD0 := hB.2.1; have hA0 := hB.2.2.2.2.1; have hy1 := hB.2.2.2.2.2.2.2.2.2.1
 have he0 : (0 : ℝ) < (P.e : ℝ) := Nat.cast_pos.mpr P.he
 dsimp only [H4Prm.u, H4Prm.q, H4Prm.v]
 rw [div_le_div_iff₀ (by linarith) he0]
 have hrb : ((P.r1 + P.e : ℕ) : ℝ) ≤ (((P.d - 1) * (P.d - P.m) : ℕ) : ℝ) := Nat.cast_le.mpr P.hr1e
 push_cast at hrb
 have hdm1 : ((P.d - 1 : ℕ) : ℝ) = P.D + 1 := hB.2.2.1
 have h1y : 1 - P.y = (P.D * P.b - ((P.r1 : ℝ) - P.b)) / (P.D * P.b) := by
  dsimp only [H4Prm.y]; rw [one_sub_div (ne_of_gt (mul_pos hD0 hb0))]
 rw [h1y]
 have hnum : (P.e : ℝ) ≤ P.D * P.b - ((P.r1 : ℝ) - P.b) := by
  have hb_eq : ((P.d - P.m : ℕ) : ℝ) = P.b := rfl
  rw [hdm1, hb_eq] at hrb; linarith
 have h1 : P.A0 / (P.D * P.b) * (P.e : ℝ) = P.A0 * ((P.e : ℝ) / (P.D * P.b)) := by ring
 rw [h1]
 exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum (mul_nonneg (le_of_lt hD0) (le_of_lt hb0))) (le_of_lt hA0)
private lemma H4Prm_yu_bounds (P : H4Prm) : toR 0 ≤ P.y ∧ P.y ≤ toR 65536 ∧ toR 0 ≤ P.u := by
 have hB := P.basics; have hb0 : 0 < P.b := by linarith [hB.1]
 have hD0 := hB.2.1; have hA0 := hB.2.2.2.2.1; have hy0 := hB.2.2.2.2.2.2.2.2.1; have hy1 := hB.2.2.2.2.2.2.2.2.2.1
 refine ⟨?_, ?_, ?_⟩
 · rw [show toR 0 = 0 by norm_num [toR]]; exact le_of_lt hy0
 · rw [show toR 65536 = 1 by norm_num [toR]]; exact le_of_lt hy1
 · rw [show toR 0 = 0 by norm_num [toR]]; dsimp only [H4Prm.u, H4Prm.q]
   exact div_nonneg (div_nonneg (le_of_lt hA0) (mul_nonneg (le_of_lt hD0) (le_of_lt hb0))) (by linarith)
private lemma H4Prm_u_le_vR (P : H4Prm) {b_v : ℝ} {vR : Nat} (hvb : P.v ≤ b_v) (hb : b_v = toR vR) : P.u ≤ toR vR := by
 rw [← hb]; exact le_trans (u_le_v P) hvb
private lemma mkInE (P : H4Prm) (hb18 : 18 ≤ P.d - P.m) (hm2 : 2 ≤ P.m)
    (hw0 : toR 0 ≤ P.w) (hw18 : P.w ≤ toR 3641) (hs0 : toR 0 ≤ P.s) (hs1 : P.s ≤ toR 65536)
    {yL yR uL uR : Nat} (hyL : toR yL ≤ P.y) (hyR : P.y ≤ toR yR) (huL : toR uL ≤ P.u) (huR : P.u ≤ toR uR)
    (h1 : yL ≤ yR) (h2 : yR ≤ 65536) (h3 : uL ≤ uR) (h4 : uR ≤ 65536) :
    InBox P 0 false 0 3641 0 65536 yL yR uL uR :=
  ⟨h1, h2, hyL, hyR, h3, h4, huL, huR, by omega, by omega, by omega, hw0, hw18, hm2, by omega, by omega, hs0, hs1⟩
private lemma solve_regime (P : H4Prm) (hX0 : 1 / 1024 < P.X0) (hb18 : 18 ≤ P.d - P.m) (hm2 : 2 ≤ P.m) (hvL : (5 / 8 : ℝ) ≤ P.v) : Goal P := by
 have hv1 : P.v ≤ 1 := P.basics.2.2.2.2.2.2.2.1
 have ⟨hy0, hy1, hu0⟩ := H4Prm_yu_bounds P
 have hw0 : toR 0 ≤ P.w := by rw [show toR 0 = 0 by norm_num [toR]]; dsimp only [H4Prm.w]; exact div_nonneg zero_le_one (by linarith only [P.basics.1])
 have hw18 : P.w ≤ toR 3641 := by
  have h1 : P.w ≤ 1 / 18 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hb18)
  have h2 : (1 / 18 : ℝ) ≤ toR 3641 := by norm_num [toR]
  linarith
 have hs0 : toR 0 ≤ P.s := by rw [show toR 0 = 0 by norm_num [toR]]; dsimp only [H4Prm.s]; exact div_nonneg (by linarith [P.basics.1]) (le_of_lt P.basics.2.2.2.1)
 have hs1 : P.s ≤ toR 65536 := by
  rw [show toR 65536 = 1 by norm_num [toR]]; dsimp only [H4Prm.s, H4Prm.b, H4Prm.dm1]
  rw [div_le_one P.basics.2.2.2.1]; exact_mod_cast (show P.d - P.m ≤ P.d - 1 by have := P.hm; omega)
 rcases le_total P.v (3 / 4) with hvl | hvr
 ·
  have huR : P.u ≤ toR 49152 := H4Prm_u_le_vR P hvl (by norm_num [toR])
  have G := goLeaf P (b_ex := 0) (dp1 := false) hX0 vt_v8_5_v vt_v8_5_t hvL hvl
  rcases le_total P.y (toR 16384) with hyl | hyr
  ·
   rcases le_total P.u (toR 24576) with hul | hur
   ·
    rcases le_total P.y (toR 8192) with hyl | hyr
    ·
     exact (SpU (SpY (SpU (SpW (SpY (SpU (SpW (SpY (SpU (SpW (SpY (SpU (SpW (SpY (SpU (SpW (SpY (SpU (SpW (SpY (G c50 M0) (G c115 (Ms M0))) (G c84 (Ms M0))) (G c18 (Ms M0))) (G c109 M0)) (G c134 M0)) (G c17 (Ms M0))) (G c66 M0)) (G c72 M0)) (G c39 (Ms M0))) (G c22 M0)) (G c17 M0)) (G c117 (Ms M0))) (SpU (SpW (G c20 M0) (G c90 (Ms M0))) (G c35 (Ms M0)))) (SpS (G c115 M0) (SpY (G c101 M0) (G c117 M0)))) (G c135 M0)) (SpU (SpW (SpY (G c73 M0) (G c74 M0)) (G c35 M0)) (G c112 (Ms M0)))) (SpS (SpY (G c93 M0) (G c109 (Ms M0))) (SpY (SpU (G c125 M0) (SpW (G c101 (Ms M0)) (G c59 M0))) (SpU (G c89 (Ms M0)) (SpW (G c118 M0) (G c53 M0)))))) (SpW (G c71 (Ms M0)) (G c10 M0))) (SpU (SpW (SpY (SpU (SpW (SpY (G c87 M0) (G c88 M0)) (G c11 M0)) (G c131 (Ms M0))) (SpU (SpW (SpY (G c77 M0) (G c45 M0)) (G c14 M0)) (G c97 (Ms M0)))) (SpS (G c63 (Ms M0)) (SpY (SpU (G c87 (Ms M0)) (G c84 M0)) (SpU (G c98 (Ms M0)) (G c67 M0))))) (G c78 M0))) (G c107 M0)) (mkInE P hb18 hm2 hw0 hw18 hs0 hs1 hy0 hyl hu0 hul (by omega) (by omega) (by omega) (by omega))
    ·
     exact (SpU (SpY (SpU (SpW (SpY (SpU (SpW (SpY (G c52 M0) (G c37 M0)) (G c28 M0)) (G c95 (Ms M0))) (SpU (SpS (G c10 (Ms M0)) (SpW (SpY (G c0 M0) (SpU (G c29 M0) (G c58 (Ms M0)))) (G c3 M0))) (G c134 (Ms M0)))) (SpS (G c42 (Ms M0)) (SpY (G c6 M0) (G c26 M0)))) (G c54 M0)) (SpU (SpW (SpY (SpU (SpS (G c3 (Ms M0)) (SpW (SpY (G c4 M0) (SpU (G c40 M0) (G c132 (Ms M0)))) (G c64 M0))) (G c116 M0)) (SpS (G c4 (Ms M0)) (SpU (SpW (SpY (SpU (G c23 M0) (G c76 (Ms M0))) (SpU (G c30 M0) (G c66 (Ms M0)))) (G c97 M0)) (G c80 (Ms M0))))) (SpS (G c13 (Ms M0)) (SpY (G c7 M0) (G c70 M0)))) (G c31 M0))) (G c125 (Ms M0))) (mkInE P hb18 hm2 hw0 hw18 hs0 hs1 hyr hyl hu0 hul (by omega) (by omega) (by omega) (by omega))
   ·
    exact (G c121 M0) (mkInE P hb18 hm2 hw0 hw18 hs0 hs1 hy0 hyl hur huR (by omega) (by omega) (by omega) (by omega))
  ·
   rcases le_total P.y (toR 32768) with hyl | hyr
   ·
    exact (SpU (SpY (SpU (SpY (SpU (SpW (SpY (SpS (G c5 (Ms M0)) (SpU (SpW (SpY (G c12 M0) (G c33 M0)) (G c133 (Ms M0))) (G c72 (Ms M0)))) (SpS (G c14 (Ms (Ms M0))) (SpU (SpW (SpY (G c60 M0) (G c90 M0)) (G c93 (Ms M0))) (G c78 (Ms M0))))) (SpS (G c6 (Ms M0)) (SpY (G c75 M0) (G c136 M0)))) (SpS (G c11 (Ms M0)) (SpW (G c113 (Ms M0)) (G c80 M0)))) (SpS (G c7 (Ms M0)) (SpW (SpU (SpY (SpW (G c68 M0) (G c130 M0)) (G c55 M0)) (G c44 (Ms M0))) (SpU (G c94 M0) (G c119 M0))))) (G c122 M0)) (SpU (SpY (SpS (G c8 (Ms M0)) (SpW (SpU (SpY (G c69 M0) (G c118 (Ms M0))) (G c29 (Ms M0))) (G c61 M0))) (SpS (G c15 (Ms (Ms (Ms M0)))) (SpW (G c95 M0) (G c126 M0)))) (G c100 (Ms M0)))) (G c108 (Ms M0))) (mkInE P hb18 hm2 hw0 hw18 hs0 hs1 hyr hyl hu0 huR (by omega) (by omega) (by omega) (by omega))
   ·
    exact (SpY (SpY (SpU (SpU (SpY (G c51 M0) (G c102 M0)) (G c96 (Ms M0))) (G c52 (Ms M0))) (G c5 M0)) (SpY (G c91 M0) (G c127 M0))) (mkInE P hb18 hm2 hw0 hw18 hs0 hs1 hyr hy1 hu0 huR (by omega) (by omega) (by omega) (by omega))
 ·
  rcases le_total P.v (7 / 8) with hvl | hvr
  ·
   have huR : P.u ≤ toR 57344 := H4Prm_u_le_vR P hvl (by norm_num [toR])
   have G := goLeaf P (b_ex := 0) (dp1 := false) hX0 vt_v14_11_v vt_v14_11_t hvr hvl
   rcases le_total P.y (toR 16384) with hyl | hyr
   ·
    rcases le_total P.u (toR 28672) with hul | hur
    ·
     rcases le_total P.y (toR 8192) with hyl | hyr
     ·
      exact (SpU (SpU (SpY (SpW (SpU (SpY (SpW (SpU (SpY (SpW (SpU (SpY (SpW (SpU (SpY (SpW (SpU (SpY (SpW (G c24 M0) (G c37 (Ms M0))) (G c83 (Ms M0))) (G c40 (Ms M0))) (G c46 (Ms M0))) (G c124 (Ms M0))) (G c62 (Ms M0))) (G c50 (Ms M0))) (G c92 M0)) (G c64 (Ms M0))) (G c135 (Ms M0))) (G c34 M0)) (G c96 M0)) (G c100 M0)) (SpW (G c63 M0) (G c67 (Ms M0)))) (SpY (G c13 M0) (G c73 (Ms M0)))) (SpS (G c71 M0) (SpU (G c51 (Ms M0)) (SpY (G c128 M0) (G c120 M0))))) (SpW (SpU (SpY (G c46 M0) (G c21 M0)) (G c99 (Ms M0))) (G c85 M0))) (SpY (SpW (G c81 (Ms M0)) (G c25 M0)) (G c119 (Ms M0)))) (G c110 M0)) (mkInE P hb18 hm2 hw0 hw18 hs0 hs1 hy0 hyl hu0 hul (by omega) (by omega) (by omega) (by omega))
     ·
      exact (SpU (SpY (SpU (SpW (SpY (SpU (SpW (G c18 M0) (G c74 (Ms M0))) (G c43 (Ms M0))) (SpU (SpS (G c12 (Ms M0)) (SpW (SpY (G c103 M0) (G c111 M0)) (G c79 (Ms M0)))) (G c123 (Ms M0)))) (G c76 M0)) (G c129 M0)) (SpU (SpW (SpY (SpU (SpS (G c9 (Ms M0)) (SpW (SpY (G c104 M0) (G c81 M0)) (G c85 (Ms M0)))) (G c103 (Ms M0))) (SpU (SpS (G c16 (Ms (Ms (Ms M0)))) (SpW (SpY (G c43 M0) (G c83 M0)) (G c60 (Ms M0)))) (G c88 (Ms M0)))) (G c124 M0)) (G c98 M0))) (G c114 (Ms M0))) (mkInE P hb18 hm2 hw0 hw18 hs0 hs1 hyr hyl hu0 hul (by omega) (by omega) (by omega) (by omega))
    ·
     exact (SpY (G c1 M0) (G c20 (Ms M0))) (mkInE P hb18 hm2 hw0 hw18 hs0 hs1 hy0 hyl hur huR (by omega) (by omega) (by omega) (by omega))
   ·
    rcases le_total P.y (toR 32768) with hyl | hyr
    ·
     exact (SpU (SpY (SpU (SpY (SpU (SpW (SpY (SpU (SpS (G c18 (Ms (Ms M0))) (SpW (SpY (G c38 M0) (G c8 M0)) (G c61 (Ms M0)))) (G c105 (Ms M0))) (SpS (G c19 (Ms (Ms M0))) (SpU (SpW (SpY (G c49 M0) (G c82 M0)) (G c104 (Ms M0))) (G c107 (Ms M0))))) (G c123 M0)) (G c99 M0)) (SpU (SpS (G c15 (Ms M0)) (SpW (SpY (SpU (SpW (SpY (G c108 M0) (G c121 (Ms M0))) (G c45 (Ms M0))) (G c91 (Ms M0))) (G c58 M0)) (G c92 (Ms M0)))) (G c112 M0))) (G c126 (Ms M0))) (SpU (SpY (SpS (G c15 (Ms (Ms M0))) (SpU (SpW (SpY (G c65 M0) (G c105 M0)) (G c130 (Ms M0))) (G c120 (Ms M0)))) (G c9 M0)) (G c137 M0))) (G c86 (Ms M0))) (mkInE P hb18 hm2 hw0 hw18 hs0 hs1 hyr hyl hu0 huR (by omega) (by omega) (by omega) (by omega))
    ·
     exact (SpY (SpY (SpU (SpU (SpY (G c39 M0) (G c139 M0)) (G c94 (Ms M0))) (G c31 (Ms M0))) (G c62 M0)) (G c47 M0)) (mkInE P hb18 hm2 hw0 hw18 hs0 hs1 hyr hy1 hu0 huR (by omega) (by omega) (by omega) (by omega))
  ·
   have huR : P.u ≤ toR 65536 := H4Prm_u_le_vR P hv1 (by norm_num [toR])
   have G := goLeaf P (b_ex := 0) (dp1 := false) hX0 vt_v8_7_v vt_v8_7_t hvr hv1
   rcases le_total P.y (toR 16384) with hyl | hyr
   ·
    exact (SpU (SpU (SpY (SpU (SpY (SpW (SpU (SpY (SpW (SpU (SpY (SpW (SpU (SpY (SpW (SpU (SpY (G c48 M0) (G c82 (Ms M0))) (G c41 (Ms M0))) (G c22 (Ms M0))) (G c122 (Ms M0))) (G c59 (Ms M0))) (G c16 (Ms M0))) (G c138 M0)) (G c111 (Ms M0))) (G c30 (Ms M0))) (G c131 M0)) (G c41 M0)) (G c128 (Ms M0))) (G c2 M0)) (SpY (G c32 M0) (G c129 (Ms M0)))) (SpU (SpY (SpW (SpU (G c36 M0) (G c70 (Ms M0))) (G c33 (Ms M0))) (SpW (SpU (SpY (G c79 M0) (G c56 M0)) (G c102 (Ms M0))) (G c38 (Ms M0)))) (G c132 M0))) (SpY (SpU (G c133 M0) (G c86 M0)) (G c49 (Ms M0)))) (SpU (SpY (SpU (G c113 M0) (G c116 (Ms M0))) (G c14 (Ms M0))) (G c57 M0))) (mkInE P hb18 hm2 hw0 hw18 hs0 hs1 hy0 hyl hu0 huR (by omega) (by omega) (by omega) (by omega))
   ·
    rcases le_total P.y (toR 32768) with hyl | hyr
    ·
     exact (SpU (SpY (SpU (SpY (SpU (SpW (SpY (SpU (G c27 M0) (G c65 (Ms M0))) (SpU (SpS (G c22 (Ms (Ms M0))) (SpW (G c15 M0) (G c19 (Ms M0)))) (G c53 (Ms M0)))) (G c28 (Ms M0))) (G c77 (Ms M0))) (SpU (SpS (G c16 (Ms (Ms M0))) (SpW (SpY (SpU (G c44 M0) (G c69 (Ms M0))) (G c114 M0)) (G c21 (Ms M0)))) (G c75 (Ms M0)))) (G c106 (Ms M0))) (SpU (SpY (SpU (SpS (G c22 (Ms (Ms (Ms M0)))) (SpW (G c19 M0) (G c26 (Ms M0)))) (G c68 (Ms M0))) (G c42 M0)) (G c127 (Ms M0)))) (G c136 (Ms M0))) (mkInE P hb18 hm2 hw0 hw18 hs0 hs1 hyr hyl hu0 huR (by omega) (by omega) (by omega) (by omega))
    ·
     exact (SpY (SpY (SpU (SpU (G c16 M0) (G c110 (Ms M0))) (G c34 (Ms M0))) (G c89 M0)) (G c106 M0)) (mkInE P hb18 hm2 hw0 hw18 hs0 hs1 hyr hy1 hu0 huR (by omega) (by omega) (by omega) (by omega))
end OMA.H4E6
theorem OMA.solution : OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro d m r1 r0 e hd hm hmd hr1 hr0 he hr1e srH th xV y hH4 hX0 hb18 hm2 hvL
  obtain ⟨α, hval, hP⟩ := OMA.H4E6.solve_regime ⟨d, m, r1, r0, e, hd, hm, hmd, hr1, hr0, he, hr1e, hH4⟩ hX0 hb18 hm2 hvL
  exact ⟨α, hval.1, hval.2, hP⟩
