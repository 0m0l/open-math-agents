import OMAReductions.R_mo_264127_R1_H2_R1_H4_R1_H2_R1_H1_R1
import Mathlib
open scoped BigOperators
namespace OMA.H4AB1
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
def betaLo (yL : Nat) : Nat := let z := Nat.mul 16 yL; fdivLo z (Nat.add 65536 z)
def betaHi (yR : Nat) : Nat := let z := Nat.mul 16 yR; fdivHi z (Nat.add 65536 z)
def c5Lo (yR : Nat) : Nat := fdivLo 327680 (Nat.add 327680 yR)
def c5Hi (yL : Nat) : Nat := fdivHi 327680 (Nat.add 327680 yL)
inductive ONat | none | some (a : Nat)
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
inductive OExactCell | none | some (IB1 IB2 F S_sum : Nat)
inductive DmuBox | mk (tau_max mvtA1_hi mvtE1_hi gW1_lo dmuD_hi_box : Nat) (can_U2 : Bool)
                      (u2_eps ep_tan_box : List DmuEp)
def fN (v : Nat) (k : Nat → Bool) : Bool := match v with | 0 => k 0 | n + 1 => k (Nat.add n 1)
def fOEC (v : Nat) (k : Nat → OExactCell) : OExactCell := match v with | 0 => k 0 | n + 1 => k (Nat.add n 1)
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
def exactAllAux (b b1 b1sq bb1 pL pR X0_lo gap_lo t_top XW_hi : Nat) (doT3 needSt : Bool) :
    Nat → Nat → Nat → Nat → Nat → Nat → OExactCell
  | 0, _, IB1, IB2, F, S_sum => OExactCell.some IB1 IB2 F S_sum
  | rem + 1, k, IB1, IB2, F, S_sum =>
    let bmk := Nat.sub b1 k
    let Xk_lo := Nat.div (Nat.add (Nat.mul bmk X0_lo) (Nat.mul k 65536)) b1
    let Xkg := Nat.div (Nat.add (Nat.mul bmk gap_lo) (Nat.mul k (Nat.sub 65536 pR))) b1
    let denB := fmulLo Xk_lo Xkg
    match denB with
    | 0 => OExactCell.none
    | _ =>
      let termB := mulDivHi bmk 4294967296 (Nat.mul b1sq denB)
      fOEC (Nat.add IB1 termB) fun IB1' =>
      fOEC (match Nat.beq k 1 with | true => IB2 | false => Nat.add IB2 termB) fun IB2' =>
      fOEC (Nat.add k 1) fun k' =>
      match doT3 with
      | false => exactAllAux b b1 b1sq bb1 pL pR X0_lo gap_lo t_top XW_hi false false rem k' IB1' IB2' F S_sum
      | true =>
        let XWk_lo := Nat.div (Nat.add (Nat.mul bmk (Nat.add X0_lo (Nat.div t_top b))) (Nat.mul k 65536)) b1
        let denT := fmulLo XWk_lo Xkg
        match denT with
        | 0 => OExactCell.none
        | _ =>
          let d_hi := mulDivHi (Nat.mul bmk t_top) 65536 (Nat.mul bb1 denT)
          fOEC (fdivHi (Nat.add d_hi F) (Nat.add 65536 (fmulLo pL d_hi))) fun F' =>
          match needSt with
          | false => exactAllAux b b1 b1sq bb1 pL pR X0_lo gap_lo t_top XW_hi true false rem k' IB1' IB2' F' S_sum
          | true =>
            let XWk_hi := Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul bmk XW_hi) (Nat.mul k 65536)) b1) 1) b1
            let XWkg_hi := Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul bmk (Nat.sub XW_hi pL)) (Nat.mul k (Nat.sub 65536 pL))) b1) 1) b1
            let ds_hi := fmulHi XWk_hi XWkg_hi
            let tSt := match ds_hi with | 0 => 0 | _ => Nat.div (Nat.mul bmk 4294967296) (Nat.mul bb1 ds_hi)
            fOEC (Nat.add S_sum tSt) fun S_sum' =>
            exactAllAux b b1 b1sq bb1 pL pR X0_lo gap_lo t_top XW_hi true true rem k' IB1' IB2' F' S_sum'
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
     aD_lo aD_hi extra_lo extra_hi _r_w_lo _r_w_hi
     r0A_lo r0A_hi T2_c0 t2_c0_extra Q_extra_om T2_c0_2 t2_c0_2 Q_extra_om2 _a0 _ch _ce
     _mc_ok _f1L _d_f1L : Nat) (_mc_box : ONat)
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
            fN dmuD_hi_i fun dmuD_hi_i => fN t_top fun t_top => fN gL_i fun _ => fN gR_i fun _ =>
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
            | 0 => false
            | _ =>
              let b1 := Nat.sub b_exact 1
              let b1sq := Nat.mul b1 b1
              let bb1 := Nat.mul b_exact b1
              let bb2 := Nat.mul b_exact (Nat.sub b_exact 2)
              let eff_g := nmax gap_lo (Nat.sub xL pR)
              let XW_hi_raw := Nat.add xR (Nat.div (Nat.add t_top b1) b_exact)
              let XW_hi := nmin 65536 XW_hi_raw
              fN b1 fun b1 => fN b1sq fun b1sq => fN bb1 fun bb1 => fN eff_g fun eff_g => fN XW_hi fun XW_hi =>
              match exactAllAux b_exact b1 b1sq bb1 pL pR xL eff_g t_top XW_hi (ngt t3m 0) needSt (Nat.sub b1 1) 1 0 0 0 0 with
              | OExactCell.none => false
              | OExactCell.some IB1 IB2 F S_sum =>
                let X1_lo := Nat.div (Nat.add (Nat.mul (Nat.sub b1 1) xL) 65536) b1
                let X1_hi := Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.sub b1 1) xR) 65536) b1) 1) b1
                let exc_n := mulDivHi (fmulHi (Nat.sub (Nat.add (Nat.mul 2 xR) t_top) (Nat.add 65536 pL)) IB1) b1 bb2
                let C1_n := mulDivHi 65536 65536 (Nat.mul b_exact X1_lo)
                let Mc_n := match Nat.beq b_exact 3 with
                  | true => 0
                  | false => mulDivHi (fmulHi (Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.sub b1 2) xR) 131072) b1) 1) b1) IB2) b1sq bb2
                fN X1_hi fun X1_hi => fN exc_n fun exc_n => fN C1_n fun C1_n => fN Mc_n fun Mc_n =>
                let m1_c0 := Nat.add C1_n (fmulHi (Nat.sub 65536 (fdivLo pL X1_hi)) Mc_n)
                let sMc := fmulLo sL_eff Mc_n
                let m1_can := match Nat.ble sMc 65536 with
                  | true => Nat.add Mc_n (fmulHi C1_n (Nat.sub 65536 sMc))
                  | false => Nat.sub Mc_n (fmulLo (fdivLo wL X1_hi) (Nat.sub sMc 65536))
                let M1 := Nat.add exc_n (nmin m1_c0 m1_can)
                let M2_adj := fdivHi (Nat.add exc_n (Nat.add C1_n Mc_n)) (Nat.add 65536 wL)
                match t3m with
                | 0 =>
                  let xw1 := fmulHi XW_hi IB1
                  let exp_sl := fmulHi r0A_hi (fmulHi (fmulHi (Nat.sub 65536 wL) (Nat.sub 65536 pL)) xw1)
                  let sl1 := Nat.add T2_c0 exp_sl
                  let sl2 := Nat.add T2_c0_2 (fdivHi exp_sl (Nat.add 65536 wL))
                  fin M1 M2_adj exc_n C1_n Mc_n X1_hi sl1 t2_c0_extra sl2 t2_c0_2 0 0 0 0 0 0
                | _ =>
                  let t3 := fmulHi (fmulHi r0A_hi XW_hi) F
                  let st := match band needSt (Nat.ble XW_hi_raw 65536) with
                    | false => 0
                    | true =>
                      let XW_lo := nmin 65536 (Nat.add xL (Nat.div t_top b_exact))
                      fmulLo (fmulLo r0A_lo XW_lo) (fmulLo (Nat.sub 65536 (fmulHi pR F)) S_sum)
                  match mkT3Opt oid t3 st t_top wL wR pL T2_c0 t2_c0_extra T2_c0_2 t2_c0_2 0 xL extra_lo aD_lo_i aD_hi_i with
                  | T3Opt.mk sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 => fin M1 M2_adj exc_n C1_n Mc_n X1_hi sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2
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
        | 0 => false
        | _ =>
          fN wL fun wL => fN wR fun wR => fN sL_eff fun sL_eff => fN sR_eff fun sR_eff =>
          fN pL fun pL => fN pR fun pR => fN qL fun qL => fN qR fun qR =>
          fN H0A_lo fun H0A_lo => fN H0A_1mp_lo fun H0A_1mp_lo => fN g_lo_box fun g_lo_box =>
          fN g_hi_box fun g_hi_box => fN gap_lo fun gap_lo => fN aD_lo fun aD_lo => fN aD_hi fun aD_hi =>
          fN extra_lo fun extra_lo => fN extra_hi fun extra_hi => fN r_w_lo fun r_w_lo => fN r_w_hi fun r_w_hi =>
          fN r0A_lo fun r0A_lo => fN r0A_hi fun r0A_hi => fN T2_c0 fun T2_c0 => fN t2_c0_extra fun t2_c0_extra =>
          fN Q_extra_om fun Q_extra_om => fN T2_c0_2 fun T2_c0_2 => fN t2_c0_2 fun t2_c0_2 =>
          fN Q_extra_om2 fun Q_extra_om2 => fN a0 fun a0 => fN ch fun ch => fN ce fun ce =>
          fN X0_lo fun X0_lo => fN dX0 fun dX0 =>
          checkBinsAux (checkOneBin vt b_exact can_Dp1 t3m oid disc
            wL wR sL_eff sR_eff pL pR yL yR qL qR H0A_lo H0A_1mp_lo g_lo_box g_hi_box gap_lo
            aD_lo aD_hi extra_lo extra_hi r_w_lo r_w_hi
            r0A_lo r0A_hi T2_c0 t2_c0_extra Q_extra_om T2_c0_2 t2_c0_2 Q_extra_om2 a0 ch ce
            0 0 0 ONat.none cb tau_max mvtA1_hi mvtE1_hi gW1_lo dmuD_hi_box can_U2 u2_eps ep_tan_box)
            X0_lo dX0 Nx Nx 0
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
    (_wL0 _wR0 sL0 sR0 yL yR uL uR : Nat) : Bool :=
  match b_exact with
  | 0 => false
  | _ =>
    let wL := Nat.div 65536 b_exact
    let wR := Nat.div (Nat.sub (Nat.add 65536 b_exact) 1) b_exact
    match can_Dp1 with
    | true => evalTagCont tag vt b_exact true wL wR 65536 65536 wL wR yL yR uL uR
    | false =>
      let p_cap := nmin 9363 (Nat.div (Nat.add 65536 b_exact) (Nat.add b_exact 1))
      let pR := nmin sR0 p_cap
      let sL_eff := nmin 65536 (Nat.mul b_exact sL0)
      let sR_eff := nmin 65536 (Nat.mul b_exact pR)
      evalTagCont tag vt b_exact false wL wR sL_eff sR_eff sL0 pR yL yR uL uR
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
private def vt_v14_0 : VTable := .mk 0 8192 0 1529 0 4166 0 330 61370 65536 [.mk 0 0 0 0 163840 0 0,.mk 32805 765 2085 165 262440 16680 1320,.mk 4096 0 0 0 180224 0 0,.mk 23328 280 800 32 239112 9736 520,.mk 9216 0 0 0 198144 1536 0,.mk 15552 64 192 0 217728 4736 128]
private abbrev v0 := vt_v14_0
private def vt_v14_1 : VTable := .mk 8192 12288 1528 3010 4165 7862 329 910 57674 61371 [.mk 1049760 24480 66720 5280 8398080 533760 42240,.mk 1954815 89775 234495 27135 10425680 1250640 144720,.mk 1201392 32240 87280 7408 8771328 644864 55040,.mk 1742186 70362 185706 19818 9986704 1073808 115344,.mk 1366632 42152 113256 10344 9160128 771520 71104,.mk 1546524 54684 145692 14364 9565056 914304 91008]
private abbrev v1 := vt_v14_1
private def vt_v14_10 : VTable := .mk 45056 49152 17323 18916 35229 37586 12310 14003 27950 30307 [.mk 29229255 7726455 15712455 5490375 42515280 22854480 7986000,.mk 36879360 10644480 21150720 7879680 49172480 28200960 10506240,.mk 30626748 8241068 16683964 5904316 43774992 23852048 8442896,.mk 35211008 9987840 19941120 7333632 47767552 27058176 9953280,.mk 32087664 8788208 17710704 6348144 45069696 24884608 8922496,.mk 33614784 9369792 18795456 6823872 46400256 25953024 9425664]
private abbrev v10 := vt_v14_10
private def vt_v14_11 : VTable := .mk 49152 57344 18915 21885 37585 41676 14002 17318 23860 27951 [.mk 1152480 332640 660960 246240 1536640 881280 328320,.mk 1771875 591675 1126755 468195 2025000 1287720 535080,.mk 1256752 373680 736560 280368 1624448 952704 362880,.mk 1626750 527926 1014398 412286 1917000 1196104 486472,.mk 1370040 419544 820152 319032 1716960 1028832 400608,.mk 1493100 470764 912492 362796 1814400 1109888 441728]
private abbrev v11 := vt_v14_11
private def vt_v14_12 : VTable := .mk 57344 61440 21884 23264 41675 43446 17317 18921 22090 23861 [.mk 56700000 18933600 36056160 14982240 64800000 41207040 17122560,.mk 69264075 24586875 45916875 19996875 73881680 48978000 21330000,.mk 59022000 19953584 37853872 15876784 66528000 42672896 17900288,.mk 66553094 23340150 43762950 18879750 71975056 47333520 20422800,.mk 61435800 21026264 39735192 16822680 68299200 44181952 18708928,.mk 63944940 22154220 41703660 17822700 70114560 45735168 19549440]
private abbrev v12 := vt_v14_12
private def vt_v14_13 : VTable := .mk 61440 65536 23263 24576 43445 45056 18920 20480 20480 22091 [.mk 69264075 24586875 45916875 19996875 73881680 48978000 21330000,.mk 83886080 31457280 57671680 26214400 83886080 57671680 26214400,.mk 71975056 25833600 48070800 21114000 75788304 50622480 22237200,.mk 80740352 29949952 55115776 24838144 81788928 55836672 25165824,.mk 74788864 27141120 50319360 22291200 77741056 52313088 23178240,.mk 77709312 28512256 52666368 23531520 79740928 54050816 24154112]
private abbrev v13 := vt_v14_13
private def vt_v14_2 : VTable := .mk 12288 16384 3009 4719 7861 11849 909 1783 53687 57675 [.mk 1954815 89775 234495 27135 10425680 1250640 144720,.mk 3200000 230400 578560 87040 12800000 2314240 348160,.mk 2167444 109188 283284 34452 10864656 1427472 174096,.mk 2912000 192256 487168 69376 12288000 2064384 294912,.mk 2397040 132336 340848 43632 11320960 1621632 208512,.mk 2644800 159808 408384 55104 11795200 1833728 248576]
private abbrev v2 := vt_v14_2
private def vt_v14_3 : VTable := .mk 16384 20480 4718 6546 11848 15847 1782 2907 49689 53688 [.mk 3200000 230400 578560 87040 12800000 2314240 348160,.mk 4862025 485625 1175625 215625 15558480 3762000 690000,.mk 3488000 268544 669952 104704 13312000 2564096 401408,.mk 4482324 420100 1025300 180500 14965776 3431440 605200,.mk 3796800 312384 773952 125760 13843200 2833152 461568,.mk 4127760 362640 891920 150800 14394240 3122048 529280]
private abbrev v3 := vt_v14_3
private def vt_v14_4 : VTable := .mk 20480 24576 6545 8420 15846 19700 2906 4231 45836 49690 [.mk 4862025 485625 1175625 215625 15558480 3762000 690000,.mk 7027680 902880 2112480 453600 18740480 5633280 1209600,.mk 5241726 551150 1325950 250750 16151184 4092560 774800,.mk 6537872 799632 1884816 391824 18059008 5213952 1085184,.mk 5646564 624740 1493220 291300 16765056 4444288 868480,.mk 6078072 707256 1678968 338040 17400768 4817856 971712]
private abbrev v4 := vt_v14_4
private def vt_v14_5 : VTable := .mk 24576 28672 8419 10294 19699 23330 4230 5704 42206 45837 [.mk 7027680 902880 2112480 453600 18740480 5633280 1209600,.mk 9794435 1538355 3486595 852355 22387280 7969360 1948240,.mk 7517488 1006128 2340144 515376 19421952 6052608 1334016,.mk 9173918 1385230 3160990 752542 21608592 7452816 1775760,.mk 8037304 1120248 2589624 585144 20126656 6495168 1469376,.mk 8588844 1246252 2862636 663852 20855296 6961664 1616384]
private abbrev v5 := vt_v14_5
private def vt_v14_6 : VTable := .mk 28672 32768 10293 12137 23329 26700 5703 7282 38836 42207 [.mk 9794435 1538355 3486595 852355 22387280 7969360 1948240,.mk 13271040 2457600 5406720 1474560 26542080 10813440 2949120,.mk 10414952 1691480 3812200 952168 23165968 8485904 2120720,.mk 12496896 2240512 4960256 1323008 25657344 10190848 2719744,.mk 11070912 1858752 4165056 1063104 23970048 9027840 2306304,.mk 11764224 2041344 4547072 1186304 24800256 9595904 2505728]
private abbrev v6 := vt_v14_6
private def vt_v14_7 : VTable := .mk 32768 36864 12136 13930 26699 29802 7281 8929 35734 38837 [.mk 13271040 2457600 5406720 1474560 26542080 10813440 2949120,.mk 17578125 3736125 7993485 2394765 31250000 14210640 4257360,.mk 14045184 2674688 5853184 1626112 27426816 11436032 3178496,.mk 16625000 3438936 7400808 2175336 30250000 13472784 3961872,.mk 14860800 2909696 6332928 1792512 28339200 12086272 3423232,.mk 15720000 3163968 6848064 1975104 29280000 12764928 3684096]
private abbrev v7 := vt_v14_7
private def vt_v14_8 : VTable := .mk 36864 40960 13929 15661 29801 32641 8928 10613 32895 35735 [.mk 17578125 3736125 7993485 2394765 31250000 14210640 4257360,.mk 22848800 5460000 11380000 3700000 36558080 18208000 5920000,.mk 18531250 4033314 8586162 2614194 32250000 14948496 4552848,.mk 21688784 5064400 10613200 3394000 35433216 17345280 5548800,.mk 19532500 4352724 9218772 2852820 33280000 15716352 4866048,.mk 20584200 4695880 9893640 3112200 34340800 16515008 5197760]
private abbrev v8 := vt_v14_8
private def vt_v14_9 : VTable := .mk 40960 45056 15660 17324 32640 35230 10612 12311 30306 32896 [.mk 22848800 5460000 11380000 3700000 36558080 18208000 5920000,.mk 29229255 7726455 15712455 5490375 42515280 22854480 7986000,.mk 24008816 5855600 12146800 4006000 37682944 19070720 6291200,.mk 27831762 7211842 14740946 5076434 41255568 21856912 7529104,.mk 25224264 6278280 12960840 4336200 38840256 19965888 6682560,.mk 26497692 6729756 13824668 4692380 40030848 20894336 7094912]
private abbrev v9 := vt_v14_9
private def vt_v8_1 : VTable := .mk 8192 16384 1528 4719 4165 11849 329 1783 53687 61371 [.mk 32805 765 2085 165 262440 16680 1320,.mk 100000 7200 18080 2720 400000 72320 10880,.mk 42282 1250 3370 298 285768 23624 2120,.mk 82000 4816 12368 1616 368000 56704 7552,.mk 53460 2004 5332 532 311040 32512 3328,.mk 66600 3144 8232 936 338400 43488 5088]
private abbrev v22 := vt_v8_1
private def vt_v8_2 : VTable := .mk 16384 24576 4718 8420 11848 19700 1782 4231 45836 53688 [.mk 100000 7200 18080 2720 400000 72320 10880,.mk 219615 28215 66015 14175 585640 176040 37800,.mk 118000 9584 23792 3824 432000 87936 14208,.mk 189002 21762 51786 10314 543048 149832 30024,.mk 138600 12680 31080 5352 466400 105952 18400,.mk 162140 16668 40284 7452 503360 126528 23616]
private abbrev v23 := vt_v8_2
private def vt_v8_3 : VTable := .mk 24576 32768 8419 12137 19699 26700 4230 7282 38836 45837 [.mk 219615 28215 66015 14175 585640 176040 37800,.mk 414720 76800 168960 46080 829440 337920 92160,.mk 250228 34668 80244 18036 628232 202248 45576,.mk 366336 63232 141056 36608 774144 299008 77824,.mk 284592 42480 97200 22896 673728 231360 54720,.mk 323136 51904 117312 28992 722304 263552 65408]
private abbrev v24 := vt_v8_3
private def vt_v8_4 : VTable := .mk 32768 40960 12136 15661 26699 32641 7281 10613 32895 38837 [.mk 414720 76800 168960 46080 829440 337920 92160,.mk 714025 170625 355625 115625 1142440 569000 185000,.mk 463104 90368 196864 55552 884736 376832 106496,.mk 641524 145900 307700 96500 1072136 515080 161800,.mk 516672 106176 228928 66880 943488 419200 122752,.mk 575952 124560 265680 80400 1005888 465216 141120]
private abbrev v25 := vt_v8_4
private def vt_v8_5 : VTable := .mk 40960 49152 15660 18916 32640 37586 10612 14003 27950 32896 [.mk 714025 170625 355625 115625 1142440 569000 185000,.mk 1152480 332640 660960 246240 1536640 881280 328320,.mk 786526 195350 403550 134750 1212744 622920 208200,.mk 1048208 291600 585360 212112 1448832 809856 293760,.mk 865956 223460 457380 156900 1287104 680896 233920,.mk 952952 255384 517752 182520 1365728 743136 262368]
private abbrev v26 := vt_v8_5
private def vt_v8_7 : VTable := .mk 57344 65536 21884 24576 41675 45056 17317 20480 20480 23861 [.mk 1771875 591675 1126755 468195 2025000 1287720 535080,.mk 2621440 983040 1802240 819200 2621440 1802240 819200,.mk 1917000 655424 1239112 524104 2133000 1379336 583688,.mk 2424832 888832 1642496 733184 2490368 1687552 753664,.mk 2073600 725760 1361920 586432 2246400 1476352 636160,.mk 2242560 803328 1496064 655872 2365440 1579008 692736]
private abbrev v27 := vt_v8_7
private def vt_vb7_0 : VTable := .mk 16384 18432 4718 5623 11848 13859 1782 2317 51677 53688 [.mk 102400000 7372800 18513920 2785280 409600000 74055680 11141120,.mk 127159245 10909485 26889165 4494285 452121760 95605920 15979680,.mk 107008000 7983104 19976192 3067904 417792000 78053376 11993088,.mk 121852328 10099080 24990120 4088232 443299872 90978336 14891040,.mk 111782400 8638976 21539328 3377664 426137600 82204672 12900352,.mk 116728640 9343296 23208768 3716928 434639360 86512128 13865472]
private abbrev v14 := vt_vb7_0
private def vt_vb7_1 : VTable := .mk 18432 20480 5622 6546 13858 15847 2316 2907 49689 51678 [.mk 127159245 10909485 26889165 4494285 452121760 95605920 15979680,.mk 155584800 15540000 37620000 6900000 497871360 120384000 22080000,.mk 132466162 11719890 28788210 4900338 460943648 100233504 17068320,.mk 149509584 14491600 35214800 6338000 488388096 115095040 20723200,.mk 137956308 12584916 30804948 5341140 469926912 105022464 18220032,.mk 143635464 13507720 32945160 5819400 479074176 109975424 19437440]
private abbrev v15 := vt_vb7_1
private def vt_vb7_2 : VTable := .mk 20480 22528 6545 7481 15846 17798 2906 3547 47738 49690 [.mk 155584800 15540000 37620000 6900000 497871360 120384000 22080000,.mk 188034055 21462375 51063815 10175495 547008160 148549280 29601440,.mk 161660016 16588400 40025200 7462000 507354624 125672960 23436800,.mk 181116946 20134642 48078866 9420818 536831264 142566688 27944224,.mk 167936328 17701320 42565960 8067400 517007232 131131264 24864640,.mk 174419868 18882204 45248412 8719260 526831872 136761600 26366208]
private abbrev v16 := vt_vb7_2
private def vt_vb7_3 : VTable := .mk 22528 24576 7480 8420 17797 19700 3546 4231 45836 47739 [.mk 188034055 21462375 51063815 10175495 547008160 148549280 29601440,.mk 224885760 28892160 67599360 14515200 599695360 180264960 38707200,.mk 194951164 22790108 54048764 10930172 557185056 154531872 31258656,.mk 217048832 27240192 63956736 13526784 588791808 173555712 36716544,.mk 202088304 24193136 57188208 11737968 567539456 160691968 32995072,.mk 209451968 25675200 60488640 12602304 578074112 167032320 34813440]
private abbrev v17 := vt_vb7_3
private def vt_vb7_4 : VTable := .mk 24576 26624 8419 9359 19699 21546 4230 4951 43990 45837 [.mk 224885760 28892160 67599360 14515200 599695360 180264960 38707200,.mk 266540625 38063025 87627345 20135505 656100000 215698080 49564320,.mk 232722688 30544128 71241984 15503616 610598912 186974208 40697856,.mk 257701500 36038236 83244668 18867836 644436000 208228384 47206432,.mk 240799680 32283072 75059136 16555968 621688320 193869312 42776064,.mk 249123600 34113040 79057680 17676048 632966400 200953088 44944640]
private abbrev v18 := vt_vb7_4
private def vt_vb7_5 : VTable := .mk 26624 28672 9358 10294 21545 23330 4950 5704 42206 43991 [.mk 266540625 38063025 87627345 20135505 656100000 215698080 49564320,.mk 313421920 49227360 111571040 27275360 716392960 255019520 62343680,.mk 275379750 40087814 92010022 21403174 667764000 223167776 51922208,.mk 303493648 46777360 106361360 25678352 703933952 246754816 59584000,.mk 284480100 42212196 96588388 22746724 679622400 230831872 54376192,.mk 293848920 44440536 101369688 24170328 691678080 238693248 56929152]
private abbrev v19 := vt_vb7_5
private def vt_vb7_6 : VTable := .mk 28672 30720 10293 11221 23329 25049 5703 6482 40487 42207 [.mk 313421920 49227360 111571040 27275360 716392960 255019520 62343680,.mk 365976075 62656875 139876875 36196875 780748960 298404000 77220000,.mk 323350192 51677360 116780720 28872368 728851968 263284224 65103360,.mk 354867014 59725350 133748550 34215750 767459616 289308960 74023200,.mk 333562008 54240536 122208408 30558360 741514112 271752064 67967872,.mk 344065004 56921580 127861740 32337900 754382336 280425984 70940160]
private abbrev v20 := vt_vb7_6
private def vt_vb7_7 : VTable := .mk 30720 32768 11220 12137 25048 26700 6481 7282 38836 40488 [.mk 365976075 62656875 139876875 36196875 780748960 298404000 77220000,.mk 424673280 78643200 173015040 47185920 849346560 346030080 94371840,.mk 377085136 65588400 146005200 38178000 794038304 307499040 80416800,.mk 412286976 75169792 165871616 44761088 835190784 336068608 90701824,.mk 388501248 68647680 152375040 40262400 807539712 316806144 83727360,.mk 400232448 71839744 158994432 42455040 821256192 326328320 87154688]
private abbrev v21 := vt_vb7_7
private def twAll : List Nat := [0x9980208080a12090295080b029712980d9808070c980398089802980808,0x3961398129b039c080c0296039712080c970897089b080512970c08029b,0x139c120a129c02070d9712050c07039b0809120b089c029c120702050806,0x1296099c139b129a0201120c0317139708010206029a09970005020b1206,0x89a0c05034713470948099b0c950395091703480c06000113080c960318,0xd9c1295020a0d960c0b03150947131703160308009a0c9c0c9b1348020c,0x34609081408090b094b090c039a0c830d9b009b09180345140508961316,0x916139a02810d17140100091307049513180c81131509380c0103071299,0x12010d880803034b06950c82009c030114060d950c0c0d1809370338000a,0x94c032809960d16030b03370496134b13370c0a0802134613960c84094a,0x49808881305130b031b0883069a0302134c092813060c88030c09071338,0xd9a0927049b069608950c9a1301099a034c0946009914020949031c0d08,0x1395130c091b090a12880d02091a033500950204034a0299140706050306,0x202139909150d0704970d87069b0388130203360d4705960d371327031a,0x133b130a0d480305091913880d15049c0c020899030a069c009809060d28,0x93b1328040510960117009600971005088213490e97020309360f971326,0x59c0c8605951097134a0902093c0804091c0d0313190118033b09030988,0x9010909000c131c02880282028300070d04059805970d380325059b1309,0x385013a0697000813360d011345030303990c991287010107970c87074c,0x31909261403148200060d461198049a033c03c8032b0e05088101160284,0x7960148079b079c03270da70db8148303a80c0408870d270e8314950884,0x945000b0d450c030e080209132903b8131b0f9b1404011c03ab15380e95,0x904132b074b1083149709990e961496131a109814810dc6119c0e07014a,0x38c1099048505880d990401100a0326059a120201190329040b030403c7,0x128b1304028a09390198019913a7092a093a019c038b1095019b05360f96,0x1020e980115010b133a109b0795040a092904060f9803b703870c090d86,0x386092b109c0925109a]
private abbrev Sp := ShardSpec.mk
private abbrev Cb (xs : List ShardSpec) : Type := PLift (checkBatch twAll xs = true)
private abbrev T := true
private abbrev F := false
private abbrev SA (vt : VTable) (b : Nat) (ws : List Nat) (yL yR uL uR : Nat) := Sp vt b T ws 0 0 65536 65536 yL yR uL uR
private def c0 : Cb [SA v24 10 [0x51140114450451140247491d02501cd09402505ad16b416b45ad016b4000,0xc5dd7750dd4dd7753750dd4dd775375dd43750045114114450455d411404,0xcc11c9060c1072e4dd609ba803972e4720044150880a82a0a802a4405402,0x1200004080408112208a4411405489111400452222802952295203972391,0x4284428508010448260c102c504891202448244824489002c51258b62890,0x214221420850a104284] 0 16384 0 32768] := ⟨by decide +kernel⟩
private def c1 : Cb [SA v6 8 [0x2020ae441407f41fd0724400b402d004ad008139402004e53940394e5000,0x204020408045484408d148046811a011a0468110234052454802952295,0xe1401c82a390540f743dd03dd0054150540000b402d002d002d00b401d50,0xaca8ca832a035a0d680d6835a035a0d6800d6835a105cc17204182418241,0x548ea8032aca8cab2acab2a000a82a32a0a8ca82a00a82a000cab2a32a32,0xc1453d305c17050c1453d30514f4034e934e9d200aaeaa91d575475] 0 16384 0 32768] := ⟨by decide +kernel⟩
private def c2 : Cb [SA v6 9 [0x1510501505404140882a0a20a0005a295229c9452a4052a452a4052a4000,0x81052a548292b5ad45256b5a95a82952a4014a914a90015054150054f14,0x60906081060904152082a0a8041824120c1054830408304002db4000810,0x4284083048306081041505420c182104152082a0041b148304b142090609,0x2101655005014956552550042841224122448024482412241200214221] 0 32768 0 32768] := ⟨by decide +kernel⟩
private def c3 : Cb [SA v3 8 [0xa0a40a9006519775065dd40723aa0ca32832800408040804020400810000,0xe40035ceebba9ba81baeea6ea0e5c8e4dd7750004ad000081008054882a0,0x9a7480ca32832e91940650048912024003400d0034000d00378501cb9720,0x2aca832aca8cab2a00002e0a2280288b8288a0069d3a434e934e93481a74,0x2cab28b2aca2ca0d682cab280d6835a000280a32aca8cab2a32aca80cab,0xb2aca2cab2aca0b2aca2cab28b2aca0] 0 65536 0 20480] := ⟨by decide +kernel⟩
private def c4 : Cb [SA v9 8 [0x52a40375dd45ad3750dd416b45ad05ad05ad16b405ad016b402040201000,0x3ba02a0a80ee803ba0ba80a548a548a4ad5495a8a54a90052a5480295229,0xc817a05e8e40bd01cb91c8012acab2a92a84aa70bc2f0a1c280a83ba02a0,0xca7280729ca7281ca728729ca000912091224059565522caa40122412241,0x41830420c120c1019582ca90400c154982e0b82860aa4c154801ca729ca1,0x5956559416559565010a14208508] 0 32768 0 45056] := ⟨by decide +kernel⟩
private def c5 : Cb [SA v7 8 [0xa914a9520082b91c882a0a0444ad0882569112b401d50081020040801000,0x3c53c5f14007f41d5014a9520a4535ad6a0a4ad6b52b55256a02952a4014,0xb406b406b41ad01ad006b41227150c54820ac10540e17850f74e140f17c5,0x2040048904891200aa2a910552200912091200a82a39720a8390001ad06,0xc10830483040113444d1134113400c140982e0b82860a04c14080010201,0x4285080282cab2aca106] 0 32768 0 36864] := ⟨by decide +kernel⟩
private def c6 : Cb [SA v22 11 [0xd0874087421d0000204224419465148ca29065014a914a914a9052a40000,0xa0c9a5cb72800ea811d575475400baa040087421d021d021d08740874021,0x2b5ad40008102039215c839721a749a7480c9b728326dca172dca03268c9,0x154551540d3a74e9034e934e934e900000810200459565165596b50ad565,0x5014d3a4d22434e904e9d2000850a10d3a74869d269d3a40055154550,0x280a691209d3a4] 0 32768 0 16384] := ⟨by decide +kernel⟩
private def c7 : Cb [SA v1 7 [0xca728ea9ca0043a10e810e843a010e843a00a549ca2900f4394e53940000,0x150546541500541500150540150540540541500014a9520ea9ca3aaea81,0x541519505415195054001505415019565465415654195654065595005415,0x15054144141d5754394755d5001956546559519565406559519565465406,0xaca2cacaaca032aca8cab2a0cab2aca832acab2a000b2aca2cab282caa44,0xcab2a32aca8cab2a32aca802cab28cab2a32aca8cab2a00b2] 0 65536 0 12288] := ⟨by decide +kernel⟩
private def c8 : Cb [SA v26 11 [0x1505402244054880a84415220003fa0fe829d95482952295202952290000,0x3060841820912062a02ca045956559400801020102002a44150054150540,0x9ca728729ca01ca729ca0729ca1ca72800850a104285081044907150c541,0x83060841830408304822068081a411034822068081a002cab28b2aca072,0x415455154154108912057a00850a10830608418304083048241824182104,0x428] 0 65536 0 49152] := ⟨by decide +kernel⟩
private def c9 : Cb [SA v5 9 [0xad488328ca003fa0a548a5482952095aa412b4520a54a9014895a290000,0x35f4000204020408911ca91c8a54a9148039054057c50153c5f14015f14,0xcab2aca839655c8032aca8244832a0912e412e401200e8244890007401d0,0x90348934e934e90005956516559565594004c182026090449040655951c8,0x1415455014005154550550140043a74e90d3a4d20068000a029a748274e,0x55] 0 65536 0 28672] := ⟨by decide +kernel⟩
private def c10 : Cb [SA v7 9 [0x455d57501145d5751751751145d40105008139402004e53940394e50000,0x549ed2550033b400204224441488110020402040415054141053c5414f14,0xad06b406b406b41ad01ad006b4655956541959540482a0a8241502559549,0x16502b2810052a402a40804182418304082b2aca1060c1082b2904150001,0x28aa0280280214284896c5894010a104890489120091209048904800b281,0x2a80a0aa2a80a00] 0 65536 0 36864] := ⟨by decide +kernel⟩
private def c11 : Cb [SA v26 10 [0x52202a110ab4000ad02b4003d00f400f403d000f403d003d000f403d0000,0x410026f40224489102204488448800a91054150015054150054150089101,0x729ca1ca72800850a1042850a10013c2827850e14122448417241824182,0xe8003a4100748200e8003a000aa2a82a8aa0729ca728729ca01ca729ca,0x54010a1421060c108306080206c1040d103482041830420c182041007482,0x85082a8aa2a82a82112249] 0 65536 0 49152] := ⟨by decide +kernel⟩
private def c12 : Cb [SA v2 7 [0x48a4087421d052a548010e843a043a29021d0874520295229522914a9000,0x21d003dd021d0eb408740eb43ad00b96e52e5b94007740052a54829520a5,0x415015b940542e50415054140237421d087408dd2374021d0874087421d0,0x414006b41ad01ad01ad06b41ad01ad06b4006b41ad06b4001ad01505405,0x519502258944141508962522589422541489415895050004150510541505,0x16559565059548b2acab2829523aaa400655951956546559501956546559] 0 16384 0 16384,SA v22 10 [0x42850a1428400] 32768 65536 0 16384] := ⟨by decide +kernel⟩
private def c13 : Cb [SA v4 9 [0x2d1054150504150510504150500020452a40804008a5480414a914a90000,0x29194520ca3282952328a40720a82a02a6ebba9ba802bba82a00e5cb9000,0x65472069d3a4349a74e908282c14160804182418241e1400007400020402,0x48304820002a8aa0aa2a8aa0418241821060904830482032acab2a0e595,0x874b2aca832aca9a748000a0290609060906081060c1083] 0 32768 0 24576,SA v10 7 [0x5595650055956516500] 32768 65536 0 49152] := ⟨by decide +kernel⟩
private def c14 : Cb [SA v10 7 [0x503b439403b43940ed00e55272801caa452a40c9725325325325c94c9400,0x2b44512b404ad12b40009565500ad02b402b40ad002b405272872a90e50e,0x755d57505d5751755d4000bd02f402f57502f400bd003ad0eb40eb43ad01,0x229c15482900551545515402cb4b2d0b2d2cb42cb405d57500bd5d40bd01,0x728729ca002cab2aca0b2aca049a2cab28126849a0182e0a60b82e0a0295,0xc154982e0b82860aa4c170514801ca729ca1ca7280729ca7281ca] 0 16384 0 49152,SA v8 7 [0x55154154550551541545505500] 32768 65536 0 40960] := ⟨by decide +kernel⟩
private def c15 : Cb [SA v8 8 [0x204072e472e40455d44501144505d44501d50084fa04fa13e813e801000,0x6825c8240ad072e402b40ad000ad00774022442244755d51d50881100204,0x2a88a0aa2280850a107246b5072e6b50720041824120c120841048912005,0xaa4100305114c1705c14305114c1445000204020408100048904891200aa,0x2cab2aca0b2acab281060c1083060812a9060c108304830409560c] 0 32768 0 40960,SA v9 7 [0x55154154550551541545505500] 32768 65536 0 45056] := ⟨by decide +kernel⟩
private def c16 : Cb [SA v11 8 [0x4394881ca44394e50003b427d00ed027d00ed09f4027d00ed09f403b4000,0xee803ba4ab2a80ee801683ba01680ee803ba00ee8044e50891220440e539,0x1ca7280009120912240594883be8efa0efa3be82122212284880012acaa0,0x5e801ca729ca1ca7280729ca728729ca00729ca7281ca728729ca0729ca,0x8a906098a862a0912240489120003a2401d0480018e817a0aa18e817a0aa,0x428508126849a840934005515455015455154083] 0 65536 0 57344,SA v11 7 [0x24d1545515455005515424d05500] 32768 65536 0 57344] := ⟨by decide +kernel⟩
private def c17 : Cb [SA v25 11 [0xd00b400b4052a453b2a90d9414a914a90325c94c97250c94c97253250000,0x44072e47306083972008ae4450114450722288a08a390000b402d002d002,0xc102550489120244824489009565595495400154882a8aa2a8110224422,0x92089208908224000551545500204020408009830410894224020c182106,0x10a1822420c1208244904010a1208920c182009120] 0 32768 0 40960,SA v4 8 [0x10a110a110a1428400] 32768 65536 0 24576] := ⟨by decide +kernel⟩
private def c18 : Cb [SA v9 7 [0x729ca728728029522952a40325394c94394c94e50e50394c94e50e50e500,0x8a22822805e811a017a05e8011a046817a011a0017a05e811a05e8017a00,0x54000013404d01340134004d004d02b402b402b40ad00ad002b4052a4520,0xf400ad445ad42b5ad4045114ad4451140015054054150150540054150150,0x5515455154035b4d6d0d6d35b4077dad477d1df401df477d077d1df41d,0x65059565001d007416559406b41ad0074001545515404511411455114045,0x165595] 0 16384 0 22528,SA v2 7 [0x165594595655941655945956559400] 32768 65536 0 16384] := ⟨by decide +kernel⟩
private def c19 : Cb [SA v19 7 [0x7753750dd7753750dd7753750dd775375dd40dd4dd7753753750dd4036d0,0x1775dd4085dd40103775dd410340040d10340dd4375375dd4dd4dd7750dd,0x415005401500541500150540021440d375085214103421485040d0852142,0x2a0a8106082a410541505405400000015054054054150150540541501505,0xa0a8106080a82a41054083060841054152082a0418241056082a041820a8,0x54152082a00a82a0a80a802] 8192 12288 0 14336,SA v7 7 [0x55154154551540551541545505500] 32768 65536 0 36864] := ⟨by decide +kernel⟩
private def c20 : Cb [SA v8 9 [0x402d052828a54820aa548a401050e5394394c97250394e53250394e50000,0x120a890540122415015008940114450081015020040081008102e5b9400b,0x4081000160c18204101483060800a02905050020c120c12084120c120c10,0x1060c1083048304083048262b8a90400c1705305c170500382e0a0004080,0x9d40500501675001405014014010a14202595120cab2aca8] 0 65536 0 40960,SA v14 7 [0x165594595655941655945956559400] 32768 65536 0 18432] := ⟨by decide +kernel⟩
private def c21 : Cb [SA v9 9 [0x14105414003d00f400f441403d01050e5394394e50394e50e50394e50000,0xd4195dd4035f4052a452a475548ea8a5480a5480a548a54a900415051054,0x5651655956505956516541400c57153d40f519565595065465595375dd4d,0x14050050140e5394e50e53940394e53940e5394394e50034e934e9059,0xaa08455420aa00850a1012ca890655950830608418304083048270bc2904,0x2115508] 0 65536 0 45056,SA v18 7 [0x165594595651655945956516559400] 32768 65536 0 26624] := ⟨by decide +kernel⟩
private def c22 : Cb [SA v16 7 [0xdd4dd7753750015054054dd775375001dd10541505105041505041423500,0x810a4284290a00a82a0a802a6ebba9ba803972e5c8390375dd4dd4dd7750,0x41ad006b41ad06b406b41ad001ad06b41ad01ad003d42f5015a20a802a0a,0x962500000541501505415054054015054005415006559519501ad06b406b,0x419502258962507244b12912c4b128112c4a39225896250895c912c4a398,0x655951956546559501956546546559565] 8192 16384 0 11264,SA v15 7 [0x165594595655941655945956516559400] 32768 65536 0 20480] := ⟨by decide +kernel⟩
private def c23 : Cb [SA v11 10 [0x402f40005403d00f4015054150003d00f400f403d0325365d94d97650000,0xbd02f402f400bd02f40bd0002f40bd00bd02f400bd02f40bd002f40bd02f,0x10a1420850a10315c54c54c5715315315054c54315000bd02f402f40bd00,0xe5394e50e53940394e5394394e500394e50e5394394e50394e50e539400,0x84183040e160f0a41020c1821060c10385e148270bc29040059565165594,0x10a142214221420aba00850a1083060] 0 65536 0 57344,SA v16 7 [0x165594595655941655945956516559400] 32768 65536 0 22528] := ⟨by decide +kernel⟩
private def c24 : Cb [SA v27 10 [0x4511411445004511411445011445045114014a9148a548a414a9052a4000,0x252258940595652255948956500896252258942252255948956508940114,0x68040cd00394e50e5394e50394e539400e5394e53940e539400165594896,0xb82982e0a182e0a60b82811ac6a46b1a81fda11e811e9fda047a0010206,0xaa2a82a80a00a00850a108306084183040b148306084183040b16c582006,0xa2a8aa2a80] 0 65536 0 65536,SA v17 7 [0x165594595655941655945956516559400] 32768 65536 0 24576] := ⟨by decide +kernel⟩
private def c25 : Cb [SA v4 8 [0xf141dd01054150510501d52e5237285ca001522952045200452295229000,0xd3c5f14f14f14001dd0008910884488eabaaea81175402244880e7c50774,0xc1020c120c182104072e48572e4072e4072e404893c53c5f14f14f1401d,0x91209020c12089072e5c8e4720e60b9072e40048904891200920c120c12,0x2152854821528548005ce973a5ce80912] 0 16384 0 24576,SA v16 7 [0x2cab2aca0b2811655956500204080400] 8192 16384 11264 22528] := ⟨by decide +kernel⟩
private def c26 : Cb [SA v23 11 [0xcb91c800040844891088111cb908baa110ab408804488448812844250000,0x60b903151cb91c9e2804a056a22d6a0e4116b50451cb901ceea39dd43751,0x8850a1428400891221101c82a4173040054157239020f0a418270a10482e,0xa0280a00280a02802448267504cea009122404892750489275000089108,0x1405014048904891202448912000] 0 16384 0 24576,SA v6 8 [0x55154550154551540551541545505515400] 32768 65536 0 32768] := ⟨by decide +kernel⟩
private def c27 : Cb [SA v21 7 [0x74001d00ad02b402b402b40ad00ad002b402b40ad00ad00ad002b4036d00,0x15005415001505415000225896252250894007401d001d007402d002d000,0x1505415020c120c10dd775015375dd400001505405405415015054057750,0x545515415415019565465595083040541501505415005408304830420c10,0x1705c14008041830608106090609060800aa2a82a8aa15ad6a292b5ad401,0xc140982e0a60b82860a04c] 8192 16384 0 32768,SA v6 9 [0x55154550154551545500551541545505515400] 32768 65536 0 32768] := ⟨by decide +kernel⟩
private def c28 : Cb [SA v14 7 [0x4a9041548828a54a901054150504145220a828a4052a452a4522914a9000,0x43a043a10e810e800ca328ca0ca0005a02a0a80a82a02a006da002952a41,0x8280cab2a32a32acab2a32aca80ca832a397244a82c4a112c4b128010e8,0xa032a82a0a8280cab2a32a828caa0a828cab2a00082a0a20a82a0a82820a,0x82caa45956559414baaea800cab2a32aca8cab2a032aca8ca8cab2aca832,0xb2acab2] 0 16384 0 18432,SA v17 7 [0x5956559414acaa416559565594052a40a9000] 8192 16384 12288 24576] := ⟨by decide +kernel⟩
private def c29 : Cb [SA v20 7 [0x50dd408dd07d4dd775375375dd4375375dd4dd4375375dd4dd437500db40,0x7401d00740074001d001d00740074007401d001d385e14e1775dd437,0xc13c5f1400000541501501505405415015054f141500540150540054150,0x20c108304054152082a04183042082a0a82a02a04183042082a41015f142,0x65465595195654000501401405075548eabaa3aa0418202a0a90415020c1,0x65595655950195] 8192 16384 0 15360,SA v24 10 [0x10a110a1420850a1420850a1000] 32768 65536 0 32768] := ⟨by decide +kernel⟩
private def c30 : Cb [SA v23 10 [0x910881110541441441441403d105003d00f4105014a914a9148a452a4000,0x8a0468390451141147222811a00e402d1c805a00168e5c80168000408448,0x468839dd43c5026f42f51ceea393751ceea1baeea0e5c8e400b4036d01c8,0x72e4215c84290a4280e5c90a4283972003972e4720411241820244945c9,0x14a95229052a54802a91055054220a910022448844] 0 8192 0 24576,SA v24 11 [0x10a110a1420850a1420850a1000] 32768 65536 0 32768] := ⟨by decide +kernel⟩
private def c31 : Cb [SA v24 11 [0xd7750dd40224489102204489101cb9365d940250451ff41147fd01ff4000,0x2220a82a0a20a0829110500e1785e143853c5f14f14f14036d375dd4dd4d,0x8040800aa4428442840891014a914a901c82a410548304015720a8011414,0x2e2b628024489012241224480053a14e814e906087a906087a81ea000040,0x280a028418241820b2aca095956504800912091216] 0 16384 0 32768,SA v7 8 [0x55154550154551540551541545505500] 32768 65536 0 36864] := ⟨by decide +kernel⟩
private def c32 : Cb [SA v11 9 [0xca1ca7281ca44394e500d976536536500ed365d940a1d01cd07340734000,0x1545515400e1785e14385385e14e14e17853753750dd4022448910220729,0xe5394394e50394e50e53940005515455154055154550015455055154550,0x2d8b6290400014050050140e5394e50e53940394e5394394e500394e5394,0x2aa105542211541550884010a110a1082848306081629060c1043060816] 0 65536 0 57344,SA v18 7 [0xb2acab2aca029595482caa45956514a95229000] 8192 16384 13312 26624] := ⟨by decide +kernel⟩
private def c33 : Cb [SA v22 10 [0x8eabaa3aa005d50205cb72972dca0001020102397211414002040804000,0x21d087434843a10e8069021d0874087421d021d0087421d0087421d00754,0x10204008b281105414028281000204080e5cb9720e41cb90d210ee90,0x60800ab06080aa2a90455154020c120c120c1020c1208aa4108304830482,0x2cab2aca0b2acab2810609060c1020c182106090] 0 16384 0 16384,SA v19 7 [0x195655956540655951956546559500956559549542550] 12288 16384 0 14336] := ⟨by decide +kernel⟩
private def c34 : Cb [SA v7 7 [0x505401505405401505405405415015375dd4dd4015054150005415054000,0xf40f17c53c53c5f1401df477d1df4077d1df477d03c5f14f17c500000541,0x6b5ad4001df477d1df4077d1df477d0077d1df477d077d1df401df477d1d,0x8a08a000aa2a82a8aa0aa0a810609060c10055154550156b5055154550ad,0x108304830608016adaa5ab6adab6a8008b6a88a02296a88a2eaba808a228,0x83060906081060c] 8192 16384 9216 18432,SA v23 10 [0x127449d055154154551545500154550551545501545520c1000] 32768 65536 0 24576] := ⟨by decide +kernel⟩
private def c35 : Cb [SA v11 7 [0x50114451140045114114450114450451140325c94c94450c94c944532500,0x37424d04dd024d09f409f427d027d027d009f40114451140451141172504,0x412f44bd0007741dd01ddc94077400ab42ad00bd02adc94325c94c940001,0xd5b54011445b54450004511445037535b45ad0d6d35b416b40d6d12f412f,0x451144511402d5b54b56d5b54037f4dfd0dfd37f437f40116d51142d5b56,0x5515415424d055154093424d00c1705305c1705c1400] 0 16384 0 28672,SA v17 7 [0x195655950655951956559500655951951956546559506540] 12288 16384 0 12288] := ⟨by decide +kernel⟩
private def c36 : Cb [SA v13 7 [0xa13e813e813e84fa02952a414a914a9014a914a9052a40394e50e5394000,0x8d63508d6352358d40016559459565165059408b2810594081059408004f,0x2358d48d635019b48d6352358d4066d08d6352358d4066d19b63502358d4,0x4c17052550c14006f42501bd094395094250940e5795e54025094e542500,0x65595650595650305c17050c1705305c14c17050095705c14305305c14c1,0x595] 0 65536 0 65536,SA v10 7 [0x165014595655940015650141650055940500156559459405000140] 16384 32768 0 49152] := ⟨by decide +kernel⟩
private def c37 : Cb [SA v10 8 [0x408811052a4524405d5751753255d4175325c94c94325325c94c94c94000,0x39b5488e40025595495495655255002d00b400b400b4002d014a908a922a,0x729ca0729ca1ca728002448244890165394e51653940157455d15742d522,0xa483060841824182032acac100031d522caa5655200729ca728729ca01ca,0x2a8aa0aa2a8aa02a8aa0aa2a82a8021428410a1421] 0 65536 0 49152,SA v17 7 [0x165594595951956546540595955941956546546559565419565595000] 16384 32768 0 24576] := ⟨by decide +kernel⟩
private def c38 : Cb [SA v11 11 [0x2288a2288a0056a44247491d022442248e8440c9725052a452a414a90000,0x801a410034000d20801a4182001a0006802288a2288a022808a2282288a0,0x5394e50e539400e5394394e50e53940e5394394e500083060800b0405020,0xb8ac10208920c182062b8a904c571531500165595650394e5394394e500e,0x4284428442844284954010a14210449044862] 0 65536 0 57344,SA v9 7 [0x305114c14553051141544500394e5394394e500e5394e50394e50e539400] 0 16384 22528 45056] := ⟨by decide +kernel⟩
private def c39 : Cb [SA v3 9 [0x400b635002d8d4000204535a8a54856b5a95a95ad6a56a001031a8040000,0xd00002040201523914815203972006b9072e4072e401fd07f401505405,0xa48940655956541cb2aca8e40d3a4d232acab2a0cab9000d003400d00654,0x69d3a434e9d2000280a09122404890489120000280a0280a069d269894d3,0x850a110a1428400d3a748] 0 65536 0 20480,SA v19 7 [0x594655951951956546540595655941956559506546559519565419565400,0x165] 16384 32768 0 28672] := ⟨by decide +kernel⟩
private def c40 : Cb [SA v15 7 [0x75dd4dd4dd400541501505402b40540ad0012b44150541410510500db400,0x51950065419501505421415054150005415054089625375225dd4dd43753,0x41505105415054144141050415050065595195195654655956541956559,0x465465595654195019541505414065595654195415050655954146559500,0x2cab2aca0b28116559565002040804006559519565465595019565] 8192 16384 0 20480,SA v2 7 [0x655956541956546559500595655941956546559506559519565465595000,0x165594] 16384 32768 0 16384] := ⟨by decide +kernel⟩
private def c41 : Cb [SA v12 7 [0x10b7250010b725c94052a548295229520295229520a548a4052a452a4000,0x2509400005014014050c14e50bfd114024d0934093402f40bd00ed02f40,0x548a548a5480a54a914a9000942502502509425009425002509425009425,0xcab2aca0b28b2aca2ca12682ca0037a2fe80de837a0bfa02aa952a54800a,0x2cab2acab282cab2aca00b2acab282cab2aca02] 0 65536 0 61440,SA v8 7 [0xb2acab280b2aca2cab2c10165165594830416559482b2c1005956559400,0x2cab2aca] 16384 32768 0 40960] := ⟨by decide +kernel⟩
private def c42 : Cb [SA v2 8 [0x4a901cb91c8016805a0e402d00b47200a548a548a419465052a548a40000,0x912241cdca828326dca082dca00016805a00044884475548eabaa3aa0a5,0xa74e90d246e9a48dd0195654655950415051954146550504150500d3a4d2,0x50142e74b9d2e740b9d2e742e74b9d0016559565059548b2acaa45954801,0x280a0280a028009122404890489000] 0 65536 0 16384,SA v9 7 [0x405956516559565016516559406b41ad05956516506b45941ad005956500,0x1655956505956559] 16384 32768 0 45056] := ⟨by decide +kernel⟩
private def c43 : Cb [SA v25 10 [0x500002d00b400b402d004511411765365011445045114003b40ed00ed000,0x15054054dd7753750057750540045054450114450054150451141140541,0xb0420c182106090440d00255954000810882a440880102010203972228e4,0x4004891202a8aa0915455154001306080982240822420c120c120c102082,0x2a8aa0aa2a8aa0010201020] 0 16384 0 40960,SA v15 7 [0x655945940595655941655945956559405956559416559459459565165000,0x165594595651] 16384 32768 0 20480] := ⟨by decide +kernel⟩
private def c44 : Cb [SA v2 9 [0x3c57d4f14f14f17c50065dd775375dd4000204020419465052a548a40000,0x80006801a001a00680068000a54a91482952032a9065148caa4072e5c839,0x280a069d269d269d2032acab2a032b2a3281a749a74832aca8ca82a32aca,0x65595019565465595065595195654000501412244800a0282448000280a0,0xa0280a02890065595195] 0 65536 0 16384,SA v21 7 [0x951956559501950655951956546559501956559506559519565406559500,0x195654655950655] 16384 32768 0 32768] := ⟨by decide +kernel⟩
private def c45 : Cb [SA v8 7 [0x540009565517525502b40ad17505d402b40ad17500ad02b45d417505d40,0x150540151140541500150540540541500ad02b402b401502b40ad0005415,0x55154550ad6b5055ad401d7475d075d1d74077d1df4dd41d7775000054,0xbd17502f45d57502f45d4002f40bd02f402f400428442850810609060c1,0x1060c120c1020c18210609060c10005515415455002f40bd02f40] 8192 16384 0 20480,SA v8 7 [0x2e0a182a9305c1705052a400394e5394394e500e5394e50394e50e539400,0x60aa54860b8298] 0 16384 20480 40960] := ⟨by decide +kernel⟩
private def c46 : Cb [SA v10 9 [0x2204488448800a88a0a802a0a808a2282280a88a0143a29522914a90000,0x55015455154000a7429d029d2258962508941962506506504d7402244891,0x4e50e53940394e53940e5394394e50005515455055154550015455055154,0x50a1042b2a105956508306084183040b159565465400014e50050140e539,0xa2a8aa2a800a2a80a0aa008] 0 65536 0 49152,SA v7 7 [0x956501650595655941655946559505956516565459595005956559459400,0x165595650595655941655] 16384 32768 0 36864] := ⟨by decide +kernel⟩
private def c47 : Cb [SA v27 11 [0x195654195014a95229520295229520a548a40d9765325c94365325c94000,0x52a548a5480a54a914a90005959565416565565195594019565465465565,0x3a18e818e863a046b1a91ac6a077e847a1dfa11e800497d033425f40cd00,0x50042850869d269d2162d8a10749074869d24134e93480018e863a18e806,0x5154551540051541540500] 0 65536 0 65536,SA v11 7 [0x7401d0001d0551540074550074015455055007415401d00007401d007400,0x5515455015455154015401d05500] 16384 32768 0 57344] := ⟨by decide +kernel⟩
private def c48 : Cb [SA v17 7 [0x2d001505415015005415000b402d002d017501500b415005402d00542350,0x5375375dd400150540540eb43ad03ad03ad0eb40150eb40002d00b400b40,0x75dd4dd400054150577501500a344dd7750dd7753753750dd7753750dd77,0x6340018d063485007d42f5015054150150083415054020d0834054150153,0x65595654195085214850063421485214085214852140214850852140] 8192 12288 0 6144,SA v25 10 [0x142104490448418241048920810448260c1004c1121048224822420c1000,0x10a] 16384 32768 0 40960] := ⟨by decide +kernel⟩
private def c49 : Cb [SA v5 8 [0x15dd400541505400103440d1034dd4375375dd4dd4dd4dd7750dd401d500,0x208106082a41820418304830400150541500540541505401520eea41dd40,0x2c4a044b12912c4a44b1280397244ae4896251c8390083060c1020c120c1,0x882a91220041824183040830483049542080aaea9c1a3aaea8ea8112c4b1,0x2a91055154] 8192 16384 0 28672,SA v24 10 [0x422448901224122412002a8aa2a8091209122401224120912240489000] 16384 32768 0 32768] := ⟨by decide +kernel⟩
private def c50 : Cb [SA v13 9 [0xa0182e0a60a60b8298298280a54a91482952a414a9014a9148a452a4000,0x6b1a91ac6a00b6c6b1a80060b82982e0a60b828182e0a60b82860b82982e,0xdaa046b1a91ac6a00b682da11ac6a46b1a802da11ac6a46b1a802da0b684,0x5650595655940049d127449d0d3a4d269d269d2016adaa5ab6a85ab6a96a,0x5956559] 0 65536 0 65536,SA v11 7 [0x94394e500e5394e50e539400e5394e53940394e50e53940e5394394e5000,0x30502f40bd0c1705c1400bdc140bd0c170500bd00394e53] 0 16384 28672 57344] := ⟨by decide +kernel⟩
private def c51 : Cb [SA v12 8 [0xa93250034e9c94c94052a452a452a4052a452a414a9014a9148a452a4000,0x1ca729ca1ca728002cab28b2aca1ca817a72bca805e80efaa477d5203be,0x34800de84a037a1282ca04080a54a914a9014a952295200729ca728729ca,0x5956559565059565594594010a1421a749a4d3a4d3a4] 0 65536 0 61440,SA v7 7 [0x8ad03dd0f740f740f740f743dd03dd00f740f743dd03dd03dd014b405dd0,0x95495655255255956550954093424d0934024d03dd0f740f74042d007740,0x255956552550] 8192 16384 0 9216] := ⟨by decide +kernel⟩
private def c52 : Cb [SA v0 7 [0x1489400415051054150510504140052a452a4520ca2952a4014a95229000,0xa54baa29016541459505059565165594225894105414415651050895054,0xab282cab28b2aca10ab2804290a10a4284290a0060aeae0a0eabaa60aea8,0xb2acab2832aca8cab2a0b2acacaaca032aca8cab2a32aca800b2aca2c] 0 65536 0 8192,SA v23 11 [0x1830420c182041830420c1821060c1008304830420c120c1083048304000,0x280a0912240489048912004] 16384 32768 0 24576] := ⟨by decide +kernel⟩
private def c53 : Cb [SA v12 9 [0x45114011445045114045114114450011f447d047d047d047d11f411f4000,0x94e500059565594165595650595655940165594594654651650045114450,0xa10394e50e5394394e500e5394e50e539400e5394e50e53940394e53943,0x9459565594165595651650042850869d232a32aca8cae906574802952a41,0x1655] 0 65536 0 61440,SA v16 7 [0x2952828a4041505105105414105105414414052a452295229148a548a400,0x14a95229052a41055220a828] 0 8192 0 22528] := ⟨by decide +kernel⟩
private def c54 : Cb [SA v1 8 [0xa000010201414020ca328ca0ca0328ca00a54a914a952295202952a40000,0x60aa4414034e934e9d2069d220a32a0a069d269d21a50519434e9348ca20,0x594034aca69d3a40d3a45974e9034e934e934e900005014c154982e0b828,0x5956559565165] 0 65536 0 12288,SA v7 7 [0x48002a0a80a82a00a80a817a04fa017a13e804fa0ba8a548a452a4520a40,0x20a4115751140451755d45d5751750114451751140045114450052a452a5,0x14a95] 0 8192 0 18432] := ⟨by decide +kernel⟩
private def c55 : Cb [SA v18 7 [0x75dd4dd4dd4dd4dd7753750015dd4dd7750375dd4375dd4dd4dd43753750,0x57750015dd7750375dd4dd4dd7750dd7753750dd7753750015dd4dd77503,0x10609060c1001d00074025503d4bd405415015015dd7750054dd77537500,0xcab2a32a091241830608418306080] 8192 12288 0 6656,SA v19 7 [0xeaa97541d507540e5394394e53940e53940394e50e50e50e53943940e500,0xa414a95200a54a90523aaa4755d51d5052a5d514803aaea8ea8eabaa0ea8,0x29522952] 0 8192 0 28672] := ⟨by decide +kernel⟩
private def c56 : Cb [SA v13 8 [0xaa90e5795149caf2a64a012ae4b929928004081008010201002040204000,0x358d4016d08d6352358d4016d2358d48d635005b6358d400005014e5549c,0x5d1574654006f42501bd094395114e579504502358d48d635005b48d6352,0x165595655941650af40422aea106559519505] 0 65536 0 65536,SA v8 7 [0x2b400ad325c94c94c9400ad137d4df44df44df44df537d137d04df537d00,0xa0baaea2ea02288aba8228008a2288a00a548a54a90002b40ad00ad02b40,0x8a2282282288a22808a2eaba822ae] 0 8192 0 20480] := ⟨by decide +kernel⟩
private def c57 : Cb [SA v1 9 [0x2000010211414220ca82972a0a5ca0828ca828000548119414a902a40000,0x49a748000280a0280a069d269d3a40d3a419748ca069d3a4348cba434e9d,0x14050140501403480a69d3a400140534e9d21a7] 0 65536 0 12288,SA v0 9 [0x55651951cb2ae4000020402014140220a328328014140810000810201000,0x95654005956559434e9165594d2000a0280a0b2aca32acab2a02cab28e46,0x59565594195d232ba4005d3a4005655951] 0 65536 0 8192] := ⟨by decide +kernel⟩
private def c58 : Cb [SA v0 8 [0x82912c4a829128082a0a828828000040804650083280465020004081000,0x280a02800ba40174800281014080b280a6959565348082a0a20a20b12a0a,0xb2acab2832a028ca80a00280a00acab2a0cab2a32aca8000] 0 65536 0 8192,SA v0 11 [0x2028a54800a0280a0e595720e5c804505414228280004081020100204000,0x50146559565400565595000140500565595654001405195654015950005,0x5014050122412240489120244824122400] 0 65536 0 8192] := ⟨by decide +kernel⟩
private def c59 : Cb [SA v0 10 [0x4080419548ca0328ca3283280ca0a548a419548ca000102040801000,0x65595195654000140534e934e900050140140534e900140534e9005014d2,0x69d3a4195d232ba4005d3a4005] 0 65536 0 8192,SA v18 7 [0x905415000000150540540541501505405415054054015005415001505400,0x2415054120a8024482415054120a8024482a0a82a009120a82a024482a0,0x24150482a0a800a82a02a] 8192 12288 6656 13312,SA v8 8 [0x55154550154551540551541545505500] 32768 65536 0 40960] := ⟨by decide +kernel⟩
private def c60 : Cb [SA v5 8 [0xa0a808291105414414002b414a914a9052a452a452295202952a4052a400,0x20402040891088ea88a20aea808a2288a000ab90151c82a02a02a02] 0 8192 0 28672,SA v18 7 [0x54755d50755d507547547554baa0ea8ea80a548a548295229148a548a400,0x14a952a4052a5480a5d5520a4755d51d575475414baaea8a401d57] 0 8192 0 26624,SA v23 10 [0x122448000280a41830420c120801a0418241821060906084182410034000,0x154489012244809] 16384 32768 0 24576] := ⟨by decide +kernel⟩
private def c61 : Cb [SA v23 10 [0x428442850802448262504c4a00912091224012248941312826250894000,0x4285084182418210609060906081060c10830483040] 8192 16384 0 24576,SA v17 7 [0x15751055d417500e5394e50394e50394e50e50e53940e50e539439439400,0xa54a914829520a57514882a0a0a54a0a2901054145d44157505d44] 0 8192 0 24576,SA v15 7 [0x4415d5052a548a40415d51d575414882a0a29014a914baa29148a548a400,0x14a9520a5483aaa] 0 8192 0 20480] := ⟨by decide +kernel⟩
private def c62 : Cb [SA v21 7 [0x1505052a548029522952020aa44145220aa5482905229522914a91482900,0x1ca729ca0729ca7281ca728729ca00a54a905220aa44] 0 8192 0 32768,SA v17 7 [0x10542082a410000054150150540541505415054005401505400541505400,0x8304054150540830608410541508304820a904150820ac] 8192 12288 6144 12288,SA v20 7 [0xa8282952a45200a548a548082a0a20a2910552a41482914a9148a5482900,0x14a914a9520a54a90052a548291055220] 0 8192 0 30720] := ⟨by decide +kernel⟩
private def c63 : Cb [SA v24 11 [0x21420912240489048904800aa2a8aa02448244800e809120912091224000] 16384 32768 0 32768,SA v16 7 [0x651655945940595655941655945956505956559416559459459565165000,0x165594595] 16384 32768 0 22528,SA v20 7 [0x655951951956559506540595655941956559506559519565406559565400,0x165655950] 16384 32768 0 30720,SA v7 7 [0x450c1705305c14305114c1705c1404511400114451140451141144511400,0x305114] 0 16384 18432 36864,SA v4 8 [0x10e9d269d3a4000501483048304830408306084182418241000] 16384 32768 0 24576] := ⟨by decide +kernel⟩
private def c64 : Cb [SA v5 8 [0x1956550059565594195655950003400d654065595195654000d003465400,0x850caa2] 16384 32768 0 28672,SA v14 7 [0x165594655951956546540595655941956546559506559519565465595000] 16384 32768 0 18432,SA v18 7 [0x165594595951956546540595955941956546546559519565419565595000] 16384 32768 0 26624,SA v22 10 [0x5014d3a74869d3a40005014d3a4d3a434e934e934e9000] 16384 32768 0 16384,SA v6 8 [0x2142ca885950165595650122412cab2a032a24654122465400] 16384 32768 0 32768,SA v18 7 [0x195655950655951956546559500e1595195195e146546540] 12288 16384 0 13312] := ⟨by decide +kernel⟩
private def c65 : Cb [SA v19 7 [0xb554daaa40b56d52d5b542d5525ab6adaa0a54a9000] 8192 16384 14336 28672,SA v20 7 [0xc154e0aa40c1705305c143055260b82e0a0a54a9000] 8192 16384 15360 30720,SA v23 11 [0x8508850a10428508860c1000] 32768 65536 0 24576,SA v25 11 [0x4284422508211224954489000] 32768 65536 0 40960,SA v19 7 [0x165594595651655945956516559400] 32768 65536 0 28672,SA v20 7 [0x165594595651655945956516559400] 32768 65536 0 30720,SA v21 7 [0x165594595651655945956516559400] 32768 65536 0 32768,SA v9 8 [0x55154154551540551541545505500] 32768 65536 0 45056,SA v4 9 [0x55014154550140051545505501400] 32768 65536 0 24576,SA v25 10 [0x214221428410a14221b1400] 32768 65536 0 40960] := ⟨by decide +kernel⟩
private def c66 : Cb [SA v5 8 [0x10a1428410a1428400] 32768 65536 0 28672,SA v22 11 [0x850a110a143a400] 32768 65536 0 16384] := ⟨by decide +kernel⟩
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
private lemma nat_div_le_real (a b : Nat) (hb : 0< b) :
 ((Nat.div a b : ℕ) : ℝ)≤ (a : ℝ) / (b : ℝ) :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1.nat_div_le_real a b hb
private lemma om4_v_le_3_8 {v : ℝ} (hv0 : 0≤ v) (hv1 : v≤ 1) :
 om4_v v≤ 3 / 8 :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1.om4_v_le_3_8 om4_v (by intros; rfl) hv0 hv1
private lemma om4_v_div_v_le {v : ℝ} (hv0 : 0≤ v) :
 om4_v v≤ (2 / 5)*v :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1.om4_v_div_v_le om4_v (by intros; rfl) hv0
private lemma cont_M1_cancel {w p sL X1 Mc Mc_hi : ℝ}
    (_hw : 0 ≤ w) (hp : sL * w ≤ p) (hX1 : 0 < X1) (hpX1 : p ≤ X1)
    (hMc : Mc ≤ Mc_hi) (hMc_nn : 0 ≤ Mc_hi) :
 w / X1 + (1 - p / X1) * Mc ≤ Mc_hi + (w / X1) * (1 - sL * Mc_hi) :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1.cont_M1_cancel _hw hp hX1 hpX1 hMc hMc_nn
private lemma P1_ratio_tangent {ι : Type*} (s : Finset ι) {p : ℝ} (hp : 0 < p)
    (Xk XWt XWtop : ι → ℝ)
    (hXk : ∀ i ∈ s, p < Xk i) (hXWt : ∀ i ∈ s, Xk i ≤ XWt i) (hXWtop : ∀ i ∈ s, XWt i ≤ XWtop i) :
 let P1t := ∏ i ∈ s, (XWt i * (Xk i - p)) / (Xk i * (XWt i - p))
    let P1top := ∏ i ∈ s, (XWtop i * (Xk i - p)) / (Xk i * (XWtop i - p))
    (1 - P1t) / p ≤ (1 - P1top) / p - P1top * ∑ i ∈ s, (XWtop i - XWt i) / (XWtop i * (XWtop i - p)) :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1.P1_ratio_tangent s hp Xk XWt XWtop hXk hXWt hXWtop
private lemma exact_T3_inv_step_le {p pL F_cur F_hi d d_hi : ℝ}
    (hp : 0 < p) (hpL0 : 0 ≤ pL) (hpL : pL ≤ p) (hF0 : 0 ≤ F_cur) (hF1 : p * F_cur ≤ 1)
    (hF : F_cur ≤ F_hi) (hd0 : 0 ≤ d) (hd : d ≤ d_hi) :
 (d + F_cur) / (1 + p * d) ≤ (d_hi + F_hi) / (1 + pL * d_hi) :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1.exact_T3_inv_step_le hp hpL0 hpL hF0 hF1 hF hd0 hd
private lemma nmin_eq (a b : Nat) :
 nmin a b=min a b :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.nmin_eq nmin (by intros; rfl) a b
private lemma nmax_eq (a b : Nat) :
 nmax a b=max a b :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.nmax_eq nmax (by intros; rfl) a b
private lemma toR_zero  :
 toR 0=0 :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_zero toR (by intros; rfl)
private lemma toR_nonneg (n : Nat) :
 0≤ toR n :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR (by intros; rfl) n
private lemma toR_pos {n : Nat} (h : 0< n) :
 0< toR n :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_pos toR (by intros; rfl) h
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
private lemma fmulHi_sound {x y : ℝ} {a b : Nat}
 (hx0 : 0≤ x) (hx : x≤ toR a) (hy0 : 0≤ y) (hy : y≤ toR b) :
 x*y≤ toR (fmulHi a b) :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulHi_sound S rfl toR (by intros; rfl) fmulHi (fun a b => by unfold fmulHi S; rw [show Nat.add 65535 (Nat.mul a b) = Nat.add (Nat.mul a b) 65535 from Nat.add_comm _ _]) hx0 hx hy0 hy
private lemma fdivLo_sound {x y : ℝ} {a b : Nat}
 (hx : toR a≤ x) (hy0 : 0< y) (hy : y≤ toR b) :
 toR (fdivLo a b)≤ x / y :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fdivLo_sound S rfl toR (by intros; rfl) fdivLo (fun a b => by unfold fdivLo S; rw [show Nat.mul 65536 a = Nat.mul a 65536 from Nat.mul_comm _ _]) hx hy0 hy
private lemma fdivHi_sound {x y : ℝ} {a b : Nat}
 (hx0 : 0≤ x) (hx : x≤ toR a) (hy : toR b≤ y) (hb : 0< b) :
 x / y≤ toR (fdivHi a b) :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fdivHi_sound S rfl toR (by intros; rfl) fdivHi (fun a b => by unfold fdivHi S; rw [show Nat.mul 65536 a = Nat.mul a 65536 from Nat.mul_comm _ _]) hx0 hx hy hb
private lemma toR_div_floor_const {x : ℝ} {a c : Nat} (hc : 0< c) (hx : toR a≤ x) :
 toR (Nat.div a c)≤ x / (c : ℝ) :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_div_floor_const toR (by intros; rfl) hc hx
private lemma toR_div_ceil_const {x : ℝ} {a c : Nat} (hc : 0< c) (hx : x≤ toR a) :
 x / (c : ℝ)≤ toR (Nat.div (Nat.add a (Nat.sub c 1)) c) :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_div_ceil_const toR (by intros; rfl) hc hx
private lemma fN_eq (v : Nat) (k : Nat → Bool) :
 fN v k = k v :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fN_eq fN (fun v k => by cases v <;> rfl) v k
private lemma mulDivHi_ge (a b c : Nat) (hc : 0 < c) :
 (a : ℝ) * (b : ℝ) / (c : ℝ) ≤ (mulDivHi a b c : ℝ) :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.mulDivHi_ge mulDivHi (by intros; rfl) a b c hc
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
  cases vt with | mk => exact OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1_H1_R1.prepCandBox_apply_sound srR (by intros; rfl) dRdA (by intros; rfl) dRde (by intros; rfl) srHY (by intros; rfl) srHDef _hsrHDef_eq thDef (by intros; rfl) xVDef (by intros; rfl) cwY (by intros; rfl) ValidAlpha (by intros; exact Iff.rfl) om4_v (by intros; rfl) omdA4_v (by intros; rfl) de4_v (by intros; rfl) dA4_v (by intros; rfl) S rfl toR (by intros; rfl) nmin (by intros; rfl) nmax (by intros; rfl) band (by intros; rfl) bor nlt (by intros; rfl) ngt (by intros; rfl) fmulLo (by intros; rfl) fmulHi (fun a b => by unfold fmulHi S; rw [show Nat.add 65535 (Nat.mul a b) = Nat.add (Nat.mul a b) 65535 from Nat.add_comm _ _]) fdivLo (fun a b => by unfold fdivLo S; rw [show Nat.mul 65536 a = Nat.mul a 65536 from Nat.mul_comm _ _]) fdivHi (fun a b => by unfold fdivHi S; rw [show Nat.mul 65536 a = Nat.mul a 65536 from Nat.mul_comm _ _]) mulDivHi (by intros; rfl) betaLo (fun y => by dsimp only [betaLo]; rw [show Nat.add 65536 (Nat.mul 16 y) = Nat.add (Nat.mul 16 y) 65536 from Nat.add_comm _ _]) betaHi (fun y => by dsimp only [betaHi]; rw [show Nat.add 65536 (Nat.mul 16 y) = Nat.add (Nat.mul 16 y) 65536 from Nat.add_comm _ _]) c5Lo (by intros; rfl) c5Hi (by intros; rfl) VRow _vrr0 _vrr1 _vrr2 _vrr3 _vrr4 _vrr5 _vrr6 VTable VTable.mk Cand Cand.mk SecBox SecBox.none SecBox.s0 SecBox.p1 SecBox.p2 SecBox.lc4 CandBox CandBox.none CandBox.lq CandBox.q7 CandBox.a1 OCandPair OCandPair.none OCandPair.some (fun _ _ h => by cases h) (fun _ _ _ _ h => by cases h; exact ⟨rfl, rfl⟩) _sbBr (fun Q sb f h0 hs => by cases sb; exact h0; all_goals exact hs) H4Prm H4Prm.d H4Prm.m H4Prm.r1 H4Prm.r0 H4Prm.e H4Prm.hd H4Prm.hm H4Prm.hmd H4Prm.hr1 H4Prm.hr0 H4Prm.he H4Prm.hr1e H4Prm.hH4 H4Prm.b (fun _ => rfl) H4Prm.b1 (fun _ => rfl) H4Prm.b2 (fun _ => rfl) H4Prm.D (fun _ => rfl) H4Prm.dm1 (fun _ => rfl) H4Prm.p (fun _ => rfl) H4Prm.w (fun _ => rfl) H4Prm.y (fun _ => rfl) H4Prm.A0 (fun _ => rfl) H4Prm.v (fun _ => rfl) H4Prm.H0 (fun _ => rfl) H4Prm.H0A (fun _ => rfl) H4Prm.β0 (fun _ => rfl) H4Prm.aD (fun _ => rfl) H4Prm.q (fun _ => rfl) H4Prm.ylo (fun _ => rfl) H4Prm.yhi (fun _ => rfl) H4Prm.Ly (fun _ => rfl) H4Prm.K (fun _ => rfl) VTableValid _hVTableValid_eq CandEval (by intros; rfl) CandPairOk (by intros; exact Iff.rfl) fCand (by intros; rfl) fSB (by intros; rfl) fCB (by intros; rfl) mkCand (by intros; rfl) mkSBp1 (by intros; rfl) mkSBp2 (by intros; rfl) mkSBlc4 (by intros; rfl) mkCBlq (by intros; rfl) mkCBq7 (by intros; rfl) mkCBa1 (by intros; rfl) mkPairWith (by intros; rfl) mkM0t (by intros; rfl) applySecBox (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) applyCandBox (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) prepSecBox (by intro sub _ _ _ _ _ _ _ _ _ _ _ _ _ K_sub; cases sub <;> cases K_sub <;> rfl) prepCandBox (by intros; rfl) P hvt hva hvb hwR_lt hpR_lt hyL_le hyR_le hwL_le haD_le haD_hi1 hwL hwR hpL hpR hyL hyR hyloL hyhiL hyhiR hbhiR hH0AL hqR hLy hK happly
private lemma applyCandBox_c0_ge (cb : CandBox) (qR b0_lo aD_lo aD_hi : Nat)
    {l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 : Nat}
    (h : applyCandBox cb qR b0_lo aD_lo aD_hi = OCandPair.some (Cand.mk l0 l1 l2 l3 l4 l5 l6 l7 l8) (Cand.mk h0 h1 h2 h3 h4 h5 h6 h7 h8)) :
 2 * aD_lo ≤ l0 ∧ 2 * aD_hi ≤ h0 :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1_H1_R1.applyCandBox_c0_ge band bor ngt fmulLo fmulHi mulDivHi Cand Cand.mk (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) SecBox SecBox.none SecBox.s0 SecBox.p1 SecBox.p2 SecBox.lc4 (fun Q h0 h1 h2 h3 h4 sb => by cases sb; exact h0; exact h1; exact h2 _ _ _ _ _ _; exact h3 _ _ _ _ _ _; exact h4 _ _ _) CandBox CandBox.none CandBox.lq CandBox.q7 CandBox.a1 (fun Q h0 h1 h2 h3 cb => by cases cb; exact h0; exact h1 _ _ _ _ _; exact h2 _ _ _; exact h3 _) OCandPair OCandPair.none OCandPair.some (fun _ _ h => by cases h) (fun _ _ _ _ h => by cases h; exact ⟨rfl, rfl⟩) fCand (by intros; rfl) mkCand (by intros; rfl) mkPairWith (by intros; rfl) applySecBox (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) applyCandBox (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) cb qR b0_lo aD_lo aD_hi h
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
private lemma fOEC_eq (v : Nat) (k : Nat → OExactCell) : fOEC v k = k v := by cases v <;> rfl
private lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private lemma nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
private lemma nat_beq_zero_false {n : Nat} (h : Nat.beq n 0 = false) : 0 < n := by
  cases n with | zero => cases h | succ k => exact Nat.succ_pos k
private lemma toR_div_ceil_const' {x : ℝ} {a c : Nat} (hc : 0 < c) (hx : x ≤ toR a) :
    x / (c : ℝ) ≤ toR (Nat.div (Nat.sub (Nat.add a c) 1) c) := by
  have heq : Nat.sub (Nat.add a c) 1 = Nat.add a (Nat.sub c 1) := by
    simp only [nat_sub_eq, nat_add_eq]; omega
  rw [heq]; exact toR_div_ceil_const hc hx
private lemma exactAllAux_sound (d m : ℕ) (θ0 θtop : ℝ) (hmd : m + 3 ≤ d)
    (hθ0top : θ0 ≤ θtop) (hx0_gt1 : 1 < xVDef d m θ0)
    {pL pR X0_lo gap_lo t_top XW_hi : Nat} (doT3 needSt : Bool)
    (hpL : toR pL ≤ 1 / ((d - 1 : ℕ) : ℝ)) (hpR : 1 / ((d - 1 : ℕ) : ℝ) ≤ toR pR)
    (hpR1 : toR pR ≤ 1)
    (hX0L : toR X0_lo ≤ xVDef d m θ0 / ↑(d - 1))
    (hgapL : toR gap_lo ≤ xVDef d m θ0 / ↑(d - 1) - 1 / ↑(d - 1))
    (ht_top_eq : ((d - m : ℕ) : ℝ) * (xVDef d m θtop / ↑(d - 1) - xVDef d m θ0 / ↑(d - 1)) = toR t_top) :
    let b := d - m; let b1 := b - 1; let b1sq := b1 * b1; let bb1 := b * b1
    let D1 : ℝ := ↑(d - 1); let p : ℝ := 1 / D1
    let Xk : ℕ → ℝ := fun k => xVDef d (m + k) θ0 / D1
    let XWk : ℕ → ℝ := fun k => xVDef d (m + k) θtop / D1
    ∀ rem k IB1_0 IB2_0 F_0 S_0 IB1 IB2 F S_sum : Nat,
      1 ≤ k → k + rem = b1 →
      ((D1 / (b1 : ℝ)) ^ 2 * ∑ j ∈ Finset.Ico 1 k, ((b1 - j : ℕ) : ℝ) / (xVDef d (m + j) θ0 * (xVDef d (m + j) θ0 - 1)) ≤ toR IB1_0) →
      ((D1 / (b1 : ℝ)) ^ 2 * ∑ j ∈ Finset.Ico 2 k, ((b1 - j : ℕ) : ℝ) / (xVDef d (m + j) θ0 * (xVDef d (m + j) θ0 - 1)) ≤ toR IB2_0) →
      (doT3 = true → (1 - ∏ j ∈ Finset.Ico 1 k, (XWk j * (Xk j - p)) / (Xk j * (XWk j - p))) / p ≤ toR F_0) →
      (doT3 = true → needSt = true → xVDef d m θtop / D1 ≤ toR XW_hi →
        toR S_0 ≤ ∑ j ∈ Finset.Ico 1 k, ((b1 - j : ℕ) : ℝ) / ((b : ℝ) * (b1 : ℝ) * XWk j * (XWk j - p))) →
      exactAllAux b b1 b1sq bb1 pL pR X0_lo gap_lo t_top XW_hi doT3 needSt rem k IB1_0 IB2_0 F_0 S_0 =
        OExactCell.some IB1 IB2 F S_sum →
      ((D1 / (b1 : ℝ)) ^ 2 * ∑ j ∈ Finset.Ico 1 b1, ((b1 - j : ℕ) : ℝ) / (xVDef d (m + j) θ0 * (xVDef d (m + j) θ0 - 1)) ≤ toR IB1) ∧
      ((D1 / (b1 : ℝ)) ^ 2 * ∑ j ∈ Finset.Ico 2 b1, ((b1 - j : ℕ) : ℝ) / (xVDef d (m + j) θ0 * (xVDef d (m + j) θ0 - 1)) ≤ toR IB2) ∧
      (doT3 = true → (1 - ∏ j ∈ Finset.Ico 1 b1, (XWk j * (Xk j - p)) / (Xk j * (XWk j - p))) / p ≤ toR F) ∧
      (doT3 = true → needSt = true → xVDef d m θtop / D1 ≤ toR XW_hi →
        toR S_sum ≤ ∑ j ∈ Finset.Ico 1 b1, ((b1 - j : ℕ) : ℝ) / ((b : ℝ) * (b1 : ℝ) * XWk j * (XWk j - p))) := by
  intro b b1 b1sq bb1 D1 p Xk XWk rem
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb1_pos : (0 : ℝ) < (b1 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD1_pos : 0 < D1 := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := div_pos one_pos hD1_pos
  have hXk_eq : ∀ j, j ≤ b1 → Xk j = ((b1 - j : ℕ) : ℝ) / (b1 : ℝ) * (xVDef d m θ0 / D1) + (j : ℝ) / (b1 : ℝ) := fun j hj => by
    dsimp only [Xk]; unfold xVDef
    have hdm : ((d : ℝ) - 1 - m) = (b1 : ℝ) := by
      dsimp only [b1, b]; rw [Nat.cast_sub (by omega : 1 ≤ d - m), Nat.cast_sub (by omega : m ≤ d)]; push_cast; ring
    have hdj : ((d : ℝ) - 1 - ((m + j : ℕ) : ℝ)) = ((b1 - j : ℕ) : ℝ) := by
      rw [Nat.cast_sub hj]; push_cast; linarith only [hdm]
    have h1 : D1 = (m : ℝ) + (b1 : ℝ) := by dsimp only [D1, b1, b]; exact_mod_cast (show d - 1 = m + (d - m - 1) by omega)
    have hsum : ((b1 - j : ℕ) : ℝ) + (j : ℝ) = (b1 : ℝ) := by exact_mod_cast (show b1 - j + j = b1 by omega)
    rw [hdj]; field_simp [ne_of_gt hD1_pos, ne_of_gt hb1_pos]
    have : ((d : ℝ) - 1 - (m : ℝ)) = (b1 : ℝ) := hdm
    rw [this]; push_cast; nlinarith only [h1, hsum]
  have hXWk_eq : ∀ j, j ≤ b1 → XWk j = ((b1 - j : ℕ) : ℝ) / (b1 : ℝ) * (xVDef d m θtop / D1) + (j : ℝ) / (b1 : ℝ) := fun j hj => by
    dsimp only [XWk]; unfold xVDef
    have hdm : ((d : ℝ) - 1 - m) = (b1 : ℝ) := by
      dsimp only [b1, b]; rw [Nat.cast_sub (by omega : 1 ≤ d - m), Nat.cast_sub (by omega : m ≤ d)]; push_cast; ring
    have hdj : ((d : ℝ) - 1 - ((m + j : ℕ) : ℝ)) = ((b1 - j : ℕ) : ℝ) := by
      rw [Nat.cast_sub hj]; push_cast; linarith only [hdm]
    have h1 : D1 = (m : ℝ) + (b1 : ℝ) := by dsimp only [D1, b1, b]; exact_mod_cast (show d - 1 = m + (d - m - 1) by omega)
    have hsum : ((b1 - j : ℕ) : ℝ) + (j : ℝ) = (b1 : ℝ) := by exact_mod_cast (show b1 - j + j = b1 by omega)
    rw [hdj]; field_simp [ne_of_gt hD1_pos, ne_of_gt hb1_pos]
    have : ((d : ℝ) - 1 - (m : ℝ)) = (b1 : ℝ) := hdm
    rw [this]; push_cast; nlinarith only [h1, hsum]
  have hX0_gt_p : p < xVDef d m θ0 / D1 := div_lt_div_of_pos_right hx0_gt1 hD1_pos
  have hX0_le_top : xVDef d m θ0 / D1 ≤ xVDef d m θtop / D1 := by
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hD1_pos)
    unfold xVDef; have hdm : (0 : ℝ) ≤ (d : ℝ) - 1 - (m : ℝ) := by
      have : (m : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      rw [Nat.cast_sub (by omega : 1 ≤ d)] at this; push_cast at this; linarith
    nlinarith only [hθ0top, hdm]
  have hpR_le65 : pR ≤ 65536 := by unfold toR at hpR1; exact_mod_cast (show (pR : ℝ) ≤ 65536 by linarith only [hpR1])
  have hpL_le65 : pL ≤ 65536 := by
    have : toR pL ≤ 1 := le_trans hpL (le_trans hpR hpR1)
    unfold toR at this; exact_mod_cast (show (pL : ℝ) ≤ 65536 by linarith only [this])
  induction rem generalizing doT3 needSt with
  | zero =>
    intro k IB1_0 IB2_0 F_0 S_0 IB1 IB2 F S_sum hk hkb hIB1 hIB2 hF hS hres
    have hke : k = b1 := by omega
    subst hke; simp only [exactAllAux] at hres
    injection hres with h1 h2 h3 h4; subst h1; subst h2; subst h3; subst h4
    exact ⟨hIB1, hIB2, hF, hS⟩
  | succ rem ih =>
    intro k IB1_0 IB2_0 F_0 S_0 IB1 IB2 F S_sum hk hkb hIB1 hIB2 hF hS hres
    have hk_lt : k < b1 := by omega
    have hbmk_pos : 0 < Nat.sub b1 k := by change 0 < b1 - k; omega
    unfold exactAllAux at hres; simp only [fOEC_eq] at hres
    set bmk := Nat.sub b1 k
    have hbmk_eq : (bmk : ℝ) = ((b1 - k : ℕ) : ℝ) := rfl
    set Xk_lo := Nat.div (Nat.add (Nat.mul bmk X0_lo) (Nat.mul k 65536)) b1
    set Xkg := Nat.div (Nat.add (Nat.mul bmk gap_lo) (Nat.mul k (Nat.sub 65536 pR))) b1
    split at hres
    · cases hres
    · rename_i hdenB_ne
      set denB := fmulLo Xk_lo Xkg
      have hdenB_pos : 0 < denB := Nat.pos_of_ne_zero hdenB_ne
      have hXk_lo_le : toR Xk_lo ≤ Xk k := by
        rw [hXk_eq k (le_of_lt hk_lt)]
        have h1 := toR_div_floor_const (a := Nat.add (Nat.mul bmk X0_lo) (Nat.mul k 65536)) (c := b1) (by omega) (le_refl _)
        rw [toR_add, toR_mul_nat, toR_mul_nat, show toR 65536 = 1 by norm_num [toR]] at h1
        have h2 : ((bmk : ℝ) * toR X0_lo + (k : ℝ) * 1) / (b1 : ℝ) ≤ ((b1 - k : ℕ) : ℝ) / (b1 : ℝ) * (xVDef d m θ0 / D1) + (k : ℝ) / (b1 : ℝ) := by
          rw [hbmk_eq, add_div, mul_div_right_comm, mul_one]
          linarith only [mul_le_mul_of_nonneg_left (show toR X0_lo ≤ xVDef d m θ0 / D1 from hX0L) (div_nonneg (Nat.cast_nonneg (b1 - k)) (le_of_lt hb1_pos))]
        exact le_trans h1 h2
      have hXkg_le : toR Xkg ≤ Xk k - p := by
        rw [hXk_eq k (le_of_lt hk_lt)]
        have hsum : ((b1 - k : ℕ) : ℝ) / (b1 : ℝ) + (k : ℝ) / (b1 : ℝ) = 1 := by
          rw [← add_div, div_eq_one_iff_eq (ne_of_gt hb1_pos)]; exact_mod_cast (show b1 - k + k = b1 by omega)
        have hrew : ((b1 - k : ℕ) : ℝ) / (b1 : ℝ) * (xVDef d m θ0 / D1) + (k : ℝ) / (b1 : ℝ) - p =
            ((b1 - k : ℕ) : ℝ) / (b1 : ℝ) * (xVDef d m θ0 / D1 - p) + (k : ℝ) / (b1 : ℝ) * (1 - p) := by
          linear_combination p * hsum
        rw [hrew]
        have h1 := toR_div_floor_const (a := Nat.add (Nat.mul bmk gap_lo) (Nat.mul k (Nat.sub 65536 pR))) (c := b1) (by omega) (le_refl _)
        rw [toR_add, toR_mul_nat, toR_mul_nat, toR_sub_eq hpR_le65, show toR 65536 = 1 by norm_num [toR]] at h1
        have h2 : ((bmk : ℝ) * toR gap_lo + (k : ℝ) * (1 - toR pR)) / (b1 : ℝ) ≤
            ((b1 - k : ℕ) : ℝ) / (b1 : ℝ) * (xVDef d m θ0 / D1 - p) + (k : ℝ) / (b1 : ℝ) * (1 - p) := by
          rw [hbmk_eq, add_div, mul_div_right_comm, mul_div_right_comm]
          have ha := mul_le_mul_of_nonneg_left (show toR gap_lo ≤ xVDef d m θ0 / D1 - p from hgapL) (div_nonneg (Nat.cast_nonneg (b1 - k)) (le_of_lt hb1_pos))
          have hb := mul_le_mul_of_nonneg_left (show 1 - toR pR ≤ 1 - p by linarith only [hpR]) (div_nonneg (Nat.cast_nonneg k) (le_of_lt hb1_pos))
          linarith only [ha, hb]
        exact le_trans h1 h2
      have hdenB_le : toR denB ≤ Xk k * (Xk k - p) := fmulLo_sound hXk_lo_le hXkg_le
      set termB := mulDivHi bmk 4294967296 (Nat.mul b1sq denB)
      have htermB_ge : (D1 / (b1 : ℝ)) ^ 2 * (((b1 - k : ℕ) : ℝ) / (xVDef d (m + k) θ0 * (xVDef d (m + k) θ0 - 1))) ≤ toR termB := by
        have hrew : (D1 / (b1 : ℝ)) ^ 2 * (((b1 - k : ℕ) : ℝ) / (xVDef d (m + k) θ0 * (xVDef d (m + k) θ0 - 1))) =
            ((bmk : ℝ) / ((b1 : ℝ) ^ 2 * (Xk k * (Xk k - p)))) := by
          rw [hbmk_eq]; dsimp only [Xk, p]; field_simp [ne_of_gt hD1_pos, ne_of_gt hb1_pos]
        rw [hrew]
        have h1 : (bmk : ℝ) / ((b1 : ℝ) ^ 2 * (Xk k * (Xk k - p))) ≤ (bmk : ℝ) / ((b1 : ℝ) ^ 2 * toR denB) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg bmk) (mul_pos (sq_pos_of_pos hb1_pos) (toR_pos hdenB_pos))
            (mul_le_mul_of_nonneg_left hdenB_le (sq_nonneg _))
        have h2 : (bmk : ℝ) / ((b1 : ℝ) ^ 2 * toR denB) ≤ toR termB := by
          have hm := mulDivHi_ge bmk 4294967296 (Nat.mul b1sq denB) (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hdenB_pos)
          have hdiv := div_le_div_of_nonneg_right hm (by norm_num : (0 : ℝ) ≤ 65536)
          have hl : (bmk : ℝ) * (4294967296 : ℝ) / ((Nat.mul b1sq denB : ℕ) : ℝ) / 65536 = (bmk : ℝ) / ((b1 : ℝ) ^ 2 * toR denB) := by
            rw [nat_mul_eq]; unfold toR; dsimp only [b1sq]; push_cast
            field_simp [ne_of_gt hb1_pos, show (denB : ℝ) ≠ 0 by exact_mod_cast Nat.ne_of_gt hdenB_pos]
            ring
          exact hl ▸ hdiv
        exact le_trans h1 h2
      have hIB1' : (D1 / (b1 : ℝ)) ^ 2 * ∑ j ∈ Finset.Ico 1 (k + 1), ((b1 - j : ℕ) : ℝ) / (xVDef d (m + j) θ0 * (xVDef d (m + j) θ0 - 1)) ≤ toR (Nat.add IB1_0 termB) := by
        rw [Finset.sum_Ico_succ_top hk, mul_add, toR_add]; linarith only [hIB1, htermB_ge]
      have hIB2' : (D1 / (b1 : ℝ)) ^ 2 * ∑ j ∈ Finset.Ico 2 (k + 1), ((b1 - j : ℕ) : ℝ) / (xVDef d (m + j) θ0 * (xVDef d (m + j) θ0 - 1)) ≤
          toR (match Nat.beq k 1 with | true => IB2_0 | false => Nat.add IB2_0 termB) := by
        cases hkq : Nat.beq k 1
        · have hne : k ≠ 1 := fun h => by subst h; cases hkq
          have hk2 : 2 ≤ k := by omega
          rw [Finset.sum_Ico_succ_top hk2, mul_add, toR_add]; linarith only [hIB2, htermB_ge]
        · have hk1 : k = 1 := by simpa [Nat.beq_eq] using hkq
          subst hk1; simp only [Finset.Ico_self, Finset.sum_empty, mul_zero]; exact toR_nonneg IB2_0
      cases doT3
      · dsimp only at hres
        have ⟨h1, h2, _, _⟩ := ih false false (Nat.add k 1) (Nat.add IB1_0 termB) (match Nat.beq k 1 with | true => IB2_0 | false => Nat.add IB2_0 termB) F_0 S_0
          IB1 IB2 F S_sum (by change 1 ≤ k + 1; omega) (by change k + 1 + rem = b1; omega) hIB1' hIB2'
          (fun h => by cases h) (fun h _ _ => by cases h) hres
        exact ⟨h1, h2, (fun h => by cases h), (fun h _ _ => by cases h)⟩
      · dsimp only at hres
        set XWk_lo := Nat.div (Nat.add (Nat.mul bmk (Nat.add X0_lo (Nat.div t_top b))) (Nat.mul k 65536)) b1
        split at hres
        · cases hres
        · rename_i hdenT_ne
          set denT := fmulLo XWk_lo Xkg
          have hdenT_pos : 0 < denT := Nat.pos_of_ne_zero hdenT_ne
          have hXtop_lo : toR (Nat.add X0_lo (Nat.div t_top b)) ≤ xVDef d m θtop / D1 := by
            rw [toR_add]
            have h1 := toR_div_floor_const (a := t_top) (c := b) (by omega) (le_refl _)
            have h2 : toR t_top / (b : ℝ) = xVDef d m θtop / D1 - xVDef d m θ0 / D1 := by
              have ht' : (b : ℝ) * (xVDef d m θtop / D1 - xVDef d m θ0 / D1) = toR t_top := ht_top_eq
              rw [← ht']; field_simp [ne_of_gt hb_pos]
            linarith only [show toR X0_lo ≤ xVDef d m θ0 / D1 from hX0L, h1, h2]
          have hXWk_lo_le : toR XWk_lo ≤ XWk k := by
            rw [hXWk_eq k (le_of_lt hk_lt)]
            have h1 := toR_div_floor_const (a := Nat.add (Nat.mul bmk (Nat.add X0_lo (Nat.div t_top b))) (Nat.mul k 65536)) (c := b1) (by omega) (le_refl _)
            rw [toR_add, toR_mul_nat, toR_mul_nat, show toR 65536 = 1 by norm_num [toR]] at h1
            have h2 : ((bmk : ℝ) * toR (Nat.add X0_lo (Nat.div t_top b)) + (k : ℝ) * 1) / (b1 : ℝ) ≤
                ((b1 - k : ℕ) : ℝ) / (b1 : ℝ) * (xVDef d m θtop / D1) + (k : ℝ) / (b1 : ℝ) := by
              rw [hbmk_eq, add_div, mul_div_right_comm, mul_one]
              linarith only [mul_le_mul_of_nonneg_left hXtop_lo (div_nonneg (Nat.cast_nonneg (b1 - k)) (le_of_lt hb1_pos))]
            exact le_trans h1 h2
          have hdenT_le : toR denT ≤ XWk k * (Xk k - p) := fmulLo_sound hXWk_lo_le hXkg_le
          set d_hi := mulDivHi (Nat.mul bmk t_top) 65536 (Nat.mul bb1 denT)
          set F' := fdivHi (Nat.add d_hi F_0) (Nat.add 65536 (fmulLo pL d_hi))
          have hXkg_pos : 0 < Xkg := by
            by_contra h0; have h0' : Xkg = 0 := by omega
            exact hdenT_ne (by dsimp only [denT]; rw [h0']; simp [fmulLo, nat_div_eq])
          have hXk_gt_p : p < Xk k := by linarith only [toR_pos hXkg_pos, hXkg_le]
          have hXk_le_Wk : Xk k ≤ XWk k := by
            rw [hXk_eq k (le_of_lt hk_lt), hXWk_eq k (le_of_lt hk_lt)]
            linarith only [mul_le_mul_of_nonneg_left hX0_le_top (div_nonneg (Nat.cast_nonneg (b1 - k)) (le_of_lt hb1_pos))]
          have hF' : true = true → (1 - ∏ j ∈ Finset.Ico 1 (k + 1), (XWk j * (Xk j - p)) / (Xk j * (XWk j - p))) / p ≤ toR F' := fun _ => by
            set P_cur := ∏ j ∈ Finset.Ico 1 k, (XWk j * (Xk j - p)) / (Xk j * (XWk j - p))
            set dk : ℝ := (XWk k - Xk k) / (XWk k * (Xk k - p))
            have hXk_pos : 0 < Xk k := lt_trans hp_pos hXk_gt_p
            have hXWk_gt_p : p < XWk k := lt_of_lt_of_le hXk_gt_p hXk_le_Wk
            have hXWk_pos : 0 < XWk k := lt_trans hp_pos hXWk_gt_p
            have hdk_nn : 0 ≤ dk := div_nonneg (by linarith only [hXk_le_Wk]) (mul_nonneg (le_of_lt hXWk_pos) (by linarith only [hXk_gt_p]))
            have hfac_eq : (XWk k * (Xk k - p)) / (Xk k * (XWk k - p)) = 1 / (1 + p * dk) := by
              dsimp only [dk]
              have h1 : 1 + p * ((XWk k - Xk k) / (XWk k * (Xk k - p))) = (Xk k * (XWk k - p)) / (XWk k * (Xk k - p)) := by
                field_simp [ne_of_gt hXWk_pos, ne_of_gt (show 0 < Xk k - p by linarith only [hXk_gt_p])]; ring
              rw [h1, one_div_div]
            have hP_step : (1 - ∏ j ∈ Finset.Ico 1 (k + 1), (XWk j * (Xk j - p)) / (Xk j * (XWk j - p))) / p =
                (dk + (1 - P_cur) / p) / (1 + p * dk) := by
              rw [Finset.prod_Ico_succ_top hk, hfac_eq]
              have h1 : 0 < 1 + p * dk := by positivity
              field_simp [ne_of_gt hp_pos, ne_of_gt h1]; ring
            have hterm_bnds : ∀ j ∈ Finset.Ico 1 k, 0 ≤ (XWk j * (Xk j - p)) / (Xk j * (XWk j - p)) ∧
                (XWk j * (Xk j - p)) / (Xk j * (XWk j - p)) ≤ 1 := fun j hj => by
              simp only [Finset.mem_Ico] at hj
              have hjp : p < Xk j := by
                rw [hXk_eq j (by omega)]
                have hsum : ((b1 - j : ℕ) : ℝ) / (b1 : ℝ) + (j : ℝ) / (b1 : ℝ) = 1 := by
                  rw [← add_div, div_eq_one_iff_eq (ne_of_gt hb1_pos)]; exact_mod_cast (show b1 - j + j = b1 by omega)
                have hp1 : p < 1 := by
                  have h1d : (1 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < d - 1 by omega)
                  dsimp only [p, D1]; exact (div_lt_one hD1_pos).mpr h1d
                have hmul1 : ((b1 - j : ℕ) : ℝ) / (b1 : ℝ) * p ≤ ((b1 - j : ℕ) : ℝ) / (b1 : ℝ) * (xVDef d m θ0 / D1) :=
                  mul_le_mul_of_nonneg_left (le_of_lt hX0_gt_p) (div_nonneg (Nat.cast_nonneg _) (le_of_lt hb1_pos))
                have hmul2 : (j : ℝ) / (b1 : ℝ) * p < (j : ℝ) / (b1 : ℝ) * 1 :=
                  mul_lt_mul_of_pos_left hp1 (div_pos (Nat.cast_pos.mpr (by omega)) hb1_pos)
                have hp_eq : p = ((b1 - j : ℕ) : ℝ) / (b1 : ℝ) * p + (j : ℝ) / (b1 : ℝ) * p := by linear_combination -p * hsum
                linarith only [hmul1, hmul2, hp_eq]
              have hjle : Xk j ≤ XWk j := by
                rw [hXk_eq j (by omega), hXWk_eq j (by omega)]
                linarith only [mul_le_mul_of_nonneg_left hX0_le_top (div_nonneg (Nat.cast_nonneg (b1 - j)) (le_of_lt hb1_pos))]
              refine ⟨div_nonneg (mul_nonneg (le_of_lt (lt_trans hp_pos (lt_of_lt_of_le hjp hjle))) (by linarith only [hjp]))
                (mul_nonneg (le_of_lt (lt_trans hp_pos hjp)) (by linarith only [hjp, hjle])), ?_⟩
              rw [div_le_one (mul_pos (lt_trans hp_pos hjp) (by linarith only [hjp, hjle]))]
              nlinarith only [hp_pos, hjle]
            have hP_cur_le1 : P_cur ≤ 1 := Finset.prod_le_one (fun j hj => (hterm_bnds j hj).1) (fun j hj => (hterm_bnds j hj).2)
            have hP_cur_nn : 0 ≤ P_cur := Finset.prod_nonneg (fun j hj => (hterm_bnds j hj).1)
            have hdk_le : dk ≤ toR d_hi := by
              have hnum : XWk k - Xk k = ((bmk : ℝ) * toR t_top) / ((b : ℝ) * (b1 : ℝ)) := by
                have ht' : (b : ℝ) * (xVDef d m θtop / D1 - xVDef d m θ0 / D1) = toR t_top := ht_top_eq
                rw [hXWk_eq k (le_of_lt hk_lt), hXk_eq k (le_of_lt hk_lt), hbmk_eq, ← ht']
                field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos]; ring
              dsimp only [dk]; rw [hnum, div_div]
              have h1 : ((bmk : ℝ) * toR t_top) / (((b : ℝ) * (b1 : ℝ)) * (XWk k * (Xk k - p))) ≤
                  ((bmk : ℝ) * toR t_top) / (((b : ℝ) * (b1 : ℝ)) * toR denT) :=
                div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg bmk) (toR_nonneg t_top))
                  (mul_pos (mul_pos hb_pos hb1_pos) (toR_pos hdenT_pos))
                  (mul_le_mul_of_nonneg_left hdenT_le (mul_nonneg (le_of_lt hb_pos) (le_of_lt hb1_pos)))
              have h2 : ((bmk : ℝ) * toR t_top) / (((b : ℝ) * (b1 : ℝ)) * toR denT) ≤ toR d_hi := by
                have hm := mulDivHi_ge (Nat.mul bmk t_top) 65536 (Nat.mul bb1 denT)
                  (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hdenT_pos)
                have hdiv := div_le_div_of_nonneg_right hm (by norm_num : (0 : ℝ) ≤ 65536)
                have hl : ((Nat.mul bmk t_top : ℕ) : ℝ) * 65536 / ((Nat.mul bb1 denT : ℕ) : ℝ) / 65536 =
                    ((bmk : ℝ) * toR t_top) / (((b : ℝ) * (b1 : ℝ)) * toR denT) := by
                  rw [nat_mul_eq, nat_mul_eq]; unfold toR; dsimp only [bb1]; push_cast
                  field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos, show (denT : ℝ) ≠ 0 by exact_mod_cast Nat.ne_of_gt hdenT_pos]
                exact hl ▸ hdiv
              exact le_trans h1 h2
            rw [hP_step]
            have hstep := exact_T3_inv_step_le hp_pos (toR_nonneg pL) hpL
              (div_nonneg (by linarith only [hP_cur_le1]) (le_of_lt hp_pos))
              (by rw [mul_div_cancel₀ _ (ne_of_gt hp_pos)]; linarith only [hP_cur_nn])
              (hF rfl) hdk_nn hdk_le
            have hden_le : toR (Nat.add 65536 (fmulLo pL d_hi)) ≤ 1 + toR pL * toR d_hi := by
              rw [toR_add, show toR 65536 = 1 by norm_num [toR]]; linarith only [toR_fmulLo_le pL d_hi]
            have hnum_eq : toR d_hi + toR F_0 = toR (Nat.add d_hi F_0) := (toR_add d_hi F_0).symm
            have hfin := fdivHi_sound (add_nonneg (toR_nonneg d_hi) (toR_nonneg F_0)) (le_of_eq hnum_eq)
              hden_le (Nat.add_pos_left (by norm_num) _)
            exact le_trans hstep hfin
          cases needSt
          · dsimp only at hres
            exact ih true false (Nat.add k 1) (Nat.add IB1_0 termB) (match Nat.beq k 1 with | true => IB2_0 | false => Nat.add IB2_0 termB) F' S_0
              IB1 IB2 F S_sum (by change 1 ≤ k + 1; omega) (by change k + 1 + rem = b1; omega) hIB1' hIB2' hF'
              (fun _ h _ => by cases h) hres
          · dsimp only at hres
            set XWk_hi := Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul bmk XW_hi) (Nat.mul k 65536)) b1) 1) b1
            set XWkg_hi := Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul bmk (Nat.sub XW_hi pL)) (Nat.mul k (Nat.sub 65536 pL))) b1) 1) b1
            have hXWk_pos : 0 < XWk k := lt_trans hp_pos (lt_of_lt_of_le hXk_gt_p hXk_le_Wk)
            have hXWk_gt_p : 0 < XWk k - p := by linarith only [hXk_gt_p, hXk_le_Wk]
            cases hds : fmulHi XWk_hi XWkg_hi with
            | zero =>
              rw [hds] at hres
              have hS' : true = true → true = true → xVDef d m θtop / D1 ≤ toR XW_hi →
                  toR (Nat.add S_0 0) ≤ ∑ j ∈ Finset.Ico 1 (k + 1), ((b1 - j : ℕ) : ℝ) / ((b : ℝ) * (b1 : ℝ) * XWk j * (XWk j - p)) := fun _ _ hXWhi => by
                rw [Finset.sum_Ico_succ_top hk, toR_add, toR_zero, add_zero]
                have hprev := hS rfl rfl hXWhi
                have hnn : 0 ≤ ((b1 - k : ℕ) : ℝ) / ((b : ℝ) * (b1 : ℝ) * XWk k * (XWk k - p)) :=
                  div_nonneg (Nat.cast_nonneg _) (by positivity)
                linarith only [hprev, hnn]
              exact ih true true (Nat.add k 1) (Nat.add IB1_0 termB) (match Nat.beq k 1 with | true => IB2_0 | false => Nat.add IB2_0 termB) F' (Nat.add S_0 0)
                IB1 IB2 F S_sum (by change 1 ≤ k + 1; omega) (by change k + 1 + rem = b1; omega) hIB1' hIB2' hF' hS' hres
            | succ ds' =>
              have hdss : fmulHi XWk_hi XWkg_hi = Nat.succ ds' := hds
              rw [hdss] at hres
              let ds_hi := Nat.succ ds'
              have hds_pos : 0 < ds_hi := Nat.succ_pos ds'
              let tSt := Nat.div (Nat.mul bmk 4294967296) (Nat.mul bb1 ds_hi)
              have hS' : true = true → true = true → xVDef d m θtop / D1 ≤ toR XW_hi →
                  toR (Nat.add S_0 tSt) ≤ ∑ j ∈ Finset.Ico 1 (k + 1), ((b1 - j : ℕ) : ℝ) / ((b : ℝ) * (b1 : ℝ) * XWk j * (XWk j - p)) := fun _ _ hXWhi => by
                have hpL_le_top : pL ≤ XW_hi := by
                  have : toR pL ≤ toR XW_hi := le_trans hpL (le_trans (le_of_lt hX0_gt_p) (le_trans hX0_le_top hXWhi))
                  unfold toR at this; exact_mod_cast (show (pL : ℝ) ≤ (XW_hi : ℝ) by linarith only [this])
                rw [Finset.sum_Ico_succ_top hk, toR_add]
                have hprev := hS rfl rfl hXWhi
                have htSt_le : toR tSt ≤ ((b1 - k : ℕ) : ℝ) / ((b : ℝ) * (b1 : ℝ) * XWk k * (XWk k - p)) := by
                  have hXWk_hi_ge : XWk k ≤ toR XWk_hi := by
                    rw [hXWk_eq k (le_of_lt hk_lt)]
                    have h1 := toR_div_ceil_const' (a := Nat.add (Nat.mul bmk XW_hi) (Nat.mul k 65536)) (c := b1) (by omega)
                      (show ((b1 - k : ℕ) : ℝ) * (xVDef d m θtop / D1) + (k : ℝ) ≤ toR (Nat.add (Nat.mul bmk XW_hi) (Nat.mul k 65536)) by
                        rw [toR_add, toR_mul_nat, toR_mul_nat, hbmk_eq, show toR 65536 = 1 by norm_num [toR]]
                        linarith only [mul_le_mul_of_nonneg_left (show xVDef d m θtop / D1 ≤ toR XW_hi from hXWhi) (Nat.cast_nonneg (b1 - k))])
                    rw [add_div, mul_div_right_comm] at h1; exact h1
                  have hXWkg_hi_ge : XWk k - p ≤ toR XWkg_hi := by
                    rw [hXWk_eq k (le_of_lt hk_lt)]
                    have hsum : ((b1 - k : ℕ) : ℝ) / (b1 : ℝ) + (k : ℝ) / (b1 : ℝ) = 1 := by
                      rw [← add_div, div_eq_one_iff_eq (ne_of_gt hb1_pos)]; exact_mod_cast (show b1 - k + k = b1 by omega)
                    have hrew : ((b1 - k : ℕ) : ℝ) / (b1 : ℝ) * (xVDef d m θtop / D1) + (k : ℝ) / (b1 : ℝ) - p =
                        ((b1 - k : ℕ) : ℝ) / (b1 : ℝ) * (xVDef d m θtop / D1 - p) + (k : ℝ) / (b1 : ℝ) * (1 - p) := by
                      linear_combination p * hsum
                    rw [hrew]
                    have h1 := toR_div_ceil_const' (a := Nat.add (Nat.mul bmk (Nat.sub XW_hi pL)) (Nat.mul k (Nat.sub 65536 pL))) (c := b1) (by omega)
                      (show ((b1 - k : ℕ) : ℝ) * (xVDef d m θtop / D1 - p) + (k : ℝ) * (1 - p) ≤
                          toR (Nat.add (Nat.mul bmk (Nat.sub XW_hi pL)) (Nat.mul k (Nat.sub 65536 pL))) by
                        rw [toR_add, toR_mul_nat, toR_mul_nat, hbmk_eq, toR_sub_eq hpL_le_top, toR_sub_eq hpL_le65, show toR 65536 = 1 by norm_num [toR]]
                        have ha := mul_le_mul_of_nonneg_left (show xVDef d m θtop / D1 - p ≤ toR XW_hi - toR pL by linarith only [show xVDef d m θtop / D1 ≤ toR XW_hi from hXWhi, show toR pL ≤ p from hpL]) (Nat.cast_nonneg (b1 - k))
                        have hb := mul_le_mul_of_nonneg_left (show 1 - p ≤ 1 - toR pL by linarith only [show toR pL ≤ p from hpL]) (Nat.cast_nonneg k)
                        linarith only [ha, hb])
                    rw [add_div, mul_div_right_comm, mul_div_right_comm] at h1; exact h1
                  have hds_ge : XWk k * (XWk k - p) ≤ toR ds_hi := by
                    have h := fmulHi_sound (le_of_lt hXWk_pos) hXWk_hi_ge (le_of_lt hXWk_gt_p) hXWkg_hi_ge
                    rw [hdss] at h; exact h
                  have h1 : toR tSt ≤ (bmk : ℝ) / ((b : ℝ) * (b1 : ℝ) * toR ds_hi) := by
                    have hd := nat_div_le_real (Nat.mul bmk 4294967296) (Nat.mul bb1 ds_hi)
                      (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hds_pos)
                    have hdiv := div_le_div_of_nonneg_right hd (by norm_num : (0 : ℝ) ≤ 65536)
                    have hr : ((Nat.mul bmk 4294967296 : ℕ) : ℝ) / ((Nat.mul bb1 ds_hi : ℕ) : ℝ) / 65536 =
                        (bmk : ℝ) / ((b : ℝ) * (b1 : ℝ) * toR ds_hi) := by
                      rw [nat_mul_eq, nat_mul_eq]; unfold toR; dsimp only [bb1]; push_cast
                      have hds_r : (0 : ℝ) < (ds_hi : ℝ) := Nat.cast_pos.mpr hds_pos
                      rw [div_div, div_eq_div_iff (ne_of_gt (by positivity)) (ne_of_gt (by positivity))]
                      ring
                    exact hr ▸ hdiv
                  have h2 : (bmk : ℝ) / ((b : ℝ) * (b1 : ℝ) * toR ds_hi) ≤
                      ((b1 - k : ℕ) : ℝ) / ((b : ℝ) * (b1 : ℝ) * XWk k * (XWk k - p)) := by
                    rw [hbmk_eq, mul_assoc ((b : ℝ) * (b1 : ℝ)) (XWk k) (XWk k - p)]
                    exact div_le_div_of_nonneg_left (Nat.cast_nonneg (b1 - k)) (by positivity)
                      (mul_le_mul_of_nonneg_left hds_ge (by positivity))
                  exact le_trans h1 h2
                linarith only [hprev, htSt_le]
              exact ih true true (Nat.add k 1) (Nat.add IB1_0 termB) (match Nat.beq k 1 with | true => IB2_0 | false => Nat.add IB2_0 termB) F' (Nat.add S_0 tSt)
                IB1 IB2 F S_sum (by change 1 ≤ k + 1; omega) (by change k + 1 + rem = b1; omega) hIB1' hIB2' hF' hS' hres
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
private lemma sum_Ico_shift_m (d m k : ℕ) (f : ℕ → ℝ) (hmd : m + k ≤ d - 1) :
    ∑ j ∈ Finset.Ico k (d - 1 - m), f (m + j) = ∑ j ∈ Finset.Ico (m + k) (d - 1), f j := by
  refine Finset.sum_bij (fun j _ => m + j) ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
  · intro j1 _ j2 _ h; omega
  · intro j hj; simp only [Finset.mem_Ico] at hj; exact ⟨j - m, by simp only [Finset.mem_Ico]; omega, by omega⟩
  · intro j _; rfl
private lemma prod_Ico_shift_m (d m : ℕ) (f : ℕ → ℝ) (hmd : m + 1 ≤ d - 1) :
    ∏ j ∈ Finset.Ico 1 (d - 1 - m), f (m + j) = ∏ j ∈ Finset.Ico (m + 1) (d - 1), f j := by
  refine Finset.prod_bij (fun j _ => m + j) ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
  · intro j1 _ j2 _ h; omega
  · intro j hj; simp only [Finset.mem_Ico] at hj; exact ⟨j - m, by simp only [Finset.mem_Ico]; omega, by omega⟩
  · intro j _; rfl
set_option maxHeartbeats 800000 in
private lemma exact_st_tangent_bound (P : H4Prm) {c : ℕ}
    (hc_b : c ≤ P.d - P.m) (hc_dm1 : c ≤ P.d - 1) (hc_e : c ≤ P.e)
    {pR xL t_top r0A_lo r0A_hi XW_hi F S_sum : Nat}
    (hpR : P.p ≤ toR pR) (hxL : toR xL ≤ P.X0)
    (hr0A_lo : toR r0A_lo ≤ P.r0 / P.A0) (hr0A_hi : P.r0 / P.A0 ≤ toR r0A_hi)
    (ht_le : (1 - P.p) * dmuD P c ≤ toR t_top)
    (hXtop_le1 : P.X0 + toR t_top / P.b ≤ 1)
    (hXW_hi : P.X0 + toR t_top / P.b ≤ toR XW_hi)
    (hF_ge : let θ0 := thDef P.d P.m P.r1 P.r0 P.e
             let θtop := θ0 + toR t_top * P.dm1 / (P.b * P.b1)
             let P1_top := ∏ j ∈ Finset.Ico (P.m + 1) (P.d - 1),
               xVDef P.d j θtop * (xVDef P.d j θ0 - 1) / (xVDef P.d j θ0 * (xVDef P.d j θtop - 1))
             (1 - P1_top) / P.p ≤ toR F)
    (hS_le : let θ0 := thDef P.d P.m P.r1 P.r0 P.e
             let θtop := θ0 + toR t_top * P.dm1 / (P.b * P.b1)
             toR S_sum ≤ ∑ k ∈ Finset.Ico 1 (P.d - P.m - 1),
               ((P.d - P.m - 1 - k : ℕ) : ℝ) / (P.b * P.b1 * (xVDef P.d (P.m + k) θtop / P.dm1) * (xVDef P.d (P.m + k) θtop / P.dm1 - P.p))) :
    let θ0 := thDef P.d P.m P.r1 P.r0 P.e
    let θW := thDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c)
    let P1 := ∏ j ∈ Finset.Ico (P.m + 1) (P.d - 1),
      xVDef P.d j (max θ0 θW) * (xVDef P.d j θ0 - 1) / (xVDef P.d j θ0 * (xVDef P.d j (max θ0 θW) - 1))
    let T3 := (P.r0 / P.A0) * (max P.X0 (xVDef P.d P.m θW / P.dm1) * (1 - P1) / P.p)
    let t3 := fmulHi (fmulHi r0A_hi XW_hi) F
    let XW_lo := nmin 65536 (Nat.add xL (Nat.div t_top (P.d - P.m)))
    let st := fmulLo (fmulLo r0A_lo XW_lo) (fmulLo (Nat.sub 65536 (fmulHi pR F)) S_sum)
    T3 ≤ toR t3 - toR st * (toR t_top - (1 - P.p) * dmuD P c) := by
  have hB := P.basics; have hX := P.x0_identities; have hS := P.step_facts hc_b hc_dm1 hc_e
  have hb0 : 0 < P.b := by linarith only [hB.1]
  have hb10 : 0 < P.b1 := by dsimp only [H4Prm.b1]; linarith [hB.1]
  have hdm10 := hB.2.2.2.1; have hA0 := hB.2.2.2.2.1
  have hr0 : (0 : ℝ) < (P.r0 : ℝ) := Nat.cast_pos.mpr P.hr0
  have hp0 : 0 < P.p := div_pos one_pos hdm10
  have hx0_gt1 := hX.2.2.2.2.2.2.2.2.1; have hX0_lt1 := hX.2.2.2.2.2.2.2.2.2.1
  set θ0 := thDef P.d P.m P.r1 P.r0 P.e
  set θW := thDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c)
  set θM := max θ0 θW
  set θtop := θ0 + toR t_top * P.dm1 / (P.b * P.b1)
  have hθ0M : θ0 ≤ θM := le_max_left _ _
  have hXW_top_eq : xVDef P.d P.m θtop / P.dm1 = P.X0 + toR t_top / P.b := by
    have hb1_eq : (P.d : ℝ) - 1 - (P.m : ℝ) = P.b1 := by
      dsimp only [H4Prm.b1, H4Prm.b]; rw [Nat.cast_sub (by have := P.hmd; omega)]; ring
    dsimp only [H4Prm.X0, xVDef, θtop]; rw [hb1_eq]
    field_simp [ne_of_gt hdm10, ne_of_gt hb0, ne_of_gt hb10]; ring
  have hXWM_eq : xVDef P.d P.m θM / P.dm1 = max P.X0 (xVDef P.d P.m θW / P.dm1) := by
    have hb1_eq : (P.d : ℝ) - 1 - (P.m : ℝ) = P.b1 := by
      dsimp only [H4Prm.b1, H4Prm.b]; rw [Nat.cast_sub (by have := P.hmd; omega)]; ring
    dsimp only [H4Prm.X0, xVDef, θM]; rw [hb1_eq]
    rcases le_total θ0 θW with h | h
    · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right (by nlinarith only [h, hb10]) (le_of_lt hdm10))]
    · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right (by nlinarith only [h, hb10]) (le_of_lt hdm10))]
  have hθM_le_top : θM ≤ θtop := by
    have h1 := hS.2.2.2.2.1
    have h2 : P.b * (xVDef P.d P.m θM / P.dm1 - P.X0) ≤ P.b * (xVDef P.d P.m θtop / P.dm1 - P.X0) := by
      rw [hXW_top_eq]; have : P.b * (P.X0 + toR t_top / P.b - P.X0) = toR t_top := by field_simp [ne_of_gt hb0]; ring
      linarith
    have hb1_eq : (P.d : ℝ) - 1 - (P.m : ℝ) = P.b1 := by
      dsimp only [H4Prm.b1, H4Prm.b]; rw [Nat.cast_sub (by have := P.hmd; omega)]; ring
    have h3 : xVDef P.d P.m θM ≤ xVDef P.d P.m θtop := by
      have := (mul_le_mul_iff_of_pos_left hb0).mp h2
      exact (div_le_div_iff_of_pos_right hdm10).mp (by linarith)
    unfold xVDef at h3; rw [hb1_eq] at h3; nlinarith only [h3, hb10]
  have hXWM_le_top : xVDef P.d P.m θM / P.dm1 ≤ xVDef P.d P.m θtop / P.dm1 := by
    have hb1_eq : (P.d : ℝ) - 1 - (P.m : ℝ) = P.b1 := by
      dsimp only [H4Prm.b1, H4Prm.b]; rw [Nat.cast_sub (by have := P.hmd; omega)]; ring
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hdm10)
    unfold xVDef; rw [hb1_eq]; nlinarith only [hθM_le_top, hb10]
  set P1M := ∏ j ∈ Finset.Ico (P.m + 1) (P.d - 1),
    xVDef P.d j θM * (xVDef P.d j θ0 - 1) / (xVDef P.d j θ0 * (xVDef P.d j θM - 1))
  set P1_top := ∏ j ∈ Finset.Ico (P.m + 1) (P.d - 1),
    xVDef P.d j θtop * (xVDef P.d j θ0 - 1) / (xVDef P.d j θ0 * (xVDef P.d j θtop - 1))
  set b1N := P.d - P.m - 1
  have hb1N_eq : (b1N : ℝ) = P.b1 := by dsimp only [b1N, H4Prm.b1, H4Prm.b]; rw [Nat.cast_sub (by have := P.hmd; omega), Nat.cast_one]
  set Xk : ℕ → ℝ := fun k => xVDef P.d (P.m + k) θ0 / P.dm1
  set XWk : ℕ → ℝ := fun k => xVDef P.d (P.m + k) θM / P.dm1
  set XWtk : ℕ → ℝ := fun k => xVDef P.d (P.m + k) θtop / P.dm1
  have hlin : ∀ θ k, k ≤ b1N → xVDef P.d (P.m + k) θ / P.dm1 =
      xVDef P.d P.m θ / P.dm1 + (k : ℝ) / P.b1 * (1 - xVDef P.d P.m θ / P.dm1) := fun θ k hk => by
    unfold xVDef
    have hdm : P.dm1 = (P.m : ℝ) + P.b1 := by
      dsimp only [H4Prm.dm1, H4Prm.b1, H4Prm.b]
      rw [Nat.cast_sub (by have := P.hd; omega), Nat.cast_sub (by have := P.hmd; omega), Nat.cast_one]; ring
    have hd_eq : (P.d : ℝ) = (P.m : ℝ) + P.b1 + 1 := by
      have : P.dm1 = (P.d : ℝ) - 1 := by dsimp only [H4Prm.dm1]; rw [Nat.cast_sub (by have := P.hd; omega), Nat.cast_one]
      linarith
    push_cast; field_simp [ne_of_gt hdm10, ne_of_gt hb10]; rw [hdm, hd_eq]; ring
  have hP_rew : ∀ θ, ∏ j ∈ Finset.Ico (P.m + 1) (P.d - 1),
      xVDef P.d j θ * (xVDef P.d j θ0 - 1) / (xVDef P.d j θ0 * (xVDef P.d j θ - 1)) =
      ∏ k ∈ Finset.Ico 1 b1N,
        (xVDef P.d (P.m + k) θ / P.dm1 * (Xk k - P.p)) / (Xk k * (xVDef P.d (P.m + k) θ / P.dm1 - P.p)) := fun θ => by
    have hb1m : P.d - 1 - P.m = b1N := by dsimp only [b1N]; have := P.hmd; omega
    rw [← hb1m, ← prod_Ico_shift_m P.d P.m _ (by have := P.hmd; omega)]
    refine Finset.prod_congr rfl fun k _ => ?_
    dsimp only [Xk, H4Prm.p]; field_simp [ne_of_gt hdm10]
  have hpX0 : P.p < P.X0 := div_lt_div_of_pos_right hx0_gt1 hdm10
  have htan := P1_ratio_tangent (Finset.Ico 1 b1N) hp0 Xk XWk XWtk
    (fun k hk => by
      simp only [Finset.mem_Ico] at hk; dsimp only [Xk]; rw [hlin θ0 k (by omega)]
      have : 0 ≤ (k : ℝ) / P.b1 * (1 - P.X0) := mul_nonneg (div_nonneg (Nat.cast_nonneg k) (le_of_lt hb10)) (by linarith)
      dsimp only [H4Prm.X0] at this ⊢; linarith)
    (fun k hk => by
      simp only [Finset.mem_Ico] at hk; dsimp only [Xk, XWk]; rw [hlin θ0 k (by omega), hlin θM k (by omega)]
      have hk1 : (k : ℝ) / P.b1 ≤ 1 := (div_le_one hb10).mpr (by rw [← hb1N_eq]; exact_mod_cast (show k ≤ b1N by omega))
      have hX0M : xVDef P.d P.m θ0 / P.dm1 ≤ xVDef P.d P.m θM / P.dm1 := by
        rw [hXWM_eq]; exact le_max_left _ _
      nlinarith only [hk1, hX0M])
    (fun k hk => by
      simp only [Finset.mem_Ico] at hk; dsimp only [XWk, XWtk]; rw [hlin θM k (by omega), hlin θtop k (by omega)]
      have hk1 : (k : ℝ) / P.b1 ≤ 1 := (div_le_one hb10).mpr (by rw [← hb1N_eq]; exact_mod_cast (show k ≤ b1N by omega))
      nlinarith only [hk1, hXWM_le_top])
  rw [← hP_rew θM, ← hP_rew θtop] at htan
  have hsum_eq : ∑ k ∈ Finset.Ico 1 b1N, (XWtk k - XWk k) / (XWtk k * (XWtk k - P.p)) =
      (toR t_top - (1 - P.p) * dmuD P c) *
        ∑ k ∈ Finset.Ico 1 b1N, ((b1N - k : ℕ) : ℝ) / (P.b * P.b1 * XWtk k * (XWtk k - P.p)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Ico] at hk
    have hdk : XWtk k - XWk k = ((b1N - k : ℕ) : ℝ) / P.b1 * (xVDef P.d P.m θtop / P.dm1 - xVDef P.d P.m θM / P.dm1) := by
      dsimp only [XWtk, XWk]; rw [hlin θtop k (by omega), hlin θM k (by omega)]
      rw [Nat.cast_sub (by omega), hb1N_eq]; field_simp [ne_of_gt hb10]; ring
    have hdt : xVDef P.d P.m θtop / P.dm1 - xVDef P.d P.m θM / P.dm1 = (toR t_top - (1 - P.p) * dmuD P c) / P.b := by
      have h1 := hS.2.2.2.2.1
      rw [hXW_top_eq]
      have : P.b * (P.X0 + toR t_top / P.b - xVDef P.d P.m θM / P.dm1) = toR t_top - (1 - P.p) * dmuD P c := by
        have : P.b * (P.X0 + toR t_top / P.b - P.X0) = toR t_top := by field_simp [ne_of_gt hb0]; ring
        linarith
      exact (eq_div_iff (ne_of_gt hb0)).mpr (by linarith)
    rw [hdk, hdt, div_mul_div_comm, div_div, mul_div_assoc']; congr 1 <;> ring
  rw [hsum_eq] at htan
  have htan' : P1_top * P.p * ((toR t_top - (1 - P.p) * dmuD P c) *
      ∑ k ∈ Finset.Ico 1 b1N, ((b1N - k : ℕ) : ℝ) / (P.b * P.b1 * XWtk k * (XWtk k - P.p))) ≤ P1M - P1_top := by
    have hm := mul_le_mul_of_nonneg_left htan (le_of_lt hp0)
    have h1 : P.p * ((1 - P1M) / P.p) = 1 - P1M := mul_div_cancel₀ _ (ne_of_gt hp0)
    have h2 : P.p * ((1 - P1_top) / P.p - P1_top * ((toR t_top - (1 - P.p) * dmuD P c) *
        ∑ k ∈ Finset.Ico 1 b1N, ((b1N - k : ℕ) : ℝ) / (P.b * P.b1 * XWtk k * (XWtk k - P.p)))) =
        (1 - P1_top) - P1_top * P.p * ((toR t_top - (1 - P.p) * dmuD P c) *
          ∑ k ∈ Finset.Ico 1 b1N, ((b1N - k : ℕ) : ℝ) / (P.b * P.b1 * XWtk k * (XWtk k - P.p))) := by
      rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt hp0)]; ring
    linarith only [hm, h1, h2]
  have hP1M_le1 : P1M ≤ 1 := by
    have h1 := (T3_t3m0_bound P hc_b hc_dm1 hc_e).1
    have hXWM_pos : 0 < max P.X0 (xVDef P.d P.m θW / P.dm1) := lt_of_lt_of_le (lt_trans hp0 hpX0) (le_max_left _ _)
    have hr0A_pos : 0 < P.r0 / P.A0 := div_pos hr0 hA0
    have : 0 ≤ (1 - P1M) := by
      by_contra hneg; push Not at hneg
      have : (P.r0 / P.A0) * (max P.X0 (xVDef P.d P.m θW / P.dm1) * (1 - P1M) / P.p) < 0 := by
        exact mul_neg_of_pos_of_neg hr0A_pos (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hXWM_pos hneg) hp0)
      linarith only [h1, this]
    linarith only [this]
  have hP1_top_nn : 0 ≤ P1_top := by
    refine Finset.prod_nonneg fun j hj => ?_
    simp only [Finset.mem_Ico] at hj
    have hxj0 : 1 < xVDef P.d j θ0 := lt_of_lt_of_le hx0_gt1 (by
      unfold xVDef; have hmj : (P.m : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (by omega); nlinarith only [hmj, hX.2.2.2.2.2.2.2.2.2.2.1])
    have hxj_le : xVDef P.d j θ0 ≤ xVDef P.d j θtop := by
      unfold xVDef
      have h1 : (0 : ℝ) ≤ (P.d : ℝ) - 1 - (j : ℝ) := by
        have : (j : ℝ) ≤ ((P.d - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        rw [Nat.cast_sub (by have := P.hd; omega), Nat.cast_one] at this; linarith only [this]
      nlinarith only [h1, hθ0M, hθM_le_top]
    exact div_nonneg (mul_nonneg (by linarith only [hxj0, hxj_le]) (by linarith only [hxj0])) (mul_nonneg (by linarith only [hxj0]) (by linarith only [hxj0, hxj_le]))
  have hXW_top_pos : 0 < xVDef P.d P.m θtop / P.dm1 := by rw [hXW_top_eq]; linarith only [hp0, hpX0, div_nonneg (toR_nonneg t_top) (le_of_lt hb0)]
  have hT3_top_le : (P.r0 / P.A0) * (xVDef P.d P.m θtop / P.dm1 * (1 - P1_top) / P.p) ≤
      toR (fmulHi (fmulHi r0A_hi XW_hi) F) := by
    have h1 : (P.r0 / P.A0) * (xVDef P.d P.m θtop / P.dm1) ≤ toR (fmulHi r0A_hi XW_hi) :=
      fmulHi_s (div_nonneg (le_of_lt hr0) (le_of_lt hA0)) (le_of_lt hXW_top_pos) hr0A_hi (by rw [hXW_top_eq]; exact hXW_hi)
    have hF_nn : 0 ≤ (1 - P1_top) / P.p := by
      have : P1_top ≤ P1M := by
        have hsum_nn : 0 ≤ ∑ k ∈ Finset.Ico 1 b1N, ((b1N - k : ℕ) : ℝ) / (P.b * P.b1 * XWtk k * (XWtk k - P.p)) := by
          refine Finset.sum_nonneg fun k hk => ?_
          simp only [Finset.mem_Ico] at hk
          have h1 : P.p < XWtk k := by
            dsimp only [XWtk]; rw [hlin θtop k (by omega)]
            have hterm : 0 ≤ (k : ℝ) / P.b1 * (1 - xVDef P.d P.m θtop / P.dm1) :=
              mul_nonneg (div_nonneg (Nat.cast_nonneg k) (le_of_lt hb10)) (by rw [hXW_top_eq]; linarith only [hXtop_le1])
            linarith only [hpX0, hXW_top_eq, hterm, div_nonneg (toR_nonneg t_top) (le_of_lt hb0)]
          exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hb0) (le_of_lt hb10)) (le_of_lt (lt_trans hp0 h1))) (by linarith only [h1]))
        have hprod_nn : 0 ≤ P1_top * P.p * ((toR t_top - (1 - P.p) * dmuD P c) *
            ∑ k ∈ Finset.Ico 1 b1N, ((b1N - k : ℕ) : ℝ) / (P.b * P.b1 * XWtk k * (XWtk k - P.p))) :=
          mul_nonneg (mul_nonneg hP1_top_nn (le_of_lt hp0)) (mul_nonneg (by linarith only [ht_le]) hsum_nn)
        linarith only [htan', hprod_nn]
      exact div_nonneg (by linarith only [this, hP1M_le1]) (le_of_lt hp0)
    have h2 := fmulHi_s (mul_nonneg (div_nonneg (le_of_lt hr0) (le_of_lt hA0)) (le_of_lt hXW_top_pos)) hF_nn h1 hF_ge
    linarith only [h2, show (P.r0 / P.A0) * (xVDef P.d P.m θtop / P.dm1 * (1 - P1_top) / P.p) =
      (P.r0 / P.A0) * (xVDef P.d P.m θtop / P.dm1) * ((1 - P1_top) / P.p) by ring]
  have hXW_lo_le : toR (nmin 65536 (Nat.add xL (Nat.div t_top (P.d - P.m)))) ≤ xVDef P.d P.m θtop / P.dm1 := by
    rw [toR_nmin, hXW_top_eq]
    refine le_trans (min_le_right _ _) ?_
    rw [toR_add]
    have hdiv : toR (Nat.div t_top (P.d - P.m)) ≤ toR t_top / P.b := by
      unfold toR H4Prm.b
      have hnat : ((Nat.div t_top (P.d - P.m) : ℕ) : ℝ) * ((P.d - P.m : ℕ) : ℝ) ≤ (t_top : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self t_top (P.d - P.m)
      rw [div_div, div_le_div_iff₀ (by norm_num) (mul_pos (by norm_num) hb0)]; linarith
    linarith
  have hP1_lo_le : toR (Nat.sub 65536 (fmulHi pR F)) ≤ P1_top := by
    by_cases hle : fmulHi pR F ≤ 65536
    · rw [toR_sub_eq hle, show toR 65536 = 1 by norm_num [toR]]
      have h1 : 1 - P1_top ≤ P.p * toR F := by
        have := mul_le_mul_of_nonneg_left hF_ge (le_of_lt hp0)
        rw [mul_div_cancel₀ _ (ne_of_gt hp0)] at this; exact this
      have h2 : P.p * toR F ≤ toR (fmulHi pR F) := fmulHi_s (le_of_lt hp0) (toR_nonneg F) hpR (le_refl _)
      linarith
    · push Not at hle
      have hz : Nat.sub 65536 (fmulHi pR F) = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [hz, show toR 0 = 0 by norm_num [toR]]; exact hP1_top_nn
  have hst_le : toR (fmulLo (fmulLo r0A_lo (nmin 65536 (Nat.add xL (Nat.div t_top (P.d - P.m)))))
        (fmulLo (Nat.sub 65536 (fmulHi pR F)) S_sum)) ≤
      (P.r0 / P.A0) * (xVDef P.d P.m θtop / P.dm1) * P1_top *
        ∑ k ∈ Finset.Ico 1 b1N, ((b1N - k : ℕ) : ℝ) / (P.b * P.b1 * XWtk k * (XWtk k - P.p)) := by
    have h1 := fmulLo_sound hr0A_lo hXW_lo_le
    have h2 := fmulLo_sound hP1_lo_le hS_le
    have h3 := fmulLo_sound h1 h2
    rw [← mul_assoc] at h3; exact h3
  have hdiff_ge : (P.r0 / P.A0) * (xVDef P.d P.m θtop / P.dm1) * P1_top *
        (∑ k ∈ Finset.Ico 1 b1N, ((b1N - k : ℕ) : ℝ) / (P.b * P.b1 * XWtk k * (XWtk k - P.p))) *
        (toR t_top - (1 - P.p) * dmuD P c) ≤
      (P.r0 / P.A0) * (xVDef P.d P.m θtop / P.dm1 * (1 - P1_top) / P.p) -
      (P.r0 / P.A0) * (max P.X0 (xVDef P.d P.m θW / P.dm1) * (1 - P1M) / P.p) := by
    rw [← hXWM_eq]
    have hstep1 : xVDef P.d P.m θM / P.dm1 * (1 - P1M) ≤ xVDef P.d P.m θtop / P.dm1 * (1 - P1M) :=
      mul_le_mul_of_nonneg_right hXWM_le_top (by linarith)
    have hstep2 : (P.r0 / P.A0) * (xVDef P.d P.m θtop / P.dm1 * (P1M - P1_top) / P.p) ≤
        (P.r0 / P.A0) * (xVDef P.d P.m θtop / P.dm1 * (1 - P1_top) / P.p) -
        (P.r0 / P.A0) * (xVDef P.d P.m θM / P.dm1 * (1 - P1M) / P.p) := by
      have hdiv := div_le_div_of_nonneg_right hstep1 (le_of_lt hp0)
      have hr0A_nn : 0 ≤ P.r0 / P.A0 := div_nonneg (le_of_lt hr0) (le_of_lt hA0)
      have := mul_le_mul_of_nonneg_left hdiv hr0A_nn
      have hrew : (P.r0 / P.A0) * (xVDef P.d P.m θtop / P.dm1 * (P1M - P1_top) / P.p) =
          (P.r0 / P.A0) * (xVDef P.d P.m θtop / P.dm1 * (1 - P1_top) / P.p) -
          (P.r0 / P.A0) * (xVDef P.d P.m θtop / P.dm1 * (1 - P1M) / P.p) := by ring
      linarith
    have hstep3 : (P.r0 / P.A0) * (xVDef P.d P.m θtop / P.dm1) * P1_top *
          (∑ k ∈ Finset.Ico 1 b1N, ((b1N - k : ℕ) : ℝ) / (P.b * P.b1 * XWtk k * (XWtk k - P.p))) *
          (toR t_top - (1 - P.p) * dmuD P c) ≤
        (P.r0 / P.A0) * (xVDef P.d P.m θtop / P.dm1 * (P1M - P1_top) / P.p) := by
      have hmul := mul_le_mul_of_nonneg_left htan' (show 0 ≤ (P.r0 / P.A0) * (xVDef P.d P.m θtop / P.dm1) / P.p by positivity)
      have hrew1 : (P.r0 / P.A0) * (xVDef P.d P.m θtop / P.dm1) / P.p * (P1M - P1_top) =
          (P.r0 / P.A0) * (xVDef P.d P.m θtop / P.dm1 * (P1M - P1_top) / P.p) := by ring
      have hrew2 : (P.r0 / P.A0) * (xVDef P.d P.m θtop / P.dm1) / P.p *
          (P1_top * P.p * ((toR t_top - (1 - P.p) * dmuD P c) *
            ∑ k ∈ Finset.Ico 1 b1N, ((b1N - k : ℕ) : ℝ) / (P.b * P.b1 * XWtk k * (XWtk k - P.p)))) =
          (P.r0 / P.A0) * (xVDef P.d P.m θtop / P.dm1) * P1_top *
            (∑ k ∈ Finset.Ico 1 b1N, ((b1N - k : ℕ) : ℝ) / (P.b * P.b1 * XWtk k * (XWtk k - P.p))) *
            (toR t_top - (1 - P.p) * dmuD P c) := by field_simp [ne_of_gt hp0]
      linarith only [hmul, hrew1, hrew2]
    exact le_trans hstep3 hstep2
  have hdt_nn : 0 ≤ toR t_top - (1 - P.p) * dmuD P c := by linarith
  have hst_mul := mul_le_mul_of_nonneg_right hst_le hdt_nn
  linarith
set_option maxHeartbeats 1200000 in
private lemma checkOneBin_bex_sound (P : H4Prm) {a_v b_v : ℝ} {vt : VTable}
    (hvt : VTableValid a_v b_v vt) (hva : a_v ≤ P.v) (hvb : P.v ≤ b_v)
    {can_Dp1 tightY : Bool}
    {b_ex' t3m oid disc wL wR sL_eff sR_eff pL pR yL_i yW1_hi_i qR_i b0_lo_i b0_hi_i aD_lo_i aD_hi_i
     gap_lo extra_lo r0A_lo r0A_hi T2_c0 t2_c0_extra Q_om T2_c0_2 t2_c0_2 Q_om2
     mvtA1_hi mvtE1_hi gW1_lo tau_max_i u0c u0o u1c bWl dmuD_hi_i t_top xL xR : Nat}
    {u2_eps ep_tan_box : List DmuEp}
    {l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 : Nat}
    {α_raw : ℝ}
    (hb_eq : P.d - P.m = Nat.succ b_ex') (hb_le : Nat.succ b_ex' ≤ 65536)
    (hdp1 : can_Dp1 = false → P.d - P.m ≤ P.d - 2) (hdp1_t : can_Dp1 = true → P.m = 1)
    (hpR_lt : pR < 65536) (hy_le : yL_i ≤ yW1_hi_i) (hxR_le1 : xR ≤ 65536)
    (hwL : toR wL ≤ P.w) (hwR : P.w ≤ toR wR) (hpL : toR pL ≤ P.p) (hpR : P.p ≤ toR pR)
    (hsL : toR sL_eff ≤ P.s) (hsR : P.s ≤ toR sR_eff)
    (hyL : toR yL_i ≤ P.y) (hqR : P.q ≤ toR qR_i)
    (hb0L : toR b0_lo_i ≤ P.β0) (hb0R : P.β0 ≤ toR b0_hi_i)
    (haDL : toR aD_lo_i ≤ P.aD) (haDR : P.aD ≤ toR aD_hi_i)
    (hxL : toR xL ≤ P.X0) (hxR : P.X0 ≤ toR xR)
    (hgapL : toR gap_lo ≤ P.X0 - P.p) (hextraL : P.aD + toR extra_lo ≤ P.X0)
    (hr0AL : toR r0A_lo ≤ P.r0 / P.A0) (hr0AR : P.r0 / P.A0 ≤ toR r0A_hi)
    (hQ2 : toR Q_om / (1 + P.w) ≤ toR Q_om2) (hT2c : toR T2_c0 / (1 + P.w) ≤ toR T2_c0_2)
    (ht2e : toR t2_c0_extra / (1 + P.w) ≤ toR t2_c0_2)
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
    (hok : match vt with
      | VTable.mk vL _ _ omR omdAL _ deL _ _ _ rows =>
        let b_exact := Nat.succ b_ex'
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
        let b1 := Nat.sub b_exact 1
        let b1sq := Nat.mul b1 b1
        let bb1 := Nat.mul b_exact b1
        let bb2 := Nat.mul b_exact (Nat.sub b_exact 2)
        let eff_g := nmax gap_lo (Nat.sub xL pR)
        let XW_hi_raw := Nat.add xR (Nat.div (Nat.add t_top b1) b_exact)
        let XW_hi := nmin 65536 XW_hi_raw
        (match (generalizing := false) exactAllAux b_exact b1 b1sq bb1 pL pR xL eff_g t_top XW_hi (ngt t3m 0) needSt (Nat.sub b1 1) 1 0 0 0 0 with
        | OExactCell.none => false
        | OExactCell.some IB1 IB2 F S_sum =>
          let X1_lo := Nat.div (Nat.add (Nat.mul (Nat.sub b1 1) xL) 65536) b1
          let X1_hi := Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.sub b1 1) xR) 65536) b1) 1) b1
          let exc_n := mulDivHi (fmulHi (Nat.sub (Nat.add (Nat.mul 2 xR) t_top) (Nat.add 65536 pL)) IB1) b1 bb2
          let C1_n := mulDivHi 65536 65536 (Nat.mul b_exact X1_lo)
          let Mc_n := match (generalizing := false) Nat.beq b_exact 3 with
            | true => 0
            | false => mulDivHi (fmulHi (Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.sub b1 2) xR) 131072) b1) 1) b1) IB2) b1sq bb2
          let m1_c0 := Nat.add C1_n (fmulHi (Nat.sub 65536 (fdivLo pL X1_hi)) Mc_n)
          let sMc := fmulLo sL_eff Mc_n
          let m1_can := match (generalizing := false) Nat.ble sMc 65536 with
            | true => Nat.add Mc_n (fmulHi C1_n (Nat.sub 65536 sMc))
            | false => Nat.sub Mc_n (fmulLo (fdivLo wL X1_hi) (Nat.sub sMc 65536))
          let M1 := Nat.add exc_n (nmin m1_c0 m1_can)
          let M2_adj := fdivHi (Nat.add exc_n (Nat.add C1_n Mc_n)) (Nat.add 65536 wL)
          match (generalizing := false) t3m with
          | 0 =>
            let xw1 := fmulHi XW_hi IB1
            let exp_sl := fmulHi r0A_hi (fmulHi (fmulHi (Nat.sub 65536 wL) (Nat.sub 65536 pL)) xw1)
            let sl1 := Nat.add T2_c0 exp_sl
            let sl2 := Nat.add T2_c0_2 (fdivHi exp_sl (Nat.add 65536 wL))
            fin M1 M2_adj exc_n C1_n Mc_n X1_hi sl1 t2_c0_extra sl2 t2_c0_2 0 0 0 0 0 0
          | _ =>
            let t3 := fmulHi (fmulHi r0A_hi XW_hi) F
            let st := match (generalizing := false) band needSt (Nat.ble XW_hi_raw 65536) with
              | false => 0
              | true =>
                let XW_lo := nmin 65536 (Nat.add xL (Nat.div t_top b_exact))
                fmulLo (fmulLo r0A_lo XW_lo) (fmulLo (Nat.sub 65536 (fmulHi pR F)) S_sum)
            match (generalizing := false) mkT3Opt oid t3 st t_top wL wR pL T2_c0 t2_c0_extra T2_c0_2 t2_c0_2 0 xL extra_lo aD_lo_i aD_hi_i with
            | T3Opt.mk sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 => fin M1 M2_adj exc_n C1_n Mc_n X1_hi sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2) = true) :
    H4Primal P.d P.m P.r1 P.r0 P.e (max 0 α_raw) := by
  have _ := hdp1_t; have _ := hxR_le1
  have hB := P.basics; have hX := P.x0_identities
  have hb3_nat : 3 ≤ P.d - P.m := by have := P.hmd; omega
  have hb0 : 0 < P.b := by linarith only [hB.1]
  have hb10 : 0 < P.b1 := by dsimp only [H4Prm.b1]; linarith [hB.1]
  have hb20 : 0 < P.b2 := by dsimp only [H4Prm.b2]; linarith [hB.1]
  have hdm10 := hB.2.2.2.1; have hA0 := hB.2.2.2.2.1; have hD0 := hB.2.1
  have hr0 : (0 : ℝ) < (P.r0 : ℝ) := Nat.cast_pos.mpr P.hr0
  have hw0 : 0 < P.w := div_pos one_pos hb0
  have hp0 : 0 < P.p := div_pos one_pos hdm10
  have hp_sw := hB.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hx0_gt1 := hX.2.2.2.2.2.2.2.2.1; have hX0_lt1 := hX.2.2.2.2.2.2.2.2.2.1; have hθ0_le1 := hX.2.2.2.2.2.2.2.2.2.2.1
  cases vt with
  | mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows =>
  dsimp only at hok
  let b_ex := Nat.succ b_ex'
  let b1 := Nat.sub b_ex 1
  let b1sq := Nat.mul b1 b1
  let bb1 := Nat.mul b_ex b1
  let bb2 := Nat.mul b_ex (Nat.sub b_ex 2)
  let eff_g := nmax gap_lo (Nat.sub xL pR)
  let XW_hi_raw := Nat.add xR (Nat.div (Nat.add t_top b1) b_ex)
  let XW_hi := nmin 65536 XW_hi_raw
  let needSt := band (ngt t3m 0) (ngt oid 0)
  cases hex : exactAllAux b_ex b1 b1sq bb1 pL pR xL eff_g t_top XW_hi (ngt t3m 0) needSt (Nat.sub b1 1) 1 0 0 0 0 with
  | none => rw [hex] at hok; cases hok
  | some IB1 IB2 F S_sum =>
  rw [hex] at hok; simp only at hok
  set θ0 := thDef P.d P.m P.r1 P.r0 P.e
  set θtop := θ0 + toR t_top * P.dm1 / (P.b * P.b1)
  have hb1_eq : (P.d : ℝ) - 1 - (P.m : ℝ) = P.b1 := by
    dsimp only [H4Prm.b1, H4Prm.b]; rw [Nat.cast_sub (by have := P.hmd; omega)]; ring
  have hXW_top_eq : xVDef P.d P.m θtop / P.dm1 = P.X0 + toR t_top / P.b := by
    dsimp only [H4Prm.X0, xVDef, θtop]; rw [hb1_eq]
    field_simp [ne_of_gt hdm10, ne_of_gt hb0, ne_of_gt hb10]; ring
  have ht_top_ident : ((P.d - P.m : ℕ) : ℝ) * (xVDef P.d P.m θtop / ↑(P.d - 1) - xVDef P.d P.m θ0 / ↑(P.d - 1)) = toR t_top := by
    change P.b * (xVDef P.d P.m θtop / P.dm1 - P.X0) = toR t_top
    rw [hXW_top_eq]; field_simp [ne_of_gt hb0]; ring
  have hgap_eff : toR eff_g ≤ P.X0 - P.p := by
    dsimp only [eff_g]; rw [toR_nmax]; refine max_le hgapL ?_
    by_cases hle : pR ≤ xL
    · rw [toR_sub_eq hle]; linarith
    · have hz : Nat.sub xL pR = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [hz, show toR 0 = 0 by norm_num [toR]]; linarith only [div_lt_div_of_pos_right hx0_gt1 hdm10]
  have hXW_raw_ge : P.X0 + toR t_top / P.b ≤ toR XW_hi_raw := by
    dsimp only [XW_hi_raw]; rw [toR_add]
    have hdiv : toR t_top / P.b ≤ toR (Nat.div (Nat.add t_top b1) b_ex) := by
      unfold toR H4Prm.b; rw [hb_eq]
      have hpos : (0 : ℝ) < (b_ex : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos b_ex')
      have hnat : t_top ≤ Nat.div (Nat.add t_top b1) b_ex * b_ex := by
        dsimp only [b1, b_ex]
        change t_top ≤ (t_top + (b_ex' + 1 - 1)) / (b_ex' + 1) * (b_ex' + 1)
        have h1 := Nat.div_add_mod (t_top + (b_ex' + 1 - 1)) (b_ex' + 1)
        have h2 := Nat.mod_lt (t_top + (b_ex' + 1 - 1)) (show 0 < b_ex' + 1 by omega)
        rw [Nat.mul_comm]; omega
      have hcast : (t_top : ℝ) ≤ ((Nat.div (Nat.add t_top b1) b_ex : ℕ) : ℝ) * (b_ex : ℝ) := by exact_mod_cast hnat
      rw [div_div, div_le_div_iff₀ (mul_pos (by norm_num) hpos) (by norm_num)]; linarith
    linarith
  have hθ0_le_top : θ0 ≤ θtop := by
    dsimp only [θtop]
    have : 0 ≤ toR t_top * P.dm1 / (P.b * P.b1) :=
      div_nonneg (mul_nonneg (toR_nonneg t_top) (le_of_lt hdm10)) (mul_nonneg (le_of_lt hb0) (le_of_lt hb10))
    linarith
  have hEX_core :
      ((P.dm1 / P.b1) ^ 2 * ∑ j ∈ Finset.Ico (P.m + 1) (P.d - 1), ↑(P.d - 1 - j) / (xVDef P.d j θ0 * (xVDef P.d j θ0 - 1)) ≤ toR IB1) ∧
      ((P.dm1 / P.b1) ^ 2 * ∑ j ∈ Finset.Ico (P.m + 2) (P.d - 1), ↑(P.d - 1 - j) / (xVDef P.d j θ0 * (xVDef P.d j θ0 - 1)) ≤ toR IB2) ∧
      (ngt t3m 0 = true → ∀ θW : ℝ, θ0 ≤ θW → θW ≤ 1 → P.b * (xVDef P.d P.m θW / P.dm1 - P.X0) ≤ toR t_top →
        (1 - ∏ j ∈ Finset.Ico (P.m + 1) (P.d - 1),
          xVDef P.d j θW * (xVDef P.d j θ0 - 1) / (xVDef P.d j θ0 * (xVDef P.d j θW - 1))) / P.p ≤ toR F) ∧
      (XW_hi_raw ≤ 65536 → ngt t3m 0 = true → needSt = true →
        ((1 - ∏ j ∈ Finset.Ico (P.m + 1) (P.d - 1),
          xVDef P.d j θtop * (xVDef P.d j θ0 - 1) / (xVDef P.d j θ0 * (xVDef P.d j θtop - 1))) / P.p ≤ toR F) ∧
        (toR S_sum ≤ ∑ k ∈ Finset.Ico 1 (P.d - P.m - 1),
          ((P.d - P.m - 1 - k : ℕ) : ℝ) / (P.b * P.b1 * (xVDef P.d (P.m + k) θtop / P.dm1) * (xVDef P.d (P.m + k) θtop / P.dm1 - P.p)))) := by
    have hb1N : P.d - P.m - 1 = b1 := by dsimp only [b1, b_ex]; change P.d - P.m - 1 = b_ex' + 1 - 1; omega
    have hb1m : P.d - 1 - P.m = b1 := by dsimp only [b1, b_ex]; change P.d - 1 - P.m = b_ex' + 1 - 1; have := P.hmd; omega
    have hb1_c : (b1 : ℝ) = P.b1 := by rw [← hb1N]; dsimp only [H4Prm.b1, H4Prm.b]; rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hshift1 : ∑ j ∈ Finset.Ico 1 b1, ((b1 - j : ℕ) : ℝ) / (xVDef P.d (P.m + j) θ0 * (xVDef P.d (P.m + j) θ0 - 1)) =
        ∑ j ∈ Finset.Ico (P.m + 1) (P.d - 1), ↑(P.d - 1 - j) / (xVDef P.d j θ0 * (xVDef P.d j θ0 - 1)) := by
      rw [← hb1m, ← sum_Ico_shift_m P.d P.m 1 _ (by have := P.hmd; omega)]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_Ico] at hj; congr 2; omega
    have hshift2 : ∑ j ∈ Finset.Ico 2 b1, ((b1 - j : ℕ) : ℝ) / (xVDef P.d (P.m + j) θ0 * (xVDef P.d (P.m + j) θ0 - 1)) =
        ∑ j ∈ Finset.Ico (P.m + 2) (P.d - 1), ↑(P.d - 1 - j) / (xVDef P.d j θ0 * (xVDef P.d j θ0 - 1)) := by
      by_cases h2 : P.m + 2 ≤ P.d - 1
      · rw [← hb1m, ← sum_Ico_shift_m P.d P.m 2 _ h2]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Finset.mem_Ico] at hj; congr 2; omega
      · have h1 : Finset.Ico 2 b1 = ∅ := Finset.Ico_eq_empty (by omega)
        have h2' : Finset.Ico (P.m + 2) (P.d - 1) = ∅ := Finset.Ico_eq_empty (by omega)
        rw [h1, h2', Finset.sum_empty, Finset.sum_empty]
    have hshiftP : ∀ θ, ∏ j ∈ Finset.Ico 1 b1,
          (xVDef P.d (P.m + j) θ / P.dm1 * (xVDef P.d (P.m + j) θ0 / P.dm1 - P.p)) /
            (xVDef P.d (P.m + j) θ0 / P.dm1 * (xVDef P.d (P.m + j) θ / P.dm1 - P.p)) =
        ∏ j ∈ Finset.Ico (P.m + 1) (P.d - 1),
          xVDef P.d j θ * (xVDef P.d j θ0 - 1) / (xVDef P.d j θ0 * (xVDef P.d j θ - 1)) := fun θ => by
      rw [← hb1m, ← prod_Ico_shift_m P.d P.m _ (by have := P.hmd; omega)]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [H4Prm.p]; field_simp [ne_of_gt hdm10]
    have hex' : exactAllAux (P.d - P.m) (P.d - P.m - 1) ((P.d - P.m - 1) * (P.d - P.m - 1)) ((P.d - P.m) * (P.d - P.m - 1))
        pL pR xL eff_g t_top XW_hi (ngt t3m 0) needSt (P.d - P.m - 1 - 1) 1 0 0 0 0 = OExactCell.some IB1 IB2 F S_sum := by
      dsimp only [b_ex, b1, b1sq, bb1] at hex
      simpa only [hb_eq, nat_sub_eq, nat_mul_eq] using hex
    have hpR1 : toR pR ≤ 1 := by unfold toR; have : (pR : ℝ) < 65536 := Nat.cast_lt.mpr hpR_lt; linarith
    have hres := exactAllAux_sound P.d P.m θ0 θtop P.hmd hθ0_le_top hx0_gt1
      (ngt t3m 0) needSt hpL hpR hpR1 hxL hgap_eff ht_top_ident
      (P.d - P.m - 1 - 1) 1 0 0 0 0 IB1 IB2 F S_sum (le_refl 1) (by omega)
      (by simp [toR]) (by simp [toR]) (by intro _; simp [toR]) (by intro _ _ _; simp [toR]) hex'
    dsimp only at hres
    rw [hb1N, hb1_c, hshift1, hshift2, hshiftP θtop] at hres
    refine ⟨hres.1, hres.2.1, ?_, fun hraw ht3 hst => ⟨hres.2.2.1 ht3, ?_⟩⟩
    · intro ht3 θW hθ0W _ htW_le
      have hθW_le_top : θW ≤ θtop := by
        have h1 : P.b * (xVDef P.d P.m θW / P.dm1 - P.X0) ≤ P.b * (xVDef P.d P.m θtop / P.dm1 - P.X0) := by
          rw [ht_top_ident]; exact htW_le
        have h2 : xVDef P.d P.m θW ≤ xVDef P.d P.m θtop :=
          (div_le_div_iff_of_pos_right hdm10).mp (by linarith [(mul_le_mul_iff_of_pos_left hb0).mp h1])
        unfold xVDef at h2; rw [hb1_eq] at h2; nlinarith only [h2, hb10]
      have hP_le : ∏ j ∈ Finset.Ico (P.m + 1) (P.d - 1),
            xVDef P.d j θtop * (xVDef P.d j θ0 - 1) / (xVDef P.d j θ0 * (xVDef P.d j θtop - 1)) ≤
          ∏ j ∈ Finset.Ico (P.m + 1) (P.d - 1),
            xVDef P.d j θW * (xVDef P.d j θ0 - 1) / (xVDef P.d j θ0 * (xVDef P.d j θW - 1)) := by
        refine Finset.prod_le_prod (fun j hj => ?_) (fun j hj => ?_)
        · simp only [Finset.mem_Ico] at hj
          have h1 : 1 < xVDef P.d j θ0 := lt_of_lt_of_le hx0_gt1 (by unfold xVDef; have hmj : (P.m : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (by omega); nlinarith only [hθ0_le1, hmj])
          have h2 : xVDef P.d j θ0 ≤ xVDef P.d j θtop := by
            unfold xVDef; have hdj : (0 : ℝ) ≤ (P.d : ℝ) - 1 - (j : ℝ) := by
              have : (j : ℝ) ≤ ((P.d - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
              rw [Nat.cast_sub (by have := P.hd; omega), Nat.cast_one] at this; linarith
            nlinarith only [hθ0_le_top, hdj]
          exact div_nonneg (mul_nonneg (by linarith only [h1, h2]) (by linarith only [h1])) (mul_nonneg (by linarith only [h1]) (by linarith only [h1, h2]))
        · simp only [Finset.mem_Ico] at hj
          have h1 : 1 < xVDef P.d j θ0 := lt_of_lt_of_le hx0_gt1 (by unfold xVDef; have hmj : (P.m : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (by omega); nlinarith only [hθ0_le1, hmj])
          have hdj : (0 : ℝ) ≤ (P.d : ℝ) - 1 - (j : ℝ) := by
            have : (j : ℝ) ≤ ((P.d - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
            rw [Nat.cast_sub (by have := P.hd; omega), Nat.cast_one] at this; linarith
          have h2 : xVDef P.d j θ0 ≤ xVDef P.d j θW := by unfold xVDef; nlinarith only [hθ0W, hdj]
          have h3 : xVDef P.d j θW ≤ xVDef P.d j θtop := by unfold xVDef; nlinarith only [hθW_le_top, hdj]
          rw [div_le_div_iff₀ (mul_pos (by linarith only [h1]) (by linarith only [h1, h2, h3])) (mul_pos (by linarith only [h1]) (by linarith only [h1, h2]))]
          have hd : xVDef P.d j θW * (xVDef P.d j θ0 - 1) * (xVDef P.d j θ0 * (xVDef P.d j θtop - 1)) -
              xVDef P.d j θtop * (xVDef P.d j θ0 - 1) * (xVDef P.d j θ0 * (xVDef P.d j θW - 1)) =
              xVDef P.d j θ0 * (xVDef P.d j θ0 - 1) * (xVDef P.d j θtop - xVDef P.d j θW) := by ring
          have hnn : 0 ≤ xVDef P.d j θ0 * (xVDef P.d j θ0 - 1) * (xVDef P.d j θtop - xVDef P.d j θW) :=
            mul_nonneg (mul_nonneg (by linarith only [h1]) (by linarith only [h1])) (by linarith only [h3])
          linarith only [hd, hnn]
      exact le_trans (div_le_div_of_nonneg_right (by linarith) (le_of_lt hp0)) (hres.2.2.1 ht3)
    · have hXtop_le1 : xVDef P.d P.m θtop / P.dm1 ≤ 1 := by
        rw [hXW_top_eq]; exact le_trans hXW_raw_ge (by unfold toR; have : (XW_hi_raw : ℝ) ≤ 65536 := Nat.cast_le.mpr hraw; linarith)
      have hXWhi_ge : xVDef P.d P.m θtop / P.dm1 ≤ toR XW_hi := by
        dsimp only [XW_hi]; rw [toR_nmin, show toR 65536 = 1 by norm_num [toR]]
        exact le_min hXtop_le1 (by rw [hXW_top_eq]; exact hXW_raw_ge)
      have hs := hres.2.2.2 ht3 hst hXWhi_ge
      simpa only [hb1N, hb1_c] using hs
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
  set θW := thDef P.d P.m (P.r1 + c) (P.r0 + P.d - 2 - c) (P.e - c)
  set θM := max θ0 θW
  set μ0 := P.b * xVDef P.d P.m θ0
  set μW := P.b * xVDef P.d P.m θW
  set x1 := xVDef P.d (P.m + 1) θ0
  set X1 := x1 / P.dm1
  set B1 := ∑ j ∈ Finset.Ico (P.m + 1) (P.d - 1), ↑(P.d - 1 - j) / (xVDef P.d j θ0 * (xVDef P.d j θ0 - 1))
  set P1 := ∏ j ∈ Finset.Ico (P.m + 1) (P.d - 1),
    xVDef P.d j θM * (xVDef P.d j θ0 - 1) / (xVDef P.d j θ0 * (xVDef P.d j θM - 1))
  set Mc := P.b1 * xVDef P.d (P.m + 2) θ0 *
    ∑ j ∈ Finset.Ico (P.m + 2) (P.d - 1), ↑(P.d - 1 - j) / (xVDef P.d j θ0 * (xVDef P.d j θ0 - 1))
  set exc_r := max 0 (max μ0 μW - P.b1 * x1 - 1) * B1 * P.dm1 / (P.b * P.b1 * P.b2)
  set Mc_r := Mc * P.dm1 / (P.b * P.b1 * P.b2)
  set M1 := exc_r + (P.w / X1 + (1 - P.p / X1) * Mc_r)
  set M2 := exc_r + (P.w / X1 + Mc_r)
  set T2 := ((P.r0 - P.H0) / (P.A0 * P.b)) * max 0 (μW - μ0) / (xVDef P.d P.m θ0 - 1)
  set T3 := (P.r0 / P.A0) * (max P.X0 (xVDef P.d P.m θW / P.dm1) * (1 - P1) / P.p)
  have hb1_c : (b1 : ℝ) = P.b1 := by
    dsimp only [b1, b_ex, H4Prm.b1, H4Prm.b]; rw [nat_sub_eq, ← hb_eq, Nat.cast_sub (by omega), Nat.cast_one]
  have hb2_c : ((Nat.sub b_ex 2 : ℕ) : ℝ) = P.b2 := by
    dsimp only [b_ex, H4Prm.b2, H4Prm.b]; rw [nat_sub_eq, ← hb_eq, Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hb_c : (b_ex : ℝ) = P.b := by dsimp only [b_ex, H4Prm.b]; rw [← hb_eq]
  have hX1_exact : X1 = ((b1 - 1 : ℝ) * P.X0 + 1) / P.b1 := by
    have hbf := H4_base_facts P.d P.m P.r1 P.r0 P.e P.hd P.hm P.hmd P.hr1 P.hr0 P.he P.hr1e P.hH4
    have hx1 := hbf.2.2.2.1
    dsimp only [X1, x1, H4Prm.X0]; rw [hx1, ← hB.2.2.1]
    have hb12 : ((P.d - P.m - 2 : ℕ) : ℝ) = (b1 : ℝ) - 1 := by
      rw [hb1_c]; dsimp only [H4Prm.b1, H4Prm.b]; rw [Nat.cast_sub (by omega), Nat.cast_ofNat]; ring
    have hb11 : ((P.d - P.m - 1 : ℕ) : ℝ) = P.b1 := by
      dsimp only [H4Prm.b1, H4Prm.b]; rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hb12, hb11]; field_simp [ne_of_gt hb10, ne_of_gt hdm10]
  have hX0_pos : 0 < P.X0 := div_pos (by linarith only [hx0_gt1]) hdm10
  have hb1_ge2 : 2 ≤ b1 := by dsimp only [b1, b_ex]; change 2 ≤ b_ex' + 1 - 1; omega
  have hX1_pos : 0 < X1 := by
    rw [hX1_exact]
    have h2 : (2 : ℝ) ≤ (b1 : ℝ) := by exact_mod_cast hb1_ge2
    exact div_pos (by nlinarith only [h2, hX0_pos]) hb10
  have hpX1 : P.p ≤ X1 := by
    have h1 : P.p < P.X0 := div_lt_div_of_pos_right hx0_gt1 hdm10
    have h2 : P.X0 ≤ X1 := by rw [hX1_exact, le_div_iff₀ hb10, ← hb1_c]; nlinarith only [hX0_lt1]
    linarith only [h1, h2]
  let X1_lo := Nat.div (Nat.add (Nat.mul (Nat.sub b1 1) xL) 65536) b1
  let X1_hi := Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.sub b1 1) xR) 65536) b1) 1) b1
  have hX1_lo_le : toR X1_lo ≤ X1 := by
    dsimp only [X1_lo]; rw [hX1_exact, ← hb1_c]
    have hnat : ((Nat.div (Nat.add (Nat.mul (Nat.sub b1 1) xL) 65536) b1 : ℕ) : ℝ) * (b1 : ℝ) ≤
        ((Nat.sub b1 1 : ℕ) : ℝ) * (xL : ℝ) + 65536 := by
      have := Nat.div_mul_le_self ((b1 - 1) * xL + 65536) b1
      have hcast : ((Nat.div (Nat.add (Nat.mul (Nat.sub b1 1) xL) 65536) b1 * b1 : ℕ) : ℝ) ≤ (((b1 - 1) * xL + 65536 : ℕ) : ℝ) := Nat.cast_le.mpr this
      push_cast at hcast; exact hcast
    have hb1m1 : ((Nat.sub b1 1 : ℕ) : ℝ) = (b1 : ℝ) - 1 := by rw [nat_sub_eq, Nat.cast_sub (by omega), Nat.cast_one]
    rw [hb1m1] at hnat
    unfold toR at hxL ⊢
    rw [le_div_iff₀ (by rwa [hb1_c]), div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
    have hb1_nn : 0 ≤ (b1 : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ (b1 : ℝ) := by exact_mod_cast hb1_ge2
      linarith only [h2]
    nlinarith only [hnat, hxL, hb1_nn]
  have hX1_hi_ge : X1 ≤ toR X1_hi := by
    dsimp only [X1_hi]; rw [hX1_exact, ← hb1_c]
    have hnat : (b1 - 1) * xR + 65536 ≤ Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.sub b1 1) xR) 65536) b1) 1) b1 * b1 := by
      have h1 := Nat.div_add_mod ((b1 - 1) * xR + 65536 + b1 - 1) b1
      have h2 := Nat.mod_lt ((b1 - 1) * xR + 65536 + b1 - 1) (by omega : 0 < b1)
      change (b1 - 1) * xR + 65536 ≤ ((b1 - 1) * xR + 65536 + b1 - 1) / b1 * b1
      rw [Nat.mul_comm b1] at h1; omega
    have hcast : (((b1 - 1) * xR + 65536 : ℕ) : ℝ) ≤ ((Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.sub b1 1) xR) 65536) b1) 1) b1 : ℕ) : ℝ) * (b1 : ℝ) := by
      exact_mod_cast hnat
    have hb1m1 : ((b1 - 1 : ℕ) : ℝ) = (b1 : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    push_cast at hcast; rw [hb1m1] at hcast
    unfold toR at hxR ⊢
    rw [div_le_iff₀ (by rwa [hb1_c]), div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
    have hb1_nn : 0 ≤ (b1 : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ (b1 : ℝ) := by exact_mod_cast hb1_ge2
      linarith only [h2]
    nlinarith only [hcast, hxR, hb1_nn]
  let exc_n := mulDivHi (fmulHi (Nat.sub (Nat.add (Nat.mul 2 xR) t_top) (Nat.add 65536 pL)) IB1) b1 bb2
  let C1_n := mulDivHi 65536 65536 (Nat.mul b_ex X1_lo)
  let Mc_n := match Nat.beq b_ex 3 with
    | true => 0
    | false => mulDivHi (fmulHi (Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.sub b1 2) xR) 131072) b1) 1) b1) IB2) b1sq bb2
  have hbb2_pos : 0 < bb2 := by dsimp only [bb2, b_ex]; exact Nat.mul_pos (by change 0 < b_ex' + 1; omega) (by change 0 < b_ex' + 1 - 2; omega)
  have hexc_le : exc_r ≤ toR exc_n := by
    have hdiff : max 0 (max μ0 μW - P.b1 * x1 - 1) = P.dm1 * max 0 (2 * P.X0 + (1 - P.p) * dmuD P c - (1 + P.p)) := by
      have h1 : max μ0 μW - P.b1 * x1 - 1 = P.dm1 * (2 * P.X0 + (1 - P.p) * dmuD P c - (1 + P.p)) := by
        have hb1x1 : P.b1 * x1 = μ0 + P.dm1 * (1 - 2 * P.X0) := by
          have : x1 = P.dm1 * X1 := by dsimp only [X1]; field_simp [ne_of_gt hdm10]
          rw [this, hX1_exact, ← hb1_c]
          dsimp only [μ0, H4Prm.X0]
          have hbb1 : P.b = (b1 : ℝ) + 1 := by rw [hb1_c]; dsimp only [H4Prm.b1]; ring
          rw [hbb1]; field_simp [ne_of_gt hb10, ne_of_gt hdm10]; ring
        have hmax : max μ0 μW = μ0 + P.dm1 * ((1 - P.p) * dmuD P c) := by
          have : max μ0 μW - μ0 = max 0 (μW - μ0) := by
            rcases le_total μ0 μW with h | h
            · rw [max_eq_right h, max_eq_right (by linarith)]
            · rw [max_eq_left h, sub_self, max_eq_left (by linarith)]
          rw [hS.2.2.1] at this; rw [hB.2.2.2.2.2.2.2.2.2.2.1]
          have : P.dm1 * (P.D / P.dm1 * dmuD P c) = P.D * dmuD P c := by field_simp [ne_of_gt hdm10]
          linarith
        dsimp only [H4Prm.p]; rw [hb1x1, hmax]; field_simp [ne_of_gt hdm10]; ring
      rw [h1, mul_max_of_nonneg _ _ (le_of_lt hdm10), mul_zero]
    have hrew : exc_r = max 0 (2 * P.X0 + (1 - P.p) * dmuD P c - (1 + P.p)) * ((P.dm1 / P.b1) ^ 2 * B1) * P.b1 / (P.b * P.b2) := by
      dsimp only [exc_r]; rw [hdiff]; field_simp [ne_of_gt hb0, ne_of_gt hb10, ne_of_gt hb20]
    rw [hrew]
    have harg : max 0 (2 * P.X0 + (1 - P.p) * dmuD P c - (1 + P.p)) ≤ toR (Nat.sub (Nat.add (Nat.mul 2 xR) t_top) (Nat.add 65536 pL)) := by
      refine max_le (toR_nonneg _) ?_
      by_cases hle : Nat.add 65536 pL ≤ Nat.add (Nat.mul 2 xR) t_top
      · rw [toR_sub_eq hle, toR_add, toR_add, toR_mul_nat, show toR 65536 = 1 by norm_num [toR]]; push_cast; linarith
      · push Not at hle
        have hlt : 2 * toR xR + toR t_top < 1 + toR pL := by
          have : ((2 * xR + t_top : ℕ) : ℝ) < ((65536 + pL : ℕ) : ℝ) := Nat.cast_lt.mpr hle
          unfold toR; push_cast at this; linarith
        linarith [toR_nonneg (Nat.sub (Nat.add (Nat.mul 2 xR) t_top) (Nat.add 65536 pL))]
    have hB1_nn : 0 ≤ (P.dm1 / P.b1) ^ 2 * B1 := mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j hj => by
      simp only [Finset.mem_Ico] at hj
      have hj1 : 1 < xVDef P.d j θ0 := lt_of_lt_of_le hx0_gt1 (by unfold xVDef; have hmj : (P.m : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (by omega); nlinarith only [hθ0_le1, hmj])
      exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith only [hj1]) (by linarith only [hj1])))
    have hprod := fmulHi_s (le_max_left _ _) hB1_nn harg hEX_core.1
    have hbb2_r : toR bb2 = P.b * P.b2 / 65536 := by
      dsimp only [bb2]; unfold toR; change ((b_ex * (Nat.sub b_ex 2) : ℕ) : ℝ) / 65536 = _; rw [Nat.cast_mul, hb_c, hb2_c]
    have hstep : max 0 (2 * P.X0 + (1 - P.p) * dmuD P c - (1 + P.p)) * ((P.dm1 / P.b1) ^ 2 * B1) * P.b1 / (P.b * P.b2) ≤
        toR (fmulHi (Nat.sub (Nat.add (Nat.mul 2 xR) t_top) (Nat.add 65536 pL)) IB1) * toR b1 / toR bb2 := by
      have hb1_r : toR b1 = P.b1 / 65536 := by unfold toR; rw [hb1_c]
      rw [hbb2_r, hb1_r]
      have h1 : toR (fmulHi (Nat.sub (Nat.add (Nat.mul 2 xR) t_top) (Nat.add 65536 pL)) IB1) * (P.b1 / 65536) / (P.b * P.b2 / 65536) =
          toR (fmulHi (Nat.sub (Nat.add (Nat.mul 2 xR) t_top) (Nat.add 65536 pL)) IB1) * P.b1 / (P.b * P.b2) := by
        field_simp [ne_of_gt hb0, ne_of_gt hb20]
      rw [h1]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hprod (le_of_lt hb10)) (mul_nonneg (le_of_lt hb0) (le_of_lt hb20))
    exact le_trans hstep (toR_le_mulDivHi _ b1 bb2 hbb2_pos)
  have hC1_le : P.w / X1 ≤ toR C1_n := by
    have hX1_lo_pos : 0 < X1_lo := by
      dsimp only [X1_lo]
      have h1 : b1 ≤ (b1 - 1) * xL + 65536 := by
        have : b1 ≤ 65536 := by dsimp only [b1, b_ex]; change b_ex' + 1 - 1 ≤ 65536; omega
        omega
      exact Nat.div_pos h1 (by omega)
    have hmul_pos : 0 < Nat.mul b_ex X1_lo := Nat.mul_pos (Nat.succ_pos b_ex') hX1_lo_pos
    have h1 : P.w / X1 ≤ toR 65536 * toR 65536 / toR (Nat.mul b_ex X1_lo) := by
      have hden : toR (Nat.mul b_ex X1_lo) = P.b * toR X1_lo := by
        unfold toR; change ((b_ex * X1_lo : ℕ) : ℝ) / 65536 = _; rw [Nat.cast_mul, hb_c]; ring
      rw [hden, show toR 65536 = 1 by norm_num [toR], mul_one]
      dsimp only [H4Prm.w]; rw [div_div]
      exact one_div_le_one_div_of_le (mul_pos hb0 (by unfold toR; exact div_pos (Nat.cast_pos.mpr hX1_lo_pos) (by norm_num)))
        (mul_le_mul_of_nonneg_left hX1_lo_le (le_of_lt hb0))
    exact le_trans h1 (toR_le_mulDivHi 65536 65536 _ hmul_pos)
  have hMc_le : Mc_r ≤ toR Mc_n := by
    dsimp only [Mc_n]; cases hb3 : Nat.beq b_ex 3
    · have hb4 : 4 ≤ b_ex := by
        have hne : b_ex ≠ 3 := by intro h; rw [h] at hb3; cases hb3
        omega
      have hX2_exact : xVDef P.d (P.m + 2) θ0 / P.dm1 = ((b1 - 2 : ℝ) * P.X0 + 2) / P.b1 := by
        have hbf := H4_base_facts P.d P.m P.r1 P.r0 P.e P.hd P.hm P.hmd P.hr1 P.hr0 P.he P.hr1e P.hH4
        have hx2 := hbf.2.2.2.2.1
        dsimp only [H4Prm.X0]; rw [hx2, ← hB.2.2.1]
        have hb12 : ((P.d - P.m - 2 : ℕ) : ℝ) - 1 = (b1 : ℝ) - 2 := by
          rw [hb1_c]; dsimp only [H4Prm.b1, H4Prm.b]; rw [Nat.cast_sub (by omega), Nat.cast_ofNat]; ring
        have hb11 : ((P.d - P.m - 1 : ℕ) : ℝ) = P.b1 := by
          dsimp only [H4Prm.b1, H4Prm.b]; rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hb12, hb11]; field_simp [ne_of_gt hb10, ne_of_gt hdm10]
      have hX2_hi : xVDef P.d (P.m + 2) θ0 / P.dm1 ≤ toR (Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.sub b1 2) xR) 131072) b1) 1) b1) := by
        rw [hX2_exact, ← hb1_c]
        have hb1_ge3 : 3 ≤ b1 := by dsimp only [b1, b_ex]; change 3 ≤ b_ex' + 1 - 1; omega
        have hnat : (b1 - 2) * xR + 131072 ≤ Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.sub b1 2) xR) 131072) b1) 1) b1 * b1 := by
          have h1 := Nat.div_add_mod ((b1 - 2) * xR + 131072 + b1 - 1) b1
          have h2 := Nat.mod_lt ((b1 - 2) * xR + 131072 + b1 - 1) (by omega : 0 < b1)
          change (b1 - 2) * xR + 131072 ≤ ((b1 - 2) * xR + 131072 + b1 - 1) / b1 * b1
          rw [Nat.mul_comm b1] at h1; omega
        have hcast : (((b1 - 2) * xR + 131072 : ℕ) : ℝ) ≤ ((Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.sub b1 2) xR) 131072) b1) 1) b1 : ℕ) : ℝ) * (b1 : ℝ) := by
          exact_mod_cast hnat
        have hb1m2 : ((b1 - 2 : ℕ) : ℝ) = (b1 : ℝ) - 2 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
        push_cast at hcast; rw [hb1m2] at hcast
        unfold toR at hxR ⊢
        rw [div_le_iff₀ (by rwa [hb1_c]), div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
        have hb2_nn : 0 ≤ (b1 : ℝ) - 2 := by
          have h3 : (3 : ℝ) ≤ (b1 : ℝ) := by exact_mod_cast hb1_ge3
          linarith only [h3]
        nlinarith only [hcast, hxR, hb2_nn]
      have hX2_nn : 0 ≤ xVDef P.d (P.m + 2) θ0 / P.dm1 := by
        rw [hX2_exact]
        have h3 : (3 : ℝ) ≤ (b1 : ℝ) := by exact_mod_cast (show 3 ≤ b1 by dsimp only [b1, b_ex]; change 3 ≤ b_ex' + 1 - 1; omega)
        exact div_nonneg (by nlinarith only [h3, hX0_pos]) (le_of_lt hb10)
      have hB2_nn : 0 ≤ (P.dm1 / P.b1) ^ 2 * ∑ j ∈ Finset.Ico (P.m + 2) (P.d - 1), ↑(P.d - 1 - j) / (xVDef P.d j θ0 * (xVDef P.d j θ0 - 1)) :=
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j hj => by
          simp only [Finset.mem_Ico] at hj
          have hj1 : 1 < xVDef P.d j θ0 := lt_of_lt_of_le hx0_gt1 (by unfold xVDef; have hmj : (P.m : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (by omega); nlinarith only [hθ0_le1, hmj])
          exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith only [hj1]) (by linarith only [hj1])))
      have hprod := fmulHi_s hX2_nn hB2_nn hX2_hi hEX_core.2.1
      have hrew : Mc_r = (xVDef P.d (P.m + 2) θ0 / P.dm1) * ((P.dm1 / P.b1) ^ 2 *
          ∑ j ∈ Finset.Ico (P.m + 2) (P.d - 1), ↑(P.d - 1 - j) / (xVDef P.d j θ0 * (xVDef P.d j θ0 - 1))) * (P.b1 * P.b1) / (P.b * P.b2) := by
        dsimp only [Mc_r, Mc]; field_simp [ne_of_gt hb0, ne_of_gt hb10, ne_of_gt hb20, ne_of_gt hdm10]
      rw [hrew]
      have hstep : (xVDef P.d (P.m + 2) θ0 / P.dm1) * ((P.dm1 / P.b1) ^ 2 *
            ∑ j ∈ Finset.Ico (P.m + 2) (P.d - 1), ↑(P.d - 1 - j) / (xVDef P.d j θ0 * (xVDef P.d j θ0 - 1))) * (P.b1 * P.b1) / (P.b * P.b2) ≤
          toR (fmulHi (Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.sub b1 2) xR) 131072) b1) 1) b1) IB2) * toR b1sq / toR bb2 := by
        have hbb2_r : toR bb2 = P.b * P.b2 / 65536 := by dsimp only [bb2]; unfold toR; change ((b_ex * (Nat.sub b_ex 2) : ℕ) : ℝ) / 65536 = _; rw [Nat.cast_mul, hb_c, hb2_c]
        have hb1sq_r : toR b1sq = P.b1 * P.b1 / 65536 := by dsimp only [b1sq]; unfold toR; change ((b1 * b1 : ℕ) : ℝ) / 65536 = _; rw [Nat.cast_mul, hb1_c]
        rw [hbb2_r, hb1sq_r]
        have h1 : toR (fmulHi (Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.sub b1 2) xR) 131072) b1) 1) b1) IB2) *
            (P.b1 * P.b1 / 65536) / (P.b * P.b2 / 65536) =
            toR (fmulHi (Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.sub b1 2) xR) 131072) b1) 1) b1) IB2) *
            (P.b1 * P.b1) / (P.b * P.b2) := by field_simp [ne_of_gt hb0, ne_of_gt hb20]
        rw [h1]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hprod (mul_nonneg (le_of_lt hb10) (le_of_lt hb10))) (mul_nonneg (le_of_lt hb0) (le_of_lt hb20))
      exact le_trans hstep (toR_le_mulDivHi _ b1sq bb2 hbb2_pos)
    · have hb3e : b_ex = 3 := (beq_eq_true_iff _ _).mp hb3
      have hemp : Finset.Ico (P.m + 2) (P.d - 1) = ∅ := Finset.Ico_eq_empty (by omega)
      dsimp only [Mc_r, Mc]; rw [hemp, Finset.sum_empty, mul_zero, zero_mul, zero_div, show toR 0 = 0 by norm_num [toR]]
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
    have hle := (H4_base_facts P.d P.m P.r1 P.r0 P.e P.hd P.hm P.hmd P.hr1 P.hr0 P.he P.hr1e P.hH4).2.2.2.2.2.2.2.2.1
    dsimp only [T2]; exact div_nonneg (mul_nonneg (div_nonneg (by linarith) (mul_nonneg (le_of_lt hA0) (le_of_lt hb0))) (le_max_left _ _)) (by linarith)
  have hT3_t0 := T3_t3m0_bound P hc_b hc_dm1 hc_e
  have hT23_nn : 0 ≤ T2 + T3 := add_nonneg hT2_nn hT3_t0.1
  let m1_c0 := Nat.add C1_n (fmulHi (Nat.sub 65536 (fdivLo pL X1_hi)) Mc_n)
  let sMc := fmulLo sL_eff Mc_n
  let m1_can := match Nat.ble sMc 65536 with
    | true => Nat.add Mc_n (fmulHi C1_n (Nat.sub 65536 sMc))
    | false => Nat.sub Mc_n (fmulLo (fdivLo wL X1_hi) (Nat.sub sMc 65536))
  let M1_n := Nat.add exc_n (nmin m1_c0 m1_can)
  let M2_adj := fdivHi (Nat.add exc_n (Nat.add C1_n Mc_n)) (Nat.add 65536 wL)
  have hM1_c0 : M1 ≤ toR (Nat.add exc_n m1_c0) := by
    have hdiv : toR (fdivLo pL X1_hi) ≤ P.p / X1 := fdivLo_sound hpL hX1_pos hX1_hi_ge
    have hle65 : fdivLo pL X1_hi ≤ 65536 := by
      have : toR (fdivLo pL X1_hi) ≤ 1 := le_trans hdiv ((div_le_one hX1_pos).mpr hpX1)
      unfold toR at this; exact_mod_cast (show (fdivLo pL X1_hi : ℝ) ≤ 65536 by linarith)
    have homp : 1 - P.p / X1 ≤ toR (Nat.sub 65536 (fdivLo pL X1_hi)) := by
      rw [toR_sub_eq hle65, show toR 65536 = 1 by norm_num [toR]]; linarith
    have hmul : (1 - P.p / X1) * Mc_r ≤ toR (fmulHi (Nat.sub 65536 (fdivLo pL X1_hi)) Mc_n) :=
      fmulHi_s (by rw [sub_nonneg, div_le_one hX1_pos]; exact hpX1) hMc_nn homp hMc_le
    dsimp only [M1, m1_c0]; simp only [toR_add]; linarith
  have hM1_can : M1 ≤ toR (Nat.add exc_n m1_can) := by
    have hcan := cont_M1_cancel (sL := toR sL_eff) (le_of_lt hw0)
      (by have : toR sL_eff * P.w ≤ P.s * P.w := mul_le_mul_of_nonneg_right hsL (le_of_lt hw0); linarith only [this, hp_sw])
      hX1_pos hpX1 hMc_le (toR_nonneg Mc_n)
    exact m1_scoup_pt_le (le_of_lt hw0) hwL hX1_pos hX1_hi_ge hexc_le hC1_le (by dsimp only [M1]; linarith only [hcan])
  have hM1_le : M1 ≤ toR M1_n := by
    dsimp only [M1_n]; rw [toR_add, toR_nmin]
    rw [toR_add] at hM1_c0 hM1_can
    have : M1 - toR exc_n ≤ min (toR m1_c0) (toR m1_can) := le_min (by linarith) (by linarith)
    linarith
  have hM2_le : M2 / (1 + P.w) ≤ toR M2_adj := by
    have hnum : M2 ≤ toR (Nat.add exc_n (Nat.add C1_n Mc_n)) := by simp only [toR_add]; dsimp only [M2]; linarith
    have hden : toR (Nat.add 65536 wL) ≤ 1 + P.w := by rw [toR_add, show toR 65536 = 1 by norm_num [toR]]; linarith
    exact fdivHi_sound hM2_nn hnum hden (by change 0 < 65536 + wL; omega)
  have hmaxX_le : max P.X0 (xVDef P.d P.m θW / P.dm1) ≤ toR XW_hi := by
    dsimp only [XW_hi]; rw [toR_nmin, show toR 65536 = 1 by norm_num [toR]]
    refine le_min (max_le (le_of_lt hX0_lt1) hS.2.2.2.2.2.2.2) ?_
    have h1 : max P.X0 (xVDef P.d P.m θW / P.dm1) ≤ P.X0 + toR t_top / P.b := by
      have h2 := hS.2.2.2.1
      have h3 : max P.X0 (xVDef P.d P.m θW / P.dm1) - P.X0 = max 0 (xVDef P.d P.m θW / P.dm1 - P.X0) := by
        rcases le_total P.X0 (xVDef P.d P.m θW / P.dm1) with h | h
        · rw [max_eq_right h, max_eq_right (by linarith)]
        · rw [max_eq_left h, sub_self, max_eq_left (by linarith)]
      have h4 : P.b * max 0 (xVDef P.d P.m θW / P.dm1 - P.X0) = max 0 (P.b * (xVDef P.d P.m θW / P.dm1 - P.X0)) := by
        rw [mul_max_of_nonneg _ _ (le_of_lt hb0), mul_zero]
      have h5 : max 0 (xVDef P.d P.m θW / P.dm1 - P.X0) ≤ toR t_top / P.b := by
        rw [le_div_iff₀ hb0, mul_comm, h4, h2]; exact ht_le
      linarith
    exact le_trans h1 hXW_raw_ge
  cases ht3m : t3m with
  | zero =>
    rw [ht3m] at hok; simp only at hok
    let xw1 := fmulHi XW_hi IB1
    let exp_sl := fmulHi r0A_hi (fmulHi (fmulHi (Nat.sub 65536 wL) (Nat.sub 65536 pL)) xw1)
    let sl1 := Nat.add T2_c0 exp_sl
    let sl2 := Nat.add T2_c0_2 (fdivHi exp_sl (Nat.add 65536 wL))
    have hxw_le : max P.X0 (xVDef P.d P.m θW / P.dm1) * ((P.dm1 / P.b1) ^ 2 * B1) ≤ toR xw1 :=
      fmulHi_s (le_trans (le_of_lt hX0_pos) (le_max_left _ _)) (mul_nonneg (sq_nonneg _) hB1_nn) hmaxX_le hEX_core.1
    have hwL_le : wL ≤ 65536 := by
      have : toR wL ≤ 1 := le_trans hwL (by dsimp only [H4Prm.w]; rw [div_le_one hb0]; linarith [hB.1])
      unfold toR at this; exact_mod_cast (show (wL : ℝ) ≤ 65536 by linarith)
    have hpL_le : pL ≤ 65536 := by
      have : toR pL ≤ 1 := le_trans hpL (le_trans hpR (by unfold toR; have : (pR : ℝ) < 65536 := Nat.cast_lt.mpr hpR_lt; linarith))
      unfold toR at this; exact_mod_cast (show (pL : ℝ) ≤ 65536 by linarith)
    have h1mw : 1 - P.w ≤ toR (Nat.sub 65536 wL) := by rw [toR_sub_eq hwL_le, show toR 65536 = 1 by norm_num [toR]]; linarith
    have h1mp_le : 1 - P.p ≤ toR (Nat.sub 65536 pL) := by rw [toR_sub_eq hpL_le, show toR 65536 = 1 by norm_num [toR]]; linarith
    have h1mw_nn : 0 ≤ 1 - P.w := by dsimp only [H4Prm.w]; rw [sub_nonneg, div_le_one hb0]; linarith [hB.1]
    have h1mp_nn : 0 ≤ 1 - P.p := by rw [hB.2.2.2.2.2.2.2.2.2.2.1]; positivity
    have hexp_ge : (P.r0 / P.A0) * (1 - P.w) * (1 - P.p) * (max P.X0 (xVDef P.d P.m θW / P.dm1) * ((P.dm1 / P.b1) ^ 2 * B1)) ≤ toR exp_sl := by
      have h1 := fmulHi_s h1mw_nn h1mp_nn h1mw h1mp_le
      have h12_nn : 0 ≤ ((1 - P.w) * (1 - P.p)) * (max P.X0 (xVDef P.d P.m θW / P.dm1) * ((P.dm1 / P.b1) ^ 2 * B1)) :=
        mul_nonneg (mul_nonneg h1mw_nn h1mp_nn)
          (mul_nonneg (le_trans (le_of_lt hX0_pos) (le_max_left _ _)) (mul_nonneg (sq_nonneg _) hB1_nn))
      have h2 := fmulHi_s (mul_nonneg h1mw_nn h1mp_nn)
        (mul_nonneg (le_trans (le_of_lt hX0_pos) (le_max_left _ _)) (mul_nonneg (sq_nonneg _) hB1_nn)) h1 hxw_le
      have h3 := fmulHi_s (div_nonneg (le_of_lt hr0) (le_of_lt hA0)) h12_nn hr0AR h2
      linarith [show (P.r0 / P.A0) * (1 - P.w) * (1 - P.p) * (max P.X0 (xVDef P.d P.m θW / P.dm1) * ((P.dm1 / P.b1) ^ 2 * B1)) =
        (P.r0 / P.A0) * (((1 - P.w) * (1 - P.p)) * (max P.X0 (xVDef P.d P.m θW / P.dm1) * ((P.dm1 / P.b1) ^ 2 * B1))) by ring]
    have hT3_le : T3 ≤ toR exp_sl * dmuD P c := le_trans hT3_t0.2 (mul_le_mul_of_nonneg_right hexp_ge (div_nonneg (le_max_left _ _) (le_of_lt hD0)))
    have hT1_all : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → P.aD = (1 - θ) * toR aD_lo_i + θ * toR aD_hi_i →
        T2 + T3 ≤ toR t2_c0_extra + toR Q_om * om4_v P.v + ((1 - θ) * (toR 0 - toR 0) + θ * (-toR 0)) + toR sl1 * dmuD P c := fun θ _ _ _ => by
      rw [show toR 0 = 0 by norm_num [toR]]; simp only [sub_self, neg_zero, mul_zero, add_zero]
      dsimp only [sl1]; rw [toR_add]; linarith [hcf.2.2.2.2]
    have hT2_all : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → P.aD = (1 - θ) * toR aD_lo_i + θ * toR aD_hi_i →
        (T2 + T3) / (1 + P.w) ≤ toR t2_c0_2 + toR Q_om2 * om4_v P.v + ((1 - θ) * (toR 0 - toR 0) + θ * (-toR 0)) + toR sl2 * dmuD P c := fun θ _ _ _ => by
      rw [show toR 0 = 0 by norm_num [toR]]; simp only [sub_self, neg_zero, mul_zero, add_zero]
      have hw1 : 0 < 1 + P.w := by linarith
      have h1 : (T2 + T3) / (1 + P.w) ≤ toR T2_c0 / (1 + P.w) * dmuD P c + toR t2_c0_extra / (1 + P.w) +
          toR Q_om / (1 + P.w) * om4_v P.v + toR exp_sl / (1 + P.w) * dmuD P c := by
        have := div_le_div_of_nonneg_right (add_le_add hcf.2.2.2.2 hT3_le) (le_of_lt hw1)
        linarith [show (toR T2_c0 * dmuD P c + toR t2_c0_extra + toR Q_om * om4_v P.v + toR exp_sl * dmuD P c) / (1 + P.w) =
          toR T2_c0 / (1 + P.w) * dmuD P c + toR t2_c0_extra / (1 + P.w) + toR Q_om / (1 + P.w) * om4_v P.v + toR exp_sl / (1 + P.w) * dmuD P c by ring]
      have hexp2 : toR exp_sl / (1 + P.w) ≤ toR (fdivHi exp_sl (Nat.add 65536 wL)) :=
        fdivHi_sound (toR_nonneg exp_sl) (le_refl _) (by rw [toR_add, show toR 65536 = 1 by norm_num [toR]]; linarith) (by change 0 < 65536 + wL; omega)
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
    have ht3_gt : ngt (Nat.succ t3m') 0 = true := by unfold ngt; exact Nat.ble_eq.mpr (by change 0 + 1 ≤ t3m' + 1; omega)
    let t3 := fmulHi (fmulHi r0A_hi XW_hi) F
    let st := match band (band (ngt (Nat.succ t3m') 0) (ngt oid 0)) (Nat.ble XW_hi_raw 65536) with
      | false => 0
      | true =>
        let XW_lo := nmin 65536 (Nat.add xL (Nat.div t_top b_ex))
        fmulLo (fmulLo r0A_lo XW_lo) (fmulLo (Nat.sub 65536 (fmulHi pR F)) S_sum)
    have hT3_plain : T3 ≤ toR t3 - toR 0 * (P.X0 - toR xL) := by
      rw [show toR 0 = 0 by norm_num [toR], zero_mul, sub_zero]
      have hF_M := hEX_core.2.2.1 (by rw [ht3m]; exact ht3_gt) θM (le_max_left _ _) (max_le hθ0_le1 hS.2.2.2.2.2.2.1)
        (by rw [hS.2.2.2.2.1]; exact ht_le)
      have h1 := fmulHi_s (div_nonneg (le_of_lt hr0) (le_of_lt hA0)) (le_trans (le_of_lt hX0_pos) (le_max_left _ _)) hr0AR hmaxX_le
      have h1mP1_nn : 0 ≤ (1 - P1) / P.p := by
        have hpos : 0 < (P.r0 / P.A0) * max P.X0 (xVDef P.d P.m θW / P.dm1) := mul_pos (div_pos hr0 hA0) (lt_of_lt_of_le hX0_pos (le_max_left _ _))
        have h2 := hT3_t0.1
        have : (P.r0 / P.A0) * max P.X0 (xVDef P.d P.m θW / P.dm1) * ((1 - P1) / P.p) =
            (P.r0 / P.A0) * (max P.X0 (xVDef P.d P.m θW / P.dm1) * (1 - P1) / P.p) := by ring
        by_contra hneg; push Not at hneg; nlinarith only [hpos, h2, this, hneg]
      have h2 := fmulHi_s (mul_nonneg (div_nonneg (le_of_lt hr0) (le_of_lt hA0)) (le_trans (le_of_lt hX0_pos) (le_max_left _ _))) h1mP1_nn h1 hF_M
      dsimp only [T3, t3]; linarith [show (P.r0 / P.A0) * (max P.X0 (xVDef P.d P.m θW / P.dm1) * (1 - P1) / P.p) =
        (P.r0 / P.A0) * max P.X0 (xVDef P.d P.m θW / P.dm1) * ((1 - P1) / P.p) by ring]
    have hT3_st : T3 ≤ toR t3 - toR st * (toR t_top - (1 - P.p) * dmuD P c) - toR 0 * (P.X0 - toR xL) := by
      dsimp only [st]; cases hst_b : band (band (ngt (Nat.succ t3m') 0) (ngt oid 0)) (Nat.ble XW_hi_raw 65536)
      · have h := hT3_plain; simp only [show toR 0 = 0 by norm_num [toR], zero_mul, sub_zero] at h ⊢; exact h
      · have hraw_le : XW_hi_raw ≤ 65536 := by
          cases h1 : band (ngt (Nat.succ t3m') 0) (ngt oid 0)
          · rw [h1] at hst_b; cases hst_b
          · rw [h1] at hst_b; unfold band at hst_b; exact Nat.ble_eq.mp hst_b
        have hnst_t : needSt = true := by
          dsimp only [needSt]; rw [ht3m]
          cases h1 : band (ngt (Nat.succ t3m') 0) (ngt oid 0)
          · rw [h1] at hst_b; cases hst_b
          · rfl
        have hXtop_le1 : P.X0 + toR t_top / P.b ≤ 1 :=
          le_trans hXW_raw_ge (by unfold toR; have : (XW_hi_raw : ℝ) ≤ 65536 := Nat.cast_le.mpr hraw_le; linarith)
        have hXWhi_ge : P.X0 + toR t_top / P.b ≤ toR XW_hi := by
          dsimp only [XW_hi]; rw [toR_nmin, show toR 65536 = 1 by norm_num [toR]]; exact le_min hXtop_le1 hXW_raw_ge
        have ⟨hF_top, hS_top⟩ := hEX_core.2.2.2 hraw_le (by rw [ht3m]; exact ht3_gt) hnst_t
        have htan := exact_st_tangent_bound P hc_b hc_dm1 hc_e hpR hxL hr0AL hr0AR ht_le hXtop_le1 hXWhi_ge hF_top hS_top
        dsimp only at htan
        rw [show toR 0 = 0 by norm_num [toR], zero_mul, sub_zero]
        rw [hb_eq] at htan
        exact htan
    have hmk := mkT3Opt_sound P (oid := oid) (t3 := t3) (st := st) (t_top := t_top) (wL := wL) (wR := wR) (pL := pL)
      (T2_c0 := T2_c0) (t2_c0_extra := t2_c0_extra) (T2_c0_2 := T2_c0_2) (t2_c0_2 := t2_c0_2)
      (cad := 0) (xL := xL) (extra_lo := extra_lo) (aD_lo := aD_lo_i) (aD_hi := aD_hi_i)
      (Q_om := Q_om) (Q_om2 := Q_om2) (dmuD_v := dmuD P c) (T2 := T2) (T3 := T3)
      hwL hwR hpL hQ2 hT2c ht2e (div_nonneg (le_max_left _ _) (le_of_lt hD0)) ht_le hextraL hxL hcf.2.2.2.2 hT3_st hT3_plain
    cases hmkt : mkT3Opt oid t3 st t_top wL wR pL T2_c0 t2_c0_extra T2_c0_2 t2_c0_2 0 xL extra_lo aD_lo_i aD_hi_i with
    | mk sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 =>
      rw [hmkt] at hmk hok; simp only at hok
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
    {mc_box : ONat} {cb : CandBox} {u2_eps ep_tan_box : List DmuEp}
    (hb_spec : (b_exact = 0 → False) ∧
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
  | zero => rw [hbex] at hok; cases hok
  | succ b_ex' =>
    rw [hbex] at hok; simp only at hok
    have ⟨hb_eq, hb_le⟩ := hb_spec.2 (by rw [hbex]; exact Nat.succ_pos b_ex')
    rw [hbex] at hb_eq hb_le
    exact checkOneBin_bex_sound P (vt := VTable.mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows)
      (extra_lo := extra_lo)
      hvt hva hvb hb_eq hb_le hdp1 hdp1_t hpR_lt hy_i_le_yW hxR_le1
      hwL hwR hpL hpR hsL hsR hyL_i hqR_i hb0L_i hb0R_i haDL_i haDR_i hxL hxR
      hgapL (by linarith only [hextraL]) hr0AL hr0AR hQ2 hT2c ht2e hc0L hc0H rfl hc_facts hθ_cand hok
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
    rw [hbex] at hok; cases hok
  | succ b_ex' =>
    rw [hbex] at hok; simp only [fN_eq] at hok
    obtain ⟨xL, xR, hxL_ge, hxR_le, hxL_r, hxR_r, hbin⟩ := checkBinsAux_sound (x := P.X0) hNx_pos (by rw [hX0_add]; exact hX0R)
      Nx 0 (by omega) hNx_pos (by change toR (X0_lo + (dX0 * 0) / Nx) ≤ P.X0; simp only [Nat.mul_zero, Nat.zero_div, Nat.add_zero]; exact hX0L) hok
    rw [hX0_add] at hxR_le
    exact checkOneBin_sound P hvt hvtT hva hvb
      ⟨fun h => (by cases h), fun _ => by rw [← hbex]; exact hb_spec.2 (by rw [hbex]; exact Nat.succ_pos b_ex')⟩
      hdp1 hdp1_t hpR_lt hpL_le hsR1 hyL_le hyR_le haD_hi1 (lt_of_lt_of_le hX0_pos hxL_ge) (le_trans hxR_le hX0_hi1)
      hwL hwR hpL hpR hsL hsR hyL hyR hqL hqR hH0AL hH0A1mp hgL_box hgR_box hgapL haDL haDR hextraL hextraR
      hrwL hrwR hr0AL hr0AR hr0AR_pos hQ2 hT2c ht2e hcb_sound hdmub.1 hdmub.2 hT2_box hxL_r hxR_r hbin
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
    rw [hbex] at hok; cases hok
  | succ b_ex' =>
    rw [hbex] at hrest hok
    rcases hrest with ⟨hb_eq, hb3, hb_le, hdp⟩
    let b_ex := Nat.succ b_ex'
    let wL := Nat.div 65536 b_ex
    let wR := Nat.div (Nat.sub (Nat.add 65536 b_ex) 1) b_ex
    have hwL' : toR wL ≤ P.w := by
      dsimp only [wL, H4Prm.w, H4Prm.b]; rw [hb_eq]; unfold toR
      have h1 : (Nat.div 65536 b_ex : ℝ) * (b_ex : ℝ) ≤ 65536 := by exact_mod_cast Nat.div_mul_le_self 65536 b_ex
      rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr (Nat.succ_pos b_ex'))]; linarith
    have hwR' : P.w ≤ toR wR := by
      dsimp only [wR, H4Prm.w, H4Prm.b]; rw [hb_eq]; unfold toR
      have h1 : 65536 ≤ Nat.div (Nat.sub (Nat.add 65536 b_ex) 1) b_ex * b_ex := by
        have ha := Nat.div_add_mod (65536 + b_ex - 1) b_ex
        have hm := Nat.mod_lt (65536 + b_ex - 1) (show 0 < b_ex from Nat.succ_pos b_ex')
        change 65536 ≤ (65536 + b_ex - 1) / b_ex * b_ex
        rw [Nat.mul_comm]; omega
      have hcast : (65536 : ℝ) ≤ (Nat.div (Nat.sub (Nat.add 65536 b_ex) 1) b_ex : ℝ) * (b_ex : ℝ) := by exact_mod_cast h1
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos b_ex')) (by norm_num)]; linarith
    have hwL_le' : wL ≤ wR := by dsimp only [wL, wR]; exact Nat.div_le_div_right (by change 65536 ≤ 65536 + b_ex - 1; omega)
    have hwR_lt' : wR < 65536 := by
      dsimp only [wR]; change (65536 + b_ex - 1) / b_ex < 65536
      have hb3' : 3 ≤ b_ex := hb3
      exact Nat.div_lt_of_lt_mul (by omega)
    cases hcan : can_Dp1 with
    | true =>
      rw [hcan] at hdp hok; dsimp only at hok
      have hs1 : P.s = 1 := by dsimp only [H4Prm.s, H4Prm.b, H4Prm.dm1]; rw [hdp, div_self (ne_of_gt hdm10)]
      have hpw : P.p = P.w := by dsimp only [H4Prm.p, H4Prm.w, H4Prm.b, H4Prm.dm1]; rw [hdp]
      exact evalTagCont_sound P hvt hvtT hva hvb ⟨(fun h => by cases h), fun _ => ⟨hb_eq, hb_le⟩⟩
        (fun h => by cases h) (fun _ => hdp) hwR_lt' hwL_le' hwR_lt' (le_refl 65536) hyR_le hX0_gt64
        hwL' hwR' (by rw [hs1, show toR 65536 = 1 by norm_num [toR]]) (by rw [hs1, show toR 65536 = 1 by norm_num [toR]])
        (by rw [hpw]; exact hwL') (by rw [hpw]; exact hwR') hyL hyR huL huR hok
    | false =>
      rw [hcan] at hdp hok; dsimp only at hok
      rcases hdp with ⟨hm2, _, _, hpL0, hpR0⟩
      let p_cap := nmin 9363 (Nat.div (Nat.add 65536 b_ex) (Nat.add b_ex 1))
      let pR := nmin sR0 p_cap
      let sL_eff := nmin 65536 (Nat.mul b_ex sL0)
      let sR_eff := nmin 65536 (Nat.mul b_ex pR)
      have hp_cap_ge : P.p ≤ toR p_cap := by
        dsimp only [p_cap]; rw [toR_nmin]; refine le_min hp_le9363 ?_
        have hdm1_ge : b_ex + 1 ≤ P.d - 1 := by omega
        have h1 : P.p ≤ 1 / ((b_ex + 1 : ℕ) : ℝ) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hdm1_ge)
        have h2 : 65536 ≤ Nat.div (Nat.add 65536 b_ex) (Nat.add b_ex 1) * (b_ex + 1) := by
          have ha := Nat.div_add_mod (65536 + b_ex) (b_ex + 1)
          have hm := Nat.mod_lt (65536 + b_ex) (show 0 < b_ex + 1 from Nat.succ_pos b_ex)
          change 65536 ≤ (65536 + b_ex) / (b_ex + 1) * (b_ex + 1)
          rw [Nat.mul_comm]; omega
        have hcast : (65536 : ℝ) ≤ (Nat.div (Nat.add 65536 b_ex) (Nat.add b_ex 1) : ℝ) * ((b_ex + 1 : ℕ) : ℝ) := by exact_mod_cast h2
        have h3 : 1 / ((b_ex + 1 : ℕ) : ℝ) ≤ toR (Nat.div (Nat.add 65536 b_ex) (Nat.add b_ex 1)) := by
          unfold toR; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        exact le_trans h1 h3
      have hpR' : P.p ≤ toR pR := by dsimp only [pR]; rw [toR_nmin]; exact le_min hpR0 hp_cap_ge
      have hpR_le9363 : pR ≤ 9363 := by dsimp only [pR, p_cap]; rw [nmin_eq, nmin_eq]; exact le_trans (min_le_right _ _) (min_le_left _ _)
      have hpR_lt' : pR < 65536 := lt_of_le_of_lt hpR_le9363 (by norm_num)
      have hs_eq : P.s = (b_ex : ℝ) * P.p := by dsimp only [H4Prm.s, H4Prm.p, H4Prm.b]; rw [hb_eq]; ring
      have hsL' : toR sL_eff ≤ P.s := by
        dsimp only [sL_eff]; rw [toR_nmin]; refine le_trans (min_le_right _ _) ?_
        rw [toR_mul_nat, hs_eq]; exact mul_le_mul_of_nonneg_left hpL0 (Nat.cast_nonneg _)
      have hsR' : P.s ≤ toR sR_eff := by
        dsimp only [sR_eff]; rw [toR_nmin, show toR 65536 = 1 by norm_num [toR]]
        refine le_min (by dsimp only [H4Prm.s, H4Prm.b, H4Prm.dm1]; rw [div_le_one hdm10]; exact_mod_cast (show P.d - P.m ≤ P.d - 1 by omega)) ?_
        rw [toR_mul_nat, hs_eq]; exact mul_le_mul_of_nonneg_left hpR' (Nat.cast_nonneg _)
      have hsR1' : sR_eff ≤ 65536 := by dsimp only [sR_eff]; rw [nmin_eq]; exact min_le_left _ _
      exact evalTagCont_sound P hvt hvtT hva hvb ⟨(fun h => by cases h), fun _ => ⟨hb_eq, hb_le⟩⟩
        (fun _ => by omega) (fun h => by cases h) hwR_lt' hwL_le' hpR_lt' hsR1' hyR_le hX0_gt64
        hwL' hwR' hsL' hsR' hpL0 hpR' hyL hyR huL huR hok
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
private lemma vt_v14_0_v : VTableValid (0) (1 / 8) vt_v14_0 := VTableValid_of_bernstein (0) (1 / 8) (163840) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [toR,om4_v,omdA4_v,de4_v,dA4_v]) (fun _ => by refine ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩)
private lemma vt_v14_0_t : VTableTight (0) (1 / 8) vt_v14_0 := by norm_num [VTableTight, vt_v14_0, toR, omdA4_v, de4_v]
private lemma vt_v14_1_v : VTableValid (1 / 8) (3 / 16) vt_v14_1 := VTableValid_of_bernstein (1 / 8) (3 / 16) (5242880) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [toR,om4_v,omdA4_v,de4_v,dA4_v]) (fun _ => by refine ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩)
private lemma vt_v14_1_t : VTableTight (1 / 8) (3 / 16) vt_v14_1 := by norm_num [VTableTight, vt_v14_1, toR, omdA4_v, de4_v]
private lemma vt_v14_10_v : VTableValid (11 / 16) (3 / 4) vt_v14_10 := VTableValid_of_bernstein (11 / 16) (3 / 4) (5242880) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [toR,om4_v,omdA4_v,de4_v,dA4_v]) (fun _ => by refine ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩)
private lemma vt_v14_10_t : VTableTight (11 / 16) (3 / 4) vt_v14_10 := by norm_num [VTableTight, vt_v14_10, toR, omdA4_v, de4_v]
private lemma vt_v14_11_v : VTableValid (3 / 4) (7 / 8) vt_v14_11 := VTableValid_of_bernstein (3 / 4) (7 / 8) (163840) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [toR,om4_v,omdA4_v,de4_v,dA4_v]) (fun _ => by refine ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩)
private lemma vt_v14_11_t : VTableTight (3 / 4) (7 / 8) vt_v14_11 := by norm_num [VTableTight, vt_v14_11, toR, omdA4_v, de4_v]
private lemma vt_v14_12_v : VTableValid (7 / 8) (15 / 16) vt_v14_12 := VTableValid_of_bernstein (7 / 8) (15 / 16) (5242880) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [toR,om4_v,omdA4_v,de4_v,dA4_v]) (fun _ => by refine ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩)
private lemma vt_v14_12_t : VTableTight (7 / 8) (15 / 16) vt_v14_12 := by norm_num [VTableTight, vt_v14_12, toR, omdA4_v, de4_v]
private lemma vt_v14_13_v : VTableValid (15 / 16) (1) vt_v14_13 := VTableValid_of_bernstein (15 / 16) (1) (5242880) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [toR,om4_v,omdA4_v,de4_v,dA4_v]) (fun _ => by refine ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩)
private lemma vt_v14_13_t : VTableTight (15 / 16) (1) vt_v14_13 := by norm_num [VTableTight, vt_v14_13, toR, omdA4_v, de4_v]
private lemma vt_v14_2_v : VTableValid (3 / 16) (1 / 4) vt_v14_2 := VTableValid_of_bernstein (3 / 16) (1 / 4) (5242880) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [toR,om4_v,omdA4_v,de4_v,dA4_v]) (fun _ => by refine ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩)
private lemma vt_v14_2_t : VTableTight (3 / 16) (1 / 4) vt_v14_2 := by norm_num [VTableTight, vt_v14_2, toR, omdA4_v, de4_v]
private lemma vt_v14_3_v : VTableValid (1 / 4) (5 / 16) vt_v14_3 := VTableValid_of_bernstein (1 / 4) (5 / 16) (5242880) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [toR,om4_v,omdA4_v,de4_v,dA4_v]) (fun _ => by refine ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩)
private lemma vt_v14_3_t : VTableTight (1 / 4) (5 / 16) vt_v14_3 := by norm_num [VTableTight, vt_v14_3, toR, omdA4_v, de4_v]
private lemma vt_v14_4_v : VTableValid (5 / 16) (3 / 8) vt_v14_4 := VTableValid_of_bernstein (5 / 16) (3 / 8) (5242880) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [toR,om4_v,omdA4_v,de4_v,dA4_v]) (fun _ => by refine ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩)
private lemma vt_v14_4_t : VTableTight (5 / 16) (3 / 8) vt_v14_4 := by norm_num [VTableTight, vt_v14_4, toR, omdA4_v, de4_v]
private lemma vt_v14_5_v : VTableValid (3 / 8) (7 / 16) vt_v14_5 := VTableValid_of_bernstein (3 / 8) (7 / 16) (5242880) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [toR,om4_v,omdA4_v,de4_v,dA4_v]) (fun _ => by refine ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩)
private lemma vt_v14_5_t : VTableTight (3 / 8) (7 / 16) vt_v14_5 := by norm_num [VTableTight, vt_v14_5, toR, omdA4_v, de4_v]
private lemma vt_v14_6_v : VTableValid (7 / 16) (1 / 2) vt_v14_6 := VTableValid_of_bernstein (7 / 16) (1 / 2) (5242880) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [toR,om4_v,omdA4_v,de4_v,dA4_v]) (fun _ => by refine ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩)
private lemma vt_v14_6_t : VTableTight (7 / 16) (1 / 2) vt_v14_6 := by norm_num [VTableTight, vt_v14_6, toR, omdA4_v, de4_v]
private lemma vt_v14_7_v : VTableValid (1 / 2) (9 / 16) vt_v14_7 := VTableValid_of_bernstein (1 / 2) (9 / 16) (5242880) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [toR,om4_v,omdA4_v,de4_v,dA4_v]) (fun _ => by refine ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩)
private lemma vt_v14_7_t : VTableTight (1 / 2) (9 / 16) vt_v14_7 := by norm_num [VTableTight, vt_v14_7, toR, omdA4_v, de4_v]
private lemma vt_v14_8_v : VTableValid (9 / 16) (5 / 8) vt_v14_8 := VTableValid_of_bernstein (9 / 16) (5 / 8) (5242880) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [toR,om4_v,omdA4_v,de4_v,dA4_v]) (fun _ => by refine ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩)
private lemma vt_v14_8_t : VTableTight (9 / 16) (5 / 8) vt_v14_8 := by norm_num [VTableTight, vt_v14_8, toR, omdA4_v, de4_v]
private lemma vt_v14_9_v : VTableValid (5 / 8) (11 / 16) vt_v14_9 := VTableValid_of_bernstein (5 / 8) (11 / 16) (5242880) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [toR,om4_v,omdA4_v,de4_v,dA4_v]) (fun _ => by refine ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩)
private lemma vt_v14_9_t : VTableTight (5 / 8) (11 / 16) vt_v14_9 := by norm_num [VTableTight, vt_v14_9, toR, omdA4_v, de4_v]
private lemma vt_v8_1_v : VTableValid (1 / 8) (1 / 4) vt_v8_1 := VTableValid_of_bernstein (1 / 8) (1 / 4) (163840) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [toR,om4_v,omdA4_v,de4_v,dA4_v]) (fun _ => by refine ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩)
private lemma vt_v8_1_t : VTableTight (1 / 8) (1 / 4) vt_v8_1 := by norm_num [VTableTight, vt_v8_1, toR, omdA4_v, de4_v]
private lemma vt_v8_2_v : VTableValid (1 / 4) (3 / 8) vt_v8_2 := VTableValid_of_bernstein (1 / 4) (3 / 8) (163840) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [toR,om4_v,omdA4_v,de4_v,dA4_v]) (fun _ => by refine ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩)
private lemma vt_v8_2_t : VTableTight (1 / 4) (3 / 8) vt_v8_2 := by norm_num [VTableTight, vt_v8_2, toR, omdA4_v, de4_v]
private lemma vt_v8_3_v : VTableValid (3 / 8) (1 / 2) vt_v8_3 := VTableValid_of_bernstein (3 / 8) (1 / 2) (163840) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [toR,om4_v,omdA4_v,de4_v,dA4_v]) (fun _ => by refine ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩)
private lemma vt_v8_3_t : VTableTight (3 / 8) (1 / 2) vt_v8_3 := by norm_num [VTableTight, vt_v8_3, toR, omdA4_v, de4_v]
private lemma vt_v8_4_v : VTableValid (1 / 2) (5 / 8) vt_v8_4 := VTableValid_of_bernstein (1 / 2) (5 / 8) (163840) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [toR,om4_v,omdA4_v,de4_v,dA4_v]) (fun _ => by refine ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩)
private lemma vt_v8_4_t : VTableTight (1 / 2) (5 / 8) vt_v8_4 := by norm_num [VTableTight, vt_v8_4, toR, omdA4_v, de4_v]
private lemma vt_v8_5_v : VTableValid (5 / 8) (3 / 4) vt_v8_5 := VTableValid_of_bernstein (5 / 8) (3 / 4) (163840) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [toR,om4_v,omdA4_v,de4_v,dA4_v]) (fun _ => by refine ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩)
private lemma vt_v8_5_t : VTableTight (5 / 8) (3 / 4) vt_v8_5 := by norm_num [VTableTight, vt_v8_5, toR, omdA4_v, de4_v]
private lemma vt_v8_7_v : VTableValid (7 / 8) (1) vt_v8_7 := VTableValid_of_bernstein (7 / 8) (1) (163840) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [toR,om4_v,omdA4_v,de4_v,dA4_v]) (fun _ => by refine ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩)
private lemma vt_v8_7_t : VTableTight (7 / 8) (1) vt_v8_7 := by norm_num [VTableTight, vt_v8_7, toR, omdA4_v, de4_v]
private lemma vt_vb7_0_v : VTableValid (1 / 4) (9 / 32) vt_vb7_0 := VTableValid_of_bernstein (1 / 4) (9 / 32) (167772160) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [toR,om4_v,omdA4_v,de4_v,dA4_v]) (fun _ => by refine ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩)
private lemma vt_vb7_0_t : VTableTight (1 / 4) (9 / 32) vt_vb7_0 := by norm_num [VTableTight, vt_vb7_0, toR, omdA4_v, de4_v]
private lemma vt_vb7_1_v : VTableValid (9 / 32) (5 / 16) vt_vb7_1 := VTableValid_of_bernstein (9 / 32) (5 / 16) (167772160) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [toR,om4_v,omdA4_v,de4_v,dA4_v]) (fun _ => by refine ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩)
private lemma vt_vb7_1_t : VTableTight (9 / 32) (5 / 16) vt_vb7_1 := by norm_num [VTableTight, vt_vb7_1, toR, omdA4_v, de4_v]
private lemma vt_vb7_2_v : VTableValid (5 / 16) (11 / 32) vt_vb7_2 := VTableValid_of_bernstein (5 / 16) (11 / 32) (167772160) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [toR,om4_v,omdA4_v,de4_v,dA4_v]) (fun _ => by refine ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩)
private lemma vt_vb7_2_t : VTableTight (5 / 16) (11 / 32) vt_vb7_2 := by norm_num [VTableTight, vt_vb7_2, toR, omdA4_v, de4_v]
private lemma vt_vb7_3_v : VTableValid (11 / 32) (3 / 8) vt_vb7_3 := VTableValid_of_bernstein (11 / 32) (3 / 8) (167772160) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [toR,om4_v,omdA4_v,de4_v,dA4_v]) (fun _ => by refine ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩)
private lemma vt_vb7_3_t : VTableTight (11 / 32) (3 / 8) vt_vb7_3 := by norm_num [VTableTight, vt_vb7_3, toR, omdA4_v, de4_v]
private lemma vt_vb7_4_v : VTableValid (3 / 8) (13 / 32) vt_vb7_4 := VTableValid_of_bernstein (3 / 8) (13 / 32) (167772160) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [toR,om4_v,omdA4_v,de4_v,dA4_v]) (fun _ => by refine ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩)
private lemma vt_vb7_4_t : VTableTight (3 / 8) (13 / 32) vt_vb7_4 := by norm_num [VTableTight, vt_vb7_4, toR, omdA4_v, de4_v]
private lemma vt_vb7_5_v : VTableValid (13 / 32) (7 / 16) vt_vb7_5 := VTableValid_of_bernstein (13 / 32) (7 / 16) (167772160) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [toR,om4_v,omdA4_v,de4_v,dA4_v]) (fun _ => by refine ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩)
private lemma vt_vb7_5_t : VTableTight (13 / 32) (7 / 16) vt_vb7_5 := by norm_num [VTableTight, vt_vb7_5, toR, omdA4_v, de4_v]
private lemma vt_vb7_6_v : VTableValid (7 / 16) (15 / 32) vt_vb7_6 := VTableValid_of_bernstein (7 / 16) (15 / 32) (167772160) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [toR,om4_v,omdA4_v,de4_v,dA4_v]) (fun _ => by refine ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩)
private lemma vt_vb7_6_t : VTableTight (7 / 16) (15 / 32) vt_vb7_6 := by norm_num [VTableTight, vt_vb7_6, toR, omdA4_v, de4_v]
private lemma vt_vb7_7_v : VTableValid (15 / 32) (1 / 2) vt_vb7_7 := VTableValid_of_bernstein (15 / 32) (1 / 2) (167772160) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [toR,om4_v,omdA4_v,de4_v,dA4_v]) (fun _ => by refine ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩)
private lemma vt_vb7_7_t : VTableTight (15 / 32) (1 / 2) vt_vb7_7 := by norm_num [VTableTight, vt_vb7_7, toR, omdA4_v, de4_v]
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
private lemma goAB (P : H4Prm) (hX0 : 1 / 1024 < P.X0) (hm1 : P.m = 1)
    (hy0 : toR 0 ≤ P.y) (hy1 : P.y ≤ toR 65536) (hu0 : toR 0 ≤ P.u)
    {b_ex : Nat} (hbe : P.d - P.m = b_ex) (hb65 : b_ex ≤ 65536)
    ⦃a_v b_v : ℝ⦄ ⦃vt : VTable⦄ (hv : VTableValid a_v b_v vt) (ht : VTableTight a_v b_v vt)
    (hva : a_v ≤ P.v) (hvb : P.v ≤ b_v) ⦃uR : Nat⦄
    (f : (∀ {xs code wL wR sL sR yL yR uL uR}, PLift (checkBatch twAll xs = true) → ShardSpec.mk vt b_ex true code wL wR sL sR yL yR uL uR ∈ xs → InBox P b_ex true wL wR sL sR yL yR uL uR → Goal P) → InBox P b_ex true 0 0 65536 65536 0 65536 0 uR → Goal P)
    (hbr : b_v = toR uR) : Goal P := by
  have hb3 : 3 ≤ b_ex := by have := P.hmd; omega
  have huR65 : uR ≤ 65536 := by
    have hb1 : b_v ≤ 1 := by cases vt; exact hv.2.2.1
    rw [hbr] at hb1; unfold toR at hb1; exact_mod_cast (show (uR : ℝ) ≤ 65536 by linarith)
  exact f (fun hc hm hi => checkBatch_sound P hc.down hm hv ht hva hvb hX0 hi)
    ⟨by omega, by omega, hy0, hy1, by omega, huR65, hu0, H4Prm_u_le_vR P hvb hbr,
      by cases b_ex with | zero => omega | succ _ => exact ⟨hbe, hb3, hb65, hm1⟩⟩
private lemma solve_AB_7 (P : H4Prm) (hX0 : 1 / 1024 < P.X0) (hm1 : P.m = 1) (hbe : P.d - P.m = 7) : Goal P := by
 have hv0 : (0 : ℝ) ≤ P.v := le_of_lt P.basics.2.2.2.2.2.2.1; have hv1 : P.v ≤ 1 := P.basics.2.2.2.2.2.2.2.1
 have ⟨hy0, hy1, hu0⟩ := H4Prm_yu_bounds P
 have J := goAB P hX0 hm1 hy0 hy1 hu0 hbe (by omega)
 rcases le_total P.v (7 / 16) with hvl | hvr
 ·
  rcases le_total P.v (9 / 32) with hvl | hvr
  ·
   rcases le_total P.v (3 / 16) with hvl | hvr
   ·
    rcases le_total P.v (1 / 8) with hvl | hvr
    ·
     exact J vt_v14_0_v vt_v14_0_t hv0 hvl (fun G => (G c52 M0)) (by norm_num [toR])
    ·
     exact J vt_v14_1_v vt_v14_1_t hvr hvl (fun G => (G c7 M0)) (by norm_num [toR])
   ·
    rcases le_total P.v (1 / 4) with hvl | hvr
    ·
     exact J vt_v14_2_v vt_v14_2_t hvr hvl (fun G => (SpY (SpY (G c12 M0) (G c40 (Ms M0))) (G c18 (Ms M0)))) (by norm_num [toR])
    ·
     exact J vt_vb7_0_v vt_vb7_0_t hvr hvl (fun G => (SpY (SpY (G c28 M0) (G c64 (Ms M0))) (G c20 (Ms M0)))) (by norm_num [toR])
  ·
   rcases le_total P.v (11 / 32) with hvl | hvr
   ·
    rcases le_total P.v (5 / 16) with hvl | hvr
    ·
     exact J vt_vb7_1_v vt_vb7_1_t hvr hvl (fun G => (SpY (SpY (SpY (G c61 (Ms (Ms M0))) (G c40 M0)) (G c43 (Ms M0))) (G c22 (Ms M0)))) (by norm_num [toR])
    ·
     exact J vt_vb7_2_v vt_vb7_2_t hvr hvl (fun G => (SpY (SpY (SpY (G c53 (Ms M0)) (SpU (G c22 M0) (G c25 (Ms M0)))) (G c63 (Ms M0))) (G c23 (Ms M0)))) (by norm_num [toR])
   ·
    rcases le_total P.v (3 / 8) with hvl | hvr
    ·
     exact J vt_vb7_3_v vt_vb7_3_t hvr hvl (fun G => (SpY (SpY (SpY (G c61 (Ms M0)) (SpU (SpY (SpU (G c48 M0) (G c62 (Ms M0))) (G c35 (Ms M0))) (G c28 (Ms M0)))) (G c37 (Ms M0))) (G c24 (Ms M0)))) (by norm_num [toR])
    ·
     rcases le_total P.v (13 / 32) with hvl | hvr
     ·
      exact J vt_vb7_4_v vt_vb7_4_t hvr hvl (fun G => (SpY (SpY (SpY (G c60 (Ms M0)) (SpU (SpY (SpU (G c55 M0) (G c59 (Ms M0))) (G c64 (Ms (Ms (Ms (Ms (Ms M0))))))) (G c32 (Ms M0)))) (G c64 (Ms (Ms M0)))) (G c21 (Ms M0)))) (by norm_num [toR])
     ·
      exact J vt_vb7_5_v vt_vb7_5_t hvr hvl (fun G => (SpY (SpY (SpY (G c55 (Ms M0)) (SpU (SpY (G c19 M0) (G c33 (Ms M0))) (G c65 M0))) (G c39 (Ms M0))) (G c65 (Ms (Ms (Ms (Ms M0))))))) (by norm_num [toR])
 ·
  rcases le_total P.v (5 / 8) with hvl | hvr
  ·
   rcases le_total P.v (1 / 2) with hvl | hvr
   ·
    rcases le_total P.v (15 / 32) with hvl | hvr
    ·
     exact J vt_vb7_6_v vt_vb7_6_t hvr hvl (fun G => (SpY (SpY (SpY (G c62 (Ms (Ms M0))) (SpU (G c29 M0) (G c65 (Ms M0)))) (G c63 (Ms (Ms M0)))) (G c65 (Ms (Ms (Ms (Ms (Ms M0)))))))) (by norm_num [toR])
    ·
     exact J vt_vb7_7_v vt_vb7_7_t hvr hvl (fun G => (SpY (SpY (SpY (G c62 M0) (G c27 M0)) (G c44 (Ms M0))) (G c65 (Ms (Ms (Ms (Ms (Ms (Ms M0))))))))) (by norm_num [toR])
   ·
    rcases le_total P.v (9 / 16) with hvl | hvr
    ·
     exact J vt_v14_7_v vt_v14_7_t hvr hvl (fun G => (SpY (SpY (SpU (SpY (G c54 (Ms M0)) (SpU (G c51 (Ms M0)) (G c34 M0))) (G c63 (Ms (Ms (Ms M0))))) (G c46 (Ms M0))) (G c19 (Ms M0)))) (by norm_num [toR])
    ·
     exact J vt_v14_8_v vt_v14_8_t hvr hvl (fun G => (SpY (SpY (SpU (SpY (G c56 (Ms M0)) (G c45 M0)) (G c45 (Ms M0))) (G c41 (Ms M0))) (G c14 (Ms M0)))) (by norm_num [toR])
  ·
   rcases le_total P.v (3 / 4) with hvl | hvr
   ·
    rcases le_total P.v (11 / 16) with hvl | hvr
    ·
     exact J vt_v14_9_v vt_v14_9_t hvr hvl (fun G => (SpY (SpY (SpU (G c18 M0) (G c38 (Ms M0))) (G c42 (Ms M0))) (G c15 (Ms M0)))) (by norm_num [toR])
    ·
     exact J vt_v14_10_v vt_v14_10_t hvr hvl (fun G => (SpY (SpY (G c14 M0) (G c36 (Ms M0))) (G c13 (Ms M0)))) (by norm_num [toR])
   ·
    rcases le_total P.v (7 / 8) with hvl | hvr
    ·
     exact J vt_v14_11_v vt_v14_11_t hvr hvl (fun G => (SpY (SpY (SpU (G c35 M0) (G c50 (Ms M0))) (G c47 (Ms M0))) (G c16 (Ms M0)))) (by norm_num [toR])
    ·
     rcases le_total P.v (15 / 16) with hvl | hvr
     ·
      exact J vt_v14_12_v vt_v14_12_t hvr hvl (fun G => (G c41 M0)) (by norm_num [toR])
     ·
      exact J vt_v14_13_v vt_v14_13_t hvr hv1 (fun G => (G c36 M0)) (by norm_num [toR])
private lemma solve_AB_8 (P : H4Prm) (hX0 : 1 / 1024 < P.X0) (hm1 : P.m = 1) (hbe : P.d - P.m = 8) : Goal P := by
 have hv0 : (0 : ℝ) ≤ P.v := le_of_lt P.basics.2.2.2.2.2.2.1; have hv1 : P.v ≤ 1 := P.basics.2.2.2.2.2.2.2.1
 have ⟨hy0, hy1, hu0⟩ := H4Prm_yu_bounds P
 have J := goAB P hX0 hm1 hy0 hy1 hu0 hbe (by omega)
 rcases le_total P.v (1 / 2) with hvl | hvr
 ·
  rcases le_total P.v (1 / 4) with hvl | hvr
  ·
   rcases le_total P.v (1 / 8) with hvl | hvr
   ·
    exact J vt_v14_0_v vt_v14_0_t hv0 hvl (fun G => (G c58 M0)) (by norm_num [toR])
   ·
    rcases le_total P.v (3 / 16) with hvl | hvr
    ·
     exact J vt_v14_1_v vt_v14_1_t hvr hvl (fun G => (G c54 M0)) (by norm_num [toR])
    ·
     exact J vt_v14_2_v vt_v14_2_t hvr hvl (fun G => (G c42 M0)) (by norm_num [toR])
  ·
   rcases le_total P.v (3 / 8) with hvl | hvr
   ·
    rcases le_total P.v (5 / 16) with hvl | hvr
    ·
     exact J vt_v14_3_v vt_v14_3_t hvr hvl (fun G => (G c3 M0)) (by norm_num [toR])
    ·
     exact J vt_v14_4_v vt_v14_4_t hvr hvl (fun G => (SpY (SpY (G c25 M0) (G c63 (Ms (Ms (Ms (Ms M0)))))) (G c17 (Ms M0)))) (by norm_num [toR])
   ·
    rcases le_total P.v (7 / 16) with hvl | hvr
    ·
     exact J vt_v14_5_v vt_v14_5_t hvr hvl (fun G => (SpY (SpY (SpY (G c60 M0) (G c49 M0)) (G c64 M0)) (G c66 M0))) (by norm_num [toR])
    ·
     exact J vt_v14_6_v vt_v14_6_t hvr hvl (fun G => (SpY (SpY (G c1 M0) (G c64 (Ms (Ms (Ms (Ms M0)))))) (G c26 (Ms M0)))) (by norm_num [toR])
 ·
  rcases le_total P.v (11 / 16) with hvl | hvr
  ·
   rcases le_total P.v (9 / 16) with hvl | hvr
   ·
    exact J vt_v14_7_v vt_v14_7_t hvr hvl (fun G => (SpY (G c5 M0) (G c31 (Ms M0)))) (by norm_num [toR])
   ·
    rcases le_total P.v (5 / 8) with hvl | hvr
    ·
     exact J vt_v14_8_v vt_v14_8_t hvr hvl (fun G => (SpY (G c15 M0) (G c59 (Ms (Ms M0))))) (by norm_num [toR])
    ·
     exact J vt_v14_9_v vt_v14_9_t hvr hvl (fun G => (SpY (G c4 M0) (G c65 (Ms (Ms (Ms (Ms (Ms (Ms (Ms M0)))))))))) (by norm_num [toR])
  ·
   rcases le_total P.v (7 / 8) with hvl | hvr
   ·
    rcases le_total P.v (3 / 4) with hvl | hvr
    ·
     exact J vt_v14_10_v vt_v14_10_t hvr hvl (fun G => (G c37 M0)) (by norm_num [toR])
    ·
     exact J vt_v14_11_v vt_v14_11_t hvr hvl (fun G => (G c16 M0)) (by norm_num [toR])
   ·
    rcases le_total P.v (15 / 16) with hvl | hvr
    ·
     exact J vt_v14_12_v vt_v14_12_t hvr hvl (fun G => (G c51 M0)) (by norm_num [toR])
    ·
     exact J vt_v14_13_v vt_v14_13_t hvr hv1 (fun G => (G c56 M0)) (by norm_num [toR])
private lemma solve_AB_9 (P : H4Prm) (hX0 : 1 / 1024 < P.X0) (hm1 : P.m = 1) (hbe : P.d - P.m = 9) : Goal P := by
 have hv0 : (0 : ℝ) ≤ P.v := le_of_lt P.basics.2.2.2.2.2.2.1; have hv1 : P.v ≤ 1 := P.basics.2.2.2.2.2.2.2.1
 have ⟨hy0, hy1, hu0⟩ := H4Prm_yu_bounds P
 have J := goAB P hX0 hm1 hy0 hy1 hu0 hbe (by omega)
 rcases le_total P.v (1 / 2) with hvl | hvr
 ·
  rcases le_total P.v (1 / 4) with hvl | hvr
  ·
   rcases le_total P.v (1 / 8) with hvl | hvr
   ·
    exact J vt_v14_0_v vt_v14_0_t hv0 hvl (fun G => (G c57 (Ms M0))) (by norm_num [toR])
   ·
    rcases le_total P.v (3 / 16) with hvl | hvr
    ·
     exact J vt_v14_1_v vt_v14_1_t hvr hvl (fun G => (G c57 M0)) (by norm_num [toR])
    ·
     exact J vt_v14_2_v vt_v14_2_t hvr hvl (fun G => (G c44 M0)) (by norm_num [toR])
  ·
   rcases le_total P.v (3 / 8) with hvl | hvr
   ·
    rcases le_total P.v (5 / 16) with hvl | hvr
    ·
     exact J vt_v14_3_v vt_v14_3_t hvr hvl (fun G => (G c39 M0)) (by norm_num [toR])
    ·
     exact J vt_v14_4_v vt_v14_4_t hvr hvl (fun G => (SpY (G c13 M0) (G c65 (Ms (Ms (Ms (Ms (Ms (Ms (Ms (Ms M0))))))))))) (by norm_num [toR])
   ·
    rcases le_total P.v (7 / 16) with hvl | hvr
    ·
     exact J vt_v14_5_v vt_v14_5_t hvr hvl (fun G => (G c9 M0)) (by norm_num [toR])
    ·
     exact J vt_v14_6_v vt_v14_6_t hvr hvl (fun G => (SpY (G c2 M0) (G c27 (Ms M0)))) (by norm_num [toR])
 ·
  rcases le_total P.v (11 / 16) with hvl | hvr
  ·
   rcases le_total P.v (9 / 16) with hvl | hvr
   ·
    exact J vt_v14_7_v vt_v14_7_t hvr hvl (fun G => (G c10 M0)) (by norm_num [toR])
   ·
    rcases le_total P.v (5 / 8) with hvl | hvr
    ·
     exact J vt_v14_8_v vt_v14_8_t hvr hvl (fun G => (G c20 M0)) (by norm_num [toR])
    ·
     exact J vt_v14_9_v vt_v14_9_t hvr hvl (fun G => (G c21 M0)) (by norm_num [toR])
  ·
   rcases le_total P.v (7 / 8) with hvl | hvr
   ·
    rcases le_total P.v (3 / 4) with hvl | hvr
    ·
     exact J vt_v14_10_v vt_v14_10_t hvr hvl (fun G => (G c46 M0)) (by norm_num [toR])
    ·
     exact J vt_v14_11_v vt_v14_11_t hvr hvl (fun G => (G c32 M0)) (by norm_num [toR])
   ·
    rcases le_total P.v (15 / 16) with hvl | hvr
    ·
     exact J vt_v14_12_v vt_v14_12_t hvr hvl (fun G => (G c53 M0)) (by norm_num [toR])
    ·
     exact J vt_v14_13_v vt_v14_13_t hvr hv1 (fun G => (G c50 M0)) (by norm_num [toR])
private lemma solve_AB_10 (P : H4Prm) (hX0 : 1 / 1024 < P.X0) (hm1 : P.m = 1) (hbe : P.d - P.m = 10) : Goal P := by
 have hv0 : (0 : ℝ) ≤ P.v := le_of_lt P.basics.2.2.2.2.2.2.1; have hv1 : P.v ≤ 1 := P.basics.2.2.2.2.2.2.2.1
 have ⟨hy0, hy1, hu0⟩ := H4Prm_yu_bounds P
 have J := goAB P hX0 hm1 hy0 hy1 hu0 hbe (by omega)
 rcases le_total P.v (1 / 2) with hvl | hvr
 ·
  rcases le_total P.v (1 / 4) with hvl | hvr
  ·
   rcases le_total P.v (1 / 8) with hvl | hvr
   ·
    exact J vt_v14_0_v vt_v14_0_t hv0 hvl (fun G => (G c59 M0)) (by norm_num [toR])
   ·
    exact J vt_v8_1_v vt_v8_1_t hvr hvl (fun G => (SpY (SpY (G c33 M0) (G c64 (Ms (Ms (Ms M0))))) (G c12 (Ms M0)))) (by norm_num [toR])
  ·
   rcases le_total P.v (3 / 8) with hvl | hvr
   ·
    exact J vt_v8_2_v vt_v8_2_t hvr hvl (fun G => (SpY (SpY (SpY (G c30 M0) (G c61 M0)) (G c60 (Ms (Ms M0)))) (G c34 (Ms M0)))) (by norm_num [toR])
   ·
    exact J vt_v8_3_v vt_v8_3_t hvr hvl (fun G => (SpY (SpY (G c0 M0) (G c49 (Ms M0))) (G c29 (Ms M0)))) (by norm_num [toR])
 ·
  rcases le_total P.v (3 / 4) with hvl | hvr
  ·
   rcases le_total P.v (5 / 8) with hvl | hvr
   ·
    exact J vt_v8_4_v vt_v8_4_t hvr hvl (fun G => (SpY (SpY (G c43 M0) (G c48 (Ms M0))) (G c65 (Ms (Ms (Ms (Ms (Ms (Ms (Ms (Ms (Ms M0)))))))))))) (by norm_num [toR])
   ·
    exact J vt_v8_5_v vt_v8_5_t hvr hvl (fun G => (G c11 M0)) (by norm_num [toR])
  ·
   rcases le_total P.v (7 / 8) with hvl | hvr
   ·
    exact J vt_v14_11_v vt_v14_11_t hvr hvl (fun G => (G c23 M0)) (by norm_num [toR])
   ·
    exact J vt_v8_7_v vt_v8_7_t hvr hv1 (fun G => (G c24 M0)) (by norm_num [toR])
private lemma solve_AB_11 (P : H4Prm) (hX0 : 1 / 1024 < P.X0) (hm1 : P.m = 1) (hbe : P.d - P.m = 11) : Goal P := by
 have hv0 : (0 : ℝ) ≤ P.v := le_of_lt P.basics.2.2.2.2.2.2.1; have hv1 : P.v ≤ 1 := P.basics.2.2.2.2.2.2.2.1
 have ⟨hy0, hy1, hu0⟩ := H4Prm_yu_bounds P
 have J := goAB P hX0 hm1 hy0 hy1 hu0 hbe (by omega)
 rcases le_total P.v (1 / 2) with hvl | hvr
 ·
  rcases le_total P.v (1 / 4) with hvl | hvr
  ·
   rcases le_total P.v (1 / 8) with hvl | hvr
   ·
    exact J vt_v14_0_v vt_v14_0_t hv0 hvl (fun G => (G c58 (Ms M0))) (by norm_num [toR])
   ·
    exact J vt_v8_1_v vt_v8_1_t hvr hvl (fun G => (SpY (G c6 M0) (G c66 (Ms M0)))) (by norm_num [toR])
  ·
   rcases le_total P.v (3 / 8) with hvl | hvr
   ·
    exact J vt_v8_2_v vt_v8_2_t hvr hvl (fun G => (SpY (SpY (G c26 M0) (G c52 (Ms M0))) (G c65 (Ms (Ms M0))))) (by norm_num [toR])
   ·
    exact J vt_v8_3_v vt_v8_3_t hvr hvl (fun G => (SpY (SpY (G c31 M0) (G c63 M0)) (G c30 (Ms M0)))) (by norm_num [toR])
 ·
  rcases le_total P.v (3 / 4) with hvl | hvr
  ·
   rcases le_total P.v (5 / 8) with hvl | hvr
   ·
    exact J vt_v8_4_v vt_v8_4_t hvr hvl (fun G => (SpY (G c17 M0) (G c65 (Ms (Ms (Ms M0)))))) (by norm_num [toR])
   ·
    exact J vt_v8_5_v vt_v8_5_t hvr hvl (fun G => (G c8 M0)) (by norm_num [toR])
  ·
   rcases le_total P.v (7 / 8) with hvl | hvr
   ·
    exact J vt_v14_11_v vt_v14_11_t hvr hvl (fun G => (G c38 M0)) (by norm_num [toR])
   ·
    exact J vt_v8_7_v vt_v8_7_t hvr hv1 (fun G => (G c47 M0)) (by norm_num [toR])
private lemma solve_regime (P : H4Prm) (hX0 : 1 / 1024 < P.X0) (hbR : P.d - P.m ≤ 11) (hm1 : P.m = 1) : Goal P := by
 have hb7 : 7 ≤ P.d - P.m := by have := P.hd; omega
 interval_cases hb : P.d - P.m
 · exact solve_AB_7 P hX0 hm1 hb
 · exact solve_AB_8 P hX0 hm1 hb
 · exact solve_AB_9 P hX0 hm1 hb
 · exact solve_AB_10 P hX0 hm1 hb
 · exact solve_AB_11 P hX0 hm1 hb
end OMA.H4AB1
theorem OMA.solution : OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro d m r1 r0 e hd hm hmd hr1 hr0 he hr1e srH th xV y hH4 hX0 hbR hm1
  obtain ⟨α, hval, hP⟩ := OMA.H4AB1.solve_regime ⟨d, m, r1, r0, e, hd, hm, hmd, hr1, hr0, he, hr1e, hH4⟩ hX0 hbR hm1
  exact ⟨α, hval.1, hval.2, hP⟩
