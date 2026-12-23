import OMAReductions.R_mo_264127_R1_H2_R1_H4_R1_H2_R1
import Mathlib

namespace OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1_H3_R1

def H1 : Prop :=
 ∀ d m r1 r0 e : ℕ, 8 ≤ d → 1 ≤ m → m+3 ≤ d → d - m < r1 → 1 ≤ r0 → 1 ≤ e →
 r1+e ≤ (d - 1)*(d - m) →
 let srH : ℕ → ℕ → ℕ → ℕ → ℝ := fun k a1 a0 ae =>
  if a1 ≤ d - k then min (a0 : ℝ) ae else
  let ys := ((a1 : ℝ) - ↑(d - k)) / (↑(d - 2)*↑(d - k))
  let A := 5*(a0 : ℝ) / (5+ys); let β := 16*ys / (16*ys+1)
  let R := if A+ae = 0 then 0 else A*ae*(A ^ 2+3*A*ae+(ae : ℝ) ^ 2) / (A+ae) ^ 3
  (1 - β)*min A ae+β*R
 let th : ℕ → ℕ → ℕ → ℕ → ℝ := fun k a1 a0 ae =>
  if k ≤ d - 2 then (((a1 : ℝ)+srH k a1 a0 ae) / ↑(d - k) - k) / ↑(d - 1 - k) else 0
 let xV : ℕ → ℝ → ℝ := fun k θ => (k : ℝ)+θ*((d : ℝ) - 1 - k)
 let y : ℝ := ((r1 : ℝ) - ↑(d - m)) / (↑(d - 2)*↑(d - m))
 5*r0 ≤ (5+y)*e → 1 / 1024 < xV m (th m r1 r0 e) / ↑(d - 1) → 18 ≤ d - m → m = 1 →
 ∃ α : ℝ, 0 ≤ α ∧
 (∀ (a du w : Fin (d - m) → ℕ), (∑ r, a r = r1) → (∑ r, w r = e) →
 (∀ r, a r+du r+w r ≤ d - 1 ∧ du r ≤ d - m - 1 ∧ r1 - a r+du r+(e - w r) ≤ (d - 1)*(d - m - 1)) →
 -α ≤ ∑ r, (a r : ℝ)*(th m r1 r0 e - th (m+1) (r1 - a r+du r) (r0+w r) (e - w r))) ∧
 (∀ c, c ≤ d - m ∧ c ≤ d - 1 ∧ c ≤ e →
 let θ0 := th m r1 r0 e; let θW := th m (r1+c) (r0+d - 2 - c) (e - c)
 let H0 := srH m r1 r0 e; let μ0 := ↑(d - m)*xV m θ0; let μW := ↑(d - m)*xV m θW
 let x1 := xV (m+1) θ0; let C1 := (↑(d - (m+1)) : ℝ)*↑(d - 1 - (m+1))
 let B1 := ∑ j ∈ Finset.Ico (m+1) (d - 1), ↑(d - 1 - j) / (xV j θ0*(xV j θ0 - 1))
 let P1 := ∏ j ∈ Finset.Ico (m+1) (d - 1), xV j (max θ0 θW)*(xV j θ0 - 1) / (xV j θ0*(xV j (max θ0 θW) - 1))
 let Q0 := H0*↑(d - m) - (r0 - H0)*max 0 (μW - μ0) / (xV m θ0 - 1) - r0*max μ0 μW*(1 - P1)
 let Mlin := max 0 (max μ0 μW - ↑(d - (m+1))*x1 - 1)*B1+C1 / x1
 let Mc := ↑(d - (m+1))*xV (m+2) θ0*∑ j ∈ Finset.Ico (m+2) (d - 1), ↑(d - 1 - j) / (xV j θ0*(xV j θ0 - 1))
 α*(Mlin+(1 - 1 / x1)*Mc) ≤ Q0 ∧ α*(Mlin+Mc) ≤ H0+Q0)

def H2 : Prop :=
 ∀ d m r1 r0 e : ℕ, 8 ≤ d → 1 ≤ m → m+3 ≤ d → d - m < r1 → 1 ≤ r0 → 1 ≤ e →
 r1+e ≤ (d - 1)*(d - m) →
 let srH : ℕ → ℕ → ℕ → ℕ → ℝ := fun k a1 a0 ae =>
  if a1 ≤ d - k then min (a0 : ℝ) ae else
  let ys := ((a1 : ℝ) - ↑(d - k)) / (↑(d - 2)*↑(d - k))
  let A := 5*(a0 : ℝ) / (5+ys); let β := 16*ys / (16*ys+1)
  let R := if A+ae = 0 then 0 else A*ae*(A ^ 2+3*A*ae+(ae : ℝ) ^ 2) / (A+ae) ^ 3
  (1 - β)*min A ae+β*R
 let th : ℕ → ℕ → ℕ → ℕ → ℝ := fun k a1 a0 ae =>
  if k ≤ d - 2 then (((a1 : ℝ)+srH k a1 a0 ae) / ↑(d - k) - k) / ↑(d - 1 - k) else 0
 let xV : ℕ → ℝ → ℝ := fun k θ => (k : ℝ)+θ*((d : ℝ) - 1 - k)
 let y : ℝ := ((r1 : ℝ) - ↑(d - m)) / (↑(d - 2)*↑(d - m))
 5*r0 ≤ (5+y)*e → 1 / 1024 < xV m (th m r1 r0 e) / ↑(d - 1) → 18 ≤ d - m → 2 ≤ m → (5*(r0 : ℝ) / (5+y)) / (e : ℝ) ≤ 3 / 8 →
 ∃ α : ℝ, 0 ≤ α ∧
 (∀ (a du w : Fin (d - m) → ℕ), (∑ r, a r = r1) → (∑ r, w r = e) →
 (∀ r, a r+du r+w r ≤ d - 1 ∧ du r ≤ d - m - 1 ∧ r1 - a r+du r+(e - w r) ≤ (d - 1)*(d - m - 1)) →
 -α ≤ ∑ r, (a r : ℝ)*(th m r1 r0 e - th (m+1) (r1 - a r+du r) (r0+w r) (e - w r))) ∧
 (∀ c, c ≤ d - m ∧ c ≤ d - 1 ∧ c ≤ e →
 let θ0 := th m r1 r0 e; let θW := th m (r1+c) (r0+d - 2 - c) (e - c)
 let H0 := srH m r1 r0 e; let μ0 := ↑(d - m)*xV m θ0; let μW := ↑(d - m)*xV m θW
 let x1 := xV (m+1) θ0; let C1 := (↑(d - (m+1)) : ℝ)*↑(d - 1 - (m+1))
 let B1 := ∑ j ∈ Finset.Ico (m+1) (d - 1), ↑(d - 1 - j) / (xV j θ0*(xV j θ0 - 1))
 let P1 := ∏ j ∈ Finset.Ico (m+1) (d - 1), xV j (max θ0 θW)*(xV j θ0 - 1) / (xV j θ0*(xV j (max θ0 θW) - 1))
 let Q0 := H0*↑(d - m) - (r0 - H0)*max 0 (μW - μ0) / (xV m θ0 - 1) - r0*max μ0 μW*(1 - P1)
 let Mlin := max 0 (max μ0 μW - ↑(d - (m+1))*x1 - 1)*B1+C1 / x1
 let Mc := ↑(d - (m+1))*xV (m+2) θ0*∑ j ∈ Finset.Ico (m+2) (d - 1), ↑(d - 1 - j) / (xV j θ0*(xV j θ0 - 1))
 α*(Mlin+(1 - 1 / x1)*Mc) ≤ Q0 ∧ α*(Mlin+Mc) ≤ H0+Q0)

def H3 : Prop :=
 ∀ d m r1 r0 e : ℕ, 8 ≤ d → 1 ≤ m → m+3 ≤ d → d - m < r1 → 1 ≤ r0 → 1 ≤ e →
 r1+e ≤ (d - 1)*(d - m) →
 let srH : ℕ → ℕ → ℕ → ℕ → ℝ := fun k a1 a0 ae =>
  if a1 ≤ d - k then min (a0 : ℝ) ae else
  let ys := ((a1 : ℝ) - ↑(d - k)) / (↑(d - 2)*↑(d - k))
  let A := 5*(a0 : ℝ) / (5+ys); let β := 16*ys / (16*ys+1)
  let R := if A+ae = 0 then 0 else A*ae*(A ^ 2+3*A*ae+(ae : ℝ) ^ 2) / (A+ae) ^ 3
  (1 - β)*min A ae+β*R
 let th : ℕ → ℕ → ℕ → ℕ → ℝ := fun k a1 a0 ae =>
  if k ≤ d - 2 then (((a1 : ℝ)+srH k a1 a0 ae) / ↑(d - k) - k) / ↑(d - 1 - k) else 0
 let xV : ℕ → ℝ → ℝ := fun k θ => (k : ℝ)+θ*((d : ℝ) - 1 - k)
 let y : ℝ := ((r1 : ℝ) - ↑(d - m)) / (↑(d - 2)*↑(d - m))
 5*r0 ≤ (5+y)*e → 1 / 1024 < xV m (th m r1 r0 e) / ↑(d - 1) → 18 ≤ d - m → 2 ≤ m → 3 / 8 ≤ (5*(r0 : ℝ) / (5+y)) / (e : ℝ) →
 ∃ α : ℝ, 0 ≤ α ∧
 (∀ (a du w : Fin (d - m) → ℕ), (∑ r, a r = r1) → (∑ r, w r = e) →
 (∀ r, a r+du r+w r ≤ d - 1 ∧ du r ≤ d - m - 1 ∧ r1 - a r+du r+(e - w r) ≤ (d - 1)*(d - m - 1)) →
 -α ≤ ∑ r, (a r : ℝ)*(th m r1 r0 e - th (m+1) (r1 - a r+du r) (r0+w r) (e - w r))) ∧
 (∀ c, c ≤ d - m ∧ c ≤ d - 1 ∧ c ≤ e →
 let θ0 := th m r1 r0 e; let θW := th m (r1+c) (r0+d - 2 - c) (e - c)
 let H0 := srH m r1 r0 e; let μ0 := ↑(d - m)*xV m θ0; let μW := ↑(d - m)*xV m θW
 let x1 := xV (m+1) θ0; let C1 := (↑(d - (m+1)) : ℝ)*↑(d - 1 - (m+1))
 let B1 := ∑ j ∈ Finset.Ico (m+1) (d - 1), ↑(d - 1 - j) / (xV j θ0*(xV j θ0 - 1))
 let P1 := ∏ j ∈ Finset.Ico (m+1) (d - 1), xV j (max θ0 θW)*(xV j θ0 - 1) / (xV j θ0*(xV j (max θ0 θW) - 1))
 let Q0 := H0*↑(d - m) - (r0 - H0)*max 0 (μW - μ0) / (xV m θ0 - 1) - r0*max μ0 μW*(1 - P1)
 let Mlin := max 0 (max μ0 μW - ↑(d - (m+1))*x1 - 1)*B1+C1 / x1
 let Mc := ↑(d - (m+1))*xV (m+2) θ0*∑ j ∈ Finset.Ico (m+2) (d - 1), ↑(d - 1 - j) / (xV j θ0*(xV j θ0 - 1))
 α*(Mlin+(1 - 1 / x1)*Mc) ≤ Q0 ∧ α*(Mlin+Mc) ≤ H0+Q0)

open scoped BigOperators

theorem main : H1 → H2 → H3 → OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro h1 h2 h3 d m r1 r0 e hd hm hmd hr1 hr0 he hr1e srH th xV y h5 hX hb
  by_cases hm1 : m = 1
  · exact h1 d m r1 r0 e hd hm hmd hr1 hr0 he hr1e h5 hX hb hm1
  · rcases le_total ((5*(r0 : ℝ) / (5+y)) / (e : ℝ)) (3 / 8) with hv | hv
    · exact h2 d m r1 r0 e hd hm hmd hr1 hr0 he hr1e h5 hX hb (by omega) hv
    · exact h3 d m r1 r0 e hd hm hmd hr1 hr0 he hr1e h5 hX hb (by omega) hv

section ContinuumS1
variable (xVDef : ℕ → ℕ → ℝ → ℝ) (hxVDef : ∀ (d k : ℕ) (θ : ℝ), xVDef d k θ = (k : ℝ)+θ*((d : ℝ) - 1 - k))
variable (hFun : ℝ → ℝ) (hhFun_eq : ∀ x, hFun x = Real.log (1 / x) / (1 - x))
variable (Phi0 : ℝ → ℝ) (hPhi0 : ∀ x, Phi0 x = 1 / (1 - x) - x * Real.log (1 / x) / (1 - x) ^ 2)
variable (FExp : ℝ → ℝ) (hFExp : ∀ y, FExp y = hFun (Real.exp (-y)))
variable (fExp : ℝ → ℝ) (hfExp : ∀ y, fExp y = Phi0 (Real.exp (-y)))
variable (S : Nat) (hS : S = 65536)
variable (LOG2_LO : Nat) (hLOG2_LO : LOG2_LO = 45425)
variable (INV7 : Nat) (hINV7 : INV7 = 9363)
variable (XCUT : Nat) (hXCUT : XCUT = 64)
variable (letNN : Nat → (Nat → Nat) → Nat) (hletNN : ∀ v k, letNN v k = match v with | 0 => k 0 | n + 1 => k (Nat.add n 1))
variable (toR : Nat → ℝ) (htoR : ∀ (n : Nat), toR n = (n : ℝ) / (65536 : ℝ))
variable (nmin : Nat → Nat → Nat) (hnmin : ∀ (a b : Nat), nmin a b = match Nat.ble a b with | true => a | false => b)
variable (nmax : Nat → Nat → Nat) (hnmax : ∀ (a b : Nat), nmax a b = match Nat.ble a b with | true => b | false => a)
variable (band : Bool → Bool → Bool) (hband : ∀ (a b : Bool), band a b = match a with | true => b | false => false)
variable (bor : Bool → Bool → Bool) (hbor : ∀ (a b : Bool), bor a b = match a with | true => true | false => b)
variable (nlt : Nat → Nat → Bool) (hnlt : ∀ (a b : Nat), nlt a b = Nat.ble (Nat.add a 1) b)
variable (ngt : Nat → Nat → Bool) (hngt : ∀ (a b : Nat), ngt a b = Nat.ble (Nat.add b 1) a)
variable (fN : Nat → (Nat → Bool) → Bool) (hfN : ∀ v k, fN v k = match v with | 0 => k 0 | n + 1 => k (n + 1))
variable (mkON : Nat → Option Nat) (hmkON : ∀ v, mkON v = match v with | 0 => Option.some 0 | n + 1 => Option.some (n + 1))
variable (mkON2 : Nat → Nat → Option (Nat × Nat)) (hmkON2 : ∀ a b, mkON2 a b = match a, b with | 0, 0 => Option.some (0, 0) | 0, b' + 1 => Option.some (0, b' + 1) | a' + 1, 0 => Option.some (a' + 1, 0) | a' + 1, b' + 1 => Option.some (a' + 1, b' + 1))
variable (fmulLo : Nat → Nat → Nat) (hfmulLo : ∀ (a b : Nat), fmulLo a b = Nat.div (Nat.mul a b) S)
variable (fmulHi : Nat → Nat → Nat) (hfmulHi : ∀ (a b : Nat), fmulHi a b = Nat.div (Nat.add (Nat.mul a b) 65535) S)
variable (fdivLo : Nat → Nat → Nat) (hfdivLo : ∀ (a b : Nat), fdivLo a b = Nat.div (Nat.mul a S) b)
variable (fdivHi : Nat → Nat → Nat) (hfdivHi : ∀ (a b : Nat), fdivHi a b = Nat.div (Nat.sub (Nat.add (Nat.mul a S) b) 1) b)
variable (mulDivHi : Nat → Nat → Nat → Nat) (hmulDivHi : ∀ (a b c : Nat), mulDivHi a b c = match c with | 0 => 0 | n + 1 => Nat.div (Nat.add (Nat.mul a b) n) (Nat.succ n))
variable (betaLo : Nat → Nat) (hbetaLo : ∀ (yL : Nat), betaLo yL = let z := Nat.mul 16 yL; fdivLo z (Nat.add z 65536))
variable (betaHi : Nat → Nat) (hbetaHi : ∀ (yR : Nat), betaHi yR = let z := Nat.mul 16 yR; fdivHi z (Nat.add z 65536))
variable (c5Lo : Nat → Nat) (hc5Lo : ∀ (yR : Nat), c5Lo yR = fdivLo 327680 (Nat.add 327680 yR))
variable (c5Hi : Nat → Nat) (hc5Hi : ∀ (yL : Nat), c5Hi yL = fdivHi 327680 (Nat.add 327680 yL))
variable (isqrtFast : Nat → Nat) (hisqrtFast : ∀ (n : Nat), isqrtFast n = (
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
  ))
variable (logLoFast : Nat → Nat) (hlogLoFast : ∀ (x : Nat), logLoFast x = (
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
  ))
variable (phi0Hi : Nat → Nat) (hphi0Hi : ∀ (x_lo : Nat), phi0Hi x_lo = (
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
  ))
variable (invPhi0Lo : Nat → Nat) (hinvPhi0Lo : ∀ (x_lo : Nat), invPhi0Lo x_lo = let p := phi0Hi x_lo; match p with | 0 => 65536 | _ => fdivLo 65536 p)
variable (mobiusMcHiCore : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Option Nat) (hmobiusMcHiCore : ∀ (wL wR sL sR f1L d_f1L g : Nat), mobiusMcHiCore wL wR sL sR f1L d_f1L g = (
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
  ))
variable (mobiusExcHi : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Option Nat) (hmobiusExcHi : ∀ (wR pL pR gL xL xR t_top a0 ch ce : Nat), mobiusExcHi wR pL pR gL xL xR t_top a0 ch ce = (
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
  ))
variable (mobiusXw1Hi : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Option Nat) (hmobiusXw1Hi : ∀ (wR pR gL xL xR t_top a0 ch : Nat), mobiusXw1Hi wR pR gL xL xR t_top a0 ch = (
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
  ))
variable (contT3St : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (hcontT3St : ∀ (pL pR wL wR r_w_hi xL xR t_top r0A_lo r0A_hi T3 : Nat), contT3St pL pR wL wR r_w_hi xL xR t_top r0A_lo r0A_hi T3 = (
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
  ))
variable (mobiusT3AtGe : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Option Nat) (hmobiusT3AtGe : ∀ (wL wR sL sR g_e gR f0L d_f0L invP t_top : Nat), mobiusT3AtGe wL wR sL sR g_e gR f0L d_f0L invP t_top = (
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
  ))
variable (mobiusT3Hi : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Option Nat) (hmobiusT3Hi : ∀ (wL wR sL sR gL gR t_top r0A_hi : Nat), mobiusT3Hi wL wR sL sR gL gR t_top r0A_hi = (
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
            | (Option.none : Option Nat) => (Option.none : Option Nat)
            | Option.some r1 =>
              match band (ngt gR gL) (nlt (fmulLo (Nat.sub 65536 (Nat.div (Nat.add (Nat.mul 3 wR) 1) 2)) (Nat.add sL t_top)) 65536) with
              | false => let res := fmulHi r0A_hi (fmulHi t_top r1); mkON res
              | true =>
                match mobiusT3AtGe wL wR sL sR gR gR f0L d_f0L invP t_top with
                | (Option.none : Option Nat) => (Option.none : Option Nat)
                | Option.some r2 => let res := fmulHi r0A_hi (fmulHi t_top (nmax r1 r2)); mkON res
  ))
variable (rprodT3NegE : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Option Nat) (hrprodT3NegE : ∀ (pL pR wL wR r_w_lo c_lo XW_lo dXW_hi X1_gap_lo Xbm1_gap_lo t_top t_pos_lo t_pos_hi K_T1_lo base_S2 : Nat), rprodT3NegE pL pR wL wR r_w_lo c_lo XW_lo dXW_hi X1_gap_lo Xbm1_gap_lo t_top t_pos_lo t_pos_hi K_T1_lo base_S2 = (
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
          match e1_opt with | (Option.none : Option Nat) => mkON e2 | Option.some e1 => let m := nmax e1 e2; mkON m
  ))
variable (rprodT3One : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat)) (hrprodT3One : ∀ (sL_r sR_r pL pR wL wR r_w_lo r_w_hi X0_lo X0_hi gap_lo gL_i t_top r0A_lo r0A_hi : Nat), rprodT3One sL_r sR_r pL pR wL wR r_w_lo r_w_hi X0_lo X0_hi gap_lo gL_i t_top r0A_lo r0A_hi = (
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
              | (Option.none : Option Nat) => (Option.none : Option (Nat × Nat))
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
  ))

section
include letNN hletNN
lemma letNN_eq (v : Nat) (k : Nat→ Nat) : letNN v k=k v := by rw [hletNN]; cases v <;> rfl
end

lemma ble_false_iff (a b : Nat) : Nat.ble a b=false ↔ b< a := by
 rw [Bool.eq_false_iff];simp [Nat.ble_eq]

section
include nmin hnmin
lemma nmin_eq (a b : Nat) : nmin a b=min a b := by
 simp only [hnmin];cases h : Nat.ble a b
 · exact (Nat.min_eq_right (Nat.le_of_lt ((ble_false_iff a b).mp h))).symm
 · exact (Nat.min_eq_left (Nat.ble_eq.mp h)).symm
end

section
include nmax hnmax
lemma nmax_eq (a b : Nat) : nmax a b=max a b := by
 simp only [hnmax];cases h : Nat.ble a b
 · exact (Nat.max_eq_left (Nat.le_of_lt ((ble_false_iff a b).mp h))).symm
 · exact (Nat.max_eq_right (Nat.ble_eq.mp h)).symm
end

section
include nlt hnlt
lemma nlt_iff (a b : Nat) : nlt a b=true ↔ a< b := by
 simp only [hnlt];rw [Nat.ble_eq];change a+1≤ b ↔ a< b;omega
end

section
include ngt hngt
lemma ngt_iff (a b : Nat) : ngt a b=true ↔ b< a := by
 simp only [hngt];rw [Nat.ble_eq];change b+1≤ a ↔ b< a;omega
end

section
include band hband
lemma band_eq_true (a b : Bool) : band a b=true ↔ a=true∧b=true := by
 cases a <;> cases b <;> simp [hband]
end

section
include toR htoR
lemma toR_zero : toR 0=0 := by simp [htoR]
end

section
include S hS toR htoR
lemma toR_S : toR S=1 := by norm_num [htoR,hS]
end

section
include toR htoR
lemma toR_nonneg (n : Nat) : 0≤ toR n := by simp only [htoR];positivity
end

section
include toR htoR
lemma toR_pos {n : Nat} (h : 0< n) : 0< toR n := by
 simp only [htoR];exact div_pos (Nat.cast_pos.mpr h) (by norm_num)
end

section
include toR htoR
lemma toR_mono {a b : Nat} (h : a≤ b) : toR a≤ toR b := by
 simp only [htoR];exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)
end

section
include toR htoR
lemma toR_add (a b : Nat) : toR (Nat.add a b)=toR a+toR b := by
 simp only [htoR];change ((a+b : ℕ) : ℝ) / 65536=_;push_cast;ring
end

section
include toR htoR
lemma toR_mul_nat (k a : Nat) : toR (Nat.mul k a)=(k : ℝ)*toR a := by
 simp only [htoR];change ((k*a : ℕ) : ℝ) / 65536=_;push_cast;ring
end

section
include toR htoR
lemma toR_sub_eq {a b : Nat} (h : b≤ a) : toR (Nat.sub a b)=toR a - toR b := by
 simp only [htoR];change ((a - b : ℕ) : ℝ) / 65536=_;rw [Nat.cast_sub h];ring
end

section
include toR htoR
lemma toR_sub_ge (a b : Nat) : toR a - toR b≤ toR (Nat.sub a b) := by
 rcases le_or_gt b a with h | h
 · rw [(toR_sub_eq toR htoR) h]
 · have h0 : Nat.sub a b=0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt h)
   rw [h0,(toR_zero toR htoR)];have hlt : toR a≤ toR b := (toR_mono toR htoR) (Nat.le_of_lt h);linarith
end

section
include toR htoR
lemma toR_sub_eq_max (a b : Nat) : toR (Nat.sub a b)=max 0 (toR a - toR b) := by
 rcases le_or_gt b a with h | h
 · rw [(toR_sub_eq toR htoR) h,max_eq_right (sub_nonneg.mpr ((toR_mono toR htoR) h))]
 · have h0 : Nat.sub a b=0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt h)
   rw [h0,(toR_zero toR htoR),max_eq_left (sub_nonpos.mpr ((toR_mono toR htoR) (Nat.le_of_lt h)))]
end

section
include toR htoR nmin hnmin
lemma toR_nmin (a b : Nat) : toR (nmin a b)=min (toR a) (toR b) := by
 rw [(nmin_eq nmin hnmin)]
 rcases le_total a b with h | h
 · rw [min_eq_left h,min_eq_left ((toR_mono toR htoR) h)]
 · rw [min_eq_right h,min_eq_right ((toR_mono toR htoR) h)]
end

section
include toR htoR nmax hnmax
lemma toR_nmax (a b : Nat) : toR (nmax a b)=max (toR a) (toR b) := by
 rw [(nmax_eq nmax hnmax)]
 rcases le_total a b with h | h
 · rw [max_eq_right h,max_eq_right ((toR_mono toR htoR) h)]
 · rw [max_eq_left h,max_eq_left ((toR_mono toR htoR) h)]
end

section
include S hS toR htoR fmulLo hfmulLo
lemma toR_fmulLo_le (a b : Nat) : toR (fmulLo a b)≤ toR a*toR b := by
 simp only [htoR, hfmulLo, hS];have h := OMA.R_mo_264127_R1_H2_R1_H4_R1.nat_div_le_real (a*b) 65536 (by norm_num);have h1 : ((Nat.div (Nat.mul a b) 65536 : ℕ) : ℝ) / 65536≤ ((a*b : ℕ) : ℝ) / 65536 / 65536 := div_le_div_of_nonneg_right h (by norm_num);push_cast at h1;linarith [show (a : ℝ)*(b : ℝ) / 65536 / 65536=(a : ℝ) / 65536*((b : ℝ) / 65536) by ring]
end

section
include S hS toR htoR fmulHi hfmulHi
lemma toR_le_fmulHi (a b : Nat) : toR a*toR b≤ toR (fmulHi a b) := by
 simp only [htoR, hfmulHi, hS];have h := OMA.R_mo_264127_R1_H2_R1_H4_R1.real_le_nat_div_ceil (a*b) 65536 (by norm_num);have heq : Nat.sub (Nat.add (a*b) 65536) 1=Nat.add (Nat.mul a b) 65535 := by
  change a*b+65536 - 1=a*b+65535;omega
 rw [heq] at h;have h1 : ((a*b : ℕ) : ℝ) / 65536 / 65536≤ ((Nat.div (Nat.add (Nat.mul a b) 65535) 65536 : ℕ) : ℝ) / 65536 := div_le_div_of_nonneg_right h (by norm_num);push_cast at h1;linarith [show (a : ℝ)*(b : ℝ) / 65536 / 65536=(a : ℝ) / 65536*((b : ℝ) / 65536) by ring]
end

section
include S hS toR htoR fdivLo hfdivLo
lemma toR_fdivLo_le (a b : Nat) : toR (fdivLo a b)≤ toR a / toR b := by
 rcases Nat.eq_zero_or_pos b with rfl | hb
 · simp only [htoR, hfdivLo];change ((a*S / 0 : ℕ) : ℝ) / 65536≤ _;simp
 · simp only [htoR, hfdivLo, hS]
   have h := OMA.R_mo_264127_R1_H2_R1_H4_R1.nat_div_le_real (a*65536) b hb;have h1 : ((Nat.div (Nat.mul a 65536) b : ℕ) : ℝ) / 65536≤ ((a*65536 : ℕ) : ℝ) / (b : ℝ) / 65536 := div_le_div_of_nonneg_right h (by norm_num);have h2 : ((a*65536 : ℕ) : ℝ) / (b : ℝ) / 65536=(a : ℝ) / 65536 / ((b : ℝ) / 65536) := by
    push_cast;field_simp [show (b : ℝ) ≠ 0 by exact_mod_cast Nat.ne_of_gt hb]
   linarith
end

section
include S hS toR htoR fdivHi hfdivHi
lemma toR_le_fdivHi (a b : Nat) (hb : 0< b) : toR a / toR b≤ toR (fdivHi a b) := by
 simp only [htoR, hfdivHi, hS];have h := OMA.R_mo_264127_R1_H2_R1_H4_R1.real_le_nat_div_ceil (a*65536) b hb;have h1 : ((a*65536 : ℕ) : ℝ) / (b : ℝ) / 65536≤ ((Nat.div (Nat.sub (Nat.add (Nat.mul a 65536) b) 1) b : ℕ) : ℝ) / 65536 := div_le_div_of_nonneg_right h (by norm_num);have h2 : ((a*65536 : ℕ) : ℝ) / (b : ℝ) / 65536=(a : ℝ) / 65536 / ((b : ℝ) / 65536) := by
  push_cast;field_simp [show (b : ℝ) ≠ 0 by exact_mod_cast Nat.ne_of_gt hb]
 linarith
end

section
include S hS toR htoR fmulLo hfmulLo
lemma fmulLo_sound {x y : ℝ} {a b : Nat} (hx : toR a≤ x) (hy : toR b≤ y) :
 toR (fmulLo a b)≤ x*y := le_trans ((toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) a b)
 (mul_le_mul hx hy ((toR_nonneg toR htoR) b) (le_trans ((toR_nonneg toR htoR) a) hx))
end

section
include S hS toR htoR fmulHi hfmulHi
lemma fmulHi_sound {x y : ℝ} {a b : Nat}
 (hx0 : 0≤ x) (hx : x≤ toR a) (hy0 : 0≤ y) (hy : y≤ toR b) :
 x*y≤ toR (fmulHi a b) := le_trans (mul_le_mul hx hy hy0 (le_trans hx0 hx)) ((toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) a b)
end

section
include S hS toR htoR fdivLo hfdivLo
lemma fdivLo_sound {x y : ℝ} {a b : Nat}
 (hx : toR a≤ x) (hy0 : 0< y) (hy : y≤ toR b) :
 toR (fdivLo a b)≤ x / y := le_trans ((toR_fdivLo_le S hS toR htoR fdivLo hfdivLo) a b)
 (le_trans (div_le_div_of_nonneg_left ((toR_nonneg toR htoR) a) hy0 hy)
  (div_le_div_of_nonneg_right hx (le_of_lt hy0)))
end

section
include S hS toR htoR fdivHi hfdivHi
lemma fdivHi_sound {x y : ℝ} {a b : Nat}
 (hx0 : 0≤ x) (hx : x≤ toR a) (hy : toR b≤ y) (hb : 0< b) :
 x / y≤ toR (fdivHi a b) := by
 have hb0 : 0< toR b := (toR_pos toR htoR) hb;exact le_trans
  (le_trans (div_le_div_of_nonneg_right hx (le_of_lt (lt_of_lt_of_le hb0 hy)))
   (div_le_div_of_nonneg_left (le_trans hx0 hx) hb0 hy))
  ((toR_le_fdivHi S hS toR htoR fdivHi hfdivHi) a b hb)
end

section
include toR htoR
lemma toR_div_floor_const {x : ℝ} {a c : Nat} (hc : 0< c) (hx : toR a≤ x) :
 toR (Nat.div a c)≤ x / (c : ℝ) := by
 have h1 := OMA.R_mo_264127_R1_H2_R1_H4_R1.nat_div_le_real a c hc;simp only [htoR] at hx ⊢;have h2 : ((Nat.div a c : ℕ) : ℝ) / 65536≤ (a : ℝ) / (c : ℝ) / 65536 := div_le_div_of_nonneg_right h1 (by norm_num);have h3 : (a : ℝ) / (c : ℝ) / 65536=(a : ℝ) / 65536 / (c : ℝ) := by ring
 have h4 : (a : ℝ) / 65536 / (c : ℝ)≤ x / (c : ℝ) := div_le_div_of_nonneg_right hx (Nat.cast_nonneg c);linarith
end

section
include toR htoR
lemma toR_div_ceil_const {x : ℝ} {a c : Nat} (hc : 0< c) (hx : x≤ toR a) :
 x / (c : ℝ)≤ toR (Nat.div (Nat.add a (Nat.sub c 1)) c) := by
 have h1 := OMA.R_mo_264127_R1_H2_R1_H4_R1.real_le_nat_div_ceil a c hc;have heq : Nat.sub (Nat.add a c) 1=Nat.add a (Nat.sub c 1) := by
  change a+c - 1=a+(c - 1);omega
 rw [heq] at h1;simp only [htoR] at hx ⊢;have h2 : x / (c : ℝ)≤ (a : ℝ) / 65536 / (c : ℝ) := div_le_div_of_nonneg_right hx (Nat.cast_nonneg c);have h3 : (a : ℝ) / 65536 / (c : ℝ)=(a : ℝ) / (c : ℝ) / 65536 := by ring
 have h4 : (a : ℝ) / (c : ℝ) / 65536≤ ((Nat.div (Nat.add a (Nat.sub c 1)) c : ℕ) : ℝ) / 65536 := div_le_div_of_nonneg_right h1 (by norm_num);linarith
end

section
include fN hfN
lemma fN_eq (v : Nat) (k : Nat → Bool) : fN v k = k v := by rw [hfN]; cases v <;> rfl
end

section
include mkON hmkON
lemma mkON_eq (v : Nat) : mkON v = Option.some v := by rw [hmkON]; cases v <;> rfl
end

section
include mkON2 hmkON2
lemma mkON2_eq (a b : Nat) : mkON2 a b = Option.some (a, b) := by rw [hmkON2]; cases a <;> cases b <;> rfl
end

section
include bor hbor
lemma bor_eq_true {a b : Bool} : bor a b = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> simp [hbor]
end

section
include bor hbor
lemma bor_eq_false {a b : Bool} : bor a b = false ↔ a = false ∧ b = false := by
  cases a <;> cases b <;> simp [hbor]
end

section
include band hband
lemma band_eq_true' {a b : Bool} : band a b = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> simp [hband]
end

lemma nat_ble_false {a b : Nat} : Nat.ble a b = false ↔ b < a := by
  rw [← Bool.not_eq_true, Nat.ble_eq]; omega

section
include nlt hnlt
lemma nlt_eq_true {a b : Nat} : nlt a b = true ↔ a < b := by
  simp only [hnlt]; rw [Nat.ble_eq]; change a + 1 ≤ b ↔ a < b; omega
end

section
include ngt hngt
lemma ngt_eq_true {a b : Nat} : ngt a b = true ↔ b < a := by
  simp only [hngt]; rw [Nat.ble_eq]; change b + 1 ≤ a ↔ b < a; omega
end

section
include nlt hnlt
lemma nlt_eq_false {a b : Nat} : nlt a b = false ↔ b ≤ a := by
  simp only [hnlt]; rw [nat_ble_false]; change b < a + 1 ↔ b ≤ a; omega
end

section
include ngt hngt
lemma ngt_eq_false {a b : Nat} : ngt a b = false ↔ a ≤ b := by
  simp only [hngt]; rw [nat_ble_false]; change a < b + 1 ↔ a ≤ b; omega
end

section
include mulDivHi hmulDivHi
lemma mulDivHi_ge (a b c : Nat) (hc : 0 < c) :
    (a : ℝ) * (b : ℝ) / (c : ℝ) ≤ (mulDivHi a b c : ℝ) := by
  cases c with
  | zero => omega
  | succ n =>
    simp only [hmulDivHi]
    have h1 := OMA.R_mo_264127_R1_H2_R1_H4_R1.real_le_nat_div_ceil (a * b) (n + 1) (Nat.succ_pos n)
    have heq : Nat.sub (Nat.add (a * b) (n + 1)) 1 = Nat.add (Nat.mul a b) n := by
      change a * b + (n + 1) - 1 = a * b + n; omega
    rw [heq] at h1
    push_cast at h1 ⊢
    exact h1
end

section
include toR htoR mulDivHi hmulDivHi
lemma toR_le_mulDivHi (a b c : Nat) (hc : 0 < c) :
    toR a * toR b / toR c ≤ toR (mulDivHi a b c) := by
  simp only [htoR]
  have h := (mulDivHi_ge mulDivHi hmulDivHi) a b c hc
  have h1 : (a : ℝ) * (b : ℝ) / (c : ℝ) / 65536 ≤ (mulDivHi a b c : ℝ) / 65536 :=
    div_le_div_of_nonneg_right h (by norm_num)
  have h2 : (a : ℝ) / 65536 * ((b : ℝ) / 65536) / ((c : ℝ) / 65536) = (a : ℝ) * (b : ℝ) / (c : ℝ) / 65536 := by
    field_simp [show (c : ℝ) ≠ 0 by exact_mod_cast Nat.ne_of_gt hc]
  linarith only [h1, h2]
end

section
include S hS toR htoR fdivLo hfdivLo betaLo hbetaLo
lemma betaLo_le {y : ℝ} {yL : Nat} (hy : toR yL ≤ y) :
    toR (betaLo yL) ≤ 16 * y / (16 * y + 1) := by
  simp only [hbetaLo]
  have hy0 : 0 ≤ toR yL := (toR_nonneg toR htoR) yL
  have h1 : toR (fdivLo (Nat.mul 16 yL) (Nat.add (Nat.mul 16 yL) 65536)) ≤
      (16 * toR yL) / (16 * toR yL + 1) := by
    have h := (toR_fdivLo_le S hS toR htoR fdivLo hfdivLo) (Nat.mul 16 yL) (Nat.add (Nat.mul 16 yL) 65536)
    rw [(toR_add toR htoR), (toR_mul_nat toR htoR), show toR 65536 = 1 by norm_num [htoR]] at h
    simpa using h
  have h2 : (16 * toR yL) / (16 * toR yL + 1) ≤ 16 * y / (16 * y + 1) := by
    rw [div_le_div_iff₀ (by linarith only [hy0]) (by linarith only [hy0, hy])]
    nlinarith only [hy]
  exact le_trans h1 h2
end

section
include S hS toR htoR fdivHi hfdivHi betaHi hbetaHi
lemma le_betaHi {y : ℝ} {yR : Nat} (hy0 : 0 ≤ y) (hy : y ≤ toR yR) :
    16 * y / (16 * y + 1) ≤ toR (betaHi yR) := by
  simp only [hbetaHi]
  have h1 : 16 * y / (16 * y + 1) ≤ (16 * toR yR) / (16 * toR yR + 1) := by
    rw [div_le_div_iff₀ (by linarith only [hy0]) (by linarith only [hy0, hy])]
    nlinarith only [hy]
  have h2 : (16 * toR yR) / (16 * toR yR + 1) ≤
      toR (fdivHi (Nat.mul 16 yR) (Nat.add (Nat.mul 16 yR) 65536)) := by
    have h := (toR_le_fdivHi S hS toR htoR fdivHi hfdivHi) (Nat.mul 16 yR) (Nat.add (Nat.mul 16 yR) 65536) (Nat.add_pos_right _ (by norm_num))
    rw [(toR_add toR htoR), (toR_mul_nat toR htoR), show toR 65536 = 1 by norm_num [htoR]] at h
    simpa using h
  exact le_trans h1 h2
end

section
include S hS toR htoR fdivLo hfdivLo c5Lo hc5Lo
lemma c5Lo_le {y : ℝ} {yR : Nat} (hy0 : 0 ≤ y) (hy : y ≤ toR yR) :
    toR (c5Lo yR) ≤ 5 / (5 + y) := by
  simp only [hc5Lo]
  have h1 := (toR_fdivLo_le S hS toR htoR fdivLo hfdivLo) 327680 (Nat.add 327680 yR)
  rw [(toR_add toR htoR), show toR 327680 = 5 by norm_num [htoR]] at h1
  exact le_trans h1 (div_le_div_of_nonneg_left (by norm_num) (by linarith only [hy0]) (by linarith only [hy]))
end

section
include S hS toR htoR fdivHi hfdivHi c5Hi hc5Hi
lemma le_c5Hi {y : ℝ} {yL : Nat} (hy : toR yL ≤ y) :
    5 / (5 + y) ≤ toR (c5Hi yL) := by
  simp only [hc5Hi]
  have h1 := (toR_le_fdivHi S hS toR htoR fdivHi hfdivHi) 327680 (Nat.add 327680 yL) (Nat.add_pos_left (by norm_num) _)
  rw [(toR_add toR htoR), show toR 327680 = 5 by norm_num [htoR]] at h1
  have hy0 : 0 ≤ toR yL := (toR_nonneg toR htoR) yL
  exact le_trans (div_le_div_of_nonneg_left (by norm_num) (by linarith only [hy0]) (by linarith only [hy])) h1
end

section
include letNN hletNN isqrtFast hisqrtFast
lemma isqrtFast_sq_le (n : Nat) : isqrtFast n * isqrtFast n ≤ n := by
  cases n with
  | zero => simp [hisqrtFast]
  | succ m =>
    simp only [hisqrtFast]
    simp only [(letNN_eq letNN hletNN)]
    split
    · rename_i h; exact Nat.ble_eq.mp h
    · split
      · rename_i h; exact Nat.ble_eq.mp h
      · exact Nat.zero_le _
end

section
include letNN hletNN toR htoR isqrtFast hisqrtFast
lemma toR_isqrtFast_le {A B : ℝ} {a b : Nat} (ha : toR a ≤ A) (hb : toR b ≤ B) :
    toR (isqrtFast (Nat.mul a b)) ≤ Real.sqrt (A * B) := by
  have hsq : (isqrtFast (Nat.mul a b) : ℝ) ^ 2 ≤ (a : ℝ) * (b : ℝ) := by
    have h := (isqrtFast_sq_le letNN hletNN isqrtFast hisqrtFast) (a * b)
    have h' : ((isqrtFast (a * b) * isqrtFast (a * b) : ℕ) : ℝ) ≤ ((a * b : ℕ) : ℝ) := Nat.cast_le.mpr h
    push_cast at h'
    change (isqrtFast (a * b) : ℝ) ^ 2 ≤ (a : ℝ) * (b : ℝ)
    linarith only [h', sq (isqrtFast (a * b) : ℝ)]
  have hdiv : toR (isqrtFast (Nat.mul a b)) ^ 2 ≤ toR a * toR b := by
    simp only [htoR]; rw [div_pow]; nlinarith only [hsq]
  have hab : toR a * toR b ≤ A * B :=
    mul_le_mul ha hb ((toR_nonneg toR htoR) b) (le_trans ((toR_nonneg toR htoR) a) ha)
  exact Real.le_sqrt_of_sq_le (le_trans hdiv hab)
end

section
include S hS letNN hletNN toR htoR fmulLo hfmulLo fdivLo hfdivLo logLoFast hlogLoFast
lemma logLoFast_sound {r : ℝ} {x : Nat} (hx : toR x ≤ r) (hr : 1 ≤ r) :
    toR (logLoFast x) ≤ Real.log r := by
  simp only [hlogLoFast]
  cases hle : Nat.ble x 65536
  · simp only [(letNN_eq letNN hletNN)]
    have hx_gt : 65536 < x := nat_ble_false.mp hle
    set k0 := match Nat.ble 16777216 x with | true => 8 | false => 0
    set m0 := match Nat.ble 16777216 x with | true => Nat.div x 256 | false => x
    have h0 : 65536 ≤ m0 ∧ m0 * 2 ^ k0 ≤ x := by
      dsimp only [k0, m0]; cases h : Nat.ble 16777216 x
      · simp; omega
      · have hm := Nat.ble_eq.mp h; simp only; change 65536 ≤ x / 256 ∧ (x / 256) * 2 ^ 8 ≤ x; omega
    set k1 := match Nat.ble 16777216 m0 with | true => Nat.add k0 8 | false => k0
    set m1 := match Nat.ble 16777216 m0 with | true => Nat.div m0 256 | false => m0
    have h1 : 65536 ≤ m1 ∧ m1 * 2 ^ k1 ≤ x := by
      dsimp only [k1, m1]; cases h : Nat.ble 16777216 m0
      · simp; exact h0
      · have hm := Nat.ble_eq.mp h; simp only
        refine ⟨by change 65536 ≤ m0 / 256; omega, ?_⟩
        change (m0 / 256) * 2 ^ (k0 + 8) ≤ x
        calc (m0 / 256) * 2 ^ (k0 + 8) = ((m0 / 256) * 256) * 2 ^ k0 := by rw [pow_add]; ring
          _ ≤ m0 * 2 ^ k0 := Nat.mul_le_mul_right _ (Nat.div_mul_le_self m0 256)
          _ ≤ x := h0.2
    set k2 := match Nat.ble 1048576 m1 with | true => Nat.add k1 4 | false => k1
    set m2 := match Nat.ble 1048576 m1 with | true => Nat.div m1 16 | false => m1
    have h2 : 65536 ≤ m2 ∧ m2 * 2 ^ k2 ≤ x := by
      dsimp only [k2, m2]; cases h : Nat.ble 1048576 m1
      · simp; exact h1
      · have hm := Nat.ble_eq.mp h; simp only
        refine ⟨by change 65536 ≤ m1 / 16; omega, ?_⟩
        change (m1 / 16) * 2 ^ (k1 + 4) ≤ x
        calc (m1 / 16) * 2 ^ (k1 + 4) = ((m1 / 16) * 16) * 2 ^ k1 := by rw [pow_add]; ring
          _ ≤ m1 * 2 ^ k1 := Nat.mul_le_mul_right _ (Nat.div_mul_le_self m1 16)
          _ ≤ x := h1.2
    set k3 := match Nat.ble 262144 m2 with | true => Nat.add k2 2 | false => k2
    set m3 := match Nat.ble 262144 m2 with | true => Nat.div m2 4 | false => m2
    have h3 : 65536 ≤ m3 ∧ m3 * 2 ^ k3 ≤ x := by
      dsimp only [k3, m3]; cases h : Nat.ble 262144 m2
      · simp; exact h2
      · have hm := Nat.ble_eq.mp h; simp only
        refine ⟨by change 65536 ≤ m2 / 4; omega, ?_⟩
        change (m2 / 4) * 2 ^ (k2 + 2) ≤ x
        calc (m2 / 4) * 2 ^ (k2 + 2) = ((m2 / 4) * 4) * 2 ^ k2 := by rw [pow_add]; ring
          _ ≤ m2 * 2 ^ k2 := Nat.mul_le_mul_right _ (Nat.div_mul_le_self m2 4)
          _ ≤ x := h2.2
    set k4 := match Nat.ble 131072 m3 with | true => Nat.add k3 1 | false => k3
    set m4 := match Nat.ble 131072 m3 with | true => Nat.div m3 2 | false => m3
    have h4 : 65536 ≤ m4 ∧ m4 * 2 ^ k4 ≤ x := by
      dsimp only [k4, m4]; cases h : Nat.ble 131072 m3
      · simp; exact h3
      · have hm := Nat.ble_eq.mp h; simp only
        refine ⟨by change 65536 ≤ m3 / 2; omega, ?_⟩
        change (m3 / 2) * 2 ^ (k3 + 1) ≤ x
        calc (m3 / 2) * 2 ^ (k3 + 1) = ((m3 / 2) * 2) * 2 ^ k3 := by rw [pow_add]; ring
          _ ≤ m3 * 2 ^ k3 := Nat.mul_le_mul_right _ (Nat.div_mul_le_self m3 2)
          _ ≤ x := h3.2
    set t := fdivLo (Nat.sub m4 65536) (Nat.add m4 65536)
    set t2 := fmulLo t t
    have hm4_ge : (1 : ℝ) ≤ toR m4 := by
      simp only [htoR]; rw [one_le_div (by norm_num)]; exact_mod_cast h4.1
    have ht_le : toR t ≤ (toR m4 - 1) / (toR m4 + 1) := by
      have h := (toR_fdivLo_le S hS toR htoR fdivLo hfdivLo) (Nat.sub m4 65536) (Nat.add m4 65536)
      rw [(toR_sub_eq toR htoR) h4.1, (toR_add toR htoR), show toR 65536 = 1 by norm_num [htoR]] at h
      exact h
    have ht_lt1 : toR t < 1 := by
      have : (toR m4 - 1) / (toR m4 + 1) < 1 := by rw [div_lt_one (by linarith only [hm4_ge])]; linarith only [hm4_ge]
      exact lt_of_le_of_lt ht_le this
    have ht0 : 0 ≤ toR t := (toR_nonneg toR htoR) t
    have ht2_le : toR t2 ≤ toR t ^ 2 := by
      have := (toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) t t; linarith only [this, sq (toR t)]
    have ht2_lt1 : t2 < 196608 := by
      have h1' : toR t2 < 1 := lt_of_le_of_lt ht2_le (by nlinarith only [ht0, ht_lt1])
      simp only [htoR] at h1'; have : (t2 : ℝ) < 65536 := by linarith only [h1']
      have : t2 < 65536 := by exact_mod_cast this
      omega
    have hpade : toR (fdivLo (Nat.mul 6 t) (Nat.sub 196608 t2)) ≤ Real.log (toR m4) := by
      have h1' := (toR_fdivLo_le S hS toR htoR fdivLo hfdivLo) (Nat.mul 6 t) (Nat.sub 196608 t2)
      rw [(toR_mul_nat toR htoR), (toR_sub_eq toR htoR) (le_of_lt ht2_lt1), show toR 196608 = 3 by norm_num [htoR]] at h1'
      have h3t2 : 0 < 3 - toR t ^ 2 := by nlinarith only [ht0, ht_lt1]
      have h2' : 6 * toR t / (3 - toR t2) ≤ 6 * toR t / (3 - toR t ^ 2) :=
        div_le_div_of_nonneg_left (by linarith only [ht0]) h3t2 (by linarith only [ht2_le])
      have h3' := OMA.R_mo_264127_R1_H2_R1_H4_R1.log_pade_ge ht0 ht_lt1
      have h4' : (1 + toR t) / (1 - toR t) ≤ toR m4 := by
        rw [div_le_iff₀ (by linarith only [ht_lt1])]
        have := (le_div_iff₀ (by linarith only [hm4_ge])).mp ht_le
        nlinarith only [this, hm4_ge]
      have h5' : Real.log ((1 + toR t) / (1 - toR t)) ≤ Real.log (toR m4) :=
        Real.log_le_log (div_pos (by linarith only [ht0]) (by linarith only [ht_lt1])) h4'
      exact le_trans (by simpa using h1') (le_trans h2' (le_trans h3' h5'))
    have hlog2 : toR 45425 ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; simp only [htoR]; norm_num at this ⊢; linarith only [this]
    have hmul_r : toR m4 * (2 : ℝ) ^ k4 ≤ r := by
      have h' : ((m4 * 2 ^ k4 : ℕ) : ℝ) ≤ (x : ℝ) := Nat.cast_le.mpr h4.2
      push_cast at h'
      have hx' : (m4 : ℝ) / 65536 * (2 : ℝ) ^ k4 ≤ toR x := by simp only [htoR]; linarith only [h']
      rw [← htoR] at hx'; exact le_trans hx' hx
    have hlog_tot : (k4 : ℝ) * Real.log 2 + Real.log (toR m4) ≤ Real.log r := by
      have hm4_pos : 0 < toR m4 := by linarith only [hm4_ge]
      have h := Real.log_le_log (mul_pos hm4_pos (pow_pos (by norm_num : (0 : ℝ) < 2) k4)) hmul_r
      rw [Real.log_mul (ne_of_gt hm4_pos) (ne_of_gt (pow_pos (by norm_num) k4)), Real.log_pow] at h
      linarith only [h]
    change toR (Nat.add (Nat.mul k4 45425) (fdivLo (Nat.mul 6 t) (Nat.sub 196608 t2))) ≤ Real.log r
    rw [(toR_add toR htoR), (toR_mul_nat toR htoR)]
    have hk : (k4 : ℝ) * toR 45425 ≤ (k4 : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg k4)
    linarith only [hk, hpade, hlog_tot]
  · rw [(toR_zero toR htoR)]; exact Real.log_nonneg hr
end

section
include Phi0 hPhi0
lemma Phi0_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < Phi0 x := by
  simp only [hPhi0]
  have h1x : 0 < 1 - x := by linarith only [hx1]
  have hlg : Real.log (1 / x) ≤ (1 - x) / Real.sqrt x := by
    have h := OMA.R_mo_264127_R1_H2_R1_H4_R1.log_div_le_sub_div_sqrt hx0 (le_of_lt hx1)
    rwa [mul_one] at h
  have hsq : x < Real.sqrt x := by
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    have h2 : x * x < Real.sqrt x * Real.sqrt x := by
      rw [Real.mul_self_sqrt (le_of_lt hx0)]; nlinarith only [hx0, hx1]
    nlinarith only [h2, hx0, hs]
  have hlt : x * Real.log (1 / x) < 1 - x := by
    calc x * Real.log (1 / x) ≤ x * ((1 - x) / Real.sqrt x) := mul_le_mul_of_nonneg_left hlg (le_of_lt hx0)
      _ = (1 - x) * (x / Real.sqrt x) := by ring
      _ < (1 - x) * 1 := mul_lt_mul_of_pos_left ((div_lt_one (Real.sqrt_pos.mpr hx0)).mpr hsq) h1x
      _ = 1 - x := mul_one _
  have heq : 1 / (1 - x) - x * Real.log (1 / x) / (1 - x) ^ 2 = ((1 - x) - x * Real.log (1 / x)) / (1 - x) ^ 2 := by
    field_simp [ne_of_gt h1x]
  rw [heq]; exact div_pos (by linarith only [hlt]) (sq_pos_of_pos h1x)
end

section
include Phi0 hPhi0 S hS letNN hletNN toR htoR nmin hnmin fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi logLoFast hlogLoFast phi0Hi hphi0Hi
lemma phi0Hi_sound {x : ℝ} {x_lo : Nat} (hx0 : 0 < x) (hx1 : x < 1) (hxL : toR x_lo ≤ x) :
    Phi0 x ≤ toR (phi0Hi x_lo) := by
  cases x_lo with
  | zero =>
    simp only [hphi0Hi]
    have h1 := OMA.R_mo_264127_R1_H2_R1_H4_R1.Phi0_le_inv_one_add hx0 hx1
    have h2 : 1 / (1 + x) ≤ 1 := by rw [div_le_one (by linarith only [hx0])]; linarith only [hx0]
    simp only [hPhi0]; rw [show toR 65536 = 1 by norm_num [htoR]]; linarith only [h1, h2]
  | succ m =>
    simp only [hphi0Hi]
    have hxl_pos : 0 < toR (m + 1) := (toR_pos toR htoR) (Nat.succ_pos m)
    have hxl_lt1 : toR (m + 1) < 1 := lt_of_le_of_lt hxL hx1
    have hble_f : Nat.ble 65536 (m + 1) = false := by
      rw [nat_ble_false]; simp only [htoR] at hxl_lt1
      have : ((m + 1 : ℕ) : ℝ) < 65536 := by linarith only [hxl_lt1]
      exact_mod_cast this
    rw [hble_f]; dsimp only
    have hanti : Phi0 x ≤ Phi0 (toR (m + 1)) := by simpa only [hPhi0] using OMA.R_mo_264127_R1_H2_R1_H4_R1.Phi0_antitone_raw hxl_pos hxL hx1
    have hcap : Phi0 (toR (m + 1)) ≤ toR (fdivHi 65536 (Nat.add 65536 (m + 1))) := by
      have h1 : Phi0 (toR (m + 1)) ≤ 1 / (1 + toR (m + 1)) := by simpa only [hPhi0] using OMA.R_mo_264127_R1_H2_R1_H4_R1.Phi0_le_inv_one_add hxl_pos hxl_lt1
      have h2 := (toR_le_fdivHi S hS toR htoR fdivHi hfdivHi) 65536 (Nat.add 65536 (m + 1)) (Nat.add_pos_left (by norm_num) _)
      rw [(toR_add toR htoR), show toR 65536 = 1 by norm_num [htoR]] at h2
      exact le_trans h1 h2
    split
    · exact le_trans hanti hcap
    · rw [(toR_nmin toR htoR nmin hnmin)]
      refine le_min (le_trans hanti hcap) ?_
      have hm_lt : m + 1 < 65536 := by
        simp only [htoR] at hxl_lt1; exact_mod_cast (show ((m + 1 : ℕ) : ℝ) < 65536 by linarith only [hxl_lt1])
      have homx_eq : toR (Nat.sub 65536 (m + 1)) = 1 - toR (m + 1) := by
        rw [(toR_sub_eq toR htoR) (le_of_lt hm_lt), show toR 65536 = 1 by norm_num [htoR]]
      have homx_pos : 0 < Nat.sub 65536 (m + 1) := Nat.sub_pos_of_lt hm_lt
      have ht1 : 1 / (1 - toR (m + 1)) ≤ toR (fdivHi 65536 (Nat.sub 65536 (m + 1))) := by
        have h := (toR_le_fdivHi S hS toR htoR fdivHi hfdivHi) 65536 (Nat.sub 65536 (m + 1)) homx_pos
        rwa [homx_eq, show toR 65536 = 1 by norm_num [htoR]] at h
      have hinv : toR (fdivLo 65536 (m + 1)) ≤ 1 / toR (m + 1) := by
        have h := (toR_fdivLo_le S hS toR htoR fdivLo hfdivLo) 65536 (m + 1); rwa [show toR 65536 = 1 by norm_num [htoR]] at h
      have hinv_ge1 : 1 ≤ 1 / toR (m + 1) := (one_le_div hxl_pos).mpr (le_of_lt hxl_lt1)
      have hlg : toR (logLoFast (fdivLo 65536 (m + 1))) ≤ Real.log (1 / toR (m + 1)) :=
        (logLoFast_sound S hS letNN hletNN toR htoR fmulLo hfmulLo fdivLo hfdivLo logLoFast hlogLoFast) hinv hinv_ge1
      have hnum : toR (fmulLo (m + 1) (logLoFast (fdivLo 65536 (m + 1)))) ≤
          toR (m + 1) * Real.log (1 / toR (m + 1)) :=
        (fmulLo_sound S hS toR htoR fmulLo hfmulLo) (le_refl _) hlg
      have hden : (1 - toR (m + 1)) ^ 2 ≤ toR (fmulHi (Nat.sub 65536 (m + 1)) (Nat.sub 65536 (m + 1))) := by
        have h := (toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) (Nat.sub 65536 (m + 1)) (Nat.sub 65536 (m + 1))
        rw [homx_eq] at h; linarith only [h, sq (1 - toR (m + 1))]
      have ht2 : toR (fdivLo (fmulLo (m + 1) (logLoFast (fdivLo 65536 (m + 1))))
          (fmulHi (Nat.sub 65536 (m + 1)) (Nat.sub 65536 (m + 1)))) ≤
          toR (m + 1) * Real.log (1 / toR (m + 1)) / (1 - toR (m + 1)) ^ 2 :=
        (fdivLo_sound S hS toR htoR fdivLo hfdivLo) hnum (sq_pos_of_pos (by linarith only [hxl_lt1])) hden
      have hsub := (toR_sub_ge toR htoR) (fdivHi 65536 (Nat.sub 65536 (m + 1)))
        (fdivLo (fmulLo (m + 1) (logLoFast (fdivLo 65536 (m + 1))))
          (fmulHi (Nat.sub 65536 (m + 1)) (Nat.sub 65536 (m + 1))))
      simp only [hPhi0] at hanti ⊢
      linarith only [hanti, ht1, ht2, hsub]
end

section
include Phi0 hPhi0 S hS letNN hletNN toR htoR nmin hnmin fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi logLoFast hlogLoFast phi0Hi hphi0Hi invPhi0Lo hinvPhi0Lo
lemma invPhi0Lo_sound {x : ℝ} {x_lo : Nat} (hx0 : 0 < x) (hx1 : x < 1) (hxL : toR x_lo ≤ x) :
    toR (invPhi0Lo x_lo) ≤ 1 / Phi0 x := by
  simp only [hinvPhi0Lo]
  have hPhi_pos : 0 < Phi0 x := (Phi0_pos Phi0 hPhi0) hx0 hx1
  have hPhi_le : Phi0 x ≤ toR (phi0Hi x_lo) := (phi0Hi_sound Phi0 hPhi0 S hS letNN hletNN toR htoR nmin hnmin fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi logLoFast hlogLoFast phi0Hi hphi0Hi) hx0 hx1 hxL
  have hPhi_lt1 : Phi0 x ≤ 1 := le_trans (by simpa only [hPhi0] using OMA.R_mo_264127_R1_H2_R1_H4_R1.Phi0_le_inv_one_add hx0 hx1) (by rw [div_le_one (by linarith only [hx0])]; linarith only [hx0])
  cases hp : phi0Hi x_lo
  · rw [hp, (toR_zero toR htoR)] at hPhi_le; linarith only [hPhi_pos, hPhi_le]
  · rw [hp] at hPhi_le
    have h := (fdivLo_sound S hS toR htoR fdivLo hfdivLo) (show toR 65536 ≤ (1 : ℝ) by norm_num [htoR]) hPhi_pos hPhi_le
    exact h


end

section
include xVDef hxVDef hFun hhFun_eq Phi0 hPhi0 FExp hFExp fExp hfExp S hS letNN hletNN toR htoR nmin hnmin fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi isqrtFast hisqrtFast logLoFast hlogLoFast phi0Hi hphi0Hi
lemma IB1_le_mobius (d m : ℕ) (θ0 : ℝ) (hmd : m + 3 ≤ d) (hθ01 : θ0 ≤ 1)
    (hx0_gt1 : 1 < xVDef d m θ0) (hX0_lt1 : xVDef d m θ0 / ↑(d - 1) < 1)
    {pR gL xL a0 ch gm0 den : Nat}
    (hpR : 1 / ((d - 1 : ℕ) : ℝ) ≤ toR pR) (hpR1 : toR pR < 1)
    (hgL : toR gL ≤ (xVDef d m θ0 / ↑(d - 1) - 1 / ↑(d - 1)) / (1 - 1 / ↑(d - 1)))
    (hxL : toR xL ≤ xVDef d m θ0 / ↑(d - 1))
    (ha0 : toR a0 ≤ 1 / (2 * ((d - 1 - m : ℕ) : ℝ))) (ha0_lt1 : toR a0 < 1)
    (hch : 1 - toR a0 ≤ toR ch)
    (hgm : gm0 = nmin 65535 (isqrtFast (Nat.mul (Nat.add gL (fmulLo (Nat.sub 65536 gL) a0))
                                                 (Nat.add xL (fmulLo (Nat.sub 65536 xL) a0)))))
    (hgm_pos : 0 < gm0)
    (hden : den = fmulLo (Nat.sub 65536 pR) gm0) (hden_pos : 0 < den) :
    (((d - 1 : ℕ) : ℝ) / ((d - 1 - m : ℕ) : ℝ)) ^ 2 *
      (∑ j ∈ Finset.Ico (m + 1) (d - 1), ↑(d - 1 - j) / (xVDef d j θ0 * (xVDef d j θ0 - 1))) ≤
    toR (fdivHi (fmulHi (fmulHi ch ch) (phi0Hi gm0)) den) := by
  have _ := hgm_pos
  set D1 : ℝ := ↑(d - 1)
  set b1 : ℝ := ↑(d - 1 - m)
  set p : ℝ := 1 / D1
  set X0 : ℝ := xVDef d m θ0 / D1
  set g : ℝ := (X0 - p) / (1 - p)
  have hD1_pos : 0 < D1 := Nat.cast_pos.mpr (by omega)
  have hb1_pos : 0 < b1 := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := div_pos one_pos hD1_pos
  have hp_lt1 : p < 1 := lt_of_le_of_lt hpR hpR1
  have h1p_pos : 0 < 1 - p := by linarith only [hp_lt1]
  have hpX0 : p < X0 := div_lt_div_of_pos_right hx0_gt1 hD1_pos
  have hDW_pos : 0 < (X0 - X0) + p * (1 - X0) := by nlinarith only [hp_pos, hX0_lt1]
  have ha0_nn : 0 ≤ toR a0 := (toR_nonneg toR htoR) a0
  have hint := (OMA.R_mo_264127_R1_H2_R1_H4_R1.B1W_sum_le_int xVDef hxVDef) d m 0 θ0 θ0 1 p X0 X0 (toR a0) 1 hmd (le_refl θ0) hθ01 hx0_gt1
    one_pos (le_of_lt hp_pos) hp_lt1 hpX0 (le_refl X0) hX0_lt1 (le_refl X0)
    (fun s _ => by rw [one_mul]) ha0_nn (by simpa using ha0)
    (sub_le_self _ (by positivity)) (le_refl 1) (le_of_lt ha0_lt1)
  rw [Nat.add_zero, one_mul] at hint
  have heq := OMA.R_mo_264127_R1_H2_R1_H4_R1.B1W_int_eq_hFun_sub (le_of_lt hp_pos) hpX0 (le_refl X0) hX0_lt1 hDW_pos ha0_nn ha0_lt1
  dsimp only at heq
  set A := (X0 - p + toR a0 * (1 - X0)) / (1 - p)
  set B := X0 + toR a0 * (1 - X0)
  have hA_eq : A = g + (1 - g) * toR a0 := by
    dsimp only [A, g]; field_simp [ne_of_gt h1p_pos]; ring
  have hg_pos : 0 < g := div_pos (by linarith only [hpX0]) h1p_pos
  have hg_lt1 : g < 1 := by dsimp only [g]; rw [div_lt_one h1p_pos]; linarith only [hX0_lt1]
  have hA_pos : 0 < A := by rw [hA_eq]; nlinarith only [hg_pos, hg_lt1, ha0_nn]
  have hB_lt1 : B < 1 := by dsimp only [B]; nlinarith only [hX0_lt1, ha0_lt1]
  have hAB : A < B := by
    have hBA : B - A = p * (1 - X0) * (1 - toR a0) / (1 - p) := by
      dsimp only [A, B]; field_simp [ne_of_gt h1p_pos]; ring
    have : 0 < B - A := by rw [hBA]; exact div_pos (mul_pos (mul_pos hp_pos (by linarith only [hX0_lt1])) (by linarith only [ha0_lt1])) h1p_pos
    linarith only [this]
  have hhFun := (OMA.R_mo_264127_R1_H2_R1_H4_R1.hFun_sub_div_le_Phi0_gm hFun hhFun_eq Phi0 hPhi0 FExp hFExp fExp hfExp) hA_pos hAB hB_lt1
  have h1a_nn : 0 ≤ (1 - toR a0) ^ 2 / (1 - p) := div_nonneg (sq_nonneg _) (le_of_lt h1p_pos)
  have hle1 : (D1 / b1) ^ 2 * (∑ j ∈ Finset.Ico (m + 1) (d - 1), ↑(d - 1 - j) / (xVDef d j θ0 * (xVDef d j θ0 - 1))) ≤
      (1 - toR a0) ^ 2 / (1 - p) * (Phi0 (Real.sqrt (A * B)) / Real.sqrt (A * B)) := by
    have heq' : (∫ s in toR a0..1, (1 - s) / ((X0 + s * (1 - X0)) * (X0 - p + s * (1 - X0)))) =
        (1 - toR a0) ^ 2 / (1 - p) * ((hFun A - hFun B) / (B - A)) := by simpa only [hhFun_eq] using heq
    rw [heq'] at hint
    exact le_trans hint (mul_le_mul_of_nonneg_left hhFun h1a_nn)
  
  have hgL_le : gL ≤ 65536 := by
    have h1 : toR gL < 1 := lt_of_le_of_lt hgL hg_lt1
    simp only [htoR] at h1; exact_mod_cast (show (gL : ℝ) ≤ 65536 by linarith only [h1])
  have hxL_le : xL ≤ 65536 := by
    have h1 : toR xL < 1 := lt_of_le_of_lt hxL hX0_lt1
    simp only [htoR] at h1; exact_mod_cast (show (xL : ℝ) ≤ 65536 by linarith only [h1])
  have hpR_le : pR ≤ 65536 := by
    simp only [htoR] at hpR1; exact_mod_cast (show (pR : ℝ) ≤ 65536 by linarith only [hpR1])
  have hA0_le : toR (Nat.add gL (fmulLo (Nat.sub 65536 gL) a0)) ≤ A := by
    rw [(toR_add toR htoR), hA_eq]
    have h1 := (toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) (Nat.sub 65536 gL) a0
    rw [(toR_sub_eq toR htoR) hgL_le, show toR 65536 = 1 by norm_num [htoR]] at h1
    nlinarith only [h1, hgL, ha0_nn, ha0_lt1]
  have hB0_le : toR (Nat.add xL (fmulLo (Nat.sub 65536 xL) a0)) ≤ B := by
    rw [(toR_add toR htoR)]; dsimp only [B]
    have h1 := (toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) (Nat.sub 65536 xL) a0
    rw [(toR_sub_eq toR htoR) hxL_le, show toR 65536 = 1 by norm_num [htoR]] at h1
    nlinarith only [h1, hxL, ha0_nn, ha0_lt1]
  have hgm_le : toR gm0 ≤ Real.sqrt (A * B) := by
    rw [hgm, (toR_nmin toR htoR nmin hnmin)]
    exact le_trans (min_le_right _ _) ((toR_isqrtFast_le letNN hletNN toR htoR isqrtFast hisqrtFast) hA0_le hB0_le)
  have hsq_pos : 0 < Real.sqrt (A * B) := Real.sqrt_pos.mpr (mul_pos hA_pos (lt_trans hA_pos hAB))
  have hsq_lt1 : Real.sqrt (A * B) < 1 := by
    have : A * B < 1 := by nlinarith only [hA_pos, hAB, hB_lt1]
    calc Real.sqrt (A * B) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by positivity) this
      _ = 1 := Real.sqrt_one
  have hPhi_le : Phi0 (Real.sqrt (A * B)) ≤ toR (phi0Hi gm0) := (phi0Hi_sound Phi0 hPhi0 S hS letNN hletNN toR htoR nmin hnmin fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi logLoFast hlogLoFast phi0Hi hphi0Hi) hsq_pos hsq_lt1 hgm_le
  have hnum_le : (1 - toR a0) ^ 2 * Phi0 (Real.sqrt (A * B)) ≤ toR (fmulHi (fmulHi ch ch) (phi0Hi gm0)) := by
    have hc2 : (1 - toR a0) ^ 2 ≤ toR (fmulHi ch ch) := by
      have h := (fmulHi_sound S hS toR htoR fmulHi hfmulHi) (by linarith only [ha0_lt1]) hch (by linarith only [ha0_lt1]) hch
      linarith only [h, sq (1 - toR a0)]
    exact (fmulHi_sound S hS toR htoR fmulHi hfmulHi) (sq_nonneg _) hc2 (le_of_lt ((Phi0_pos Phi0 hPhi0) hsq_pos hsq_lt1)) hPhi_le
  have hden_le : toR den ≤ (1 - p) * Real.sqrt (A * B) := by
    rw [hden]
    have h1p : toR (Nat.sub 65536 pR) ≤ 1 - p := by
      rw [(toR_sub_eq toR htoR) hpR_le, show toR 65536 = 1 by norm_num [htoR]]; linarith only [hpR]
    exact (fmulLo_sound S hS toR htoR fmulLo hfmulLo) h1p hgm_le
  have hrew : (1 - toR a0) ^ 2 / (1 - p) * (Phi0 (Real.sqrt (A * B)) / Real.sqrt (A * B)) =
      ((1 - toR a0) ^ 2 * Phi0 (Real.sqrt (A * B))) / ((1 - p) * Real.sqrt (A * B)) := by rw [div_mul_div_comm]
  rw [hrew] at hle1
  exact le_trans hle1 ((fdivHi_sound S hS toR htoR fdivHi hfdivHi) (mul_nonneg (sq_nonneg _) (le_of_lt ((Phi0_pos Phi0 hPhi0) hsq_pos hsq_lt1))) hnum_le
    hden_le hden_pos)
end

section
include xVDef hxVDef hFun hhFun_eq Phi0 hPhi0 FExp hFExp fExp hfExp S hS letNN hletNN toR htoR nmin hnmin bor hbor mkON hmkON fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi isqrtFast hisqrtFast logLoFast hlogLoFast phi0Hi hphi0Hi mobiusExcHi hmobiusExcHi
lemma mobiusExcHi_sound (d m : ℕ) (θ0 θW : ℝ) (hmd : m + 3 ≤ d) (hθ01 : θ0 ≤ 1)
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
    max 0 (max μ0 μW - b1 * x1 - 1) * B1 * dm1 / (b * b1 * b2) ≤ toR r := by
  intro b b1 b2 dm1 μ0 μW x1 B1
  have _ := hwR
  have hb_pos : 0 < b := Nat.cast_pos.mpr (by omega)
  have hb1_pos : 0 < b1 := Nat.cast_pos.mpr (by omega)
  have hb2_pos : 0 < b2 := Nat.cast_pos.mpr (by omega)
  have hdm1_pos : 0 < dm1 := Nat.cast_pos.mpr (by omega)
  have hb1_eq : b1 = b - 1 := by dsimp only [b1, b]; rw [Nat.cast_sub (by omega : 1 ≤ d - m)]; simp
  have hb2_eq : b2 = b - 2 := by dsimp only [b2, b]; rw [Nat.cast_sub (by omega : 2 ≤ d - m)]; simp
  set X0 : ℝ := xVDef d m θ0 / dm1
  set XW : ℝ := xVDef d m θW / dm1
  set p : ℝ := 1 / dm1
  set w : ℝ := 1 / b
  have hx1_eq : x1 = dm1 * (X0 + (1 - X0) / b1) := by
    have hdm : ((d : ℝ) - 1 - m) = b1 := by
      dsimp only [b1]; rw [Nat.cast_sub (by omega : 1 ≤ d - m), Nat.cast_sub (by omega : m ≤ d)]; push_cast; ring
    have h1 : dm1 = (m : ℝ) + b1 := by dsimp only [dm1, b1]; exact_mod_cast (show d - 1 = m + (d - m - 1) by omega)
    dsimp only [x1, X0]; simp only [hxVDef]
    have : ((d : ℝ) - 1 - ((m + 1 : ℕ) : ℝ)) = b1 - 1 := by push_cast; linarith only [hdm]
    rw [this]; field_simp [ne_of_gt hb1_pos, ne_of_gt hdm1_pos]
    have hdm' : ((d : ℝ) - 1 - (m : ℝ)) = b1 := hdm
    rw [hdm']; push_cast; linarith only [h1]
  have hexc_id : max μ0 μW - b1 * x1 - 1 = dm1 * (2 * X0 + max 0 (b * (XW - X0)) - 1 - p) := by
    have hμ0 : μ0 = dm1 * (b * X0) := by dsimp only [μ0, X0]; field_simp [ne_of_gt hdm1_pos]
    have hμW : μW = dm1 * (b * XW) := by dsimp only [μW, XW]; field_simp [ne_of_gt hdm1_pos]
    have hmax : max μ0 μW = dm1 * (b * X0 + max 0 (b * (XW - X0))) := by
      rw [hμ0, hμW, ← mul_max_of_nonneg _ _ (le_of_lt hdm1_pos)]
      congr 1; rcases le_or_gt (b * X0) (b * XW) with h | h
      · rw [max_eq_right h, max_eq_right (by linarith only [h])]; ring
      · rw [max_eq_left (le_of_lt h), max_eq_left (by linarith only [h])]; ring
    rw [hmax, hx1_eq]; dsimp only [p]; field_simp [ne_of_gt hdm1_pos, ne_of_gt hb1_pos]; rw [hb1_eq]; ring
  have hB1_nn : 0 ≤ B1 := (OMA.R_mo_264127_R1_H2_R1_H4_R1.B1_nonneg xVDef hxVDef) d m θ0 hθ01 hx0_gt1
  have hexc_le : 2 * X0 + max 0 (b * (XW - X0)) - 1 - p ≤
      toR (Nat.sub (Nat.add (Nat.mul 2 xR) t_top) (Nat.add 65536 pL)) := by
    have h1 := (toR_sub_ge toR htoR) (Nat.add (Nat.mul 2 xR) t_top) (Nat.add 65536 pL)
    rw [(toR_add toR htoR), (toR_add toR htoR), (toR_mul_nat toR htoR), show toR 65536 = 1 by norm_num [htoR]] at h1
    push_cast at h1; linarith only [h1, hxR, ht, hpL]
  simp only [hmobiusExcHi] at hres
  set exc_arg := Nat.sub (Nat.add (Nat.mul 2 xR) t_top) (Nat.add 65536 pL)
  cases he : exc_arg with
  | zero =>
    rw [he] at hres; injection hres with hr; subst hr
    rw [he, (toR_zero toR htoR)] at hexc_le
    have hle0 : max 0 (max μ0 μW - b1 * x1 - 1) = 0 := by
      rw [hexc_id]; exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hdm1_pos) hexc_le)
    rw [hle0, zero_mul, zero_mul, zero_div, (toR_zero toR htoR)]
  | succ e' =>
    rw [he] at hres
    cases hbad : bor (Nat.ble 65536 (Nat.mul 2 wR)) (Nat.ble 65536 pR)
    · rw [hbad] at hres
      have ⟨_, hpR_f⟩ := (bor_eq_false bor hbor).mp hbad
      have hpR_lt : pR < 65536 := nat_ble_false.mp hpR_f
      have hpR1 : toR pR < 1 := by simp only [htoR]; exact (div_lt_one (by norm_num)).mpr (by exact_mod_cast hpR_lt)
      set gm0 := nmin 65535 (isqrtFast (Nat.mul (Nat.add gL (fmulLo (Nat.sub 65536 gL) a0))
                                                 (Nat.add xL (fmulLo (Nat.sub 65536 xL) a0))))
      cases hgm : gm0 with
      | zero => rw [hgm] at hres; cases hres
      | succ g' =>
        rw [hgm] at hres
        set den := fmulLo (Nat.sub 65536 pR) (g' + 1)
        cases hdn : den with
        | zero => rw [hdn] at hres; cases hres
        | succ d' =>
          rw [hdn, (mkON_eq mkON hmkON)] at hres; injection hres with hr; subst hr
          have hib1 := (IB1_le_mobius xVDef hxVDef hFun hhFun_eq Phi0 hPhi0 FExp hFExp fExp hfExp S hS letNN hletNN toR htoR nmin hnmin fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi isqrtFast hisqrtFast logLoFast hlogLoFast phi0Hi hphi0Hi) d m θ0 hmd hθ01 hx0_gt1 hX0_lt1 hpR hpR1 hgL hxL ha0 ha0_lt1 hch
            (hgm.symm) (Nat.succ_pos g') (hdn.symm) (Nat.succ_pos d')
          rw [← hgm, ← hdn, show d - 1 - m = d - m - 1 by omega] at hib1
          have hfac_eq : max 0 (max μ0 μW - b1 * x1 - 1) * B1 * dm1 / (b * b1 * b2) =
              max 0 (2 * X0 + max 0 (b * (XW - X0)) - 1 - p) *
              (w * (1 - w) / (1 - 2 * w)) * ((dm1 / b1) ^ 2 * B1) := by
            rw [hexc_id, show max 0 (dm1 * (2 * X0 + max 0 (b * (XW - X0)) - 1 - p)) =
                dm1 * max 0 (2 * X0 + max 0 (b * (XW - X0)) - 1 - p) by
              rw [mul_max_of_nonneg _ _ (le_of_lt hdm1_pos), mul_zero]]
            have h1 : b - 1 ≠ 0 := by linarith only [hb1_pos, hb1_eq]
            have h2 : b - 2 ≠ 0 := by linarith only [hb2_pos, hb2_eq]
            dsimp only [w]; rw [hb1_eq, hb2_eq]
            field_simp [ne_of_gt hb_pos, h1, h2, ne_of_gt hdm1_pos]
          rw [hfac_eq]
          have harg_le : max 0 (2 * X0 + max 0 (b * (XW - X0)) - 1 - p) ≤ toR (e' + 1) := by
            rw [← he]; exact max_le ((toR_nonneg toR htoR) _) hexc_le
          have hce_nn : 0 ≤ w * (1 - w) / (1 - 2 * w) := by
            dsimp only [w]
            have h1w : 0 < 1 - 1 / b := by rw [sub_pos, div_lt_one hb_pos]; linarith only [hb1_eq, hb1_pos]
            have h2w : 0 < 1 - 2 * (1 / b) := by
              have : 2 < b := by linarith only [hb2_eq, hb2_pos]
              have : 2 / b < 1 := (div_lt_one hb_pos).mpr this
              rw [mul_one_div]; linarith only [this]
            exact div_nonneg (mul_nonneg (div_nonneg zero_le_one (le_of_lt hb_pos)) (le_of_lt h1w)) (le_of_lt h2w)
          have hprod1 := (fmulHi_sound S hS toR htoR fmulHi hfmulHi) (le_max_left _ _) harg_le hce_nn hce
          have hIB1_nn : 0 ≤ (dm1 / b1) ^ 2 * B1 := mul_nonneg (sq_nonneg _) hB1_nn
          have hprod2 := (fmulHi_sound S hS toR htoR fmulHi hfmulHi) (mul_nonneg (le_max_left _ _) hce_nn) hprod1 hIB1_nn hib1
          simpa only [← he, ← hgm, ← hdn] using hprod2
    · rw [hbad] at hres; cases hres
end

section
include xVDef hxVDef hFun hhFun_eq Phi0 hPhi0 FExp hFExp fExp hfExp S hS letNN hletNN toR htoR nmin hnmin mkON hmkON fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi isqrtFast hisqrtFast logLoFast hlogLoFast phi0Hi hphi0Hi mobiusXw1Hi hmobiusXw1Hi
lemma mobiusXw1Hi_sound (d m : ℕ) (θ0 θW : ℝ) (hmd : m + 3 ≤ d) (hθ01 : θ0 ≤ 1)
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
    max (xVDef d m θ0 / dm1) (xVDef d m θW / dm1) * ((dm1 / b1) ^ 2 * B1) ≤ toR r := by
  intro dm1 b1 B1
  simp only [hmobiusXw1Hi] at hres
  cases hp : Nat.ble 65536 pR
  · rw [hp] at hres
    have hpR1 : toR pR < 1 := by
      have hlt : pR < 65536 := nat_ble_false.mp hp
      simp only [htoR]; exact (div_lt_one (by norm_num)).mpr (by exact_mod_cast hlt)
    set gm0 := nmin 65535 (isqrtFast (Nat.mul (Nat.add gL (fmulLo (Nat.sub 65536 gL) a0))
                                               (Nat.add xL (fmulLo (Nat.sub 65536 xL) a0))))
    cases hgm : gm0 with
    | zero => rw [hgm] at hres; cases hres
    | succ g' =>
      rw [hgm] at hres
      set den := fmulLo (Nat.sub 65536 pR) (g' + 1)
      cases hdn : den with
      | zero => rw [hdn] at hres; cases hres
      | succ d' =>
        rw [hdn, (mkON_eq mkON hmkON)] at hres; injection hres with hr; subst hr
        have hib1 := (IB1_le_mobius xVDef hxVDef hFun hhFun_eq Phi0 hPhi0 FExp hFExp fExp hfExp S hS letNN hletNN toR htoR nmin hnmin fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi isqrtFast hisqrtFast logLoFast hlogLoFast phi0Hi hphi0Hi) d m θ0 hmd hθ01 hx0_gt1 hX0_lt1 hpR hpR1 hgL hxL ha0 ha0_lt1 hch
          hgm.symm (Nat.succ_pos g') hdn.symm (Nat.succ_pos d')
        rw [← hgm, ← hdn] at hib1
        have hdm1_pos : 0 < dm1 := Nat.cast_pos.mpr (by omega)
        have hb_pos : (0 : ℝ) < ↑(d - m) := Nat.cast_pos.mpr (by omega)
        have hX0_pos : 0 < xVDef d m θ0 / dm1 := div_pos (by linarith only [hx0_gt1]) hdm1_pos
        have hXW_le : max (xVDef d m θ0 / dm1) (xVDef d m θW / dm1) ≤ toR (nmin 65536 (Nat.add xR (fmulHi wR t_top))) := by
          rw [(toR_nmin toR htoR nmin hnmin), show toR 65536 = 1 by norm_num [htoR], (toR_add toR htoR)]
          refine le_min (max_le (le_of_lt hX0_lt1) hXW_le1) ?_
          have hwt : (1 / ((d - m : ℕ) : ℝ)) * max 0 (((d - m : ℕ) : ℝ) * (xVDef d m θW / dm1 - xVDef d m θ0 / dm1)) ≤
              toR (fmulHi wR t_top) :=
            (fmulHi_sound S hS toR htoR fmulHi hfmulHi) (div_nonneg zero_le_one (le_of_lt hb_pos)) hwR (le_max_left _ _) ht
          have hmax : max (xVDef d m θ0 / dm1) (xVDef d m θW / dm1) =
              xVDef d m θ0 / dm1 + (1 / ((d - m : ℕ) : ℝ)) * max 0 (((d - m : ℕ) : ℝ) * (xVDef d m θW / dm1 - xVDef d m θ0 / dm1)) := by
            rcases le_or_gt (xVDef d m θ0 / dm1) (xVDef d m θW / dm1) with h | h
            · rw [max_eq_right h, max_eq_right (mul_nonneg (le_of_lt hb_pos) (by linarith only [h]))]
              field_simp [ne_of_gt hb_pos]; ring
            · rw [max_eq_left (le_of_lt h), max_eq_left (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hb_pos) (by linarith only [h]))]
              ring
          linarith only [hmax, hxR, hwt]
        have hB1_nn : 0 ≤ (dm1 / b1) ^ 2 * B1 := mul_nonneg (sq_nonneg _) ((OMA.R_mo_264127_R1_H2_R1_H4_R1.B1_nonneg xVDef hxVDef) d m θ0 hθ01 hx0_gt1)
        have h := (fmulHi_sound S hS toR htoR fmulHi hfmulHi) (le_trans (le_of_lt hX0_pos) (le_max_left _ _)) hXW_le hB1_nn hib1
        simpa only [← hgm, ← hdn] using h
  · rw [hp] at hres; cases hres
end

section
include nmin nmax bor hbor mkON hmkON fmulLo fmulHi fdivLo fdivHi isqrtFast phi0Hi mobiusMcHiCore hmobiusMcHiCore
lemma mobiusMcHiCore_some {wL wR sL sR f1L d_f1L gL r : Nat}
    (hres : mobiusMcHiCore wL wR sL sR f1L d_f1L gL = Option.some r) :
    Nat.ble 65536 gL = false ∧
    ∃ g5 pAL pAR sl1g bBp bBn pBL pBR sqL sqR phi posm negm M0 MR E0 ER : Nat,
      g5 = Nat.mul 5 gL ∧
      pAL = (match Nat.ble g5 196608 with | true => Nat.add gL (fmulLo (Nat.div (Nat.sub 196608 g5) 2) wL) | false => Nat.sub gL (fmulHi (Nat.div (Nat.add (Nat.sub g5 196608) 1) 2) wL)) ∧
      pAR = (match Nat.ble g5 196608 with | true => Nat.add gL (fmulLo (Nat.div (Nat.sub 196608 g5) 2) wR) | false => Nat.sub gL (fmulHi (Nat.div (Nat.add (Nat.sub g5 196608) 1) 2) wR)) ∧
      sl1g = fmulLo sL (Nat.sub 65536 gL) ∧
      bBp = Nat.add sl1g 98304 ∧
      bBn = Nat.add (Nat.div (Nat.add g5 1) 2) (fmulHi (Nat.div (Nat.add (Nat.mul 5 sl1g) 1) 2) wR) ∧
      pBL = (match Nat.ble bBn bBp with | true => Nat.add gL (fmulLo (Nat.sub bBp bBn) wL) | false => Nat.sub gL (fmulHi (Nat.sub bBn bBp) wL)) ∧
      pBR = (match Nat.ble bBn bBp with | true => Nat.add gL (fmulLo (Nat.sub bBp bBn) wR) | false => Nat.sub gL (fmulHi (Nat.sub bBn bBp) wR)) ∧
      sqL = isqrtFast (Nat.mul pAL pBL) ∧
      sqR = isqrtFast (Nat.mul pAR pBR) ∧
      phi = phi0Hi (nmin 65535 (fdivLo sqL (Nat.sub 65536 wL))) ∧
      posm = Nat.add 131072 (fmulHi sR (Nat.sub 65536 gL)) ∧
      negm = Nat.mul 3 gL ∧
      M0 = Nat.sub (match Nat.ble negm posm with | true => Nat.add gL (fmulHi (Nat.sub posm negm) wL) | false => Nat.sub gL (fmulLo (Nat.sub negm posm) wL)) (Nat.mul 3 (fmulLo sl1g (fmulLo wL wL))) ∧
      MR = Nat.sub (match Nat.ble negm posm with | true => Nat.add gL (fmulHi (Nat.sub posm negm) wR) | false => Nat.sub gL (fmulLo (Nat.sub negm posm) wR)) (Nat.mul 3 (fmulLo sl1g (fmulLo wL (Nat.sub (Nat.mul 2 wR) wL)))) ∧
      E0 = fmulLo sqL f1L ∧
      ER = Nat.add (fmulLo sqR f1L) (fmulLo (nmin sqL sqR) (fmulLo d_f1L (Nat.sub wR wL))) ∧
      0 < pAL ∧ 0 < pAR ∧ 0 < pBL ∧ 0 < pBR ∧
      0 < E0 ∧ 0 < ER ∧
      r = fmulHi phi (nmax (fdivHi M0 E0) (fdivHi MR ER)) := by
  rw [hmobiusMcHiCore] at hres
  split at hres
  · cases hres
  · rename_i hgb
    refine ⟨hgb, ?_⟩
    extract_lets g5 pAL pAR sl1g bBp bBn pBL pBR sqL sqR phi posm negm M0 MR E0 ER r' at hres
    split at hres
    · cases hres
    · rename_i hp0
      split at hres
      · cases hres
      · split at hres
        · cases hres
        · rename_i hEz
          rw [(mkON_eq mkON hmkON)] at hres; injection hres with hr
          have ⟨hpA_f, hpB_f⟩ := (bor_eq_false bor hbor).mp hp0
          have ⟨hpAL_f, hpAR_f⟩ := (bor_eq_false bor hbor).mp hpA_f
          have ⟨hpBL_f, hpBR_f⟩ := (bor_eq_false bor hbor).mp hpB_f
          have ⟨hE0_f, hER_f⟩ := (bor_eq_false bor hbor).mp hEz
          have hpos : ∀ {n : Nat}, Nat.beq n 0 = false → 0 < n := fun {n} hn =>
            Nat.pos_of_ne_zero fun h0 => by rw [h0] at hn; cases hn
          refine ⟨g5, pAL, pAR, sl1g, bBp, bBn, pBL, pBR, sqL, sqR, phi, posm, negm, M0, MR, E0, ER,
            rfl,
            rfl,
            rfl,
            rfl, rfl, rfl,
            rfl,
            rfl,
            rfl, rfl, rfl, rfl, rfl,
            rfl,
            rfl,
            rfl, rfl,
            hpos hpAL_f, hpos hpAR_f, hpos hpBL_f, hpos hpBR_f, hpos hE0_f, hpos hER_f, hr.symm⟩
end

section
include Phi0 hPhi0
lemma mobiusMcHiCore_g_step {w s g0 g : ℝ}
    (hw_pos : 0 < w) (hw7 : w ≤ 1 / 7) (hs_pos : 0 < s) (hs_le1 : s ≤ 1)
    (hg0_nn : 0 ≤ g0) (hgL : g0 ≤ g) (hg_lt1 : g < 1) :
    let a1 := 3 * w / (2 * (1 - w))
    let X0 := g + s * w * (1 - g)
    let A1g := g + a1 * (1 - g)
    let B1g := X0 + a1 * (1 - X0)
    let X2g := X0 + 2 * w / (1 - w) * (1 - X0)
    let X00 := g0 + s * w * (1 - g0)
    let A10 := g0 + a1 * (1 - g0)
    let B10 := X00 + a1 * (1 - X00)
    let X20 := X00 + 2 * w / (1 - w) * (1 - X00)
    0 < A10 ∧ 0 < B10 ∧ 0 < X20 ∧ Real.sqrt (A10 * B10) < 1 ∧
    Phi0 (Real.sqrt (A1g * B1g)) ≤ Phi0 (Real.sqrt (A10 * B10)) ∧
    X2g / Real.sqrt (A1g * B1g) ≤ X20 / Real.sqrt (A10 * B10) := by
  intro a1 X0 A1g B1g X2g X00 A10 B10 X20
  have h1w_pos : 0 < 1 - w := by linarith only [hw7]
  have hp_pos : 0 < s * w := mul_pos hs_pos hw_pos
  have hp_lt1 : s * w < 1 := by nlinarith only [hw7, hs_le1, hw_pos]
  have ha1_pos : 0 < a1 := div_pos (by linarith only [hw_pos]) (by linarith only [h1w_pos])
  have ha1_lt1 : a1 < 1 := by dsimp only [a1]; rw [div_lt_one (by linarith only [h1w_pos])]; linarith only [hw7]
  have hg0_lt1 : g0 < 1 := lt_of_le_of_lt hgL hg_lt1
  have hX0_lt1 : X0 < 1 := by dsimp only [X0]; nlinarith only [hg_lt1, hp_lt1]
  have hX00_le : X00 ≤ X0 := by dsimp only [X0, X00]; nlinarith only [hgL, hp_lt1]
  have hX00_lt1 : X00 < 1 := lt_of_le_of_lt hX00_le hX0_lt1
  have hX00_nn : 0 ≤ X00 := by dsimp only [X00]; nlinarith only [hg0_nn, hg0_lt1, hp_pos]
  have hA10_pos : 0 < A10 := by dsimp only [A10]; nlinarith only [hg0_nn, hg0_lt1, ha1_pos]
  have hB10_pos : 0 < B10 := by dsimp only [B10]; nlinarith only [hX00_nn, hX00_lt1, ha1_pos]
  have hA10_le : A10 ≤ A1g := by dsimp only [A10, A1g]; nlinarith only [hgL, ha1_lt1]
  have hB10_le : B10 ≤ B1g := by dsimp only [B10, B1g]; nlinarith only [hX00_le, ha1_lt1]
  have hA1g_pos : 0 < A1g := lt_of_lt_of_le hA10_pos hA10_le
  have hB1g_pos : 0 < B1g := lt_of_lt_of_le hB10_pos hB10_le
  have hA1g_lt1 : A1g < 1 := by dsimp only [A1g]; nlinarith only [hg_lt1, ha1_lt1]
  have hB1g_lt1 : B1g < 1 := by dsimp only [B1g]; nlinarith only [hX0_lt1, ha1_lt1]
  have hsq0_pos : 0 < Real.sqrt (A10 * B10) := Real.sqrt_pos.mpr (mul_pos hA10_pos hB10_pos)
  have hsqg_lt1 : Real.sqrt (A1g * B1g) < 1 := by
    have : A1g * B1g < 1 := by nlinarith only [hA1g_pos, hA1g_lt1, hB1g_lt1]
    calc Real.sqrt (A1g * B1g) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by positivity) this
      _ = 1 := Real.sqrt_one
  have hsq0_le_g : Real.sqrt (A10 * B10) ≤ Real.sqrt (A1g * B1g) :=
    Real.sqrt_le_sqrt (mul_le_mul hA10_le hB10_le (le_of_lt hB10_pos) (le_of_lt hA1g_pos))
  have hsq0_lt1 : Real.sqrt (A10 * B10) < 1 := lt_of_le_of_lt hsq0_le_g hsqg_lt1
  have hPhi_g : Phi0 (Real.sqrt (A1g * B1g)) ≤ Phi0 (Real.sqrt (A10 * B10)) := by
    simpa only [hPhi0] using OMA.R_mo_264127_R1_H2_R1_H4_R1.Phi0_antitone_raw hsq0_pos hsq0_le_g hsqg_lt1
  have hXA_anti : X2g / A1g ≤ X20 / A10 := by
    rw [div_le_div_iff₀ hA1g_pos hA10_pos]
    have hX2g_rw : (1 - w) * X2g = (2 * w + (1 - 3 * w) * s * w) + (1 - 3 * w) * (1 - s * w) * g := by
      dsimp only [X2g, X0]; field_simp [ne_of_gt h1w_pos]; ring
    have hX20_rw : (1 - w) * X20 = (2 * w + (1 - 3 * w) * s * w) + (1 - 3 * w) * (1 - s * w) * g0 := by
      dsimp only [X20, X00]; field_simp [ne_of_gt h1w_pos]; ring
    have hA1g_rw : (1 - w) * A1g = 3 / 2 * w + (1 - 5 / 2 * w) * g := by
      dsimp only [A1g, a1]; field_simp [ne_of_gt h1w_pos]; ring
    have hA10_rw : (1 - w) * A10 = 3 / 2 * w + (1 - 5 / 2 * w) * g0 := by
      dsimp only [A10, a1]; field_simp [ne_of_gt h1w_pos]; ring
    have hdiff : ((1 - w) * X20) * ((1 - w) * A1g) - ((1 - w) * X2g) * ((1 - w) * A10) =
        w * (g - g0) * ((1 - 5 / 2 * w) * (2 + (1 - 3 * w) * s) - 3 / 2 * (1 - 3 * w) * (1 - s * w)) := by
      rw [hX2g_rw, hX20_rw, hA1g_rw, hA10_rw]; ring
    have hcoef : 0 ≤ (1 - 5 / 2 * w) * (2 + (1 - 3 * w) * s) - 3 / 2 * (1 - 3 * w) * (1 - s * w) := by
      have hfac : (1 - 5 / 2 * w) * (2 + (1 - 3 * w) * s) - 3 / 2 * (1 - 3 * w) * (1 - s * w) =
          1 / 2 * (1 - w) + s * ((1 - w) * (1 - 3 * w)) := by ring
      rw [hfac]
      have h13w : 0 < 1 - 3 * w := by linarith only [hw7]
      have hprod : 0 ≤ (1 - w) * (1 - 3 * w) := mul_nonneg (le_of_lt h1w_pos) (le_of_lt h13w)
      nlinarith only [h1w_pos, hs_pos, hprod]
    have hnn : 0 ≤ ((1 - w) * X20) * ((1 - w) * A1g) - ((1 - w) * X2g) * ((1 - w) * A10) := by
      rw [hdiff]; exact mul_nonneg (mul_nonneg (le_of_lt hw_pos) (by linarith only [hgL])) hcoef
    have h1w2 : 0 < (1 - w) ^ 2 := sq_pos_of_pos h1w_pos
    nlinarith only [hnn, h1w2]
  have hXB_anti : X2g / B1g ≤ X20 / B10 := by
    rw [div_le_div_iff₀ hB1g_pos hB10_pos]
    have hX2g_rw : (1 - w) * X2g = 2 * w + (1 - 3 * w) * X0 := by dsimp only [X2g]; field_simp [ne_of_gt h1w_pos]; ring
    have hX20_rw : (1 - w) * X20 = 2 * w + (1 - 3 * w) * X00 := by dsimp only [X20]; field_simp [ne_of_gt h1w_pos]; ring
    have hB1g_rw : (1 - w) * B1g = 3 / 2 * w + (1 - 5 / 2 * w) * X0 := by dsimp only [B1g, a1]; field_simp [ne_of_gt h1w_pos]; ring
    have hB10_rw : (1 - w) * B10 = 3 / 2 * w + (1 - 5 / 2 * w) * X00 := by dsimp only [B10, a1]; field_simp [ne_of_gt h1w_pos]; ring
    have hdiff : ((1 - w) * X20) * ((1 - w) * B1g) - ((1 - w) * X2g) * ((1 - w) * B10) =
        1 / 2 * w * (1 - w) * (X0 - X00) := by rw [hX2g_rw, hX20_rw, hB1g_rw, hB10_rw]; ring
    have hnn : 0 ≤ ((1 - w) * X20) * ((1 - w) * B1g) - ((1 - w) * X2g) * ((1 - w) * B10) := by
      rw [hdiff]; exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hw_pos)) (le_of_lt h1w_pos)) (by linarith only [hX00_le])
    have h1w2 : 0 < (1 - w) ^ 2 := sq_pos_of_pos h1w_pos
    nlinarith only [hnn, h1w2]
  have h2w_pos : 0 < 2 * w / (1 - w) := div_pos (by linarith only [hw_pos]) h1w_pos
  have hX20_pos : 0 < X20 := by dsimp only [X20]; nlinarith only [hX00_nn, hX00_lt1, h2w_pos]
  have hX2g_pos : 0 < X2g := by dsimp only [X2g]; nlinarith only [hX00_nn, hX00_le, hX0_lt1, h2w_pos]
  have hrat_g : X2g / Real.sqrt (A1g * B1g) ≤ X20 / Real.sqrt (A10 * B10) := by
    have hsq_le : (X2g / Real.sqrt (A1g * B1g)) ^ 2 ≤ (X20 / Real.sqrt (A10 * B10)) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (le_of_lt (mul_pos hA1g_pos hB1g_pos)),
          Real.sq_sqrt (le_of_lt (mul_pos hA10_pos hB10_pos))]
      have hL : X2g ^ 2 / (A1g * B1g) = (X2g / A1g) * (X2g / B1g) := by rw [div_mul_div_comm, sq]
      have hR : X20 ^ 2 / (A10 * B10) = (X20 / A10) * (X20 / B10) := by rw [div_mul_div_comm, sq]
      rw [hL, hR]
      exact mul_le_mul hXA_anti hXB_anti (div_nonneg (le_of_lt hX2g_pos) (le_of_lt hB1g_pos))
        (div_nonneg (le_of_lt hX20_pos) (le_of_lt hA10_pos))
    have hL_nn : 0 ≤ X2g / Real.sqrt (A1g * B1g) := div_nonneg (le_of_lt hX2g_pos) (le_of_lt (Real.sqrt_pos.mpr (mul_pos hA1g_pos hB1g_pos)))
    have hR_nn : 0 ≤ X20 / Real.sqrt (A10 * B10) := div_nonneg (le_of_lt hX20_pos) (le_of_lt hsq0_pos)
    nlinarith only [hsq_le, hL_nn, hR_nn]
  exact ⟨hA10_pos, hB10_pos, hX20_pos, hsq0_lt1, hPhi_g, hrat_g⟩
end

section
include Phi0 hPhi0 S hS letNN hletNN toR htoR nmin hnmin fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi isqrtFast hisqrtFast logLoFast hlogLoFast phi0Hi hphi0Hi
lemma mobiusMcHiCore_pAB_bounds {w s t : ℝ} {wL wR sL gL g5 pAL pAR sl1g bBp bBn pBL pBR sqL sqR phi : Nat}
    (hw_pos : 0 < w) (hw7 : w ≤ 1 / 7) (hs_pos : 0 < s)
    (hwL : toR wL ≤ w) (hwR : w ≤ toR wR) (hwR3 : 3 * toR wR < 1)
    (hsL : toR sL ≤ s) (hg0_lt1 : toR gL < 1) (hgL_le : gL ≤ 65536)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hw_t : w = (1 - t) * toR wL + t * toR wR)
    (hg5 : g5 = Nat.mul 5 gL)
    (hpAL : pAL = (match Nat.ble g5 196608 with | true => Nat.add gL (fmulLo (Nat.div (Nat.sub 196608 g5) 2) wL) | false => Nat.sub gL (fmulHi (Nat.div (Nat.add (Nat.sub g5 196608) 1) 2) wL)))
    (hpAR : pAR = (match Nat.ble g5 196608 with | true => Nat.add gL (fmulLo (Nat.div (Nat.sub 196608 g5) 2) wR) | false => Nat.sub gL (fmulHi (Nat.div (Nat.add (Nat.sub g5 196608) 1) 2) wR)))
    (hsl1g : sl1g = fmulLo sL (Nat.sub 65536 gL))
    (hbBp : bBp = Nat.add sl1g 98304)
    (hbBn : bBn = Nat.add (Nat.div (Nat.add g5 1) 2) (fmulHi (Nat.div (Nat.add (Nat.mul 5 sl1g) 1) 2) wR))
    (hpBL : pBL = (match Nat.ble bBn bBp with | true => Nat.add gL (fmulLo (Nat.sub bBp bBn) wL) | false => Nat.sub gL (fmulHi (Nat.sub bBn bBp) wL)))
    (hpBR : pBR = (match Nat.ble bBn bBp with | true => Nat.add gL (fmulLo (Nat.sub bBp bBn) wR) | false => Nat.sub gL (fmulHi (Nat.sub bBn bBp) wR)))
    (hsqL : sqL = isqrtFast (Nat.mul pAL pBL))
    (hsqR : sqR = isqrtFast (Nat.mul pAR pBR))
    (hphi : phi = phi0Hi (nmin 65535 (fdivLo sqL (Nat.sub 65536 wL))))
    (hpAL_pos : 0 < pAL) (hpAR_pos : 0 < pAR) (hpBL_pos : 0 < pBL) (hpBR_pos : 0 < pBR) :
    let g0 := toR gL
    let a1 := 3 * w / (2 * (1 - w))
    let X00 := g0 + s * w * (1 - g0)
    let A10 := g0 + a1 * (1 - g0)
    let B10 := X00 + a1 * (1 - X00)
    toR sl1g ≤ s * (1 - g0) ∧
    (0 < A10 → (1 - t) * toR sqL + t * toR sqR ≤ Real.sqrt (((1 - w) * A10) * ((1 - w) * B10))) ∧
    (0 < A10 → 0 < B10 → Real.sqrt (A10 * B10) < 1 → Phi0 (Real.sqrt (A10 * B10)) ≤ toR phi) := by
  intro g0 a1 X00 A10 B10
  have h1w_pos : 0 < 1 - w := by linarith only [hw7]
  have hwLR : toR wL ≤ toR wR := le_trans hwL hwR
  have hwL_lt1 : toR wL < 1 := by linarith only [hwL, hw7]
  have hwL_le65 : wL ≤ 65536 := by simp only [htoR] at hwL_lt1; exact_mod_cast (show (wL : ℝ) ≤ 65536 by linarith only [hwL_lt1])
  have hg5_toR : toR g5 = 5 * g0 := by rw [hg5, (toR_mul_nat toR htoR)]; dsimp only [g0]; push_cast; rfl
  have hpA_bound : ∀ wn : Nat,
      0 < (match Nat.ble g5 196608 with
        | true => Nat.add gL (fmulLo (Nat.div (Nat.sub 196608 g5) 2) wn)
        | false => Nat.sub gL (fmulHi (Nat.div (Nat.add (Nat.sub g5 196608) 1) 2) wn)) →
      toR (match Nat.ble g5 196608 with
        | true => Nat.add gL (fmulLo (Nat.div (Nat.sub 196608 g5) 2) wn)
        | false => Nat.sub gL (fmulHi (Nat.div (Nat.add (Nat.sub g5 196608) 1) 2) wn)) ≤
      g0 + (3 - 5 * g0) / 2 * toR wn := fun wn hpos => by
    cases hc : Nat.ble g5 196608
    · rw [hc] at hpos
      have hgt : 196608 < g5 := nat_ble_false.mp hc
      have hsub_le : fmulHi (Nat.div (Nat.add (Nat.sub g5 196608) 1) 2) wn ≤ gL :=
        Nat.le_of_lt (Nat.lt_of_sub_pos hpos)
      have hdiv : (5 * g0 - 3) / 2 ≤ toR (Nat.div (Nat.add (Nat.sub g5 196608) 1) 2) := by
        have h1 := toR_div_ceil_const toR htoR (a := Nat.sub g5 196608) (c := 2) Nat.zero_lt_two
          (show 5 * g0 - 3 ≤ toR (Nat.sub g5 196608) by
            rw [(toR_sub_eq toR htoR) (le_of_lt hgt), show toR 196608 = 3 by norm_num [htoR], hg5_toR])
        simpa only [Nat.cast_ofNat] using h1
      have hmul : (5 * g0 - 3) / 2 * toR wn ≤ toR (fmulHi (Nat.div (Nat.add (Nat.sub g5 196608) 1) 2) wn) :=
        (fmulHi_sound S hS toR htoR fmulHi hfmulHi) (by
          have : (3 : ℝ) < 5 * g0 := by
            have h' : (196608 : ℝ) < (g5 : ℝ) := by exact_mod_cast hgt
            rw [← hg5_toR]; simp only [htoR]; linarith only [h']
          linarith only [this]) hdiv ((toR_nonneg toR htoR) wn) (le_refl _)
      rw [(toR_sub_eq toR htoR) hsub_le]; linarith only [hmul]
    · have hle : g5 ≤ 196608 := Nat.ble_eq.mp hc
      rw [(toR_add toR htoR)]
      have hdiv : toR (Nat.div (Nat.sub 196608 g5) 2) ≤ (3 - 5 * g0) / 2 := by
        have h1 := toR_div_floor_const toR htoR (a := Nat.sub 196608 g5) (c := 2) Nat.zero_lt_two
          (show toR (Nat.sub 196608 g5) ≤ 3 - 5 * g0 by
            rw [(toR_sub_eq toR htoR) hle, show toR 196608 = 3 by norm_num [htoR], hg5_toR])
        simpa only [Nat.cast_ofNat] using h1
      have hmul : toR (fmulLo (Nat.div (Nat.sub 196608 g5) 2) wn) ≤ (3 - 5 * g0) / 2 * toR wn :=
        (fmulLo_sound S hS toR htoR fmulLo hfmulLo) hdiv (le_refl _)
      linarith only [hmul]
  have hpAL_le : toR pAL ≤ g0 + (3 - 5 * g0) / 2 * toR wL := by rw [hpAL]; exact hpA_bound wL (hpAL ▸ hpAL_pos)
  have hpAR_le : toR pAR ≤ g0 + (3 - 5 * g0) / 2 * toR wR := by rw [hpAR]; exact hpA_bound wR (hpAR ▸ hpAR_pos)
  have hsl1g_le : toR sl1g ≤ s * (1 - g0) := by
    rw [hsl1g]
    have h1 : toR (Nat.sub 65536 gL) ≤ 1 - g0 := by
      rw [(toR_sub_eq toR htoR) hgL_le, show toR 65536 = 1 by norm_num [htoR]]
    exact (fmulLo_sound S hS toR htoR fmulLo hfmulLo) hsL h1
  have hbBp_eq : toR bBp = toR sl1g + 3 / 2 := by
    rw [hbBp, (toR_add toR htoR), show toR 98304 = 3 / 2 by norm_num [htoR]]
  have hbBn_ge : 5 / 2 * g0 + 5 / 2 * toR sl1g * toR wR ≤ toR bBn := by
    rw [hbBn, (toR_add toR htoR)]
    have h1 : 5 / 2 * g0 ≤ toR (Nat.div (Nat.add g5 1) 2) := by
      have h := toR_div_ceil_const toR htoR (a := g5) (c := 2) Nat.zero_lt_two (le_of_eq hg5_toR.symm)
      push_cast at h; linarith only [h]
    have h2 : 5 / 2 * toR sl1g ≤ toR (Nat.div (Nat.add (Nat.mul 5 sl1g) 1) 2) := by
      have h := toR_div_ceil_const toR htoR (a := Nat.mul 5 sl1g) (c := 2) Nat.zero_lt_two
        (show 5 * toR sl1g ≤ toR (Nat.mul 5 sl1g) by rw [(toR_mul_nat toR htoR)]; push_cast; exact le_refl _)
      push_cast at h; linarith only [h]
    have h3 := (fmulHi_sound S hS toR htoR fmulHi hfmulHi) (by linarith only [(toR_nonneg toR htoR) sl1g]) h2 ((toR_nonneg toR htoR) wR) (le_refl _)
    linarith only [h1, h3]
  have hpB_bound : ∀ wn : Nat,
      0 < (match Nat.ble bBn bBp with | true => Nat.add gL (fmulLo (Nat.sub bBp bBn) wn) | false => Nat.sub gL (fmulHi (Nat.sub bBn bBp) wn)) →
      toR (match Nat.ble bBn bBp with | true => Nat.add gL (fmulLo (Nat.sub bBp bBn) wn) | false => Nat.sub gL (fmulHi (Nat.sub bBn bBp) wn)) ≤
      g0 + (toR sl1g * (1 - 5 / 2 * toR wR) + (3 - 5 * g0) / 2) * toR wn := fun wn hpos => by
    cases hc : Nat.ble bBn bBp
    · rw [hc] at hpos
      have hgt : bBp < bBn := nat_ble_false.mp hc
      have hsub_le : fmulHi (Nat.sub bBn bBp) wn ≤ gL :=
        Nat.le_of_lt (Nat.lt_of_sub_pos hpos)
      rw [(toR_sub_eq toR htoR) hsub_le]
      have hmul : (toR bBn - toR bBp) * toR wn ≤ toR (fmulHi (Nat.sub bBn bBp) wn) := by
        have := (toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) (Nat.sub bBn bBp) wn
        rw [(toR_sub_eq toR htoR) (le_of_lt hgt)] at this; exact this
      have hdiff : toR bBp - toR bBn ≤ toR sl1g * (1 - 5 / 2 * toR wR) + (3 - 5 * g0) / 2 := by
        rw [hbBp_eq]; linarith only [hbBn_ge]
      nlinarith only [hmul, hdiff, (toR_nonneg toR htoR) wn]
    · have hle : bBn ≤ bBp := Nat.ble_eq.mp hc
      rw [(toR_add toR htoR)]
      have hd : toR (Nat.sub bBp bBn) ≤ toR sl1g * (1 - 5 / 2 * toR wR) + (3 - 5 * g0) / 2 := by
        rw [(toR_sub_eq toR htoR) hle, hbBp_eq]; linarith only [hbBn_ge]
      have hmul : toR (fmulLo (Nat.sub bBp bBn) wn) ≤ (toR sl1g * (1 - 5 / 2 * toR wR) + (3 - 5 * g0) / 2) * toR wn :=
        (fmulLo_sound S hS toR htoR fmulLo hfmulLo) hd (le_refl _)
      linarith only [hmul]
  have hpBL_le : toR pBL ≤ g0 + (toR sl1g * (1 - 5 / 2 * toR wR) + (3 - 5 * g0) / 2) * toR wL := by rw [hpBL]; exact hpB_bound wL (hpBL ▸ hpBL_pos)
  have hpBR_le : toR pBR ≤ g0 + (toR sl1g * (1 - 5 / 2 * toR wR) + (3 - 5 * g0) / 2) * toR wR := by rw [hpBR]; exact hpB_bound wR (hpBR ▸ hpBR_pos)
  refine ⟨hsl1g_le, fun hA10_pos => ?_, fun hA10_pos hB10_pos hsq0_lt1 => ?_⟩
  · have hpAw_eq : (1 - w) * A10 = (1 - t) * (g0 + (3 - 5 * g0) / 2 * toR wL) + t * (g0 + (3 - 5 * g0) / 2 * toR wR) := by
      dsimp only [A10, a1]
      have h1 : (1 - w) * (g0 + 3 * w / (2 * (1 - w)) * (1 - g0)) = g0 + (3 - 5 * g0) / 2 * w := by
        field_simp [ne_of_gt h1w_pos]; ring
      rw [h1, hw_t]; ring
    have hpBw_ge : (1 - t) * (g0 + (toR sl1g * (1 - 5 / 2 * toR wR) + (3 - 5 * g0) / 2) * toR wL) +
        t * (g0 + (toR sl1g * (1 - 5 / 2 * toR wR) + (3 - 5 * g0) / 2) * toR wR) ≤ (1 - w) * B10 := by
      dsimp only [B10, X00, a1]
      have h1 : (1 - w) * ((g0 + s * w * (1 - g0)) + 3 * w / (2 * (1 - w)) * (1 - (g0 + s * w * (1 - g0)))) =
          g0 + (s * (1 - g0) * (1 - 5 / 2 * w) + (3 - 5 * g0) / 2) * w := by
        field_simp [ne_of_gt h1w_pos]; ring
      rw [h1]
      have hlin : (1 - t) * (g0 + (toR sl1g * (1 - 5 / 2 * toR wR) + (3 - 5 * g0) / 2) * toR wL) +
          t * (g0 + (toR sl1g * (1 - 5 / 2 * toR wR) + (3 - 5 * g0) / 2) * toR wR) =
          g0 + (toR sl1g * (1 - 5 / 2 * toR wR) + (3 - 5 * g0) / 2) * w := by rw [hw_t]; ring
      rw [hlin]
      have h25R : 0 ≤ 1 - 5 / 2 * toR wR := by linarith only [hwR3]
      have h1' : toR sl1g * (1 - 5 / 2 * toR wR) ≤ s * (1 - g0) * (1 - 5 / 2 * w) :=
        mul_le_mul hsl1g_le (by linarith only [hwR]) h25R (mul_nonneg (le_of_lt hs_pos) (by linarith only [hg0_lt1]))
      have h1'' := mul_le_mul_of_nonneg_right (add_le_add_right h1' ((3 - 5 * g0) / 2)) (le_of_lt hw_pos)
      linarith only [h1'']
    have hL : toR sqL ≤ Real.sqrt (toR pAL * toR pBL) := by rw [hsqL]; exact (toR_isqrtFast_le letNN hletNN toR htoR isqrtFast hisqrtFast) (le_refl _) (le_refl _)
    have hR : toR sqR ≤ Real.sqrt (toR pAR * toR pBR) := by rw [hsqR]; exact (toR_isqrtFast_le letNN hletNN toR htoR isqrtFast hisqrtFast) (le_refl _) (le_refl _)
    have h1 := OMA.R_mo_264127_R1_H2_R1_H4_R1.sqrt_linear_prod_ge_secant ((toR_nonneg toR htoR) pAL) ((toR_nonneg toR htoR) pAR) ((toR_nonneg toR htoR) pBL) ((toR_nonneg toR htoR) pBR) ht0 ht1
    have hpA_sec : (1 - t) * toR pAL + t * toR pAR ≤ (1 - w) * A10 := by
      rw [hpAw_eq]
      exact add_le_add (mul_le_mul_of_nonneg_left hpAL_le (by linarith only [ht1])) (mul_le_mul_of_nonneg_left hpAR_le ht0)
    have hpB_sec : (1 - t) * toR pBL + t * toR pBR ≤ (1 - w) * B10 :=
      le_trans (add_le_add (mul_le_mul_of_nonneg_left hpBL_le (by linarith only [ht1])) (mul_le_mul_of_nonneg_left hpBR_le ht0)) hpBw_ge
    have hprod : ((1 - t) * toR pAL + t * toR pAR) * ((1 - t) * toR pBL + t * toR pBR) ≤ ((1 - w) * A10) * ((1 - w) * B10) :=
      mul_le_mul hpA_sec hpB_sec (by nlinarith only [(toR_nonneg toR htoR) pBL, (toR_nonneg toR htoR) pBR, ht0, ht1]) (mul_nonneg (le_of_lt h1w_pos) (le_of_lt hA10_pos))
    have h2 : (1 - t) * toR sqL + t * toR sqR ≤ (1 - t) * Real.sqrt (toR pAL * toR pBL) + t * Real.sqrt (toR pAR * toR pBR) :=
      add_le_add (mul_le_mul_of_nonneg_left hL (by linarith only [ht1])) (mul_le_mul_of_nonneg_left hR ht0)
    exact le_trans h2 (le_trans h1 (Real.sqrt_le_sqrt hprod))
  · rw [hphi]
    have hsq0_pos : 0 < Real.sqrt (A10 * B10) := Real.sqrt_pos.mpr (mul_pos hA10_pos hB10_pos)
    have hAL : toR pAL / (1 - toR wL) ≤ A10 := by
      rw [div_le_iff₀ (by linarith only [hwL_lt1])]
      have h1 : A10 * (1 - toR wL) - (g0 + (3 - 5 * g0) / 2 * toR wL) =
          (1 - g0) * (3 / 2 * (w - toR wL)) / (1 - w) := by
        dsimp only [A10, a1]; field_simp [ne_of_gt h1w_pos]; ring
      have hnn : 0 ≤ (1 - g0) * (3 / 2 * (w - toR wL)) / (1 - w) :=
        div_nonneg (mul_nonneg (by linarith only [hg0_lt1]) (by linarith only [hwL])) (le_of_lt h1w_pos)
      linarith only [hpAL_le, h1, hnn]
    have hBL : toR pBL / (1 - toR wL) ≤ B10 := by
      rw [div_le_iff₀ (by linarith only [hwL_lt1])]
      have h1 : toR pBL ≤ g0 + (s * (1 - g0) * (1 - 5 / 2 * toR wL) + (3 - 5 * g0) / 2) * toR wL := by
        have h25R : 0 ≤ 1 - 5 / 2 * toR wR := by linarith only [hwR3]
        have h' : toR sl1g * (1 - 5 / 2 * toR wR) ≤ s * (1 - g0) * (1 - 5 / 2 * toR wL) :=
          mul_le_mul hsl1g_le (by linarith only [hwLR]) h25R (mul_nonneg (le_of_lt hs_pos) (by linarith only [hg0_lt1]))
        have h'' := mul_le_mul_of_nonneg_right (add_le_add_right h' ((3 - 5 * g0) / 2)) ((toR_nonneg toR htoR) wL)
        linarith only [hpBL_le, h'']
      have h2 : B10 * (1 - toR wL) - (g0 + (s * (1 - g0) * (1 - 5 / 2 * toR wL) + (3 - 5 * g0) / 2) * toR wL) =
          (1 - g0) * (w - toR wL) * ((3 / 2 + s * (1 - 5 / 2 * (w + toR wL - w * toR wL))) / (1 - w)) := by
        dsimp only [B10, X00, a1]; field_simp [ne_of_gt h1w_pos]; ring
      have h3 : 0 ≤ (3 / 2 + s * (1 - 5 / 2 * (w + toR wL - w * toR wL))) / (1 - w) := by
        have hwu : 0 ≤ 1 - 5 / 2 * (w + toR wL - w * toR wL) := by nlinarith only [hwL, hw7, (toR_nonneg toR htoR) wL]
        have hs' : 0 ≤ s * (1 - 5 / 2 * (w + toR wL - w * toR wL)) := mul_nonneg (le_of_lt hs_pos) hwu
        exact div_nonneg (by linarith only [hs']) (le_of_lt h1w_pos)
      have hnn : 0 ≤ (1 - g0) * (w - toR wL) * ((3 / 2 + s * (1 - 5 / 2 * (w + toR wL - w * toR wL))) / (1 - w)) :=
        mul_nonneg (mul_nonneg (by linarith only [hg0_lt1]) (by linarith only [hwL])) h3
      linarith only [h1, h2, hnn]
    have hgmL : toR (nmin 65535 (fdivLo sqL (Nat.sub 65536 wL))) ≤ Real.sqrt (A10 * B10) := by
      rw [(toR_nmin toR htoR nmin hnmin)]
      refine le_trans (min_le_right _ _) ?_
      have hdiv : toR (fdivLo sqL (Nat.sub 65536 wL)) ≤ toR sqL / (1 - toR wL) := by
        have h := (toR_fdivLo_le S hS toR htoR fdivLo hfdivLo) sqL (Nat.sub 65536 wL)
        rwa [(toR_sub_eq toR htoR) hwL_le65, show toR 65536 = 1 by norm_num [htoR]] at h
      have hsq' : toR sqL / (1 - toR wL) ≤ Real.sqrt (A10 * B10) := by
        have h1 : toR sqL ≤ Real.sqrt (toR pAL * toR pBL) := by rw [hsqL]; exact (toR_isqrtFast_le letNN hletNN toR htoR isqrtFast hisqrtFast) (le_refl _) (le_refl _)
        have h2 : Real.sqrt (toR pAL * toR pBL) / (1 - toR wL) = Real.sqrt ((toR pAL / (1 - toR wL)) * (toR pBL / (1 - toR wL))) := by
          have h1wl : 0 < 1 - toR wL := by linarith only [hwL_lt1]
          rw [show (toR pAL / (1 - toR wL)) * (toR pBL / (1 - toR wL)) = (toR pAL * toR pBL) / (1 - toR wL) ^ 2 by rw [div_mul_div_comm, sq],
              Real.sqrt_div (mul_nonneg ((toR_nonneg toR htoR) pAL) ((toR_nonneg toR htoR) pBL)), Real.sqrt_sq (le_of_lt h1wl)]
        exact le_trans (div_le_div_of_nonneg_right h1 (by linarith only [hwL_lt1]))
          (h2 ▸ Real.sqrt_le_sqrt (mul_le_mul hAL hBL (div_nonneg ((toR_nonneg toR htoR) pBL) (by linarith only [hwL_lt1])) (le_of_lt hA10_pos)))
      exact le_trans hdiv hsq'
    exact (phi0Hi_sound Phi0 hPhi0 S hS letNN hletNN toR htoR nmin hnmin fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi logLoFast hlogLoFast phi0Hi hphi0Hi) hsq0_pos hsq0_lt1 hgmL
end

section
include S hS toR htoR nmin hnmin fmulLo hfmulLo fmulHi hfmulHi
lemma mobiusMcHiCore_ME_bounds {w s t : ℝ} {wL wR sR f1L d_f1L gL sl1g sqL sqR posm negm M0 MR E0 ER : Nat}
    (hw_pos : 0 < w) (hw7 : w ≤ 1 / 7) (hs_pos : 0 < s) (hsR : s ≤ toR sR) (hsR1 : toR sR ≤ 1)
    (hwL : toR wL ≤ w) (hwR : w ≤ toR wR)
    (hg0_lt1 : toR gL < 1) (hgL_le : gL ≤ 65536)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hw_t : w = (1 - t) * toR wL + t * toR wR)
    (hf1L : toR f1L ≤ (1 - 2 * toR wL) * (1 - toR sR * toR wL) / (1 - 5 / 2 * toR wL) ^ 2)
    (hdf1L : toR d_f1L ≤ ((3 - toR sR) + (3 / 2 * toR sR - 5) * toR wL) / (1 - 5 / 2 * toR wL) ^ 3)
    (hsl1g_le : toR sl1g ≤ s * (1 - toR gL))
    (hposm : posm = Nat.add 131072 (fmulHi sR (Nat.sub 65536 gL)))
    (hnegm : negm = Nat.mul 3 gL)
    (hM0 : M0 = Nat.sub (match Nat.ble negm posm with | true => Nat.add gL (fmulHi (Nat.sub posm negm) wL) | false => Nat.sub gL (fmulLo (Nat.sub negm posm) wL)) (Nat.mul 3 (fmulLo sl1g (fmulLo wL wL))))
    (hMR : MR = Nat.sub (match Nat.ble negm posm with | true => Nat.add gL (fmulHi (Nat.sub posm negm) wR) | false => Nat.sub gL (fmulLo (Nat.sub negm posm) wR)) (Nat.mul 3 (fmulLo sl1g (fmulLo wL (Nat.sub (Nat.mul 2 wR) wL)))))
    (hE0 : E0 = fmulLo sqL f1L)
    (hER : ER = Nat.add (fmulLo sqR f1L) (fmulLo (nmin sqL sqR) (fmulLo d_f1L (Nat.sub wR wL))))
    {pAw pBw : ℝ} (hsq_sec : (1 - t) * toR sqL + t * toR sqR ≤ Real.sqrt (pAw * pBw)) :
    let g0 := toR gL
    let X00 := g0 + s * w * (1 - g0)
    let X20 := X00 + 2 * w / (1 - w) * (1 - X00)
    let Mw := (1 - w) * X20
    let f1w := (1 - 2 * w) * (1 - s * w) / (1 - 5 / 2 * w) ^ 2
    Mw ≤ (1 - t) * toR M0 + t * toR MR ∧
    (1 - t) * toR E0 + t * toR ER ≤ Real.sqrt (pAw * pBw) * f1w := by
  intro g0 X00 X20 Mw f1w
  have h1w_pos : 0 < 1 - w := by linarith only [hw7]
  have h12w_pos : 0 < 1 - 2 * w := by linarith only [hw7]
  have hwLR : toR wL ≤ toR wR := le_trans hwL hwR
  have hwL_le_w : wL ≤ wR := by simp only [htoR] at hwLR; exact_mod_cast (show (wL : ℝ) ≤ (wR : ℝ) by linarith only [hwLR])
  constructor
  · have hMw_eq : Mw = g0 + (2 + s * (1 - g0) - 3 * g0) * w - 3 * s * (1 - g0) * w ^ 2 := by
      dsimp only [Mw, X20, X00]; field_simp [ne_of_gt h1w_pos]; ring
    have hw2_ge : (1 - t) * (toR wL * toR wL) + t * (toR wL * (2 * toR wR - toR wL)) ≤ w ^ 2 := by
      have hid : w ^ 2 - ((1 - t) * (toR wL * toR wL) + t * (toR wL * (2 * toR wR - toR wL))) = (w - toR wL) ^ 2 := by
        rw [hw_t]; ring
      linarith only [hid, sq_nonneg (w - toR wL)]
    have hposm_ge : 2 + s * (1 - g0) ≤ toR posm := by
      rw [hposm, (toR_add toR htoR), show toR 131072 = 2 by norm_num [htoR]]
      have h1 := (fmulHi_sound S hS toR htoR fmulHi hfmulHi) (le_of_lt hs_pos) hsR (by linarith only [hg0_lt1])
        (show 1 - g0 ≤ toR (Nat.sub 65536 gL) by rw [(toR_sub_eq toR htoR) hgL_le, show toR 65536 = 1 by norm_num [htoR]])
      linarith only [h1]
    have hM_pt : ∀ wn w2n : Nat, toR w2n ≤ toR wL * (2 * toR wn - toR wL) →
        g0 + ((2 : ℝ) + s * ((1 : ℝ) - g0) - (3 : ℝ) * g0) * toR wn - (3 : ℝ) * toR sl1g * (toR wL * ((2 : ℝ) * toR wn - toR wL)) ≤
        toR (Nat.sub (match Nat.ble negm posm with
          | true => Nat.add gL (fmulHi (Nat.sub posm negm) wn)
          | false => Nat.sub gL (fmulLo (Nat.sub negm posm) wn)) (Nat.mul 3 (fmulLo sl1g w2n))) := fun wn w2n hw2n => by
      have hsub := (toR_sub_ge toR htoR) (match Nat.ble negm posm with
          | true => Nat.add gL (fmulHi (Nat.sub posm negm) wn)
          | false => Nat.sub gL (fmulLo (Nat.sub negm posm) wn)) (Nat.mul 3 (fmulLo sl1g w2n))
      have h3 : toR (Nat.mul 3 (fmulLo sl1g w2n)) ≤ 3 * toR sl1g * (toR wL * (2 * toR wn - toR wL)) := by
        rw [(toR_mul_nat toR htoR)]; push_cast
        have := (fmulLo_sound S hS toR htoR fmulLo hfmulLo) (le_refl (toR sl1g)) hw2n; linarith only [this]
      have hnegm_eq : toR negm = 3 * g0 := by rw [hnegm, (toR_mul_nat toR htoR)]; dsimp only [g0]; push_cast; rfl
      have h1 : g0 + ((2 : ℝ) + s * ((1 : ℝ) - g0) - (3 : ℝ) * g0) * toR wn ≤
          toR (match Nat.ble negm posm with
            | true => Nat.add gL (fmulHi (Nat.sub posm negm) wn)
            | false => Nat.sub gL (fmulLo (Nat.sub negm posm) wn)) := by
        cases hc : Nat.ble negm posm
        · dsimp only
          have hgt : posm < negm := nat_ble_false.mp hc
          have hs1 := (toR_sub_ge toR htoR) gL (fmulLo (Nat.sub negm posm) wn)
          have hm1 : toR (fmulLo (Nat.sub negm posm) wn) ≤ (3 * g0 - (2 + s * (1 - g0))) * toR wn := by
            have h := (toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) (Nat.sub negm posm) wn
            rw [(toR_sub_eq toR htoR) (le_of_lt hgt), hnegm_eq] at h
            nlinarith only [h, hposm_ge, (toR_nonneg toR htoR) wn]
          dsimp only [g0] at hm1 ⊢; linarith only [hs1, hm1]
        · dsimp only
          have hle : negm ≤ posm := Nat.ble_eq.mp hc
          rw [(toR_add toR htoR)]
          have hm1 : (2 + s * (1 - g0) - 3 * g0) * toR wn ≤ toR (fmulHi (Nat.sub posm negm) wn) := by
            have h := (toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) (Nat.sub posm negm) wn
            rw [(toR_sub_eq toR htoR) hle, hnegm_eq] at h
            nlinarith only [h, hposm_ge, (toR_nonneg toR htoR) wn]
          dsimp only [g0] at hm1 ⊢; linarith only [hm1]
      linarith only [hsub, h1, h3]
    have hM0_ge : g0 + (2 + s * (1 - g0) - 3 * g0) * toR wL - 3 * toR sl1g * (toR wL * (2 * toR wL - toR wL)) ≤ toR M0 := by
      rw [hM0]; exact hM_pt wL (fmulLo wL wL) (by rw [show 2 * toR wL - toR wL = toR wL by ring]; exact (toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) wL wL)
    have hMR_ge : g0 + (2 + s * (1 - g0) - 3 * g0) * toR wR - 3 * toR sl1g * (toR wL * (2 * toR wR - toR wL)) ≤ toR MR := by
      rw [hMR]; exact hM_pt wR (fmulLo wL (Nat.sub (Nat.mul 2 wR) wL)) (by
        have h := (toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) wL (Nat.sub (Nat.mul 2 wR) wL)
        rw [(toR_sub_eq toR htoR) (show wL ≤ Nat.mul 2 wR from le_trans hwL_le_w (Nat.le_mul_of_pos_left wR Nat.zero_lt_two)), (toR_mul_nat toR htoR)] at h
        push_cast at h; exact h)
    have hMw_le' : Mw ≤ g0 + (2 + s * (1 - g0) - 3 * g0) * w - 3 * toR sl1g * w ^ 2 := by
      rw [hMw_eq]
      have hsq : 3 * toR sl1g * w ^ 2 ≤ 3 * (s * (1 - g0)) * w ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsl1g_le (by norm_num)) (sq_nonneg w)
      linarith only [hsq]
    have hlin : (1 - t) * (g0 + (2 + s * (1 - g0) - 3 * g0) * toR wL - 3 * toR sl1g * (toR wL * (2 * toR wL - toR wL))) +
        t * (g0 + (2 + s * (1 - g0) - 3 * g0) * toR wR - 3 * toR sl1g * (toR wL * (2 * toR wR - toR wL))) =
        g0 + (2 + s * (1 - g0) - 3 * g0) * w - 3 * toR sl1g * ((1 - t) * (toR wL * toR wL) + t * (toR wL * (2 * toR wR - toR wL))) := by
      rw [hw_t]; ring
    have hM0_w := mul_le_mul_of_nonneg_left hM0_ge (sub_nonneg.mpr ht1)
    have hMR_w := mul_le_mul_of_nonneg_left hMR_ge ht0
    have hw2_w := mul_le_mul_of_nonneg_left hw2_ge (by linarith only [(toR_nonneg toR htoR) sl1g] : 0 ≤ 3 * toR sl1g)
    linarith only [hMw_le', hM0_w, hMR_w, hlin, hw2_w]
  · have hf1w_ge : toR f1L + t * (toR d_f1L * (toR wR - toR wL)) ≤ f1w := by
      have h1 : (1 - 2 * w) * (1 - toR sR * w) / (1 - 5 / 2 * w) ^ 2 ≤ f1w := by
        dsimp only [f1w]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith only [hsR, hw_pos]) (le_of_lt h12w_pos)) (sq_nonneg _)
      have htan := OMA.R_mo_264127_R1_H2_R1_H4_R1.inv_f1_tangent_le ((toR_nonneg toR htoR) wL) hwL hw7 ((toR_nonneg toR htoR) sR) hsR1
      have hdw : w - toR wL = t * (toR wR - toR wL) := by rw [hw_t]; ring
      have h2 : toR f1L + toR d_f1L * (w - toR wL) ≤ (1 - 2 * w) * (1 - toR sR * w) / (1 - 5 / 2 * w) ^ 2 := by
        have hd := mul_le_mul_of_nonneg_right hdf1L (sub_nonneg.mpr hwL)
        linarith only [htan, hf1L, hd]
      rw [hdw] at h2; linarith only [h1, h2]
    have hE0_le : toR E0 ≤ toR sqL * toR f1L := by rw [hE0]; exact (toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) sqL f1L
    have hER_le : toR ER ≤ toR sqR * toR f1L + min (toR sqL) (toR sqR) * (toR d_f1L * (toR wR - toR wL)) := by
      rw [hER, (toR_add toR htoR)]
      have h1 := (toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) sqR f1L
      have h2 : toR (fmulLo d_f1L (Nat.sub wR wL)) ≤ toR d_f1L * (toR wR - toR wL) := by
        have := (toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) d_f1L (Nat.sub wR wL); rwa [(toR_sub_eq toR htoR) hwL_le_w] at this
      have h3 := (fmulLo_sound S hS toR htoR fmulLo hfmulLo) (show toR (nmin sqL sqR) ≤ min (toR sqL) (toR sqR) by rw [(toR_nmin toR htoR nmin hnmin)]) h2
      linarith only [h1, h3]
    have hmin_le : min (toR sqL) (toR sqR) ≤ (1 - t) * toR sqL + t * toR sqR := by
      have h1 : min (toR sqL) (toR sqR) ≤ toR sqL := min_le_left _ _
      have h2 : min (toR sqL) (toR sqR) ≤ toR sqR := min_le_right _ _
      nlinarith only [h1, h2, ht0, ht1]
    have hprod1 : (1 - t) * toR E0 + t * toR ER ≤
        ((1 - t) * toR sqL + t * toR sqR) * (toR f1L + t * (toR d_f1L * (toR wR - toR wL))) := by
      have hd_nn : 0 ≤ toR d_f1L * (toR wR - toR wL) := mul_nonneg ((toR_nonneg toR htoR) d_f1L) (by linarith only [hwLR])
      have hmul_min : t * (min (toR sqL) (toR sqR) * (toR d_f1L * (toR wR - toR wL))) ≤
          ((1 - t) * toR sqL + t * toR sqR) * (t * (toR d_f1L * (toR wR - toR wL))) := by
        have := mul_le_mul_of_nonneg_right hmin_le (mul_nonneg ht0 hd_nn); linarith only [this]
      have h1 := mul_le_mul_of_nonneg_left hE0_le (sub_nonneg.mpr ht1)
      have h2 := mul_le_mul_of_nonneg_left hER_le ht0
      have h3 : (1 - t) * (toR sqL * toR f1L) + t * (toR sqR * toR f1L) +
          ((1 - t) * toR sqL + t * toR sqR) * (t * (toR d_f1L * (toR wR - toR wL))) =
          ((1 - t) * toR sqL + t * toR sqR) * (toR f1L + t * (toR d_f1L * (toR wR - toR wL))) := by ring
      linarith only [h1, h2, hmul_min, h3]
    have hf1_nn : 0 ≤ toR f1L + t * (toR d_f1L * (toR wR - toR wL)) :=
      add_nonneg ((toR_nonneg toR htoR) f1L) (mul_nonneg ht0 (mul_nonneg ((toR_nonneg toR htoR) d_f1L) (by linarith only [hwLR])))
    exact le_trans hprod1 (mul_le_mul hsq_sec hf1w_ge hf1_nn (Real.sqrt_nonneg _))
end

section
include xVDef hxVDef hFun hhFun_eq Phi0 hPhi0 FExp hFExp fExp hfExp S hS letNN hletNN toR htoR nmin hnmin nmax hnmax bor hbor mkON hmkON fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi isqrtFast hisqrtFast logLoFast hlogLoFast phi0Hi hphi0Hi mobiusMcHiCore hmobiusMcHiCore
lemma mobiusMcHiCore_sound (d m : ℕ) (θ0 : ℝ) (hmd : m + 5 ≤ d) (hθ01 : θ0 ≤ 1)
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
    Mc * dm1 / (b * b1 * b2) ≤ toR r := by
  intro b b1 b2 dm1 Mc
  have hb_pos : 0 < b := Nat.cast_pos.mpr (by omega)
  have hb1_pos : 0 < b1 := Nat.cast_pos.mpr (by omega)
  have hb2_pos : 0 < b2 := Nat.cast_pos.mpr (by omega)
  have hdm1_pos : 0 < dm1 := Nat.cast_pos.mpr (by omega)
  have hb1_eq : b1 = b - 1 := by dsimp only [b1, b]; rw [Nat.cast_sub (by omega : 1 ≤ d - m)]; simp
  have hb2_eq : b2 = b - 2 := by dsimp only [b2, b]; rw [Nat.cast_sub (by omega : 2 ≤ d - m)]; simp
  set w : ℝ := 1 / b
  set s : ℝ := b / dm1
  set p : ℝ := 1 / dm1
  set X0 : ℝ := xVDef d m θ0 / dm1
  set g : ℝ := (X0 - p) / (1 - p)
  have hw_pos : 0 < w := div_pos one_pos hb_pos
  have hs_pos : 0 < s := div_pos hb_pos hdm1_pos
  have hs_le1 : s ≤ 1 := le_trans hsR hsR1
  have hp_eq : p = s * w := by dsimp only [p, s, w]; field_simp [ne_of_gt hb_pos, ne_of_gt hdm1_pos]
  have hp_pos : 0 < p := div_pos one_pos hdm1_pos
  have hp_lt1 : p < 1 := by rw [hp_eq]; nlinarith only [hw7, hs_le1, hw_pos]
  have h1p_pos : 0 < 1 - p := by linarith only [hp_lt1]
  have h1w_pos : 0 < 1 - w := by linarith only [hw7]
  have h12w_pos : 0 < 1 - 2 * w := by linarith only [hw7]
  have h25w_pos : 0 < 1 - 5 / 2 * w := by linarith only [hw7]
  have hpX0 : p < X0 := div_lt_div_of_pos_right hx0_gt1 hdm1_pos
  have hg_pos : 0 < g := div_pos (by linarith only [hpX0]) h1p_pos
  have hg_lt1 : g < 1 := by dsimp only [g]; rw [div_lt_one h1p_pos]; linarith only [hX0_lt1]
  have hX0_eq_g : X0 = g + s * w * (1 - g) := by
    rw [← hp_eq]; dsimp only [g]; field_simp [ne_of_gt h1p_pos]; ring
  set a1 : ℝ := 3 / (2 * b1)
  have ha1_eq : a1 = 3 * w / (2 * (1 - w)) := by
    dsimp only [a1, w]; rw [hb1_eq]; field_simp [ne_of_gt hb_pos, ne_of_gt h1w_pos]
  have ha1_pos : 0 < a1 := by dsimp only [a1]; positivity
  have ha1_lt1 : a1 < 1 := by rw [ha1_eq, div_lt_one (by linarith only [h1w_pos])]; linarith only [hw7]
  have h1a1_eq : 1 - a1 = (1 - 5 / 2 * w) / (1 - w) := by
    rw [ha1_eq]; field_simp [ne_of_gt h1w_pos]; ring
  
  have hDW_pos : 0 < (X0 - X0) + p * (1 - X0) := by nlinarith only [hp_pos, hX0_lt1]
  have hint := (OMA.R_mo_264127_R1_H2_R1_H4_R1.B1W_sum_le_int xVDef hxVDef) d m 1 θ0 θ0 1 p X0 X0 a1 1 (by omega) (le_refl θ0) hθ01 hx0_gt1
    one_pos (le_of_lt hp_pos) hp_lt1 hpX0 (le_refl X0) hX0_lt1 (le_refl X0)
    (fun t _ => by rw [one_mul]) (le_of_lt ha1_pos)
    (by dsimp only [a1, b1]; rw [show d - 1 - m = d - m - 1 by omega]; norm_num)
    (sub_le_self _ (by positivity)) (le_refl 1) (le_of_lt ha1_lt1)
  rw [one_mul] at hint
  have heq_int := OMA.R_mo_264127_R1_H2_R1_H4_R1.B1W_int_eq_hFun_sub (le_of_lt hp_pos) hpX0 (le_refl X0) hX0_lt1 hDW_pos (le_of_lt ha1_pos) ha1_lt1
  dsimp only at heq_int
  set A1g := (X0 - p + a1 * (1 - X0)) / (1 - p)
  set B1g := X0 + a1 * (1 - X0)
  have hA1g_eq : A1g = g + a1 * (1 - g) := by dsimp only [A1g, g]; field_simp [ne_of_gt h1p_pos]; ring
  have hA1g_pos : 0 < A1g := by rw [hA1g_eq]; nlinarith only [hg_pos, hg_lt1, ha1_pos]
  have hB1g_lt1 : B1g < 1 := by dsimp only [B1g]; nlinarith only [hX0_lt1, ha1_lt1]
  have hABg : A1g < B1g := by
    have hBA : B1g - A1g = p * (1 - X0) * (1 - a1) / (1 - p) := by
      dsimp only [A1g, B1g]; field_simp [ne_of_gt h1p_pos]; ring
    have : 0 < B1g - A1g := by rw [hBA]; exact div_pos (mul_pos (mul_pos hp_pos (by linarith only [hX0_lt1])) (by linarith only [ha1_lt1])) h1p_pos
    linarith only [this]
  have hhFun := (OMA.R_mo_264127_R1_H2_R1_H4_R1.hFun_sub_div_le_Phi0_gm hFun hhFun_eq Phi0 hPhi0 FExp hFExp fExp hfExp) hA1g_pos hABg hB1g_lt1
  
  set X2g : ℝ := X0 + 2 * w / (1 - w) * (1 - X0)
  have hx2_eq : xVDef d (m + 2) θ0 / dm1 = X2g := by
    have hdm : ((d : ℝ) - 1 - m) = b1 := by
      dsimp only [b1]; rw [Nat.cast_sub (by omega : 1 ≤ d - m), Nat.cast_sub (by omega : m ≤ d)]; push_cast; ring
    have h1 : dm1 = (m : ℝ) + b1 := by dsimp only [dm1, b1]; exact_mod_cast (show d - 1 = m + (d - m - 1) by omega)
    have h2 : ((d : ℝ) - 1 - ((m + 2 : ℕ) : ℝ)) = b1 - 2 := by push_cast; linarith only [hdm]
    have hw_div : 2 * w / (1 - w) = 2 / b1 := by
      dsimp only [w]; rw [hb1_eq]; field_simp [ne_of_gt hb_pos, show b - 1 ≠ 0 by linarith only [hb1_pos, hb1_eq]]
    dsimp only [X2g, X0]; rw [hw_div]; simp only [hxVDef]; rw [h2, hdm]
    field_simp [ne_of_gt hdm1_pos, ne_of_gt hb1_pos]
    rw [h1]; push_cast; ring
  have hMc_eq : Mc * dm1 / (b * b1 * b2) =
      X2g * ((1 - w) ^ 2 / (1 - 2 * w)) *
        ((dm1 / b1) ^ 2 * ∑ j ∈ Finset.Ico (m + 2) (d - 1), ↑(d - 1 - j) / (xVDef d j θ0 * (xVDef d j θ0 - 1))) := by
    dsimp only [Mc]; rw [← hx2_eq]; dsimp only [w]; rw [hb1_eq, hb2_eq]
    have h1 : b - 1 ≠ 0 := by linarith only [hb1_pos, hb1_eq]
    have h2 : b - 2 ≠ 0 := by linarith only [hb2_pos, hb2_eq]
    field_simp [ne_of_gt hb_pos, ne_of_gt hdm1_pos, h1, h2]
  have hX2g_pos : 0 < X2g := by
    dsimp only [X2g]
    have : 0 < 2 * w / (1 - w) := div_pos (by linarith only [hw_pos]) h1w_pos
    nlinarith only [hpX0, hp_pos, hX0_lt1, this]
  have hMc_le1 : Mc * dm1 / (b * b1 * b2) ≤
      Phi0 (Real.sqrt (A1g * B1g)) * (X2g / Real.sqrt (A1g * B1g)) * ((1 - 5 / 2 * w) ^ 2 / ((1 - 2 * w) * (1 - s * w))) := by
    rw [hMc_eq]
    have hS : (dm1 / b1) ^ 2 * ∑ j ∈ Finset.Ico (m + 2) (d - 1), ↑(d - 1 - j) / (xVDef d j θ0 * (xVDef d j θ0 - 1)) ≤
        (1 - a1) ^ 2 / (1 - p) * (Phi0 (Real.sqrt (A1g * B1g)) / Real.sqrt (A1g * B1g)) := by
      have hint' : (dm1 / b1) ^ 2 * ∑ j ∈ Finset.Ico (m + 2) (d - 1), ↑(d - 1 - j) / (xVDef d j θ0 * (xVDef d j θ0 - 1)) ≤
          (1 - a1) ^ 2 / (1 - p) * ((hFun A1g - hFun B1g) / (B1g - A1g)) := by
        rw [heq_int, show m + 1 + 1 = m + 2 by omega, show d - 1 - m = d - m - 1 by omega] at hint
        simp only [hhFun_eq]; exact hint
      exact le_trans hint' (mul_le_mul_of_nonneg_left hhFun (div_nonneg (sq_nonneg _) (le_of_lt h1p_pos)))
    have hfac_nn : 0 ≤ X2g * ((1 - w) ^ 2 / (1 - 2 * w)) := mul_nonneg (le_of_lt hX2g_pos) (div_nonneg (sq_nonneg _) (le_of_lt h12w_pos))
    have h1 := mul_le_mul_of_nonneg_left hS hfac_nn
    have hrew : X2g * ((1 - w) ^ 2 / (1 - 2 * w)) * ((1 - a1) ^ 2 / (1 - p) * (Phi0 (Real.sqrt (A1g * B1g)) / Real.sqrt (A1g * B1g))) =
        Phi0 (Real.sqrt (A1g * B1g)) * (X2g / Real.sqrt (A1g * B1g)) * ((1 - 5 / 2 * w) ^ 2 / ((1 - 2 * w) * (1 - s * w))) := by
      rw [h1a1_eq, hp_eq]; field_simp [ne_of_gt h1w_pos, ne_of_gt h12w_pos, ne_of_gt (by rwa [← hp_eq] : 0 < 1 - s * w)]
    linarith only [h1, hrew]
  
  obtain ⟨hgb, g5, pAL, pAR, sl1g, bBp, bBn, pBL, pBR, sqL, sqR, phi, posm, negm, M0, MR, E0, ER,
    hg5, hpAL, hpAR, hsl1g, hbBp, hbBn, hpBL, hpBR, hsqL, hsqR, hphi, hposm, hnegm, hM0, hMR, hE0, hER,
    hpAL_pos, hpAR_pos, hpBL_pos, hpBR_pos, hE0_pos, hER_pos, hr⟩ := (mobiusMcHiCore_some nmin nmax bor hbor mkON hmkON fmulLo fmulHi fdivLo fdivHi isqrtFast phi0Hi mobiusMcHiCore hmobiusMcHiCore) hres
  clear hres
  subst hr
  set g0 : ℝ := toR gL
  have hg0_nn : 0 ≤ g0 := (toR_nonneg toR htoR) gL
  have hg0_lt1 : g0 < 1 := lt_of_le_of_lt hgL hg_lt1
  have hgL_le : gL ≤ 65536 := le_of_lt (nat_ble_false.mp hgb)
  set X00 : ℝ := g0 + s * w * (1 - g0)
  set A10 : ℝ := g0 + (3 * w / (2 * (1 - w))) * (1 - g0)
  set B10 : ℝ := X00 + (3 * w / (2 * (1 - w))) * (1 - X00)
  set X20 : ℝ := X00 + 2 * w / (1 - w) * (1 - X00)
  have ⟨hA10_pos, hB10_pos, hX20_pos, hsq0_lt1, hPhi_g, hrat_g⟩ :=
    (mobiusMcHiCore_g_step Phi0 hPhi0) hw_pos hw7 hs_pos hs_le1 hg0_nn hgL hg_lt1
  have hA1g_eq' : A1g = g + (3 * w / (2 * (1 - w))) * (1 - g) := by rw [hA1g_eq, ha1_eq]
  have hB1g_eq' : B1g = (g + s * w * (1 - g)) + (3 * w / (2 * (1 - w))) * (1 - (g + s * w * (1 - g))) := by
    dsimp only [B1g]; rw [← hX0_eq_g, ha1_eq]
  have hX2g_eq' : X2g = (g + s * w * (1 - g)) + 2 * w / (1 - w) * (1 - (g + s * w * (1 - g))) := by
    dsimp only [X2g]; rw [← hX0_eq_g]
  rw [← hA1g_eq', ← hB1g_eq'] at hPhi_g hrat_g
  rw [← hX2g_eq'] at hrat_g
  have hsq0_pos : 0 < Real.sqrt (A10 * B10) := Real.sqrt_pos.mpr (mul_pos hA10_pos hB10_pos)
  have hwLR : toR wL ≤ toR wR := le_trans hwL hwR
  set t : ℝ := if toR wL = toR wR then 0 else (w - toR wL) / (toR wR - toR wL)
  have ht0 : 0 ≤ t := by
    dsimp only [t]; split_ifs with h
    · exact le_refl 0
    · exact div_nonneg (by linarith only [hwL]) (by have : toR wL < toR wR := lt_of_le_of_ne hwLR h; linarith only [this])
  have ht1 : t ≤ 1 := by
    dsimp only [t]; split_ifs with h
    · exact zero_le_one
    · have hlt : toR wL < toR wR := lt_of_le_of_ne hwLR h
      rw [div_le_one (by linarith only [hlt])]; linarith only [hwR]
  have hw_t : w = (1 - t) * toR wL + t * toR wR := by
    dsimp only [t]; split_ifs with h
    · linarith only [h, hwL, hwR]
    · have hlt : toR wL < toR wR := lt_of_le_of_ne hwLR h
      field_simp [ne_of_gt (show 0 < toR wR - toR wL by linarith only [hlt])]; ring
  set pAw : ℝ := (1 - w) * A10
  set pBw : ℝ := (1 - w) * B10
  have ⟨hsl1g_le, hsq_sec_fn, hphi_fn⟩ := (mobiusMcHiCore_pAB_bounds Phi0 hPhi0 S hS letNN hletNN toR htoR nmin hnmin fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi isqrtFast hisqrtFast logLoFast hlogLoFast phi0Hi hphi0Hi) hw_pos hw7 hs_pos
    hwL hwR hwR3 hsL hg0_lt1 hgL_le ht0 ht1 hw_t
    hg5 hpAL hpAR hsl1g hbBp hbBn hpBL hpBR hsqL hsqR hphi hpAL_pos hpAR_pos hpBL_pos hpBR_pos
  have hsq_sec : (1 - t) * toR sqL + t * toR sqR ≤ Real.sqrt (pAw * pBw) := hsq_sec_fn hA10_pos
  have hphi_le : Phi0 (Real.sqrt (A10 * B10)) ≤ toR phi := hphi_fn hA10_pos hB10_pos hsq0_lt1
  set Mw : ℝ := (1 - w) * X20
  set f1w : ℝ := (1 - 2 * w) * (1 - s * w) / (1 - 5 / 2 * w) ^ 2
  have ⟨hMw_le, hDen_ge⟩ := (mobiusMcHiCore_ME_bounds S hS toR htoR nmin hnmin fmulLo hfmulLo fmulHi hfmulHi) hw_pos hw7 hs_pos hsR hsR1 hwL hwR
    hg0_lt1 hgL_le ht0 ht1 hw_t hf1L hdf1L hsl1g_le hposm hnegm hM0 hMR hE0 hER hsq_sec
  have hDen_pos : 0 < (1 - t) * toR E0 + t * toR ER := by
    rcases eq_or_lt_of_le ht0 with ht0' | ht0'
    · rw [← ht0']; linarith only [(toR_pos toR htoR) hE0_pos]
    · linarith only [mul_pos ht0' ((toR_pos toR htoR) hER_pos), mul_nonneg (sub_nonneg.mpr ht1) (le_of_lt ((toR_pos toR htoR) hE0_pos))]
  have hmob := OMA.R_mo_264127_R1_H2_R1_H4_R1.mobius_le_max (N0 := toR M0) (NR := toR MR) ((toR_pos toR htoR) hE0_pos) ((toR_pos toR htoR) hER_pos) ht0 ht1
  have hMw_nn : 0 ≤ Mw := mul_nonneg (le_of_lt h1w_pos) (le_of_lt hX20_pos)
  have hrat_w : Mw / (Real.sqrt (pAw * pBw) * f1w) ≤ toR (nmax (fdivHi M0 E0) (fdivHi MR ER)) := by
    have h1 : Mw / (Real.sqrt (pAw * pBw) * f1w) ≤ ((1 - t) * toR M0 + t * toR MR) / ((1 - t) * toR E0 + t * toR ER) :=
      div_le_div₀ (le_trans hMw_nn hMw_le) hMw_le hDen_pos hDen_ge
    rw [(toR_nmax toR htoR nmax hnmax)]
    exact le_trans (le_trans h1 hmob) (max_le_max ((toR_le_fdivHi S hS toR htoR fdivHi hfdivHi) M0 E0 hE0_pos) ((toR_le_fdivHi S hS toR htoR fdivHi hfdivHi) MR ER hER_pos))
  have hrew2 : X20 / Real.sqrt (A10 * B10) * ((1 - 5 / 2 * w) ^ 2 / ((1 - 2 * w) * (1 - s * w))) =
      Mw / (Real.sqrt (pAw * pBw) * f1w) := by
    have hsq_eq : Real.sqrt (pAw * pBw) = (1 - w) * Real.sqrt (A10 * B10) := by
      dsimp only [pAw, pBw]
      rw [show (1 - w) * A10 * ((1 - w) * B10) = (1 - w) ^ 2 * (A10 * B10) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt h1w_pos)]
    rw [hsq_eq]; dsimp only [Mw, f1w]
    field_simp [ne_of_gt h1w_pos, ne_of_gt hsq0_pos, ne_of_gt h12w_pos, ne_of_gt h25w_pos,
      ne_of_gt (by rw [← hp_eq]; exact h1p_pos : 0 < 1 - s * w)]
  have hstep1 : Phi0 (Real.sqrt (A1g * B1g)) * (X2g / Real.sqrt (A1g * B1g)) *
      ((1 - 5 / 2 * w) ^ 2 / ((1 - 2 * w) * (1 - s * w))) ≤
      Phi0 (Real.sqrt (A10 * B10)) * (Mw / (Real.sqrt (pAw * pBw) * f1w)) := by
    rw [← hrew2]
    have h1sw : 0 ≤ 1 - s * w := by rw [← hp_eq]; exact le_of_lt h1p_pos
    have h1 : X2g / Real.sqrt (A1g * B1g) * ((1 - 5 / 2 * w) ^ 2 / ((1 - 2 * w) * (1 - s * w))) ≤
        X20 / Real.sqrt (A10 * B10) * ((1 - 5 / 2 * w) ^ 2 / ((1 - 2 * w) * (1 - s * w))) :=
      mul_le_mul_of_nonneg_right hrat_g (div_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt h12w_pos) h1sw))
    have h2 := mul_le_mul hPhi_g h1
      (mul_nonneg (div_nonneg (le_of_lt hX2g_pos) (Real.sqrt_nonneg _)) (div_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt h12w_pos) h1sw)))
      (le_of_lt ((Phi0_pos Phi0 hPhi0) hsq0_pos hsq0_lt1))
    rw [mul_assoc]; exact h2
  have hfin := (fmulHi_sound S hS toR htoR fmulHi hfmulHi) (le_of_lt ((Phi0_pos Phi0 hPhi0) hsq0_pos hsq0_lt1)) hphi_le
    (div_nonneg hMw_nn (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (mul_nonneg (le_of_lt h12w_pos) (by rw [← hp_eq]; exact le_of_lt h1p_pos)) (sq_nonneg _)))) hrat_w
  exact le_trans hMc_le1 (le_trans hstep1 hfin)


end

lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl

lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl

lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl

lemma nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl

lemma nat_beq_zero_false {n : Nat} (h : Nat.beq n 0 = false) : 0 < n := by
  cases n with | zero => cases h | succ k => exact Nat.succ_pos k

section
include toR htoR
lemma toR_div_ceil_const' {x : ℝ} {a c : Nat} (hc : 0 < c) (hx : x ≤ toR a) :
    x / (c : ℝ) ≤ toR (Nat.div (Nat.sub (Nat.add a c) 1) c) := by
  have heq : Nat.sub (Nat.add a c) 1 = Nat.add a (Nat.sub c 1) := by
    simp only [nat_sub_eq, nat_add_eq]; omega
  rw [heq]; exact (toR_div_ceil_const toR htoR) hc hx
end

section
include xVDef hxVDef S hS toR htoR nmin hnmin band hband nlt hnlt ngt hngt fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi mulDivHi hmulDivHi contT3St hcontT3St
lemma contT3St_sound (d m : ℕ) (θ0 θW θtop : ℝ) (hmd : m + 3 ≤ d)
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
        toR (contT3St pL pR wL wR r_w_hi xL xR t_top r0A_lo r0A_hi T3) * (toR t_top - t) := by
  intro D1 p b XW XW_top t P1W P1_top
  have hD1_pos : 0 < D1 := Nat.cast_pos.mpr (by omega)
  have hb_pos : 0 < b := Nat.cast_pos.mpr (by omega)
  set b1N : ℕ := d - 1 - m
  have hb1_ge2 : 2 ≤ b1N := by omega
  have hb1_pos : (0 : ℝ) < (b1N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := div_pos one_pos hD1_pos
  set X0 : ℝ := xVDef d m θ0 / D1
  set w : ℝ := 1 / b
  have hdm : ((d : ℝ) - 1 - m) = (b1N : ℝ) := by
    dsimp only [b1N]; rw [Nat.cast_sub (by omega : m ≤ d - 1), Nat.cast_sub (by omega : 1 ≤ d)]; push_cast; ring
  have hX_mono : ∀ θ1 θ2, θ1 ≤ θ2 → ∀ j, m ≤ j → j ≤ d - 1 → xVDef d j θ1 / D1 ≤ xVDef d j θ2 / D1 := fun θ1 θ2 hθ j hmj hjd => by
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hD1_pos)
    simp only [hxVDef]
    have : (0 : ℝ) ≤ (d : ℝ) - 1 - (j : ℝ) := by
      have : (j : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      rw [Nat.cast_sub (by omega : 1 ≤ d)] at this; push_cast at this; linarith
    nlinarith only [hθ, this]
  have hX0_le_W : X0 ≤ XW := hX_mono θ0 θW hθ0W m (le_refl m) (by omega)
  have hXW_le_top : XW ≤ XW_top := hX_mono θW θtop hθWtop m (le_refl m) (by omega)
  have ht_le_top : t ≤ toR t_top := by rw [← ht_top_eq]; dsimp only [t, XW_top, X0]; nlinarith only [hb_pos, hXW_le_top]
  have hP1W_le1 : P1W ≤ 1 := by
    refine Finset.prod_le_one (fun j hj => ?_) (fun j hj => ?_)
    · simp only [Finset.mem_Ico] at hj
      have h1 : 1 < xVDef d j θ0 := lt_of_lt_of_le hx0_gt1 (by simp only [hxVDef]; have : (m : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (by omega); nlinarith only [this, hθ0W, hθWtop, hθtop1])
      have h2 : xVDef d j θ0 ≤ xVDef d j θW := by
        have := hX_mono θ0 θW hθ0W j (by omega) (by omega); exact (div_le_div_iff_of_pos_right hD1_pos).mp this
      exact div_nonneg (mul_nonneg (by linarith only [h1, h2]) (by linarith only [h1])) (mul_nonneg (by linarith only [h1]) (by linarith only [h1, h2]))
    · simp only [Finset.mem_Ico] at hj
      have h1 : 1 < xVDef d j θ0 := lt_of_lt_of_le hx0_gt1 (by simp only [hxVDef]; have : (m : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (by omega); nlinarith only [this, hθ0W, hθWtop, hθtop1])
      have h2 : xVDef d j θ0 ≤ xVDef d j θW := by
        have := hX_mono θ0 θW hθ0W j (by omega) (by omega); exact (div_le_div_iff_of_pos_right hD1_pos).mp this
      rw [div_le_one (mul_pos (by linarith only [h1]) (by linarith only [h1, h2]))]; nlinarith only [h2]
  have hP1_top_le : P1_top ≤ P1W := by
    refine Finset.prod_le_prod (fun j hj => ?_) (fun j hj => ?_)
    · simp only [Finset.mem_Ico] at hj
      have h1 : 1 < xVDef d j θ0 := lt_of_lt_of_le hx0_gt1 (by simp only [hxVDef]; have : (m : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (by omega); nlinarith only [this, hθ0W, hθWtop, hθtop1])
      have h2 : xVDef d j θ0 ≤ xVDef d j θtop := by
        have := hX_mono θ0 θtop (le_trans hθ0W hθWtop) j (by omega) (by omega); exact (div_le_div_iff_of_pos_right hD1_pos).mp this
      exact div_nonneg (mul_nonneg (by linarith only [h1, h2]) (by linarith only [h1])) (mul_nonneg (by linarith only [h1]) (by linarith only [h1, h2]))
    · simp only [Finset.mem_Ico] at hj
      have h1 : 1 < xVDef d j θ0 := lt_of_lt_of_le hx0_gt1 (by simp only [hxVDef]; have : (m : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (by omega); nlinarith only [this, hθ0W, hθWtop, hθtop1])
      have h2 : xVDef d j θ0 ≤ xVDef d j θW := by
        have := hX_mono θ0 θW hθ0W j (by omega) (by omega); exact (div_le_div_iff_of_pos_right hD1_pos).mp this
      have h3 : xVDef d j θW ≤ xVDef d j θtop := by
        have := hX_mono θW θtop hθWtop j (by omega) (by omega); exact (div_le_div_iff_of_pos_right hD1_pos).mp this
      rw [div_le_div_iff₀ (mul_pos (by linarith only [h1]) (by linarith only [h1, h2, h3]))
        (mul_pos (by linarith only [h1]) (by linarith only [h1, h2]))]
      have hdiff : xVDef d j θW * (xVDef d j θ0 - 1) * (xVDef d j θ0 * (xVDef d j θtop - 1)) -
          xVDef d j θtop * (xVDef d j θ0 - 1) * (xVDef d j θ0 * (xVDef d j θW - 1)) =
          xVDef d j θ0 * (xVDef d j θ0 - 1) * (xVDef d j θtop - xVDef d j θW) := by ring
      have hnn : 0 ≤ xVDef d j θ0 * (xVDef d j θ0 - 1) * (xVDef d j θtop - xVDef d j θW) :=
        mul_nonneg (mul_nonneg (by linarith only [h1]) (by linarith only [h1])) (by linarith only [h3])
      linarith only [hdiff, hnn]
  have htriv : r0A * (XW * (1 - P1W) / p) ≤ r0A * (XW_top * (1 - P1_top) / p) := by
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (le_of_lt hp_pos)) (le_of_lt hr0A_pos)
    have hXW_nn : 0 ≤ XW := le_trans (div_nonneg (by linarith only [hx0_gt1]) (le_of_lt hD1_pos)) hX0_le_W
    exact mul_le_mul hXW_le_top (by linarith only [hP1_top_le]) (by linarith only [hP1W_le1]) (le_trans hXW_nn hXW_le_top)
  simp only [hcontT3St]
  set XW_lo := nmin 65536 (Nat.add xL (fmulLo wL t_top))
  set XW_hi := nmin 65536 (Nat.add xR (fmulHi wR t_top))
  cases hok1 : band (nlt XW_hi 65536) (ngt XW_lo 0)
  · dsimp only; rw [(toR_zero toR htoR), zero_mul, sub_zero]; exact htriv
  · dsimp only
    have ⟨hhi_lt, hlo_gt⟩ := (band_eq_true' band hband).mp hok1
    have hXWhi_lt : XW_hi < 65536 := (nlt_eq_true nlt hnlt).mp hhi_lt
    have hXWlo_pos : 0 < XW_lo := (ngt_eq_true ngt hngt).mp hlo_gt
    set P1_lo := Nat.sub 65536 (mulDivHi pR (fdivHi T3 r0A_hi) XW_lo)
    set Ps_hi := Nat.div (Nat.add (Nat.add XW_hi (Nat.sub XW_hi pL)) 1) 2
    set Qs_hi := Nat.sub 65536 XW_lo
    set L1s_hi := Nat.add Ps_hi (fmulHi r_w_hi Qs_hi)
    set omh := Nat.sub 65536 r_w_hi
    cases hL1 : L1s_hi with
    | zero =>
      simp only [hband, hngt]; rw [(toR_zero toR htoR), zero_mul, sub_zero]; exact htriv
    | succ L1' =>
      set zs_lo := fdivLo (fmulLo Qs_hi omh) (L1' + 1)
      set num := fdivLo (Nat.mul 3 (fmulLo zs_lo zs_lo)) (Nat.add 393216 (Nat.mul 4 zs_lo))
      set S_sum_lo := fdivLo (fmulLo (Nat.sub 65536 wR) num) (fmulHi Qs_hi Qs_hi)
      change r0A * (XW * ((1 : ℝ) - P1W) / p) ≤ r0A * (XW_top * ((1 : ℝ) - P1_top) / p) -
        toR (match band (ngt zs_lo 0) (ngt Qs_hi 0) with
          | false => 0
          | true => fmulLo (fmulLo r0A_lo XW_lo) (fmulLo P1_lo S_sum_lo)) * (toR t_top - t)
      cases hok2 : band (ngt zs_lo 0) (ngt Qs_hi 0)
      · dsimp only; rw [(toR_zero toR htoR), zero_mul, sub_zero]; exact htriv
      dsimp only
      have ⟨hzs_gt, hQs_gt⟩ := (band_eq_true' band hband).mp hok2
      have hzs_pos : 0 < zs_lo := (ngt_eq_true ngt hngt).mp hzs_gt
      have hQs_pos : 0 < Qs_hi := (ngt_eq_true ngt hngt).mp hQs_gt
      
      have hwt_eq : w * toR t_top = XW_top - X0 := by
        have ht' : b * (XW_top - X0) = toR t_top := ht_top_eq
        dsimp only [w]; rw [← ht']; field_simp [ne_of_gt hb_pos]
      have hXW_lo_le : toR XW_lo ≤ XW_top := by
        dsimp only [XW_lo]; rw [(toR_nmin toR htoR nmin hnmin)]
        refine le_trans (min_le_right _ _) ?_
        rw [(toR_add toR htoR)]
        have h1 : toR (fmulLo wL t_top) ≤ w * toR t_top := (fmulLo_sound S hS toR htoR fmulLo hfmulLo) hwL (le_refl _)
        linarith only [hxL, h1, hwt_eq]
      have hXW_hi_ge : XW_top ≤ toR XW_hi := by
        dsimp only [XW_hi]; rw [(toR_nmin toR htoR nmin hnmin), show toR 65536 = 1 by norm_num [htoR], (toR_add toR htoR)]
        refine le_min (le_of_lt hXtop_lt1) ?_
        have h1 : w * toR t_top ≤ toR (fmulHi wR t_top) := (fmulHi_sound S hS toR htoR fmulHi hfmulHi) (div_nonneg zero_le_one (le_of_lt hb_pos)) hwR ((toR_nonneg toR htoR) t_top) (le_refl _)
        linarith only [hxR, h1, hwt_eq]
      have hXW_top_pos : 0 < XW_top := lt_of_lt_of_le ((toR_pos toR htoR) hXWlo_pos) hXW_lo_le
      
      have hP1_lo_le : toR P1_lo ≤ P1_top := by
        dsimp only [P1_lo]
        by_cases hle : mulDivHi pR (fdivHi T3 r0A_hi) XW_lo ≤ 65536
        · rw [(toR_sub_eq toR htoR) hle, show toR 65536 = 1 by norm_num [htoR]]
          have h1 : 1 - P1_top ≤ p * (toR T3 / toR r0A_hi) / XW_top := by
            have h' := mul_le_mul_of_nonneg_left hU (le_of_lt hp_pos)
            rw [mul_div_cancel₀ _ (ne_of_gt hp_pos)] at h'
            exact (le_div_iff₀ hXW_top_pos).mpr (by linarith only [h'])
          have h2 : p * (toR T3 / toR r0A_hi) / XW_top ≤ toR pR * toR (fdivHi T3 r0A_hi) / toR XW_lo := by
            have hnum : p * (toR T3 / toR r0A_hi) ≤ toR pR * toR (fdivHi T3 r0A_hi) :=
              mul_le_mul hpR ((toR_le_fdivHi S hS toR htoR fdivHi hfdivHi) T3 r0A_hi hr0A_hi_pos) (div_nonneg ((toR_nonneg toR htoR) T3) (le_of_lt ((toR_pos toR htoR) hr0A_hi_pos))) ((toR_nonneg toR htoR) pR)
            exact div_le_div₀ (mul_nonneg ((toR_nonneg toR htoR) pR) ((toR_nonneg toR htoR) _)) hnum ((toR_pos toR htoR) hXWlo_pos) hXW_lo_le
          have h3 := (toR_le_mulDivHi toR htoR mulDivHi hmulDivHi) pR (fdivHi T3 r0A_hi) XW_lo hXWlo_pos
          linarith only [h1, h2, h3]
        · push Not at hle; rw [nat_sub_eq, Nat.sub_eq_zero_of_le (le_of_lt hle), (toR_zero toR htoR)]
          exact Finset.prod_nonneg fun j hj => by
            simp only [Finset.mem_Ico] at hj
            have h1 : 1 < xVDef d j θ0 := lt_of_lt_of_le hx0_gt1 (by simp only [hxVDef]; have : (m : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (by omega); nlinarith only [this, hθ0W, hθWtop, hθtop1])
            have h2 : xVDef d j θ0 ≤ xVDef d j θtop := (div_le_div_iff_of_pos_right hD1_pos).mp (hX_mono θ0 θtop (le_trans hθ0W hθWtop) j (by omega) (by omega))
            exact div_nonneg (mul_nonneg (by linarith only [h1, h2]) (by linarith only [h1])) (mul_nonneg (by linarith only [h1]) (by linarith only [h1, h2]))
      
      set Xk : ℕ → ℝ := fun k => X0 + (k : ℝ) / (b1N : ℝ) * (1 - X0)
      set XWk : ℕ → ℝ := fun k => XW + (k : ℝ) / (b1N : ℝ) * (1 - XW)
      set XWtk : ℕ → ℝ := fun k => XW_top + (k : ℝ) / (b1N : ℝ) * (1 - XW_top)
      have hlin_x : ∀ θ j, m ≤ j → j ≤ d - 1 → xVDef d j θ / D1 = xVDef d m θ / D1 + ((j - m : ℕ) : ℝ) / (b1N : ℝ) * (1 - xVDef d m θ / D1) := fun θ j hmj _ => by
        simp only [hxVDef]
        have h1 : D1 = (m : ℝ) + (b1N : ℝ) := by dsimp only [D1, b1N]; exact_mod_cast (show d - 1 = m + (d - 1 - m) by omega)
        have hd_eq : (d : ℝ) = (m : ℝ) + (b1N : ℝ) + 1 := by linarith only [hdm]
        have hjm : ((j - m : ℕ) : ℝ) = (j : ℝ) - (m : ℝ) := Nat.cast_sub hmj
        rw [hjm]; field_simp [ne_of_gt hD1_pos, ne_of_gt hb1_pos]; rw [h1, hd_eq]; ring
      have hP_rew : ∀ θ, ∏ j ∈ Finset.Ico (m + 1) (d - 1), xVDef d j θ * (xVDef d j θ0 - 1) / (xVDef d j θ0 * (xVDef d j θ - 1)) =
          ∏ k ∈ Finset.Ico 1 b1N, ((xVDef d m θ / D1 + (k : ℝ) / (b1N : ℝ) * (1 - xVDef d m θ / D1)) * (Xk k - p)) /
            (Xk k * ((xVDef d m θ / D1 + (k : ℝ) / (b1N : ℝ) * (1 - xVDef d m θ / D1)) - p)) := fun θ => by
        refine Finset.prod_bij (fun j _ => j - m) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
        · intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_Ico] at hj1 hj2; omega
        · intro k hk; simp only [Finset.mem_Ico] at hk; exact ⟨m + k, by simp only [Finset.mem_Ico]; omega, by omega⟩
        · intro j hj; simp only [Finset.mem_Ico] at hj
          have h1 := hlin_x θ j (by omega) (by omega)
          have h2 := hlin_x θ0 j (by omega) (by omega)
          have h1' : xVDef d j θ = D1 * (xVDef d m θ / D1 + ((j - m : ℕ) : ℝ) / (b1N : ℝ) * (1 - xVDef d m θ / D1)) := by
            rw [← h1]; field_simp [ne_of_gt hD1_pos]
          have h2' : xVDef d j θ0 = D1 * Xk (j - m) := by dsimp only [Xk, X0]; rw [← h2]; field_simp [ne_of_gt hD1_pos]
          rw [h1', h2']; dsimp only [p]; field_simp [ne_of_gt hD1_pos]
      have hpX0 : p < X0 := div_lt_div_of_pos_right hx0_gt1 hD1_pos
      have hX0_lt1 : X0 < 1 := lt_of_le_of_lt (le_trans hX0_le_W hXW_le_top) hXtop_lt1
      have htan := OMA.R_mo_264127_R1_H2_R1_H4_R1.P1_ratio_tangent (Finset.Ico 1 b1N) hp_pos Xk XWk XWtk
        (fun k hk => by
          simp only [Finset.mem_Ico] at hk; dsimp only [Xk]
          have h1 : 0 ≤ (k : ℝ) / (b1N : ℝ) * (1 - X0) := mul_nonneg (div_nonneg (Nat.cast_nonneg k) (le_of_lt hb1_pos)) (by linarith only [hX0_lt1])
          linarith only [hpX0, h1])
        (fun k hk => by
          simp only [Finset.mem_Ico] at hk; dsimp only [Xk, XWk]
          have hk1 : (k : ℝ) / (b1N : ℝ) ≤ 1 := (div_le_one hb1_pos).mpr (by exact_mod_cast (show k ≤ b1N by omega))
          nlinarith only [hX0_le_W, hk1])
        (fun k hk => by
          simp only [Finset.mem_Ico] at hk; dsimp only [XWk, XWtk]
          have hk1 : (k : ℝ) / (b1N : ℝ) ≤ 1 := (div_le_one hb1_pos).mpr (by exact_mod_cast (show k ≤ b1N by omega))
          nlinarith only [hXW_le_top, hk1])
      dsimp only at htan
      rw [← hP_rew θW, ← hP_rew θtop] at htan
      
      have hpL_le_hi : pL ≤ XW_hi := by
        have : toR pL ≤ toR XW_hi := le_trans hpL (le_trans (le_of_lt (lt_of_lt_of_le hpX0 (le_trans hX0_le_W hXW_le_top))) hXW_hi_ge)
        simp only [htoR] at this; exact_mod_cast (show (pL : ℝ) ≤ (XW_hi : ℝ) by linarith only [this])
      have hXWlo_le65 : XW_lo ≤ 65536 := by
        have : toR XW_lo < 1 := lt_of_le_of_lt hXW_lo_le hXtop_lt1
        simp only [htoR] at this; exact_mod_cast (show (XW_lo : ℝ) ≤ 65536 by linarith only [this])
      have hPs_ge : (XW_top + (XW_top - p)) / 2 ≤ toR Ps_hi := by
        have h1 := toR_div_ceil_const toR htoR (a := Nat.add XW_hi (Nat.sub XW_hi pL)) (c := 2) (by norm_num)
          (show XW_top + (XW_top - p) ≤ toR (Nat.add XW_hi (Nat.sub XW_hi pL)) by
            rw [(toR_add toR htoR), (toR_sub_eq toR htoR) hpL_le_hi]; linarith only [hXW_hi_ge, hpL])
        simpa [Ps_hi] using h1
      have hQs_ge : 1 - XW_top ≤ toR Qs_hi := by
        dsimp only [Qs_hi]; rw [(toR_sub_eq toR htoR) hXWlo_le65, show toR 65536 = 1 by norm_num [htoR]]; linarith only [hXW_lo_le]
      have hPs_pos : 0 < toR Ps_hi := lt_of_lt_of_le (by linarith only [hpX0, hX0_le_W, hXW_le_top, hXW_top_pos]) hPs_ge
      have hQs_pos_r : 0 < toR Qs_hi := (toR_pos toR htoR) hQs_pos
      have hS_int := OMA.R_mo_264127_R1_H2_R1_H4_R1.S_sum_lo_integral b1N hb1_ge2 hPs_pos hQs_pos_r
      dsimp only at hS_int
      have hh_eq : 1 / (b1N : ℝ) = w / (1 - w) := by
        have hb1_eq : (b1N : ℝ) = b - 1 := by
          dsimp only [b1N, b]; rw [show d - 1 - m = d - m - 1 by omega, Nat.cast_sub (by omega : 1 ≤ d - m)]; norm_num
        dsimp only [w]; rw [hb1_eq]; field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos]
      have h1w_eq : (1 - w) * (1 / (b1N : ℝ)) = w := by
        have h1w : 0 < 1 - w := by dsimp only [w]; rw [sub_pos, div_lt_one hb_pos]; dsimp only [b]; exact_mod_cast (show 1 < d - m by omega)
        rw [hh_eq]; field_simp [ne_of_gt h1w]
      have hsum_ge : (toR t_top - t) * ((1 - w) * ∑ k ∈ Finset.Ico 1 b1N, (1 / (b1N : ℝ)) * ((1 - (k : ℝ) / (b1N : ℝ)) / (toR Ps_hi + (k : ℝ) / (b1N : ℝ) * toR Qs_hi) ^ 2)) ≤
          ∑ k ∈ Finset.Ico 1 b1N, (XWtk k - XWk k) / (XWtk k * (XWtk k - p)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk => ?_
        simp only [Finset.mem_Ico] at hk
        have hnum_eq : XWtk k - XWk k = (toR t_top - t) * w * (1 - (k : ℝ) / (b1N : ℝ)) := by
          have hwt : w * t = XW - X0 := by dsimp only [w, t, X0]; field_simp [ne_of_gt hb_pos]
          dsimp only [XWtk, XWk]; linear_combination (1 - (k : ℝ) / (b1N : ℝ)) * (hwt - hwt_eq)
        have hden_le : XWtk k * (XWtk k - p) ≤ (toR Ps_hi + (k : ℝ) / (b1N : ℝ) * toR Qs_hi) ^ 2 := by
          have ham : XWtk k * (XWtk k - p) ≤ ((XWtk k + (XWtk k - p)) / 2) ^ 2 := by
            nlinarith only [sq_nonneg (XWtk k - (XWtk k - p))]
          have hmid : (XWtk k + (XWtk k - p)) / 2 ≤ toR Ps_hi + (k : ℝ) / (b1N : ℝ) * toR Qs_hi := by
            dsimp only [XWtk]
            have h1 : (XW_top + (k : ℝ) / (b1N : ℝ) * (1 - XW_top) + (XW_top + (k : ℝ) / (b1N : ℝ) * (1 - XW_top) - p)) / 2 =
                (XW_top + (XW_top - p)) / 2 + (k : ℝ) / (b1N : ℝ) * (1 - XW_top) := by ring
            rw [h1]; linarith only [hPs_ge, mul_le_mul_of_nonneg_left hQs_ge (div_nonneg (Nat.cast_nonneg k) (le_of_lt hb1_pos))]
          have hmid_nn : 0 ≤ (XWtk k + (XWtk k - p)) / 2 := by
            have : p < XWtk k := by
              dsimp only [XWtk]; have : 0 ≤ (k : ℝ) / (b1N : ℝ) * (1 - XW_top) := mul_nonneg (div_nonneg (Nat.cast_nonneg k) (le_of_lt hb1_pos)) (by linarith only [hXtop_lt1])
              linarith only [hpX0, hX0_le_W, hXW_le_top, this]
            linarith only [this, hp_pos]
          exact le_trans ham (by nlinarith only [hmid, hmid_nn])
        have hXWk_pos : 0 < XWtk k * (XWtk k - p) := by
          have : p < XWtk k := by
            dsimp only [XWtk]; have : 0 ≤ (k : ℝ) / (b1N : ℝ) * (1 - XW_top) := mul_nonneg (div_nonneg (Nat.cast_nonneg k) (le_of_lt hb1_pos)) (by linarith only [hXtop_lt1])
            linarith only [hpX0, hX0_le_W, hXW_le_top, this]
          exact mul_pos (lt_trans hp_pos this) (by linarith only [this])
        have hk1 : 0 ≤ 1 - (k : ℝ) / (b1N : ℝ) := sub_nonneg.mpr ((div_le_one hb1_pos).mpr (by exact_mod_cast (show k ≤ b1N by omega)))
        have hrew : (toR t_top - t) * ((1 - w) * ((1 / (b1N : ℝ)) * ((1 - (k : ℝ) / (b1N : ℝ)) / (toR Ps_hi + (k : ℝ) / (b1N : ℝ) * toR Qs_hi) ^ 2))) =
            ((toR t_top - t) * w * (1 - (k : ℝ) / (b1N : ℝ))) / (toR Ps_hi + (k : ℝ) / (b1N : ℝ) * toR Qs_hi) ^ 2 := by
          have : (1 - w) * (1 / (b1N : ℝ)) = w := h1w_eq
          calc (toR t_top - t) * ((1 - w) * ((1 / (b1N : ℝ)) * ((1 - (k : ℝ) / (b1N : ℝ)) / (toR Ps_hi + (k : ℝ) / (b1N : ℝ) * toR Qs_hi) ^ 2)))
              = (toR t_top - t) * (((1 - w) * (1 / (b1N : ℝ))) * (1 - (k : ℝ) / (b1N : ℝ))) / (toR Ps_hi + (k : ℝ) / (b1N : ℝ) * toR Qs_hi) ^ 2 := by ring
            _ = _ := by rw [this]; ring
        rw [hrew, hnum_eq]
        exact div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by linarith only [ht_le_top]) (div_nonneg zero_le_one (le_of_lt hb_pos))) hk1) hXWk_pos hden_le
      
      set z_real : ℝ := (1 - 1 / (b1N : ℝ)) * toR Qs_hi / (toR Ps_hi + 1 / (b1N : ℝ) * toR Qs_hi)
      have hzs_le : toR zs_lo ≤ z_real := by
        have h1 : toR (fmulLo Qs_hi omh) ≤ (1 - 1 / (b1N : ℝ)) * toR Qs_hi := by
          have homh : toR omh ≤ 1 - 1 / (b1N : ℝ) := by
            dsimp only [omh]
            by_cases hrw1 : r_w_hi ≤ 65536
            · rw [(toR_sub_eq toR htoR) hrw1, show toR 65536 = 1 by norm_num [htoR], hh_eq]; linarith only [hrw_hi]
            · push Not at hrw1; rw [nat_sub_eq, Nat.sub_eq_zero_of_le (le_of_lt hrw1), (toR_zero toR htoR)]
              rw [sub_nonneg, div_le_one hb1_pos]; exact_mod_cast (show 1 ≤ b1N by omega)
          have h := (fmulLo_sound S hS toR htoR fmulLo hfmulLo) (le_refl (toR Qs_hi)) homh; linarith only [h]
        have h2 : toR Ps_hi + 1 / (b1N : ℝ) * toR Qs_hi ≤ toR (L1' + 1) := by
          rw [← hL1]; dsimp only [L1s_hi]; rw [(toR_add toR htoR)]
          have h := (fmulHi_sound S hS toR htoR fmulHi hfmulHi) (div_nonneg zero_le_one (le_of_lt hb1_pos)) (hh_eq ▸ hrw_hi) (le_of_lt hQs_pos_r) (le_refl _)
          linarith only [h]
        exact (fdivLo_sound S hS toR htoR fdivLo hfdivLo) h1 (by positivity) h2
      have hnum_le : toR (fdivLo (Nat.mul 3 (fmulLo zs_lo zs_lo)) (Nat.add 393216 (Nat.mul 4 zs_lo))) ≤ z_real - Real.log (1 + z_real) := by
        have h1 : toR (fdivLo (Nat.mul 3 (fmulLo zs_lo zs_lo)) (Nat.add 393216 (Nat.mul 4 zs_lo))) ≤
            3 * toR zs_lo ^ 2 / (6 + 4 * toR zs_lo) := by
          have h := (toR_fdivLo_le S hS toR htoR fdivLo hfdivLo) (Nat.mul 3 (fmulLo zs_lo zs_lo)) (Nat.add 393216 (Nat.mul 4 zs_lo))
          rw [(toR_mul_nat toR htoR), (toR_add toR htoR), (toR_mul_nat toR htoR), show toR 393216 = 6 by norm_num [htoR]] at h
          push_cast at h
          have hsq : toR (fmulLo zs_lo zs_lo) ≤ toR zs_lo ^ 2 := by have := (toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) zs_lo zs_lo; linarith only [this, sq (toR zs_lo)]
          have hden : 0 < 6 + 4 * toR zs_lo := by linarith only [(toR_nonneg toR htoR) zs_lo]
          exact le_trans h (div_le_div_of_nonneg_right (by linarith only [hsq]) (le_of_lt hden))
        have h2 : 3 * toR zs_lo ^ 2 / (6 + 4 * toR zs_lo) ≤ toR zs_lo - Real.log (1 + toR zs_lo) :=
          OMA.R_mo_264127_R1_H2_R1_H4_R1.sub_log_one_add_ge_pade21 ((toR_nonneg toR htoR) zs_lo)
        have h3 : toR zs_lo - Real.log (1 + toR zs_lo) ≤ z_real - Real.log (1 + z_real) := by
          have hlog : Real.log (1 + z_real) - Real.log (1 + toR zs_lo) ≤ z_real - toR zs_lo := by
            have h1z : 0 < 1 + toR zs_lo := by linarith only [(toR_nonneg toR htoR) zs_lo]
            have h1r : 0 < 1 + z_real := by linarith only [(toR_nonneg toR htoR) zs_lo, hzs_le]
            rw [← Real.log_div (ne_of_gt h1r) (ne_of_gt h1z)]
            have hle := Real.log_le_sub_one_of_pos (div_pos h1r h1z)
            have hdiv : (1 + z_real) / (1 + toR zs_lo) - 1 ≤ z_real - toR zs_lo := by
              rw [show (1 + z_real) / (1 + toR zs_lo) - 1 = (z_real - toR zs_lo) / (1 + toR zs_lo) by field_simp [ne_of_gt h1z]; ring]
              exact div_le_self (by linarith only [hzs_le]) (by linarith only [(toR_nonneg toR htoR) zs_lo])
            linarith only [hle, hdiv]
          linarith only [hlog]
        exact le_trans h1 (le_trans h2 h3)
      have hSsum_le : toR S_sum_lo ≤ (1 - w) * ∑ k ∈ Finset.Ico 1 b1N, (1 / (b1N : ℝ)) * ((1 - (k : ℝ) / (b1N : ℝ)) / (toR Ps_hi + (k : ℝ) / (b1N : ℝ) * toR Qs_hi) ^ 2) := by
        have hwR_le65 : wR ≤ 65536 := by simp only [htoR] at hwR1; exact_mod_cast (show (wR : ℝ) ≤ 65536 by linarith only [hwR1])
        have h1w : toR (Nat.sub 65536 wR) ≤ 1 - w := by rw [(toR_sub_eq toR htoR) hwR_le65, show toR 65536 = 1 by norm_num [htoR]]; linarith only [hwR]
        have hnum' : toR (fmulLo (Nat.sub 65536 wR) num) ≤ (1 - w) * (z_real - Real.log (1 + z_real)) := (fmulLo_sound S hS toR htoR fmulLo hfmulLo) h1w hnum_le
        have hden' : toR Qs_hi ^ 2 ≤ toR (fmulHi Qs_hi Qs_hi) := by have := (toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) Qs_hi Qs_hi; linarith only [this, sq (toR Qs_hi)]
        have hdiv : toR S_sum_lo ≤ (1 - w) * ((z_real - Real.log (1 + z_real)) / toR Qs_hi ^ 2) := by
          rw [← mul_div_assoc]; exact (fdivLo_sound S hS toR htoR fdivLo hfdivLo) hnum' (sq_pos_of_pos hQs_pos_r) hden'
        exact le_trans hdiv (mul_le_mul_of_nonneg_left hS_int (by linarith only [hwR, hwR1]))
      
      have hSt_le : toR (fmulLo (fmulLo r0A_lo XW_lo) (fmulLo P1_lo S_sum_lo)) * (toR t_top - t) ≤
          r0A * XW_top * (P1_top * ∑ k ∈ Finset.Ico 1 b1N, (XWtk k - XWk k) / (XWtk k * (XWtk k - p))) := by
        have h1 : toR (fmulLo r0A_lo XW_lo) ≤ r0A * XW_top := (fmulLo_sound S hS toR htoR fmulLo hfmulLo) hr0A_lo hXW_lo_le
        have h2 : toR (fmulLo P1_lo S_sum_lo) * (toR t_top - t) ≤ P1_top * ∑ k ∈ Finset.Ico 1 b1N, (XWtk k - XWk k) / (XWtk k * (XWtk k - p)) := by
          have ha : toR (fmulLo P1_lo S_sum_lo) ≤ P1_top * ((1 - w) * ∑ k ∈ Finset.Ico 1 b1N, (1 / (b1N : ℝ)) * ((1 - (k : ℝ) / (b1N : ℝ)) / (toR Ps_hi + (k : ℝ) / (b1N : ℝ) * toR Qs_hi) ^ 2)) :=
            (fmulLo_sound S hS toR htoR fmulLo hfmulLo) hP1_lo_le hSsum_le
          have hb := mul_le_mul_of_nonneg_right ha (show 0 ≤ toR t_top - t by linarith only [ht_le_top])
          have hc : P1_top * ((1 - w) * ∑ k ∈ Finset.Ico 1 b1N, (1 / (b1N : ℝ)) * ((1 - (k : ℝ) / (b1N : ℝ)) / (toR Ps_hi + (k : ℝ) / (b1N : ℝ) * toR Qs_hi) ^ 2)) * (toR t_top - t) =
              P1_top * ((toR t_top - t) * ((1 - w) * ∑ k ∈ Finset.Ico 1 b1N, (1 / (b1N : ℝ)) * ((1 - (k : ℝ) / (b1N : ℝ)) / (toR Ps_hi + (k : ℝ) / (b1N : ℝ) * toR Qs_hi) ^ 2))) := by ring
          have hP1_nn : 0 ≤ P1_top := le_trans ((toR_nonneg toR htoR) P1_lo) hP1_lo_le
          exact le_trans hb (hc ▸ mul_le_mul_of_nonneg_left hsum_ge hP1_nn)
        have h3 := (toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) (fmulLo r0A_lo XW_lo) (fmulLo P1_lo S_sum_lo)
        have h4 : toR (fmulLo r0A_lo XW_lo) * (toR (fmulLo P1_lo S_sum_lo) * (toR t_top - t)) ≤
            (r0A * XW_top) * (P1_top * ∑ k ∈ Finset.Ico 1 b1N, (XWtk k - XWk k) / (XWtk k * (XWtk k - p))) :=
          mul_le_mul h1 h2 (mul_nonneg ((toR_nonneg toR htoR) _) (by linarith only [ht_le_top])) (mul_nonneg (le_of_lt hr0A_pos) (le_of_lt hXW_top_pos))
        nlinarith only [h3, h4, ht_le_top]
      have hW_le : r0A * (XW * (1 - P1W) / p) ≤ r0A * (XW_top * ((1 - P1W) / p)) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hXW_le_top (div_nonneg (by linarith only [hP1W_le1]) (le_of_lt hp_pos))) (le_of_lt hr0A_pos)
      have htan' : (1 - P1W) / p ≤ (1 - P1_top) / p - P1_top * ∑ i ∈ Finset.Ico 1 b1N, (XWtk i - XWk i) / (XWtk i * (XWtk i - p)) := htan
      have htan_mul := mul_le_mul_of_nonneg_left htan' (mul_nonneg (le_of_lt hr0A_pos) (le_of_lt hXW_top_pos))
      have hrew_top : r0A * (XW_top * (1 - P1_top) / p) = r0A * XW_top * ((1 - P1_top) / p) := by ring
      have hrew_W : r0A * (XW_top * ((1 - P1W) / p)) = r0A * XW_top * ((1 - P1W) / p) := by ring
      linarith only [hW_le, htan_mul, hSt_le, hrew_top, hrew_W]


end

section
include S hS letNN hletNN toR htoR nmin hnmin nmax hnmax band hband bor hbor ngt hngt mkON hmkON fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi isqrtFast hisqrtFast mobiusT3AtGe hmobiusT3AtGe
lemma mobiusT3AtGe_sound
    {w s t g g_e f0_val invP_val : ℝ}
    {wL wR sL sR g_eN gR f0L d_f0L invP t_top r : Nat}
    (hw0 : 0 < w) (hwL : toR wL ≤ w) (hwR : w ≤ toR wR) (hwR3 : 3 * toR wR < 1)
    (hs0 : 0 ≤ s) (hsL : toR sL ≤ s) (hsR : s ≤ toR sR) (hsR1 : toR sR ≤ 1)
    (ht_pos : 0 < t) (ht_eq : t = toR t_top)
    (hgL : 0 ≤ g) (hg_le_gR : g ≤ toR gR) (hgR1 : toR gR < 1)
    (hge_eq : g_e = toR g_eN) (hge_le_gR : g_e ≤ toR gR)
    (hinvP_pos : 0 < invP_val) (hinvP_le : toR invP ≤ invP_val)
    (hf0_le : toR f0L + toR d_f0L * (w - toR wL) ≤ f0_val)
    (hres : mobiusT3AtGe wL wR sL sR g_eN gR f0L d_f0L invP t_top = Option.some r) :
    let XW_ge := g_e + (s * (1 - g_e) + t) * w
    let XW_g := g + (s * (1 - g) + t) * w
    let a0 := w / (2 * (1 - w))
    let A_ge := g_e + a0 * (1 - g_e)
    let B_ge := XW_ge + a0 * (1 - XW_ge)
    XW_ge / (f0_val * invP_val * Real.sqrt (A_ge * B_ge) + (s * w * t / 2) * (XW_ge / XW_g)) ≤ toR r := by
  intro XW_ge XW_g a0 A_ge B_ge
  have hwR_lt1 : toR wR < 1 := by linarith only [hwR3, (toR_nonneg toR htoR) wR]
  have hwL_le_wR : wL ≤ wR := by
    have : toR wL ≤ toR wR := le_trans hwL hwR
    simp only [htoR] at this; exact_mod_cast (show (wL : ℝ) ≤ (wR : ℝ) by linarith only [this])
  have hwL_le65 : wL ≤ 65536 := by
    have : toR wL ≤ 1 := by linarith only [hwL, hwR, hwR_lt1]
    simp only [htoR] at this; exact_mod_cast (show (wL : ℝ) ≤ 65536 by linarith only [this])
  have hwR_le65 : wR ≤ 65536 := by
    simp only [htoR] at hwR_lt1; exact_mod_cast (show (wR : ℝ) ≤ 65536 by linarith only [hwR_lt1])
  have hge_lt1 : g_e < 1 := lt_of_le_of_lt hge_le_gR hgR1
  have hge_le65 : g_eN ≤ 65536 := by
    have : toR g_eN < 1 := hge_eq ▸ hge_lt1
    simp only [htoR] at this; exact_mod_cast (show (g_eN : ℝ) ≤ 65536 by linarith only [this])
  have hgR_le65 : gR ≤ 65536 := by
    simp only [htoR] at hgR1; exact_mod_cast (show (gR : ℝ) ≤ 65536 by linarith only [hgR1])
  have h1w_pos : 0 < 1 - w := by linarith only [hwR, hwR_lt1]
  have hge0 : 0 ≤ g_e := hge_eq ▸ (toR_nonneg toR htoR) g_eN
  have hXW_g_le_gR : XW_g ≤ toR gR + (s * (1 - toR gR) + t) * w := by
    dsimp only [XW_g]
    have hdiff : toR gR + (s * (1 - toR gR) + t) * w - (g + (s * (1 - g) + t) * w) = (toR gR - g) * (1 - s * w) := by ring
    have h1sw : 0 ≤ 1 - s * w := by nlinarith only [hsR, hsR1, hw0, hwR, hwR_lt1]
    nlinarith only [hdiff, hg_le_gR, h1sw]
  set g3 := Nat.mul 3 g_eN
  set pAL := match Nat.ble g3 65536 with
    | true => Nat.add g_eN (fmulLo (Nat.div (Nat.sub 65536 g3) 2) wL)
    | false => Nat.sub g_eN (fmulHi (Nat.div (Nat.add (Nat.sub g3 65536) 1) 2) wL)
  set pAR := match Nat.ble g3 65536 with
    | true => Nat.add g_eN (fmulLo (Nat.div (Nat.sub 65536 g3) 2) wR)
    | false => Nat.sub g_eN (fmulHi (Nat.div (Nat.add (Nat.sub g3 65536) 1) 2) wR)
  set c_lo := Nat.add (fmulLo sL (Nat.sub 65536 g_eN)) t_top
  set XW_lo_ge := Nat.add g_eN (fmulLo c_lo wL)
  set c_hi_gR := Nat.add (fmulHi sR (Nat.sub 65536 gR)) t_top
  set XW_gR_L := Nat.add gR (fmulHi c_hi_gR wL)
  set XW_ge_R := Nat.add g_eN (fmulLo c_lo wR)
  set XW_gR_R := Nat.add gR (fmulHi c_hi_gR wR)
  set r_xw := match band (ngt XW_gR_L 0) (ngt XW_gR_R 0) with
    | true => nmin 65536 (nmin (fdivLo XW_lo_ge XW_gR_L) (fdivLo XW_ge_R XW_gR_R))
    | false => 0
  set bBp := Nat.add c_lo (Nat.div r_xw 2)
  set bBn := Nat.add (Nat.div (Nat.add g3 1) 2) (fmulHi (Nat.div (Nat.add (Nat.mul 3 c_lo) 1) 2) wR)
  set pBL := match Nat.ble bBn bBp with
    | true => Nat.add g_eN (fmulLo (Nat.sub bBp bBn) wL)
    | false => Nat.sub g_eN (fmulHi (Nat.sub bBn bBp) wL)
  set pBR := match Nat.ble bBn bBp with
    | true => Nat.add g_eN (fmulLo (Nat.sub bBp bBn) wR)
    | false => Nat.sub g_eN (fmulHi (Nat.sub bBn bBp) wR)
  set sqL := isqrtFast (Nat.mul pAL pBL); set sqR := isqrtFast (Nat.mul pAR pBR)
  set c_hi := Nat.add (fmulHi sR (Nat.sub 65536 g_eN)) t_top
  set N0 := fmulHi (Nat.sub 65536 wL) (Nat.add g_eN (fmulHi c_hi wL))
  set c1m2 := fmulHi c_hi (Nat.sub 65536 (Nat.mul 2 wL))
  set dw := Nat.sub wR wL
  set NR := match Nat.ble g_eN c1m2 with
    | true => Nat.add N0 (fmulHi (Nat.sub c1m2 g_eN) dw)
    | false => Nat.sub N0 (fmulLo (Nat.sub g_eN c1m2) dw)
  set dfac := Nat.div (fmulLo (fmulLo (Nat.sub 65536 wR) (fmulLo sL t_top)) r_xw) 2
  set D0 := Nat.add (fmulLo (fmulLo sqL f0L) invP) (fmulLo dfac wL)
  set DR := Nat.add (Nat.add (fmulLo (fmulLo sqR f0L) invP) (fmulLo (fmulLo (nmin sqL sqR) (fmulLo d_f0L dw)) invP)) (fmulLo dfac wR)
  rw [hmobiusT3AtGe] at hres
  change (match bor (bor (Nat.beq pAL 0) (Nat.beq pAR 0)) (bor (Nat.beq pBL 0) (Nat.beq pBR 0)) with
    | true => (Option.none : Option Nat)
    | false => match bor (Nat.beq sqL 0) (Nat.beq sqR 0) with
      | true => (Option.none : Option Nat)
      | false => match bor (Nat.beq D0 0) (Nat.beq DR 0) with
        | true => (Option.none : Option Nat)
        | false => mkON (nmax (fdivHi N0 D0) (fdivHi NR DR))) = Option.some r at hres
  cases hg_p : bor (bor (Nat.beq pAL 0) (Nat.beq pAR 0)) (bor (Nat.beq pBL 0) (Nat.beq pBR 0))
  · rw [hg_p] at hres; dsimp only at hres
    have hp1 := (bor_eq_false bor hbor).mp hg_p
    have hpA := (bor_eq_false bor hbor).mp hp1.1; have hpB := (bor_eq_false bor hbor).mp hp1.2
    have hpAL_pos : 0 < pAL := nat_beq_zero_false hpA.1
    have hpAR_pos : 0 < pAR := nat_beq_zero_false hpA.2
    have hpBL_pos : 0 < pBL := nat_beq_zero_false hpB.1
    have hpBR_pos : 0 < pBR := nat_beq_zero_false hpB.2
    cases hg_sq : bor (Nat.beq sqL 0) (Nat.beq sqR 0)
    · rw [hg_sq] at hres; dsimp only at hres
      have hsq := (bor_eq_false bor hbor).mp hg_sq
      have hsqL_pos : 0 < sqL := nat_beq_zero_false hsq.1
      have hsqR_pos : 0 < sqR := nat_beq_zero_false hsq.2
      cases hg_D : bor (Nat.beq D0 0) (Nat.beq DR 0)
      · rw [hg_D] at hres; dsimp only at hres; rw [(mkON_eq mkON hmkON)] at hres; injection hres with h'; subst h'
        have hD := (bor_eq_false bor hbor).mp hg_D
        have hD0_pos : 0 < D0 := nat_beq_zero_false hD.1
        have hDR_pos : 0 < DR := nat_beq_zero_false hD.2
        
        set u : ℝ := if toR wL = toR wR then 0 else (w - toR wL) / (toR wR - toR wL)
        have hu0 : 0 ≤ u := by
          dsimp only [u]; split_ifs with h
          · exact le_refl 0
          · exact div_nonneg (by linarith only [hwL]) (by have : toR wL ≤ toR wR := le_trans hwL hwR; linarith only [this, h])
        have hu1 : u ≤ 1 := by
          dsimp only [u]; split_ifs with h
          · norm_num
          · have hlt : 0 < toR wR - toR wL := sub_pos.mpr (lt_of_le_of_ne (le_trans hwL hwR) h)
            exact (div_le_one hlt).mpr (by linarith only [hwR])
        have hw_u : w = (1 - u) * toR wL + u * toR wR := by
          dsimp only [u]; split_ifs with h
          · linarith only [hwL, hwR, h]
          · have hne : toR wR - toR wL ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
            field_simp [hne]; ring
        have hdw_eq : w - toR wL = u * toR dw := by
          dsimp only [dw]; rw [(toR_sub_eq toR htoR) hwL_le_wR, hw_u]; ring
        
        have hc_lo_le : toR c_lo ≤ s * (1 - g_e) + t := by
          dsimp only [c_lo]; rw [(toR_add toR htoR), ht_eq]
          have := (fmulLo_sound S hS toR htoR fmulLo hfmulLo) hsL (le_of_eq (by rw [(toR_sub_eq toR htoR) hge_le65, show toR 65536 = 1 by norm_num [htoR], ← hge_eq]))
          linarith only [this]
        have hc_hi_ge : s * (1 - g_e) + t ≤ toR c_hi := by
          dsimp only [c_hi]; rw [(toR_add toR htoR), ht_eq]
          have := (fmulHi_sound S hS toR htoR fmulHi hfmulHi) hs0 hsR (show 0 ≤ 1 - g_e by linarith only [hge_lt1]) (by rw [(toR_sub_eq toR htoR) hge_le65, show toR 65536 = 1 by norm_num [htoR], ← hge_eq])
          linarith only [this]
        have hc_hi_gR_ge : s * (1 - toR gR) + t ≤ toR c_hi_gR := by
          dsimp only [c_hi_gR]; rw [(toR_add toR htoR), ht_eq]
          have := (fmulHi_sound S hS toR htoR fmulHi hfmulHi) hs0 hsR (show 0 ≤ 1 - toR gR by linarith only [hgR1]) (by rw [(toR_sub_eq toR htoR) hgR_le65, show toR 65536 = 1 by norm_num [htoR]])
          linarith only [this]
        have hXW_ge_pos : 0 < XW_ge := by
          dsimp only [XW_ge]; have : 0 ≤ s * (1 - g_e) := mul_nonneg hs0 (by linarith only [hge_lt1])
          nlinarith only [hge0, this, ht_pos, hw0]
        have hr_xw_le1 : toR r_xw ≤ 1 := by
          dsimp only [r_xw]; cases band (ngt XW_gR_L 0) (ngt XW_gR_R 0)
          · dsimp only; rw [show toR 0 = 0 by norm_num [htoR]]; norm_num
          · dsimp only; rw [(toR_nmin toR htoR nmin hnmin), show toR 65536 = 1 by norm_num [htoR]]; exact min_le_left _ _
        have hr_xw_le_rat : toR r_xw ≤ XW_ge / XW_g := by
          cases hbg : band (ngt XW_gR_L 0) (ngt XW_gR_R 0)
          · dsimp only [r_xw]; rw [hbg]; dsimp only; rw [show toR 0 = 0 by norm_num [htoR]]
            exact div_nonneg (le_of_lt hXW_ge_pos)
              (by dsimp only [XW_g]; have : 0 ≤ s * (1 - g) := mul_nonneg hs0 (by linarith only [hg_le_gR, hgR1]); nlinarith only [hgL, this, ht_pos, hw0])
          · have hbg' := (band_eq_true' band hband).mp hbg
            have hLpos : 0 < toR XW_gR_L := (toR_pos toR htoR) ((ngt_eq_true ngt hngt).mp hbg'.1)
            have hRpos : 0 < toR XW_gR_R := (toR_pos toR htoR) ((ngt_eq_true ngt hngt).mp hbg'.2)
            have hrL : toR r_xw ≤ toR XW_lo_ge / toR XW_gR_L := by
              dsimp only [r_xw]; rw [hbg]; dsimp only; rw [(toR_nmin toR htoR nmin hnmin), (toR_nmin toR htoR nmin hnmin)]
              exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) ((fdivLo_sound S hS toR htoR fdivLo hfdivLo) (le_refl _) hLpos (le_refl _)))
            have hrR : toR r_xw ≤ toR XW_ge_R / toR XW_gR_R := by
              dsimp only [r_xw]; rw [hbg]; dsimp only; rw [(toR_nmin toR htoR nmin hnmin), (toR_nmin toR htoR nmin hnmin)]
              exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) ((fdivLo_sound S hS toR htoR fdivLo hfdivLo) (le_refl _) hRpos (le_refl _)))
            have h1L : toR XW_lo_ge ≤ g_e + toR c_lo * toR wL := by
              dsimp only [XW_lo_ge]; rw [(toR_add toR htoR), hge_eq]; linarith only [(toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) c_lo wL]
            have h1R : toR XW_ge_R ≤ g_e + toR c_lo * toR wR := by
              dsimp only [XW_ge_R]; rw [(toR_add toR htoR), hge_eq]; linarith only [(toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) c_lo wR]
            have h2L : toR gR + toR c_hi_gR * toR wL ≤ toR XW_gR_L := by
              dsimp only [XW_gR_L]; rw [(toR_add toR htoR) gR]; linarith only [(toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) c_hi_gR wL]
            have h2R : toR gR + toR c_hi_gR * toR wR ≤ toR XW_gR_R := by
              dsimp only [XW_gR_R]; rw [(toR_add toR htoR) gR]; linarith only [(toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) c_hi_gR wR]
            have hcrossL : toR r_xw * (toR gR + toR c_hi_gR * toR wL) ≤ g_e + toR c_lo * toR wL := by
              have := (le_div_iff₀ hLpos).mp hrL
              have hnn : 0 ≤ toR r_xw := (toR_nonneg toR htoR) _
              nlinarith only [this, h1L, h2L, hnn]
            have hcrossR : toR r_xw * (toR gR + toR c_hi_gR * toR wR) ≤ g_e + toR c_lo * toR wR := by
              have := (le_div_iff₀ hRpos).mp hrR
              have hnn : 0 ≤ toR r_xw := (toR_nonneg toR htoR) _
              nlinarith only [this, h1R, h2R, hnn]
            have hcrossW : toR r_xw * (toR gR + toR c_hi_gR * w) ≤ g_e + toR c_lo * w := by
              rw [hw_u]; nlinarith only [hcrossL, hcrossR, hu0, hu1]
            have hXW_g_le2 : XW_g ≤ toR gR + toR c_hi_gR * w := by nlinarith only [hXW_g_le_gR, hc_hi_gR_ge, hw0]
            have hXW_ge_ge2 : g_e + toR c_lo * w ≤ XW_ge := by dsimp only [XW_ge]; nlinarith only [hc_lo_le, hw0]
            have hXW_g_pos : 0 < XW_g := by
              dsimp only [XW_g]; have : 0 ≤ s * (1 - g) := mul_nonneg hs0 (by linarith only [hg_le_gR, hgR1])
              nlinarith only [hgL, this, ht_pos, hw0]
            exact (le_div_iff₀ hXW_g_pos).mpr (by nlinarith only [hcrossW, hXW_g_le2, hXW_ge_ge2, (toR_nonneg toR htoR) r_xw])
        
        have hpA_bound : ∀ (wN : Nat) (pAN : Nat), 0 < pAN →
            pAN = (match Nat.ble g3 65536 with
              | true => Nat.add g_eN (fmulLo (Nat.div (Nat.sub 65536 g3) 2) wN)
              | false => Nat.sub g_eN (fmulHi (Nat.div (Nat.add (Nat.sub g3 65536) 1) 2) wN)) →
            toR pAN ≤ g_e + (1 - 3 * g_e) / 2 * toR wN := fun wN pAN hpPos hp => by
          rw [hp] at hpPos ⊢; cases h3 : Nat.ble g3 65536
          · rw [h3] at hpPos; dsimp only at hpPos ⊢
            have hgt : 65536 < g3 := nat_ble_false.mp h3
            have hcoef : (3 * g_e - 1) / 2 ≤ toR (Nat.div (Nat.add (Nat.sub g3 65536) 1) 2) := by
              have h1 : Nat.sub g3 65536 ≤ 2 * Nat.div (Nat.add (Nat.sub g3 65536) 1) 2 := by
                simp only [nat_sub_eq, nat_add_eq, nat_div_eq]; omega
              have h2 : (Nat.sub g3 65536 : ℝ) ≤ 2 * (Nat.div (Nat.add (Nat.sub g3 65536) 1) 2 : ℝ) := by exact_mod_cast h1
              have h3' : toR (Nat.sub g3 65536) = 3 * g_e - 1 := by
                rw [(toR_sub_eq toR htoR) (le_of_lt hgt), show toR 65536 = 1 by norm_num [htoR]]; dsimp only [g3]; rw [(toR_mul_nat toR htoR), ← hge_eq]; push_cast; ring
              simp only [htoR] at h3' ⊢; linarith only [h2, h3']
            have hfm : (3 * g_e - 1) / 2 * toR wN ≤ toR (fmulHi (Nat.div (Nat.add (Nat.sub g3 65536) 1) 2) wN) :=
              (fmulHi_sound S hS toR htoR fmulHi hfmulHi) (by have : (65536 : ℝ) < (g3 : ℝ) := (by exact_mod_cast hgt); dsimp only [g3] at this; rw [nat_mul_eq] at this; push_cast at this; rw [hge_eq]; simp only [htoR]; linarith only [this]) hcoef ((toR_nonneg toR htoR) wN) (le_refl _)
            have hle : fmulHi (Nat.div (Nat.add (Nat.sub g3 65536) 1) 2) wN ≤ g_eN := by
              by_contra h; push Not at h
              have hz : Nat.sub g_eN (fmulHi (Nat.div (Nat.add (Nat.sub g3 65536) 1) 2) wN) = 0 := by
                rw [nat_sub_eq]; exact Nat.sub_eq_zero_of_le (le_of_lt h)
              rw [hz] at hpPos; omega
            rw [(toR_sub_eq toR htoR) hle, ← hge_eq]; linarith only [hfm]
          · dsimp only
            have hle : g3 ≤ 65536 := Nat.le_of_ble_eq_true h3
            have hcoef : toR (Nat.div (Nat.sub 65536 g3) 2) ≤ (1 - 3 * g_e) / 2 := by
              have h1 : 2 * Nat.div (Nat.sub 65536 g3) 2 ≤ Nat.sub 65536 g3 := by
                simp only [nat_sub_eq, nat_div_eq]; omega
              have h2 : 2 * (Nat.div (Nat.sub 65536 g3) 2 : ℝ) ≤ (Nat.sub 65536 g3 : ℝ) := by exact_mod_cast h1
              have h3' : toR (Nat.sub 65536 g3) = 1 - 3 * g_e := by
                rw [(toR_sub_eq toR htoR) hle, show toR 65536 = 1 by norm_num [htoR]]; dsimp only [g3]; rw [(toR_mul_nat toR htoR), ← hge_eq]; push_cast; ring
              simp only [htoR] at h3' ⊢; linarith only [h2, h3']
            rw [(toR_add toR htoR), ← hge_eq]; have := (fmulLo_sound S hS toR htoR fmulLo hfmulLo) hcoef (le_refl (toR wN)); linarith only [this]
        have hA_ge : (1 - u) * toR pAL + u * toR pAR ≤ (1 - w) * A_ge := by
          have hA_id : (1 - w) * A_ge = g_e + (1 - 3 * g_e) / 2 * w := by dsimp only [A_ge, a0]; field_simp [ne_of_gt h1w_pos]; ring
          rw [hA_id, hw_u]
          have hL := hpA_bound wL pAL hpAL_pos rfl; have hR := hpA_bound wR pAR hpAR_pos rfl
          nlinarith only [hL, hR, hu0, hu1]
        have hpB_bound : ∀ (wN : Nat) (pBN : Nat), 0 < pBN →
            pBN = (match Nat.ble bBn bBp with
              | true => Nat.add g_eN (fmulLo (Nat.sub bBp bBn) wN)
              | false => Nat.sub g_eN (fmulHi (Nat.sub bBn bBp) wN)) →
            toR pBN ≤ g_e + (toR c_lo * (1 - 3 / 2 * toR wR) + 1 / 2 - 3 / 2 * g_e) * toR wN := fun wN pBN hpPos hp => by
          have hbBp_le : toR bBp ≤ toR c_lo + 1 / 2 := by
            dsimp only [bBp]; rw [(toR_add toR htoR)]
            have h1 : toR (Nat.div r_xw 2) ≤ toR r_xw / 2 := by
              have : 2 * Nat.div r_xw 2 ≤ r_xw := by rw [nat_div_eq]; omega
              have h' : 2 * (Nat.div r_xw 2 : ℝ) ≤ (r_xw : ℝ) := by exact_mod_cast this
              simp only [htoR]; linarith only [h']
            linarith only [h1, hr_xw_le1]
          have hbBn_ge : 3 / 2 * g_e + 3 / 2 * toR c_lo * toR wR ≤ toR bBn := by
            dsimp only [bBn]; rw [(toR_add toR htoR) (Nat.div (Nat.add g3 1) 2)]
            have h1 : 3 / 2 * g_e ≤ toR (Nat.div (Nat.add g3 1) 2) := by
              have : g3 ≤ 2 * Nat.div (Nat.add g3 1) 2 := by simp only [nat_add_eq, nat_div_eq]; omega
              have h' : (g3 : ℝ) ≤ 2 * (Nat.div (Nat.add g3 1) 2 : ℝ) := by exact_mod_cast this
              have hg3_r : (g3 : ℝ) = 3 * (g_eN : ℝ) := by dsimp only [g3]; rw [nat_mul_eq]; push_cast; rfl
              rw [hg3_r] at h'; rw [hge_eq]; simp only [htoR]; linarith only [h']
            have h2 : 3 / 2 * toR c_lo ≤ toR (Nat.div (Nat.add (Nat.mul 3 c_lo) 1) 2) := by
              have : Nat.mul 3 c_lo ≤ 2 * Nat.div (Nat.add (Nat.mul 3 c_lo) 1) 2 := by simp only [nat_add_eq, nat_mul_eq, nat_div_eq]; omega
              have h' : (Nat.mul 3 c_lo : ℝ) ≤ 2 * (Nat.div (Nat.add (Nat.mul 3 c_lo) 1) 2 : ℝ) := by exact_mod_cast this
              have h3c : (Nat.mul 3 c_lo : ℝ) = 3 * (c_lo : ℝ) := by rw [nat_mul_eq]; push_cast; rfl
              rw [h3c] at h'; simp only [htoR]; linarith only [h']
            have h3 := (fmulHi_sound S hS toR htoR fmulHi hfmulHi) (by linarith only [(toR_nonneg toR htoR) c_lo]) h2 ((toR_nonneg toR htoR) wR) (le_refl _)
            linarith only [h1, h3]
          rw [hp] at hpPos ⊢; cases hbb : Nat.ble bBn bBp
          · rw [hbb] at hpPos; dsimp only at hpPos ⊢
            have hlt : bBp < bBn := nat_ble_false.mp hbb
            have hle_sub : fmulHi (Nat.sub bBn bBp) wN ≤ g_eN := by
              by_contra h; push Not at h
              have hz : Nat.sub g_eN (fmulHi (Nat.sub bBn bBp) wN) = 0 := by
                rw [nat_sub_eq]; exact Nat.sub_eq_zero_of_le (le_of_lt h)
              rw [hz] at hpPos; omega
            rw [(toR_sub_eq toR htoR) hle_sub, ← hge_eq]
            have hd_ge : 3 / 2 * g_e + 3 / 2 * toR c_lo * toR wR - (toR c_lo + 1 / 2) ≤ toR (Nat.sub bBn bBp) := by
              rw [(toR_sub_eq toR htoR) (le_of_lt hlt)]; linarith only [hbBp_le, hbBn_ge]
            have hfm : (3 / 2 * g_e + 3 / 2 * toR c_lo * toR wR - (toR c_lo + 1 / 2)) * toR wN ≤ toR (fmulHi (Nat.sub bBn bBp) wN) := by
              rcases le_or_gt 0 (3 / 2 * g_e + 3 / 2 * toR c_lo * toR wR - (toR c_lo + 1 / 2)) with hnn | hneg
              · exact (fmulHi_sound S hS toR htoR fmulHi hfmulHi) hnn hd_ge ((toR_nonneg toR htoR) wN) (le_refl _)
              · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hneg) ((toR_nonneg toR htoR) wN)) ((toR_nonneg toR htoR) _)
            linarith only [hfm]
          · dsimp only
            have hle : bBn ≤ bBp := Nat.le_of_ble_eq_true hbb
            rw [(toR_add toR htoR), ← hge_eq]
            have hd_le : toR (Nat.sub bBp bBn) ≤ toR c_lo * (1 - 3 / 2 * toR wR) + 1 / 2 - 3 / 2 * g_e := by
              rw [(toR_sub_eq toR htoR) hle]; linarith only [hbBp_le, hbBn_ge]
            have hfm := (fmulLo_sound S hS toR htoR fmulLo hfmulLo) hd_le (le_refl (toR wN))
            linarith only [hfm]
        have hB_ge : (1 - u) * toR pBL + u * toR pBR ≤ (1 - w) * B_ge := by
          have hB_id : (1 - w) * B_ge = g_e + ((s * (1 - g_e) + t) * (1 - 3 / 2 * w) + 1 / 2 - 3 / 2 * g_e) * w := by
            dsimp only [B_ge, XW_ge, a0]; field_simp [ne_of_gt h1w_pos]; ring
          have hB_step : g_e + (toR c_lo * (1 - 3 / 2 * toR wR) + 1 / 2 - 3 / 2 * g_e) * w ≤ (1 - w) * B_ge := by
            rw [hB_id]
            have h1 : toR c_lo * (1 - 3 / 2 * toR wR) ≤ (s * (1 - g_e) + t) * (1 - 3 / 2 * w) :=
              mul_le_mul hc_lo_le (by linarith only [hwR]) (by linarith only [hwR3]) (by nlinarith only [hs0, ht_pos, hge_lt1])
            nlinarith only [h1, hw0]
          have hL := hpB_bound wL pBL hpBL_pos rfl; have hR := hpB_bound wR pBR hpBR_pos rfl
          have hlin : (1 - u) * toR pBL + u * toR pBR ≤ g_e + (toR c_lo * (1 - 3 / 2 * toR wR) + 1 / 2 - 3 / 2 * g_e) * w := by
            rw [hw_u]; nlinarith only [hL, hR, hu0, hu1]
          exact le_trans hlin hB_step
        
        have hsq_ge : (1 - u) * toR sqL + u * toR sqR ≤ (1 - w) * Real.sqrt (A_ge * B_ge) := by
          have hsqL_le : toR sqL ≤ Real.sqrt (toR pAL * toR pBL) := (toR_isqrtFast_le letNN hletNN toR htoR isqrtFast hisqrtFast) (le_refl _) (le_refl _)
          have hsqR_le : toR sqR ≤ Real.sqrt (toR pAR * toR pBR) := (toR_isqrtFast_le letNN hletNN toR htoR isqrtFast hisqrtFast) (le_refl _) (le_refl _)
          have hsec := OMA.R_mo_264127_R1_H2_R1_H4_R1.sqrt_linear_prod_ge_secant (le_of_lt ((toR_pos toR htoR) hpAL_pos)) (le_of_lt ((toR_pos toR htoR) hpAR_pos))
            (le_of_lt ((toR_pos toR htoR) hpBL_pos)) (le_of_lt ((toR_pos toR htoR) hpBR_pos)) hu0 hu1
          have hprod_le : ((1 - u) * toR pAL + u * toR pAR) * ((1 - u) * toR pBL + u * toR pBR) ≤ ((1 - w) * A_ge) * ((1 - w) * B_ge) :=
            mul_le_mul hA_ge hB_ge (by nlinarith only [(toR_pos toR htoR) hpBL_pos, (toR_pos toR htoR) hpBR_pos, hu0, hu1]) (le_trans (by nlinarith only [(toR_pos toR htoR) hpAL_pos, (toR_pos toR htoR) hpAR_pos, hu0, hu1]) hA_ge)
          have hsqrt_eq : Real.sqrt (((1 - w) * A_ge) * ((1 - w) * B_ge)) = (1 - w) * Real.sqrt (A_ge * B_ge) := by
            rw [show ((1 - w) * A_ge) * ((1 - w) * B_ge) = (1 - w) ^ 2 * (A_ge * B_ge) by ring,
                Real.sqrt_mul (sq_nonneg (1 - w)), Real.sqrt_sq (le_of_lt h1w_pos)]
          have h1 : (1 - u) * toR sqL + u * toR sqR ≤ (1 - u) * Real.sqrt (toR pAL * toR pBL) + u * Real.sqrt (toR pAR * toR pBR) := by
            nlinarith only [hsqL_le, hsqR_le, hu0, hu1]
          exact le_trans h1 (le_trans hsec (hsqrt_eq ▸ Real.sqrt_le_sqrt hprod_le))
        
        have hN_le : (1 - w) * XW_ge ≤ (1 - u) * toR N0 + u * toR NR := by
          have hconc : (1 - w) * (g_e + toR c_hi * w) ≤ (1 - toR wL) * (g_e + toR c_hi * toR wL) + (toR c_hi * (1 - 2 * toR wL) - g_e) * (w - toR wL) := by
            have hdiff : (1 - toR wL) * (g_e + toR c_hi * toR wL) + (toR c_hi * (1 - 2 * toR wL) - g_e) * (w - toR wL) - (1 - w) * (g_e + toR c_hi * w) =
                toR c_hi * (w - toR wL) ^ 2 := by ring
            have hnn : 0 ≤ toR c_hi * (w - toR wL) ^ 2 := mul_nonneg ((toR_nonneg toR htoR) c_hi) (sq_nonneg _)
            linarith only [hdiff, hnn]
          have hN0_ge : (1 - toR wL) * (g_e + toR c_hi * toR wL) ≤ toR N0 :=
            (fmulHi_sound S hS toR htoR fmulHi hfmulHi) (by linarith only [hwL, hwR, hwR_lt1]) (by rw [(toR_sub_eq toR htoR) hwL_le65, show toR 65536 = 1 by norm_num [htoR]])
              (by nlinarith only [hge0, (toR_nonneg toR htoR) c_hi, (toR_nonneg toR htoR) wL]) (by rw [(toR_add toR htoR) g_eN, hge_eq]; linarith only [(toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) c_hi wL])
          have hwL2 : Nat.mul 2 wL ≤ 65536 := by
            have : 2 * toR wL < 1 := by linarith only [hwL, hwR, hwR3, (toR_nonneg toR htoR) wL]
            rw [nat_mul_eq]; simp only [htoR] at this
            exact_mod_cast (show ((2 * wL : ℕ) : ℝ) ≤ 65536 by push_cast; linarith only [this])
          have hc1m2_ge : toR c_hi * (1 - 2 * toR wL) ≤ toR c1m2 :=
            (fmulHi_sound S hS toR htoR fmulHi hfmulHi) ((toR_nonneg toR htoR) c_hi) (le_refl _) (by linarith only [hwL, hwR, hwR3, (toR_nonneg toR htoR) wL])
              (by rw [(toR_sub_eq toR htoR) hwL2, (toR_mul_nat toR htoR), show toR 65536 = 1 by norm_num [htoR]]; push_cast; linarith)
          have hNR_ge : (1 - toR wL) * (g_e + toR c_hi * toR wL) + (toR c_hi * (1 - 2 * toR wL) - g_e) * toR dw ≤ toR NR := by
            dsimp only [NR]; cases hgc : Nat.ble g_eN c1m2
            · dsimp only; have hlt : c1m2 < g_eN := nat_ble_false.mp hgc
              have hfl : toR (fmulLo (Nat.sub g_eN c1m2) dw) ≤ (g_e - toR c_hi * (1 - 2 * toR wL)) * toR dw :=
                (fmulLo_sound S hS toR htoR fmulLo hfmulLo) (by rw [(toR_sub_eq toR htoR) (le_of_lt hlt), ← hge_eq]; linarith only [hc1m2_ge]) (le_refl _)
              rcases le_or_gt (fmulLo (Nat.sub g_eN c1m2) dw) N0 with hle | hlt'
              · rw [(toR_sub_eq toR htoR) hle]; linarith only [hN0_ge, hfl]
              · rw [nat_sub_eq, Nat.sub_eq_zero_of_le (le_of_lt hlt'), (toR_zero toR htoR)]
                have : toR N0 < toR (fmulLo (Nat.sub g_eN c1m2) dw) := by simp only [htoR]; exact div_lt_div_of_pos_right (by exact_mod_cast hlt') (by norm_num)
                linarith only [hN0_ge, hfl, this]
            · dsimp only; have hle : g_eN ≤ c1m2 := Nat.le_of_ble_eq_true hgc
              rw [(toR_add toR htoR) N0]
              have hfh : (toR c_hi * (1 - 2 * toR wL) - g_e) * toR dw ≤ toR (fmulHi (Nat.sub c1m2 g_eN) dw) := by
                rcases le_or_gt 0 (toR c_hi * (1 - 2 * toR wL) - g_e) with hnn | hneg
                · exact (fmulHi_sound S hS toR htoR fmulHi hfmulHi) hnn (by rw [(toR_sub_eq toR htoR) hle, ← hge_eq]; linarith only [hc1m2_ge]) ((toR_nonneg toR htoR) dw) (le_refl _)
                · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hneg) ((toR_nonneg toR htoR) dw)) ((toR_nonneg toR htoR) _)
              linarith only [hN0_ge, hfh]
          have hstep1 : (1 - w) * XW_ge ≤ (1 - w) * (g_e + toR c_hi * w) :=
            mul_le_mul_of_nonneg_left (by dsimp only [XW_ge]; nlinarith only [hc_hi_ge, hw0]) (le_of_lt h1w_pos)
          have hlin_id : (1 - toR wL) * (g_e + toR c_hi * toR wL) + (toR c_hi * (1 - 2 * toR wL) - g_e) * (w - toR wL) =
              (1 - u) * ((1 - toR wL) * (g_e + toR c_hi * toR wL)) + u * ((1 - toR wL) * (g_e + toR c_hi * toR wL) + (toR c_hi * (1 - 2 * toR wL) - g_e) * toR dw) := by
            rw [hdw_eq]; ring
          nlinarith only [hstep1, hconc, hlin_id, hN0_ge, hNR_ge, hu0, hu1]
        have hD_le : (1 - u) * toR D0 + u * toR DR ≤ (1 - w) * (f0_val * invP_val * Real.sqrt (A_ge * B_ge) + (s * w * t / 2) * (XW_ge / XW_g)) := by
          have hdfac_le : toR dfac ≤ (1 - w) * s * t / 2 * (XW_ge / XW_g) := by
            dsimp only [dfac]
            have hdiv2 : toR (Nat.div (fmulLo (fmulLo (Nat.sub 65536 wR) (fmulLo sL t_top)) r_xw) 2) ≤
                toR (fmulLo (fmulLo (Nat.sub 65536 wR) (fmulLo sL t_top)) r_xw) / 2 := by
              have : 2 * Nat.div (fmulLo (fmulLo (Nat.sub 65536 wR) (fmulLo sL t_top)) r_xw) 2 ≤ fmulLo (fmulLo (Nat.sub 65536 wR) (fmulLo sL t_top)) r_xw := by
                rw [nat_div_eq]; omega
              have h' : 2 * (Nat.div (fmulLo (fmulLo (Nat.sub 65536 wR) (fmulLo sL t_top)) r_xw) 2 : ℝ) ≤ (fmulLo (fmulLo (Nat.sub 65536 wR) (fmulLo sL t_top)) r_xw : ℝ) := by exact_mod_cast this
              simp only [htoR]; linarith only [h']
            have h1 : toR (fmulLo (fmulLo (Nat.sub 65536 wR) (fmulLo sL t_top)) r_xw) ≤ (1 - w) * (s * t) * (XW_ge / XW_g) :=
              (fmulLo_sound S hS toR htoR fmulLo hfmulLo) ((fmulLo_sound S hS toR htoR fmulLo hfmulLo) (by rw [(toR_sub_eq toR htoR) hwR_le65, show toR 65536 = 1 by norm_num [htoR]]; linarith only [hwR])
                ((fmulLo_sound S hS toR htoR fmulLo hfmulLo) hsL (le_of_eq ht_eq.symm))) hr_xw_le_rat
            linarith only [hdiv2, h1, show (1 - w) * (s * t) * (XW_ge / XW_g) / 2 = (1 - w) * s * t / 2 * (XW_ge / XW_g) by ring]
          have hdf_term : (1 - u) * toR (fmulLo dfac wL) + u * toR (fmulLo dfac wR) ≤ (1 - w) * ((s * w * t / 2) * (XW_ge / XW_g)) := by
            have hL := (toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) dfac wL; have hR := (toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) dfac wR
            have hlin : (1 - u) * (toR dfac * toR wL) + u * (toR dfac * toR wR) = toR dfac * w := by rw [hw_u]; ring
            have hmul := mul_le_mul_of_nonneg_right hdfac_le (le_of_lt hw0)
            nlinarith only [hL, hR, hlin, hmul, hu0, hu1, show (1 - w) * s * t / 2 * (XW_ge / XW_g) * w = (1 - w) * ((s * w * t / 2) * (XW_ge / XW_g)) by ring]
          have hsq_term : (1 - u) * toR (fmulLo (fmulLo sqL f0L) invP) +
              u * (toR (fmulLo (fmulLo sqR f0L) invP) + toR (fmulLo (fmulLo (nmin sqL sqR) (fmulLo d_f0L dw)) invP)) ≤
              (1 - w) * (f0_val * invP_val * Real.sqrt (A_ge * B_ge)) := by
            have hL : toR (fmulLo (fmulLo sqL f0L) invP) ≤ toR sqL * toR f0L * invP_val :=
              (fmulLo_sound S hS toR htoR fmulLo hfmulLo) ((toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) sqL f0L) hinvP_le
            have hR1 : toR (fmulLo (fmulLo sqR f0L) invP) ≤ toR sqR * toR f0L * invP_val :=
              (fmulLo_sound S hS toR htoR fmulLo hfmulLo) ((toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) sqR f0L) hinvP_le
            have hmin_le : toR (nmin sqL sqR) ≤ (1 - u) * toR sqL + u * toR sqR := by
              rw [(toR_nmin toR htoR nmin hnmin)]; nlinarith only [min_le_left (toR sqL) (toR sqR), min_le_right (toR sqL) (toR sqR), hu0, hu1]
            have hR2 : toR (fmulLo (fmulLo (nmin sqL sqR) (fmulLo d_f0L dw)) invP) ≤ ((1 - u) * toR sqL + u * toR sqR) * (toR d_f0L * toR dw) * invP_val :=
              (fmulLo_sound S hS toR htoR fmulLo hfmulLo) ((fmulLo_sound S hS toR htoR fmulLo hfmulLo) hmin_le ((toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) d_f0L dw)) hinvP_le
            have hcomb : (1 - u) * (toR sqL * toR f0L * invP_val) +
                u * (toR sqR * toR f0L * invP_val + ((1 - u) * toR sqL + u * toR sqR) * (toR d_f0L * toR dw) * invP_val) =
                ((1 - u) * toR sqL + u * toR sqR) * (toR f0L + toR d_f0L * (w - toR wL)) * invP_val := by
              rw [hdw_eq]; ring
            have hf0_nn : 0 ≤ toR f0L + toR d_f0L * (w - toR wL) := by nlinarith only [(toR_nonneg toR htoR) f0L, (toR_nonneg toR htoR) d_f0L, hwL]
            have hsq_nn : 0 ≤ (1 - u) * toR sqL + u * toR sqR := by nlinarith only [(toR_nonneg toR htoR) sqL, (toR_nonneg toR htoR) sqR, hu0, hu1]
            have hfin : ((1 - u) * toR sqL + u * toR sqR) * (toR f0L + toR d_f0L * (w - toR wL)) * invP_val ≤
                ((1 - w) * Real.sqrt (A_ge * B_ge)) * f0_val * invP_val :=
              mul_le_mul_of_nonneg_right (mul_le_mul hsq_ge hf0_le hf0_nn (le_trans hsq_nn hsq_ge)) (le_of_lt hinvP_pos)
            nlinarith only [hL, hR1, hR2, hcomb, hfin, hu0, hu1, show ((1 - w) * Real.sqrt (A_ge * B_ge)) * f0_val * invP_val = (1 - w) * (f0_val * invP_val * Real.sqrt (A_ge * B_ge)) by ring]
          dsimp only [D0, DR]; rw [(toR_add toR htoR), (toR_add toR htoR), (toR_add toR htoR), mul_add, mul_add]; linarith only [hsq_term, hdf_term]
        
        have hD_pos : 0 < (1 - u) * toR D0 + u * toR DR := by
          rcases eq_or_lt_of_le hu0 with h0 | h0
          · rw [← h0]; linarith only [(toR_pos toR htoR) hD0_pos]
          · nlinarith only [mul_pos h0 ((toR_pos toR htoR) hDR_pos), mul_nonneg (sub_nonneg.mpr hu1) (le_of_lt ((toR_pos toR htoR) hD0_pos))]
        have hmob := OMA.R_mo_264127_R1_H2_R1_H4_R1.mobius_le_max ((toR_pos toR htoR) hD0_pos) ((toR_pos toR htoR) hDR_pos) hu0 hu1 (N0 := toR N0) (NR := toR NR)
        have hfrac : XW_ge / (f0_val * invP_val * Real.sqrt (A_ge * B_ge) + (s * w * t / 2) * (XW_ge / XW_g)) ≤
            ((1 - u) * toR N0 + u * toR NR) / ((1 - u) * toR D0 + u * toR DR) := by
          rw [show XW_ge / (f0_val * invP_val * Real.sqrt (A_ge * B_ge) + (s * w * t / 2) * (XW_ge / XW_g)) =
              ((1 - w) * XW_ge) / ((1 - w) * (f0_val * invP_val * Real.sqrt (A_ge * B_ge) + (s * w * t / 2) * (XW_ge / XW_g))) by
              field_simp [ne_of_gt h1w_pos]]
          exact le_trans (div_le_div_of_nonneg_right hN_le (le_of_lt (lt_of_lt_of_le hD_pos hD_le)))
            (div_le_div_of_nonneg_left (le_trans (mul_nonneg (le_of_lt h1w_pos) (le_of_lt hXW_ge_pos)) hN_le) hD_pos hD_le)
        have hmax_le : max (toR N0 / toR D0) (toR NR / toR DR) ≤ toR (nmax (fdivHi N0 D0) (fdivHi NR DR)) := by
          rw [(toR_nmax toR htoR nmax hnmax)]
          exact max_le_max ((toR_le_fdivHi S hS toR htoR fdivHi hfdivHi) N0 D0 hD0_pos) ((toR_le_fdivHi S hS toR htoR fdivHi hfdivHi) NR DR hDR_pos)
        exact le_trans hfrac (le_trans hmob hmax_le)
      · rw [hg_D] at hres; cases hres
    · rw [hg_sq] at hres; cases hres
  · rw [hg_p] at hres; cases hres
end

section
include xVDef hxVDef hFun hhFun_eq Phi0 hPhi0 FExp hFExp fExp hfExp S hS letNN hletNN toR htoR nmin hnmin nmax hnmax band hband bor hbor nlt hnlt ngt hngt mkON hmkON fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi isqrtFast hisqrtFast logLoFast hlogLoFast phi0Hi hphi0Hi invPhi0Lo hinvPhi0Lo mobiusT3AtGe hmobiusT3AtGe mobiusT3Hi hmobiusT3Hi
set_option maxHeartbeats 800000 in
lemma mobiusT3Hi_sound (d m : ℕ) (θ0 θW r0A : ℝ)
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
      (xVDef d j θW * (xVDef d j θ0 - 1)) / (xVDef d j θ0 * (xVDef d j θW - 1))) / p) ≤ toR res := by
  intro D1 p XW
  set b : ℝ := ↑(d - m); set w : ℝ := 1 / b; set s : ℝ := b / D1
  set b1 : ℝ := ↑(d - 1 - m); set X0 : ℝ := xVDef d m θ0 / D1; set g : ℝ := (X0 - p) / (1 - p)
  set t : ℝ := toR t_top
  have hD1_pos : 0 < D1 := Nat.cast_pos.mpr (by omega)
  have hb_pos : 0 < b := Nat.cast_pos.mpr (by omega)
  have hb1_pos : 0 < b1 := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := div_pos one_pos hD1_pos
  have hw_pos : 0 < w := div_pos one_pos hb_pos
  have hs_pos : 0 < s := div_pos hb_pos hD1_pos
  have hps_eq : p = s * w := by dsimp only [p, s, w]; field_simp [ne_of_gt hb_pos, ne_of_gt hD1_pos]
  have hb1_eq : b1 = b - 1 := by
    dsimp only [b1, b]; rw [show d - 1 - m = d - m - 1 by omega, Nat.cast_sub (by omega : 1 ≤ d - m)]; norm_num
  have h1w_pos : 0 < 1 - w := by linarith only [hw7]
  have hp_lt1 : p < 1 := by dsimp only [p]; rw [div_lt_one hD1_pos]; dsimp only [D1]; exact_mod_cast (show 1 < d - 1 by omega)
  have h1p_pos : 0 < 1 - p := by linarith only [hp_lt1]
  have hpX0 : p < X0 := div_lt_div_of_pos_right hx0_gt1 hD1_pos
  have hX0W : X0 ≤ XW := by
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hD1_pos)
    simp only [hxVDef]; have : (0 : ℝ) ≤ (d : ℝ) - 1 - (m : ℝ) := by
      have : (m : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      rw [Nat.cast_sub (by omega : 1 ≤ d)] at this; push_cast at this; linarith
    nlinarith only [hθ0W, this]
  have hX0_lt1 : X0 < 1 := lt_of_le_of_lt hX0W hXW_lt1
  have hg_pos : 0 < g := div_pos (by linarith only [hpX0]) h1p_pos
  have hg_lt1 : g < 1 := (div_lt_one h1p_pos).mpr (by linarith only [hX0_lt1])
  have hXW_X0 : XW = X0 + w * t := by
    have ht' : b * (XW - X0) = t := ht_eq
    dsimp only [w]; rw [← ht']; field_simp [ne_of_gt hb_pos]; ring
  have hXW_eq_g : XW = g + (s * (1 - g) + t) * w := by
    have hX0_g : X0 = p + (1 - p) * g := by dsimp only [g]; field_simp [ne_of_gt h1p_pos]; ring
    rw [hXW_X0, hX0_g, hps_eq]; ring
  simp only [hmobiusT3Hi] at hres
  cases hg0 : bor (bor (Nat.ble 65536 (Nat.mul 3 wR)) (Nat.ble 65536 gR)) (ngt gL gR)
  · rw [hg0] at hres; dsimp only at hres
    have hg0' := (bor_eq_false bor hbor).mp hg0; have hg0a := (bor_eq_false bor hbor).mp hg0'.1
    have hwR3_lt65 : Nat.mul 3 wR < 65536 := nat_ble_false.mp hg0a.1
    have hgR_lt65 : gR < 65536 := nat_ble_false.mp hg0a.2
    have hgL_le_gR : gL ≤ gR := (ngt_eq_false ngt hngt).mp hg0'.2
    have hwR3 : 3 * toR wR < 1 := by
      have h : (Nat.mul 3 wR : ℝ) < 65536 := by exact_mod_cast hwR3_lt65
      rw [nat_mul_eq] at h; simp only [htoR]; push_cast at h; linarith only [h]
    have hgR_lt1 : toR gR < 1 := by simp only [htoR]; exact (div_lt_one (by norm_num)).mpr (by exact_mod_cast hgR_lt65)
    cases ht0_c : t_top with
    | zero =>
      rw [ht0_c] at hres; injection hres with h'; subst h'
      have ht_zero : t = 0 := by dsimp only [t]; rw [ht0_c]; norm_num [htoR]
      have hXeq : XW = X0 := by rw [hXW_X0, ht_zero, mul_zero, add_zero]
      have hθeq : θW = θ0 := by
        have h1 : xVDef d m θW = xVDef d m θ0 := by dsimp only [XW, X0] at hXeq; exact (div_left_inj' (ne_of_gt hD1_pos)).mp hXeq
        simp only [hxVDef] at h1
        have hne : ((d : ℝ) - 1 - (m : ℝ)) ≠ 0 := by
          have : (m : ℝ) + 1 < (d : ℝ) := by exact_mod_cast (by omega : m + 1 < d)
          linarith only [this]
        have : ((d : ℝ) - 1 - (m : ℝ)) * (θW - θ0) = 0 := by linarith only [h1]
        linarith only [(mul_eq_zero.mp this).resolve_left hne]
      have hP1 : ∏ j ∈ Finset.Ico (m + 1) (d - 1), (xVDef d j θW * (xVDef d j θ0 - 1)) / (xVDef d j θ0 * (xVDef d j θW - 1)) = 1 := by
        rw [hθeq]; refine Finset.prod_eq_one fun j hj => ?_
        simp only [Finset.mem_Ico] at hj
        have hxj : 1 < xVDef d j θ0 := by
          have h1 : xVDef d j θ0 - xVDef d m θ0 = ((j : ℝ) - (m : ℝ)) * (1 - θ0) := by simp only [hxVDef]; ring
          have : (m : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (by omega)
          nlinarith only [h1, this, hθ0W, hθW1, hx0_gt1]
        exact div_self (ne_of_gt (mul_pos (by linarith only [hxj]) (by linarith only [hxj])))
      rw [hP1, sub_self, mul_zero, zero_div, mul_zero, show toR 0 = 0 by norm_num [htoR]]
    | succ t_pred =>
      split at hres
      · omega
      have ht_pos : 0 < t := by dsimp only [t]; rw [ht0_c]; exact (toR_pos toR htoR) (Nat.succ_pos _)
      split at hres
      · cases hres
      · rename_i hd0L_ne
        set d0L := Nat.sub 65536 (Nat.div (Nat.mul 3 wL) 2)
        have hd0L_pos : 0 < d0L := Nat.pos_of_ne_zero hd0L_ne
        set a0L := Nat.div (fdivLo wL (Nat.sub 65536 wL)) 2
        set A0_lo := Nat.add gL (fmulLo (Nat.sub 65536 gL) a0L)
        set XW_lo_box := Nat.add gL (fmulLo (Nat.add (fmulLo sL (Nat.sub 65536 gL)) t_top) wL)
        set B0_lo := Nat.add XW_lo_box (fmulLo (Nat.sub 65536 XW_lo_box) a0L)
        set gm_lo := nmin 65535 (isqrtFast (Nat.mul A0_lo B0_lo))
        set XW_hi_raw := Nat.add gR (fmulHi (Nat.add (fmulHi sR (Nat.sub 65536 gR)) t_top) wR)
        cases hgm : bor (bor (Nat.beq gm_lo 0) (Nat.beq XW_hi_raw 0)) (Nat.ble 65536 XW_hi_raw)
        · rw [hgm] at hres; dsimp only at hres
          have hgm_pos : 0 < gm_lo := nat_beq_zero_false ((bor_eq_false bor hbor).mp ((bor_eq_false bor hbor).mp hgm).1).1
          set d0sq := fmulHi d0L d0L
          set f0L := fdivLo (fmulLo (Nat.sub 65536 wL) (Nat.sub 65536 (fmulHi sR wL))) d0sq
          set df0n := Nat.sub (Nat.sub 131072 sR) (fmulHi (Nat.div (Nat.add (Nat.sub 196608 sR) 1) 2) wL)
          set d0cu := fmulHi d0sq d0L
          set invP := invPhi0Lo gm_lo
          have hd0_ge : 1 - 3 / 2 * toR wL ≤ toR d0L := by
            have hw32 : Nat.div (Nat.mul 3 wL) 2 ≤ 65536 := by
              have : 3 * toR wL < 1 := by linarith only [hwL, hwR, hwR3]
              simp only [htoR] at this
              have h3 : 3 * wL ≤ 65536 := by exact_mod_cast (show ((3 * wL : ℕ) : ℝ) ≤ 65536 by push_cast; linarith only [this])
              simp only [nat_div_eq, nat_mul_eq]; omega
            have hdiv : toR (Nat.div (Nat.mul 3 wL) 2) ≤ 3 / 2 * toR wL := by
              have : 2 * Nat.div (Nat.mul 3 wL) 2 ≤ Nat.mul 3 wL := by simp only [nat_div_eq, nat_mul_eq]; omega
              have h' : 2 * (Nat.div (Nat.mul 3 wL) 2 : ℝ) ≤ (Nat.mul 3 wL : ℝ) := by exact_mod_cast this
              have h3w : (Nat.mul 3 wL : ℝ) = 3 * (wL : ℝ) := by rw [nat_mul_eq]; push_cast; rfl
              rw [h3w] at h'; simp only [htoR]; linarith only [h']
            dsimp only [d0L]; rw [(toR_sub_eq toR htoR) hw32, show toR 65536 = 1 by norm_num [htoR]]; linarith only [hdiv]
          have hd0_pos : 0 < 1 - 3 / 2 * toR wL := by linarith only [hwL, hw7]
          have hd0sq_ge : (1 - 3 / 2 * toR wL) ^ 2 ≤ toR d0sq := by
            have := (fmulHi_sound S hS toR htoR fmulHi hfmulHi) (le_of_lt hd0_pos) hd0_ge (le_of_lt hd0_pos) hd0_ge; linarith only [this, sq (1 - 3 / 2 * toR wL)]
          have hd0cu_ge : (1 - 3 / 2 * toR wL) ^ 3 ≤ toR d0cu := by
            have := (fmulHi_sound S hS toR htoR fmulHi hfmulHi) (sq_nonneg _) hd0sq_ge (le_of_lt hd0_pos) hd0_ge
            linarith only [this, pow_succ (1 - 3 / 2 * toR wL) 2]
          have hd0cu_pos : 0 < d0cu := by
            by_contra h0; have h0' : d0cu = 0 := by omega
            have h1 : 0 < toR d0cu := lt_of_lt_of_le (pow_pos hd0_pos 3) hd0cu_ge
            rw [h0', (toR_zero toR htoR)] at h1; exact lt_irrefl 0 h1
          obtain ⟨dcu', hdcu⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd0cu_pos)
          rw [hdcu] at hres
          set d_f0L := fdivLo df0n (Nat.succ dcu')
          change (match mobiusT3AtGe wL wR sL sR gL gR f0L d_f0L invP t_top with
            | (Option.none : Option Nat) => (Option.none : Option Nat)
            | Option.some r1 => match band (ngt gR gL) (nlt (fmulLo (Nat.sub 65536 (Nat.div (Nat.add (Nat.mul 3 wR) 1) 2)) (Nat.add sL t_top)) 65536) with
              | false => mkON (fmulHi r0A_hi (fmulHi t_top r1))
              | true => match mobiusT3AtGe wL wR sL sR gR gR f0L d_f0L invP t_top with
                | (Option.none : Option Nat) => (Option.none : Option Nat)
                | Option.some r2 => mkON (fmulHi r0A_hi (fmulHi t_top (nmax r1 r2)))) = Option.some res at hres
          
          set a0 : ℝ := w / (2 * (1 - w))
          set A := g + a0 * (1 - g); set B := XW + a0 * (1 - XW)
          set f0_val : ℝ := (1 - w) * (1 - s * w) / (1 - 3 / 2 * w) ^ 2
          have ha0_eq : a0 = 1 / (2 * b1) := by dsimp only [a0, w]; rw [hb1_eq]; field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos]
          have ha0_pos : 0 < a0 := by dsimp only [a0]; positivity
          have ha0_lt1 : a0 < 1 := by dsimp only [a0]; rw [div_lt_one (by linarith only [h1w_pos])]; linarith only [hw7]
          have hA_eq : A = (X0 - p + a0 * (1 - X0)) / (1 - p) := by dsimp only [A, g]; field_simp [ne_of_gt h1p_pos]; ring
          have hA_pos : 0 < A := by dsimp only [A]; nlinarith only [hg_pos, hg_lt1, ha0_pos]
          have hB_lt1 : B < 1 := by dsimp only [B]; nlinarith only [hXW_lt1, ha0_lt1]
          have hAB : A < B := by
            have hBA : B - A = ((XW - X0) + p * (1 - XW)) * (1 - a0) / (1 - p) := by
              rw [hA_eq]; dsimp only [B]; field_simp [ne_of_gt h1p_pos]; ring
            have hpos : 0 < B - A := by rw [hBA]; exact div_pos (mul_pos (by nlinarith only [hX0W, hp_pos, hXW_lt1]) (by linarith only [ha0_lt1])) h1p_pos
            linarith only [hpos]
          have hgm_r_pos : 0 < Real.sqrt (A * B) := Real.sqrt_pos.mpr (mul_pos hA_pos (lt_trans hA_pos hAB))
          have hgm_r_lt1 : Real.sqrt (A * B) < 1 := by
            have : A * B < 1 := by nlinarith only [hA_pos, hAB, hB_lt1]
            calc Real.sqrt (A * B) < Real.sqrt 1 := Real.sqrt_lt_sqrt (mul_nonneg (le_of_lt hA_pos) (le_of_lt (lt_trans hA_pos hAB))) this
              _ = 1 := Real.sqrt_one
          have hPhi_pos : 0 < Phi0 (Real.sqrt (A * B)) := (Phi0_pos Phi0 hPhi0) hgm_r_pos hgm_r_lt1
          have hf0_pos : 0 < f0_val := by
            dsimp only [f0_val]; have : 0 < 1 - s * w := by rw [← hps_eq]; exact h1p_pos
            have : 0 < 1 - 3 / 2 * w := by linarith only [hw7]
            positivity
          
          have hwL_le65 : wL ≤ 65536 := by
            have : toR wL ≤ 1 := by linarith only [hwL, hw7]
            simp only [htoR] at this; exact_mod_cast (show (wL : ℝ) ≤ 65536 by linarith only [this])
          have hgL_le65 : gL ≤ 65536 := by omega
          have ha0L_le : toR a0L ≤ a0 := by
            dsimp only [a0L, a0]
            have hdiv : toR (Nat.div (fdivLo wL (Nat.sub 65536 wL)) 2) ≤ toR (fdivLo wL (Nat.sub 65536 wL)) / 2 := by
              have : 2 * Nat.div (fdivLo wL (Nat.sub 65536 wL)) 2 ≤ fdivLo wL (Nat.sub 65536 wL) := by rw [nat_div_eq]; omega
              have h' : 2 * (Nat.div (fdivLo wL (Nat.sub 65536 wL)) 2 : ℝ) ≤ (fdivLo wL (Nat.sub 65536 wL) : ℝ) := by exact_mod_cast this
              simp only [htoR]; linarith only [h']
            have hfd : toR (fdivLo wL (Nat.sub 65536 wL)) ≤ w / (1 - w) :=
              (fdivLo_sound S hS toR htoR fdivLo hfdivLo) hwL h1w_pos (by rw [(toR_sub_eq toR htoR) hwL_le65, show toR 65536 = 1 by norm_num [htoR]]; linarith only [hwL])
            linarith only [hdiv, hfd, show w / (1 - w) / 2 = w / (2 * (1 - w)) by rw [div_div, mul_comm]]
          have hA0_le : toR A0_lo ≤ A := by
            dsimp only [A0_lo, A]; rw [(toR_add toR htoR)]
            have h1 := (fmulLo_sound S hS toR htoR fmulLo hfmulLo) (le_of_eq (by rw [(toR_sub_eq toR htoR) hgL_le65, show toR 65536 = 1 by norm_num [htoR]])) ha0L_le
            nlinarith only [h1, hgL, ha0_pos, ha0_lt1]
          have hXW_lo_le : toR XW_lo_box ≤ XW := by
            dsimp only [XW_lo_box]; rw [(toR_add toR htoR), hXW_eq_g]
            have hc : toR (Nat.add (fmulLo sL (Nat.sub 65536 gL)) t_top) ≤ s * (1 - toR gL) + t := by
              rw [(toR_add toR htoR)]; have := (fmulLo_sound S hS toR htoR fmulLo hfmulLo) hsL (le_of_eq (by rw [(toR_sub_eq toR htoR) hgL_le65, show toR 65536 = 1 by norm_num [htoR]])); linarith only [this]
            have hfm := (fmulLo_sound S hS toR htoR fmulLo hfmulLo) hc hwL
            have hinc : toR gL + (s * (1 - toR gL) + t) * w ≤ g + (s * (1 - g) + t) * w := by
              have hdiff : (g + (s * (1 - g) + t) * w) - (toR gL + (s * (1 - toR gL) + t) * w) = (g - toR gL) * (1 - s * w) := by ring
              have : 0 ≤ 1 - s * w := by rw [← hps_eq]; exact le_of_lt h1p_pos
              nlinarith only [hdiff, hgL, this]
            linarith only [hfm, hinc]
          have hXW_lo_le65 : XW_lo_box ≤ 65536 := by
            have : toR XW_lo_box < 1 := lt_of_le_of_lt hXW_lo_le hXW_lt1
            simp only [htoR] at this; exact_mod_cast (show (XW_lo_box : ℝ) ≤ 65536 by linarith only [this])
          have hB0_le : toR B0_lo ≤ B := by
            dsimp only [B0_lo, B]; rw [(toR_add toR htoR)]
            have h1 := (fmulLo_sound S hS toR htoR fmulLo hfmulLo) (le_of_eq (by rw [(toR_sub_eq toR htoR) hXW_lo_le65, show toR 65536 = 1 by norm_num [htoR]])) ha0L_le
            nlinarith only [h1, hXW_lo_le, ha0_pos, ha0_lt1]
          have hgm_le : toR gm_lo ≤ Real.sqrt (A * B) := by
            dsimp only [gm_lo]; rw [(toR_nmin toR htoR nmin hnmin)]; exact le_trans (min_le_right _ _) ((toR_isqrtFast_le letNN hletNN toR htoR isqrtFast hisqrtFast) hA0_le hB0_le)
          have hinvP_le : toR invP ≤ 1 / Phi0 (Real.sqrt (A * B)) := (invPhi0Lo_sound Phi0 hPhi0 S hS letNN hletNN toR htoR nmin hnmin fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi logLoFast hlogLoFast phi0Hi hphi0Hi invPhi0Lo hinvPhi0Lo) hgm_r_pos hgm_r_lt1 hgm_le
          
          have hf0_tan : toR f0L + toR d_f0L * (w - toR wL) ≤ f0_val := by
            have htan := OMA.R_mo_264127_R1_H2_R1_H4_R1.inv_f0_tangent_le ((toR_nonneg toR htoR) wL) hwL hw7 (le_trans (le_of_lt hs_pos) hsR) hsR1
            have hf0_mono : (1 - w) * (1 - toR sR * w) / (1 - 3 / 2 * w) ^ 2 ≤ f0_val := by
              dsimp only [f0_val]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith only [hsR, hw_pos]) (le_of_lt h1w_pos)) (sq_nonneg _)
            have hsRwL_le65 : fmulHi sR wL ≤ 65536 := by
              have h1 : sR ≤ 65536 := by simp only [htoR] at hsR1; exact_mod_cast (show (sR : ℝ) ≤ 65536 by linarith only [hsR1])
              have : sR * wL ≤ 65536 * 65536 := Nat.mul_le_mul h1 hwL_le65
              simp only [hfmulHi, hS]; simp only [nat_div_eq, nat_add_eq, nat_mul_eq]; omega
            have hf0L_le : toR f0L ≤ (1 - toR wL) * (1 - toR sR * toR wL) / (1 - 3 / 2 * toR wL) ^ 2 :=
              (fdivLo_sound S hS toR htoR fdivLo hfdivLo) ((fmulLo_sound S hS toR htoR fmulLo hfmulLo) (le_of_eq (by rw [(toR_sub_eq toR htoR) hwL_le65, show toR 65536 = 1 by norm_num [htoR]]))
                (by rw [(toR_sub_eq toR htoR) hsRwL_le65, show toR 65536 = 1 by norm_num [htoR]]; linarith only [(toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) sR wL]))
                (sq_pos_of_pos hd0_pos) hd0sq_ge
            have hdf0L_le : toR d_f0L ≤ ((2 - toR sR) + (1 / 2 * toR sR - 3 / 2) * toR wL) / (1 - 3 / 2 * toR wL) ^ 3 := by
              have hnum_nn : 0 ≤ (2 - toR sR) + (1 / 2 * toR sR - 3 / 2) * toR wL := by nlinarith only [hsR1, hwL, hw7, (toR_nonneg toR htoR) sR, (toR_nonneg toR htoR) wL]
              have hsR_le131 : sR ≤ 131072 := by simp only [htoR] at hsR1; exact_mod_cast (show (sR : ℝ) ≤ 131072 by linarith only [hsR1])
              have h3s : (3 - toR sR) / 2 ≤ toR (Nat.div (Nat.add (Nat.sub 196608 sR) 1) 2) := by
                have : Nat.sub 196608 sR ≤ 2 * Nat.div (Nat.add (Nat.sub 196608 sR) 1) 2 := by
                  simp only [nat_sub_eq, nat_add_eq, nat_div_eq]; omega
                have h' : (Nat.sub 196608 sR : ℝ) ≤ 2 * (Nat.div (Nat.add (Nat.sub 196608 sR) 1) 2 : ℝ) := by exact_mod_cast this
                have hsub : toR (Nat.sub 196608 sR) = 3 - toR sR := by rw [(toR_sub_eq toR htoR) (by omega), show toR 196608 = 3 by norm_num [htoR]]
                simp only [htoR] at hsub ⊢; linarith only [h', hsub]
              have hnum_le : toR df0n ≤ (2 - toR sR) + (1 / 2 * toR sR - 3 / 2) * toR wL := by
                dsimp only [df0n]
                rcases le_or_gt (fmulHi (Nat.div (Nat.add (Nat.sub 196608 sR) 1) 2) wL) (Nat.sub 131072 sR) with hle | hlt
                · rw [(toR_sub_eq toR htoR) hle, (toR_sub_eq toR htoR) hsR_le131, show toR 131072 = 2 by norm_num [htoR]]
                  have hfm := (fmulHi_sound S hS toR htoR fmulHi hfmulHi) (by linarith only [hsR1]) h3s ((toR_nonneg toR htoR) wL) (le_refl _)
                  linarith only [hfm]
                · rw [nat_sub_eq, Nat.sub_eq_zero_of_le (le_of_lt hlt), (toR_zero toR htoR)]; exact hnum_nn
              dsimp only [d_f0L]; exact (fdivLo_sound S hS toR htoR fdivLo hfdivLo) hnum_le (pow_pos hd0_pos 3) (hdcu ▸ hd0cu_ge)
            have hmul := mul_le_mul_of_nonneg_right hdf0L_le (show 0 ≤ w - toR wL by linarith only [hwL])
            linarith only [hf0L_le, hmul, htan, hf0_mono]
          
          have hT3_step : XW * (1 - ∏ j ∈ Finset.Ico (m + 1) (d - 1),
              (xVDef d j θW * (xVDef d j θ0 - 1)) / (xVDef d j θ0 * (xVDef d j θW - 1))) / p ≤
              t * (XW / (f0_val * (1 / Phi0 (Real.sqrt (A * B))) * Real.sqrt (A * B) + s * w * t / 2)) := by
            have hexp := (OMA.R_mo_264127_R1_H2_R1_H4_R1.one_sub_P1_exp_le xVDef hxVDef) d m θ0 θW hmd (le_trans hθ0W hθW1) hx0_gt1
            dsimp only at hexp
            rw [max_eq_right hθ0W, max_eq_right (by linarith only [hθ0W] : 0 ≤ θW - θ0)] at hexp
            set Su := ∑ j ∈ Finset.Ico (m + 1) (d - 1), ↑(d - 1 - j) * (θW - θ0) / (xVDef d j θW * (xVDef d j θ0 - 1))
            have hSu_nn : 0 ≤ Su := Finset.sum_nonneg fun j hj => by
              simp only [Finset.mem_Ico] at hj
              have hxj0 : 1 < xVDef d j θ0 := by
                have h1 : xVDef d j θ0 - xVDef d m θ0 = ((j : ℝ) - (m : ℝ)) * (1 - θ0) := by simp only [hxVDef]; ring
                have : (m : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (by omega)
                nlinarith only [h1, this, hθ0W, hθW1, hx0_gt1]
              have hxjW : xVDef d j θ0 ≤ xVDef d j θW := by
                simp only [hxVDef]
                have : (j : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
                rw [Nat.cast_sub (by omega : 1 ≤ d)] at this; push_cast at this
                nlinarith only [hθ0W, this]
              have h1 : 0 < xVDef d j θ0 - 1 := by linarith only [hxj0]
              have h2 : 0 < xVDef d j θW := by linarith only [hxj0, hxjW]
              exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hθ0W])) (le_of_lt (mul_pos h2 h1))
            have hSu_le : Su ≤ p * t * Phi0 (Real.sqrt (A * B)) / (f0_val * Real.sqrt (A * B)) := by
              have hθ_eq : θW - θ0 = (D1 / b1) * (w * t) := by
                have h1 : xVDef d m θW - xVDef d m θ0 = b1 * (θW - θ0) := by
                  simp only [hxVDef]
                  have : (b1 : ℝ) = (d : ℝ) - 1 - (m : ℝ) := by
                    dsimp only [b1]; rw [Nat.cast_sub (by omega : m ≤ d - 1), Nat.cast_sub (by omega : 1 ≤ d)]; simp
                  rw [this]; ring
                have h2 : xVDef d m θW - xVDef d m θ0 = D1 * (w * t) := by
                  have hXW_X0' : XW - X0 = w * t := by linarith only [hXW_X0]
                  dsimp only [XW, X0] at hXW_X0'; field_simp [ne_of_gt hD1_pos] at hXW_X0'; linarith only [hXW_X0']
                have h3 : b1 * (θW - θ0) = D1 * (w * t) := by linarith only [h1, h2]
                field_simp [ne_of_gt hb1_pos]; linarith only [h3]
              have hDW_pos : 0 < (XW - X0) + p * (1 - XW) := by nlinarith only [hX0W, hp_pos, hXW_lt1]
              have hint := (OMA.R_mo_264127_R1_H2_R1_H4_R1.B1W_sum_le_int xVDef hxVDef) d m 0 θ0 θW 1 p X0 XW a0 1 hmd hθ0W hθW1 hx0_gt1
                one_pos (le_of_lt hp_pos) hp_lt1 hpX0 hX0W hXW_lt1 (le_refl XW) (fun _ _ => by rw [one_mul])
                (le_of_lt ha0_pos) (by rw [ha0_eq]; dsimp only [b1]; simp)
                (by
                  have hpos : 0 < 1 / (2 * b1) := div_pos one_pos (by linarith only [hb1_pos])
                  dsimp only [b1] at hpos; linarith only [hpos]) (le_refl 1) (le_of_lt ha0_lt1)
              rw [Nat.add_zero, one_mul] at hint
              have heq := OMA.R_mo_264127_R1_H2_R1_H4_R1.B1W_int_eq_hFun_sub (le_of_lt hp_pos) hpX0 hX0W hXW_lt1 hDW_pos (le_of_lt ha0_pos) ha0_lt1
              dsimp only at heq; rw [← hA_eq] at heq
              have hhFun := (OMA.R_mo_264127_R1_H2_R1_H4_R1.hFun_sub_div_le_Phi0_gm hFun hhFun_eq Phi0 hPhi0 FExp hFExp fExp hfExp) hA_pos hAB hB_lt1
              have hint2 : (D1 / b1) ^ 2 * (∑ j ∈ Finset.Ico (m + 1) (d - 1), ↑(d - 1 - j) / (xVDef d j θW * (xVDef d j θ0 - 1))) ≤
                  (1 - a0) ^ 2 / (1 - p) * (Phi0 (Real.sqrt (A * B)) / Real.sqrt (A * B)) := by
                have heq' : (∫ s in a0..1, (1 - s) / ((XW + s * (1 - XW)) * (X0 - p + s * (1 - X0)))) =
                    (1 - a0) ^ 2 / (1 - p) * ((hFun A - hFun B) / (B - A)) := by simpa only [hhFun_eq] using heq
                rw [heq'] at hint; exact le_trans hint (mul_le_mul_of_nonneg_left hhFun (div_nonneg (sq_nonneg _) (le_of_lt h1p_pos)))
              have hSu_fac : Su = (b1 / D1) * (w * t) * ((D1 / b1) ^ 2 * ∑ j ∈ Finset.Ico (m + 1) (d - 1), ↑(d - 1 - j) / (xVDef d j θW * (xVDef d j θ0 - 1))) := by
                dsimp only [Su]; rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
                rw [hθ_eq]; field_simp [ne_of_gt hb1_pos, ne_of_gt hD1_pos]
              rw [hSu_fac]
              have hcoef_id : (b1 / D1) * (w * t) * ((1 - a0) ^ 2 / (1 - p) * (Phi0 (Real.sqrt (A * B)) / Real.sqrt (A * B))) =
                  p * t * Phi0 (Real.sqrt (A * B)) / (f0_val * Real.sqrt (A * B)) := by
                have h1a : 1 - a0 = (1 - 3 / 2 * w) / (1 - w) := by dsimp only [a0]; field_simp [ne_of_gt h1w_pos]; ring
                have hb1w : b1 * w = 1 - w := by rw [hb1_eq]; dsimp only [w]; field_simp [ne_of_gt hb_pos]
                dsimp only [f0_val]; rw [h1a, ← hps_eq, show (b1 / D1) * (w * t) = (b1 * w) * (p * t) by dsimp only [p]; ring, hb1w]
                have h32 : (1 - 3 / 2 * w) ≠ 0 := ne_of_gt (by linarith only [hw7])
                field_simp [ne_of_gt h1w_pos, ne_of_gt h1p_pos, h32, ne_of_gt hgm_r_pos]
              rw [← hcoef_id]
              exact mul_le_mul_of_nonneg_left hint2 (by positivity)
            set U := p * t * Phi0 (Real.sqrt (A * B)) / (f0_val * Real.sqrt (A * B))
            have hU_pos : 0 < U := by dsimp only [U]; positivity
            have hpade : 1 - Real.exp (-Su) ≤ U / (1 + U / 2) := by
              have h1 := OMA.R_mo_264127_R1_H2_R1_H4_R1.one_sub_exp_neg_le_pade hSu_nn
              have h2 : Su / (1 + Su / 2) ≤ U / (1 + U / 2) := by
                rw [div_le_div_iff₀ (by linarith only [hSu_nn]) (by linarith only [hU_pos])]; nlinarith only [hSu_le]
              exact le_trans h1 h2
            have hXW_pos : 0 < XW := lt_of_lt_of_le (lt_trans hp_pos hpX0) hX0W
            have h1 : XW * (1 - ∏ j ∈ Finset.Ico (m + 1) (d - 1), (xVDef d j θW * (xVDef d j θ0 - 1)) / (xVDef d j θ0 * (xVDef d j θW - 1))) / p ≤
                XW * (U / (1 + U / 2)) / p :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_trans hexp hpade) (le_of_lt hXW_pos)) (le_of_lt hp_pos)
            have hid : XW * (U / (1 + U / 2)) / p = t * (XW / (f0_val * (1 / Phi0 (Real.sqrt (A * B))) * Real.sqrt (A * B) + s * w * t / 2)) := by
              dsimp only [U]; rw [← hps_eq]
              have hd1 : 0 < 1 + p * t * Phi0 (Real.sqrt (A * B)) / (f0_val * Real.sqrt (A * B)) / 2 := by positivity
              have hd2 : 0 < f0_val * (1 / Phi0 (Real.sqrt (A * B))) * Real.sqrt (A * B) + p * t / 2 := by positivity
              field_simp [ne_of_gt hp_pos, ne_of_gt hf0_pos, ne_of_gt hgm_r_pos, ne_of_gt hPhi_pos, ne_of_gt hd1, ne_of_gt hd2]
            linarith only [h1, hid]
          
          have hge_reduce : ∀ (g_eN : Nat) (r_e : Nat), toR g_eN ≤ toR gR →
              (g_eN = gL ∨ g_eN = gR) →
              (XW / Real.sqrt (A * B) ≤
                (toR g_eN + (s * (1 - toR g_eN) + t) * w) /
                Real.sqrt ((toR g_eN + a0 * (1 - toR g_eN)) * ((toR g_eN + (s * (1 - toR g_eN) + t) * w) + a0 * (1 - (toR g_eN + (s * (1 - toR g_eN) + t) * w))))) →
              mobiusT3AtGe wL wR sL sR g_eN gR f0L d_f0L invP t_top = Option.some r_e →
              XW / (f0_val * (1 / Phi0 (Real.sqrt (A * B))) * Real.sqrt (A * B) + s * w * t / 2) ≤ toR r_e := fun g_eN r_e hgeR _ hratio hge_res => by
            set g_e := toR g_eN
            set XW_ge := g_e + (s * (1 - g_e) + t) * w
            set A_ge := g_e + a0 * (1 - g_e); set B_ge := XW_ge + a0 * (1 - XW_ge)
            have hXW_pos : 0 < XW := lt_of_lt_of_le (lt_trans hp_pos hpX0) hX0W
            have hXW_ge_pos : 0 < XW_ge := by
              dsimp only [XW_ge]; have hg_nn : 0 ≤ g_e := (toR_nonneg toR htoR) g_eN
              have hs_nn : 0 ≤ s * (1 - g_e) := mul_nonneg (le_of_lt hs_pos) (by linarith only [hgeR, hgR_lt1])
              nlinarith only [ht_pos, hw_pos, hg_nn, hs_nn]
            have hA_ge_pos : 0 < A_ge := by dsimp only [A_ge]; have := (toR_nonneg toR htoR) g_eN; nlinarith only [this, ha0_pos, hgeR, hgR_lt1]
            have hB_ge_pos' : 0 < B_ge := by
              have : B_ge = XW_ge * (1 - a0) + a0 := by dsimp only [B_ge]; ring
              rw [this]; nlinarith only [hXW_ge_pos, ha0_pos, ha0_lt1]
            have hsq_ge_pos : 0 < Real.sqrt (A_ge * B_ge) := Real.sqrt_pos.mpr (mul_pos hA_ge_pos hB_ge_pos')
            have hstep_rat : Real.sqrt (A_ge * B_ge) / XW_ge ≤ Real.sqrt (A * B) / XW := by
              rw [div_le_div_iff₀ hXW_ge_pos hXW_pos]
              have := (div_le_div_iff₀ hgm_r_pos hsq_ge_pos).mp hratio
              linarith only [this]
            have hstep_inv : XW / (f0_val * (1 / Phi0 (Real.sqrt (A * B))) * Real.sqrt (A * B) + s * w * t / 2) ≤
                XW_ge / (f0_val * (1 / Phi0 (Real.sqrt (A * B))) * Real.sqrt (A_ge * B_ge) + (s * w * t / 2) * (XW_ge / XW)) := by
              have hd1 : 0 < f0_val * (1 / Phi0 (Real.sqrt (A * B))) * Real.sqrt (A * B) + s * w * t / 2 := by positivity
              have hd2 : 0 < f0_val * (1 / Phi0 (Real.sqrt (A * B))) * Real.sqrt (A_ge * B_ge) + (s * w * t / 2) * (XW_ge / XW) := by positivity
              rw [div_le_div_iff₀ hd1 hd2]
              have hmul : Real.sqrt (A_ge * B_ge) * XW ≤ Real.sqrt (A * B) * XW_ge := by
                have := (div_le_div_iff₀ hXW_ge_pos hXW_pos).mp hstep_rat; linarith only [this]
              have h1 : f0_val * (1 / Phi0 (Real.sqrt (A * B))) * (Real.sqrt (A_ge * B_ge) * XW) ≤
                  f0_val * (1 / Phi0 (Real.sqrt (A * B))) * (Real.sqrt (A * B) * XW_ge) :=
                mul_le_mul_of_nonneg_left hmul (by positivity)
              have h2 : XW * (s * w * t / 2 * (XW_ge / XW)) = XW_ge * (s * w * t / 2) := by
                calc XW * (s * w * t / 2 * (XW_ge / XW)) = s * w * t / 2 * (XW_ge / XW * XW) := by ring
                  _ = XW_ge * (s * w * t / 2) := by rw [div_mul_cancel₀ _ (ne_of_gt hXW_pos)]; ring
              linarith only [h1, h2]
            have hmb := (mobiusT3AtGe_sound S hS letNN hletNN toR htoR nmin hnmin nmax hnmax band hband bor hbor ngt hngt mkON hmkON fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi isqrtFast hisqrtFast mobiusT3AtGe hmobiusT3AtGe) hw_pos hwL hwR hwR3 (le_of_lt hs_pos) hsL hsR hsR1 ht_pos rfl
              (le_of_lt hg_pos) hgR hgR_lt1 rfl hgeR (div_pos one_pos hPhi_pos) hinvP_le hf0_tan hge_res
            dsimp only at hmb; rw [← hXW_eq_g] at hmb
            exact le_trans hstep_inv hmb
          
          have hA_rew : ∀ x : ℝ, x + a0 * (1 - x) = a0 + (1 - a0) * x := fun x => by ring
          have hXW_rew : ∀ x : ℝ, x + (s * (1 - x) + t) * w = (s + t) * w + (1 - s * w) * x := fun x => by ring
          have hX'0 : 0 < 1 - s * w := by rw [← hps_eq]; exact h1p_pos
          have hX'1 : 1 - s * w ≤ 1 := by nlinarith only [hs_pos, hw_pos]
          cases hr1 : mobiusT3AtGe wL wR sL sR gL gR f0L d_f0L invP t_top with
          | none => rw [hr1] at hres; cases hres
          | some r1 =>
            rw [hr1] at hres; dsimp only at hres
            have hfin_r : ∀ R : Nat, XW / (f0_val * (1 / Phi0 (Real.sqrt (A * B))) * Real.sqrt (A * B) + s * w * t / 2) ≤ toR R →
                r0A * (XW * (1 - ∏ j ∈ Finset.Ico (m + 1) (d - 1),
                  (xVDef d j θW * (xVDef d j θ0 - 1)) / (xVDef d j θ0 * (xVDef d j θW - 1))) / p) ≤ toR (fmulHi r0A_hi (fmulHi t_top R)) := fun R hR => by
              have h1 := mul_le_mul_of_nonneg_left hR (le_of_lt ht_pos)
              have h2 := le_trans hT3_step (le_trans h1 ((fmulHi_sound S hS toR htoR fmulHi hfmulHi) (le_of_lt ht_pos) (show t ≤ toR t_top from le_refl _) ((toR_nonneg toR htoR) R) (le_refl (toR R))))
              have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hr0A_pos)
              exact le_trans h3 ((fmulHi_sound S hS toR htoR fmulHi hfmulHi) (le_of_lt hr0A_pos) hr0A_hi ((toR_nonneg toR htoR) (fmulHi t_top R)) (le_refl (toR (fmulHi t_top R))))
            cases hbr : band (ngt gR gL) (nlt (fmulLo (Nat.sub 65536 (Nat.div (Nat.add (Nat.mul 3 wR) 1) 2)) (Nat.add sL t_top)) 65536)
            · rw [hbr] at hres; dsimp only at hres; rw [(mkON_eq mkON hmkON)] at hres; injection hres with h'; subst h'
              refine hfin_r r1 (hge_reduce gL r1 ((toR_mono toR htoR) hgL_le_gR) (Or.inl rfl) ?_ hr1)
              
              rcases eq_or_lt_of_le hgL_le_gR with hge | hglt
              · have hgeq : g = toR gL := le_antisymm (by rw [hge]; exact hgR) hgL
                dsimp only [A, B]; rw [hXW_eq_g, hgeq]
              · have hcond_b : nlt (fmulLo (Nat.sub 65536 (Nat.div (Nat.add (Nat.mul 3 wR) 1) 2)) (Nat.add sL t_top)) 65536 = false := by
                  have hgt_t : ngt gR gL = true := (ngt_eq_true ngt hngt).mpr hglt
                  rw [hgt_t, hband] at hbr; exact hbr
                have hge65 : 65536 ≤ fmulLo (Nat.sub 65536 (Nat.div (Nat.add (Nat.mul 3 wR) 1) 2)) (Nat.add sL t_top) := (nlt_eq_false nlt hnlt).mp hcond_b
                have hprod_ge1 : 1 ≤ (1 - 3 / 2 * w) * (s + t) := by
                  have h1 : (1 : ℝ) ≤ toR (fmulLo (Nat.sub 65536 (Nat.div (Nat.add (Nat.mul 3 wR) 1) 2)) (Nat.add sL t_top)) := by
                    rw [← show toR 65536 = 1 by norm_num [htoR]]; exact (toR_mono toR htoR) hge65
                  have h2 : toR (Nat.sub 65536 (Nat.div (Nat.add (Nat.mul 3 wR) 1) 2)) ≤ 1 - 3 / 2 * w := by
                    have h32 : Nat.div (Nat.add (Nat.mul 3 wR) 1) 2 ≤ 65536 := by
                      have h3w := hwR3_lt65; simp only [nat_div_eq, nat_add_eq, nat_mul_eq] at h3w ⊢; omega
                    have hceil : 3 / 2 * toR wR ≤ toR (Nat.div (Nat.add (Nat.mul 3 wR) 1) 2) := by
                      have : Nat.mul 3 wR ≤ 2 * Nat.div (Nat.add (Nat.mul 3 wR) 1) 2 := by
                        simp only [nat_div_eq, nat_add_eq, nat_mul_eq]; omega
                      have h' : (Nat.mul 3 wR : ℝ) ≤ 2 * (Nat.div (Nat.add (Nat.mul 3 wR) 1) 2 : ℝ) := by exact_mod_cast this
                      have h3w : (Nat.mul 3 wR : ℝ) = 3 * (wR : ℝ) := by rw [nat_mul_eq]; push_cast; rfl
                      rw [h3w] at h'; simp only [htoR]; linarith only [h']
                    rw [(toR_sub_eq toR htoR) h32, show toR 65536 = 1 by norm_num [htoR]]; linarith only [hceil, hwR]
                  have h3 : toR (Nat.add sL t_top) ≤ s + t := by rw [(toR_add toR htoR)]; linarith only [hsL]
                  exact le_trans h1 ((fmulLo_sound S hS toR htoR fmulLo hfmulLo) h2 h3)
                have hcond : (1 - s * w) * a0 - (1 - a0) * ((s + t) * w) + a0 ≤ 0 := by
                  have h1a : 1 - a0 = (1 - 3 / 2 * w) / (1 - w) := by dsimp only [a0]; field_simp [ne_of_gt h1w_pos]; ring
                  rw [h1a]; dsimp only [a0]
                  have heq : (1 - s * w) * (w / (2 * (1 - w))) - (1 - 3 / 2 * w) / (1 - w) * ((s + t) * w) + w / (2 * (1 - w)) =
                      w / (1 - w) * (1 - (1 - 3 / 2 * w) * (s + t) - s * w / 2) := by field_simp [ne_of_gt h1w_pos]; ring
                  rw [heq]; exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (le_of_lt hw_pos) (le_of_lt h1w_pos)) (by nlinarith only [hprod_ge1, hs_pos, hw_pos])
                have hm := OMA.R_mo_264127_R1_H2_R1_H4_R1.mobius_g_antitone (A' := 1 - a0) (c := (s + t) * w) ha0_pos (by linarith only [ha0_lt1])
                  (mul_nonneg (add_nonneg (le_of_lt hs_pos) (le_of_lt ht_pos)) (le_of_lt hw_pos)) hX'0 hX'1 ((toR_nonneg toR htoR) gL) hgL hcond
                dsimp only [A, B]; rw [hXW_eq_g]
                simpa only [hA_rew, hXW_rew] using hm
            · rw [hbr] at hres; dsimp only at hres
              cases hr2 : mobiusT3AtGe wL wR sL sR gR gR f0L d_f0L invP t_top with
              | none => rw [hr2] at hres; cases hres
              | some r2 =>
                rw [hr2] at hres; dsimp only at hres; rw [(mkON_eq mkON hmkON)] at hres; injection hres with h'; subst h'
                refine hfin_r (nmax r1 r2) ?_
                have hq := OMA.R_mo_264127_R1_H2_R1_H4_R1.mobius_g_quasiconvex (A' := 1 - a0) (c := (s + t) * w) ha0_pos (by linarith only [ha0_lt1])
                  (mul_nonneg (add_nonneg (le_of_lt hs_pos) (le_of_lt ht_pos)) (le_of_lt hw_pos)) hX'0 hX'1 ((toR_nonneg toR htoR) gL) hgL hgR
                have hq' : XW / Real.sqrt (A * B) ≤
                    max ((toR gL + (s * (1 - toR gL) + t) * w) / Real.sqrt ((toR gL + a0 * (1 - toR gL)) * ((toR gL + (s * (1 - toR gL) + t) * w) + a0 * (1 - (toR gL + (s * (1 - toR gL) + t) * w)))))
                        ((toR gR + (s * (1 - toR gR) + t) * w) / Real.sqrt ((toR gR + a0 * (1 - toR gR)) * ((toR gR + (s * (1 - toR gR) + t) * w) + a0 * (1 - (toR gR + (s * (1 - toR gR) + t) * w))))) := by
                  dsimp only [A, B]; rw [hXW_eq_g]; simpa only [hA_rew, hXW_rew] using hq
                rw [(toR_nmax toR htoR nmax hnmax)]
                rcases le_max_iff.mp hq' with h1 | h2
                · exact le_trans (hge_reduce gL r1 ((toR_mono toR htoR) hgL_le_gR) (Or.inl rfl) h1 hr1) (le_max_left _ _)
                · exact le_trans (hge_reduce gR r2 (le_refl _) (Or.inr rfl) h2 hr2) (le_max_right _ _)
        · rw [hgm] at hres; cases hres
  · rw [hg0] at hres; cases hres
end

section
include toR htoR
lemma toR_sub_eq_zero {a b : Nat} (h : a ≤ b) : toR (Nat.sub a b) = 0 := by
  have h0 : Nat.sub a b = 0 := Nat.sub_eq_zero_of_le h
  rw [h0, (toR_zero toR htoR)]
end

section
include xVDef hxVDef
lemma P1_Rprod_neg_theta (d m : ℕ) (θ0 θW θ : ℝ)
    (hm : 1 ≤ m) (hb5 : m + 5 ≤ d) (hθ0W : θ0 ≤ θW) (hθW1 : θW ≤ 1)
    (hx0_gt1 : 1 < xVDef d m θ0) (hXW_lt1 : xVDef d m θW / ↑(d - 1) < 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hθp : let D1 : ℝ := ↑(d - 1); let b1N : ℕ := d - 1 - m
           ((b1N - 2 : ℕ) : ℝ) / (b1N : ℝ) * (θ * (xVDef d m θW / D1 - xVDef d m θ0 / D1)) ≤ 1 / D1)
    (hlt : let D1 : ℝ := ↑(d - 1); let b : ℝ := ↑(d - m); let w : ℝ := 1 / b
           let X0 := xVDef d m θ0 / D1; let XW := xVDef d m θW / D1
           (1 - X0) / (1 - w) < (XW - X0) / w) :
    let D1 : ℝ := ↑(d - 1); let p : ℝ := 1 / D1; let b : ℝ := ↑(d - m); let w : ℝ := 1 / b
    let b1N : ℕ := d - 1 - m
    let X0 := xVDef d m θ0 / D1; let XW := xVDef d m θW / D1
    let Xk : ℕ → ℝ := fun k => X0 + (k : ℝ) / (b1N : ℝ) * (1 - X0)
    let XWk : ℕ → ℝ := fun k => XW + (k : ℝ) / (b1N : ℝ) * (1 - XW)
    let t_pos : ℝ := (1 - X0) / (1 - w); let t_neg : ℝ := (XW - X0) / w
    let P_top : ℝ := ((Xk 1 - p) + XW) / 2; let Q_top : ℝ := ((1 - X0) + (1 - XW)) / 2
    let S2_val : ℝ := ∑ k ∈ Finset.Ico 1 (b1N - 1), ((k : ℝ) / (b1N : ℝ)) * (1 / (b1N : ℝ)) / (P_top + ((k : ℝ) / (b1N : ℝ)) * Q_top) ^ 2
    let z1 := (1 - θ) * (Xk 1 - p) + θ * (XWk 1 - p)
    let zbm1 := (1 - θ) * (Xk (b1N - 1) - p) + θ * (XWk (b1N - 1) - p)
    let T1n := (1 - 3 * w) * (t_neg - t_pos) / (z1 * zbm1)
    let Rprod := ∏ k ∈ Finset.Ico 1 (b1N - 1), (1 + p * ((Xk (k + 1) - XWk k) / (Xk (k + 1) * (XWk k - p))))
    p * T1n ≤ 1 → 1 + p * ((t_neg * (1 - w) * S2_val) * (1 - p * T1n) - T1n) ≤ Rprod := by
  intro D1 p b w b1N X0 XW Xk XWk t_pos t_neg P_top Q_top S2_val z1 zbm1 T1n Rprod hpT
  have _ := hm
  have _ := hθW1
  have hlt' : t_pos < t_neg := hlt
  have hb_ge5 : (5 : ℝ) ≤ b := by dsimp only [b]; exact_mod_cast (show 5 ≤ d - m by omega)
  have hb_pos : 0 < b := by linarith only [hb_ge5]
  have hb1N_ge4 : 4 ≤ b1N := by omega
  have hb1_pos : (0 : ℝ) < (b1N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD1_pos : 0 < D1 := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := div_pos one_pos hD1_pos
  have hw_pos : 0 < w := div_pos one_pos hb_pos
  have h1w_pos : 0 < 1 - w := by dsimp only [w]; rw [sub_pos, div_lt_one hb_pos]; linarith only [hb_ge5]
  have hpX0 : p < X0 := div_lt_div_of_pos_right hx0_gt1 hD1_pos
  have hX0W : X0 ≤ XW := by
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hD1_pos)
    simp only [hxVDef]; have : (0 : ℝ) ≤ (d : ℝ) - 1 - (m : ℝ) := by
      have : (m : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (show m + 1 ≤ d by omega)
      linarith only [this]
    nlinarith only [hθ0W, this]
  have hX0_lt1 : X0 < 1 := lt_of_le_of_lt hX0W hXW_lt1
  have htn_nn : 0 ≤ t_neg := div_nonneg (by linarith only [hX0W]) (le_of_lt hw_pos)
  have hb1_eq : (b1N : ℝ) = b - 1 := by
    have h : b1N + 1 = d - m := by omega
    have h' : (b1N : ℝ) + 1 = b := by dsimp only [b]; exact_mod_cast h
    linarith only [h']
  have h1w_eq : 1 - w = (b1N : ℝ) / b := by dsimp only [w]; rw [hb1_eq]; field_simp [ne_of_gt hb_pos]
  have hb1m2_eq : ((b1N - 2 : ℕ) : ℝ) * w = 1 - 3 * w := by
    have h1 : ((b1N - 2 : ℕ) : ℝ) = b - 3 := by
      have h : (b1N - 2) + 3 = d - m := by omega
      have h' : ((b1N - 2 : ℕ) : ℝ) + 3 = b := by dsimp only [b]; exact_mod_cast h
      linarith only [h']
    dsimp only [w]; rw [h1]; field_simp [ne_of_gt hb_pos]
  have hden_pos : ∀ k : ℕ, 0 < Xk (k + 1) * (XWk k - p) := fun k => by
    have h1 : 0 < Xk (k + 1) := by dsimp only [Xk]; have : 0 ≤ ((k + 1 : ℕ) : ℝ) / (b1N : ℝ) * (1 - X0) := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hb1_pos)) (by linarith only [hX0_lt1]); linarith only [hp_pos, hpX0, this]
    have h2 : 0 < XWk k - p := by dsimp only [XWk]; have : 0 ≤ (k : ℝ) / (b1N : ℝ) * (1 - XW) := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hb1_pos)) (by linarith only [hXW_lt1]); linarith only [hpX0, hX0W, this]
    exact mul_pos h1 h2
  have hnum_id : ∀ k : ℕ, Xk (k + 1) - XWk k = ((k : ℝ) / (b1N : ℝ)) * (w * t_neg) - w * (t_neg - t_pos) := fun k => by
    dsimp only [Xk, XWk, t_neg, t_pos]
    rw [h1w_eq]; dsimp only [w]; push_cast
    field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos]
    ring
  set u : ℕ → ℝ := fun k => ((k : ℝ) / (b1N : ℝ)) * (w * t_neg) / (Xk (k + 1) * (XWk k - p))
  set v : ℕ → ℝ := fun k => w * (t_neg - t_pos) / (Xk (k + 1) * (XWk k - p))
  have hu_nn : ∀ k ∈ Finset.Ico 1 (b1N - 1), 0 ≤ u k := fun k _ =>
    div_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg k) (le_of_lt hb1_pos)) (mul_nonneg (le_of_lt hw_pos) htn_nn)) (le_of_lt (hden_pos k))
  have hv_nn : ∀ k ∈ Finset.Ico 1 (b1N - 1), 0 ≤ v k := fun k _ =>
    div_nonneg (mul_nonneg (le_of_lt hw_pos) (by linarith only [hlt'])) (le_of_lt (hden_pos k))
  have htel2 : ∑ k ∈ Finset.Ico 1 (b1N - 1), (1 : ℝ) / (Xk (k + 1) * (XWk k - p)) ≤
      ((b1N - 2 : ℕ) : ℝ) / (z1 * zbm1) :=
    (OMA.R_mo_264127_R1_H2_R1_H4_R1.P1_neg_tel_theta b1N hb1N_ge4 hp_pos hpX0 hX0W hXW_lt1 hθ0 hθ1 hθp).2.2
  have hv_sum : ∑ k ∈ Finset.Ico 1 (b1N - 1), v k ≤ T1n := by
    have h1 : ∑ k ∈ Finset.Ico 1 (b1N - 1), v k = (w * (t_neg - t_pos)) * ∑ k ∈ Finset.Ico 1 (b1N - 1), 1 / (Xk (k + 1) * (XWk k - p)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by dsimp only [v]; ring
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left htel2 (mul_nonneg (le_of_lt hw_pos) (sub_nonneg.mpr (le_of_lt hlt')))
    have heq : w * (t_neg - t_pos) * (((b1N - 2 : ℕ) : ℝ) / (z1 * zbm1)) = T1n := by
      dsimp only [T1n]; rw [← hb1m2_eq]; ring
    linarith only [h2, heq]
  
  have hu_sum : t_neg * (1 - w) * S2_val ≤ ∑ k ∈ Finset.Ico 1 (b1N - 1), u k := by
    dsimp only [S2_val]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hden_le : Xk (k + 1) * (XWk k - p) ≤ (P_top + ((k : ℝ) / (b1N : ℝ)) * Q_top) ^ 2 := by
      have ham : Xk (k + 1) * (XWk k - p) ≤ ((Xk (k + 1) + (XWk k - p)) / 2) ^ 2 := by nlinarith only [sq_nonneg (Xk (k + 1) - (XWk k - p))]
      have hmid : (Xk (k + 1) + (XWk k - p)) / 2 ≤ P_top + ((k : ℝ) / (b1N : ℝ)) * Q_top := by
        dsimp only [Xk, XWk, P_top, Q_top]; push_cast
        have h1 : (X0 + ((k : ℝ) + 1) / (b1N : ℝ) * (1 - X0) + (XW + (k : ℝ) / (b1N : ℝ) * (1 - XW) - p)) / 2 =
            ((X0 + 1 / (b1N : ℝ) * (1 - X0) - p + XW) / 2) + ((k : ℝ) / (b1N : ℝ)) * (((1 - X0) + (1 - XW)) / 2) := by ring
        linarith only [h1]
      have hmid_nn : 0 ≤ (Xk (k + 1) + (XWk k - p)) / 2 := by
        have ha : 0 < Xk (k + 1) := by dsimp only [Xk]; have : 0 ≤ ((k + 1 : ℕ) : ℝ) / (b1N : ℝ) * (1 - X0) := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hb1_pos)) (by linarith only [hX0_lt1]); linarith only [hp_pos, hpX0, this]
        have hb : 0 < XWk k - p := by dsimp only [XWk]; have : 0 ≤ (k : ℝ) / (b1N : ℝ) * (1 - XW) := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hb1_pos)) (by linarith only [hXW_lt1]); linarith only [hpX0, hX0W, this]
        linarith only [ha, hb]
      exact le_trans ham (by nlinarith only [hmid, hmid_nn])
    have hrew : t_neg * (1 - w) * ((k : ℝ) / (b1N : ℝ) * (1 / (b1N : ℝ)) / (P_top + (k : ℝ) / (b1N : ℝ) * Q_top) ^ 2) =
        ((k : ℝ) / (b1N : ℝ)) * (w * t_neg) / (P_top + (k : ℝ) / (b1N : ℝ) * Q_top) ^ 2 := by
      have : (1 - w) * (1 / (b1N : ℝ)) = w := by rw [h1w_eq]; dsimp only [w]; field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos]
      calc t_neg * (1 - w) * ((k : ℝ) / (b1N : ℝ) * (1 / (b1N : ℝ)) / (P_top + (k : ℝ) / (b1N : ℝ) * Q_top) ^ 2)
          = ((k : ℝ) / (b1N : ℝ)) * (((1 - w) * (1 / (b1N : ℝ))) * t_neg) / (P_top + (k : ℝ) / (b1N : ℝ) * Q_top) ^ 2 := by ring
        _ = _ := by rw [this]
    rw [hrew]; dsimp only [u]
    exact div_le_div_of_nonneg_left (mul_nonneg (div_nonneg (Nat.cast_nonneg k) (le_of_lt hb1_pos)) (mul_nonneg (le_of_lt hw_pos) htn_nn)) (hden_pos k) hden_le
  have hps := OMA.R_mo_264127_R1_H2_R1_H4_R1.P1_prod_split_bound (Finset.Ico 1 (b1N - 1)) p (le_of_lt hp_pos) u v hu_nn hv_nn
    (le_trans (mul_le_mul_of_nonneg_left hv_sum (le_of_lt hp_pos)) hpT)
  have hR_eq : ∏ k ∈ Finset.Ico 1 (b1N - 1), (1 + p * (u k - v k)) = Rprod := by
    dsimp only [Rprod]; refine Finset.prod_congr rfl fun k _ => ?_; dsimp only [u, v]; rw [hnum_id k]; ring
  rw [hR_eq] at hps
  have hS2_nn : 0 ≤ t_neg * (1 - w) * S2_val := mul_nonneg (mul_nonneg htn_nn (le_of_lt h1w_pos))
    (Finset.sum_nonneg fun k _ => div_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg k) (le_of_lt hb1_pos)) (div_nonneg zero_le_one (le_of_lt hb1_pos))) (sq_nonneg _))
  have h1pT_nn : 0 ≤ 1 - p * T1n := by linarith only [hpT]
  have h1pT_le : 1 - p * T1n ≤ 1 - p * ∑ k ∈ Finset.Ico 1 (b1N - 1), v k := by
    have := mul_le_mul_of_nonneg_left hv_sum (le_of_lt hp_pos); linarith only [this]
  have hcomb : (t_neg * (1 - w) * S2_val) * (1 - p * T1n) - T1n ≤
      (∑ k ∈ Finset.Ico 1 (b1N - 1), u k) * (1 - p * ∑ k ∈ Finset.Ico 1 (b1N - 1), v k) - ∑ k ∈ Finset.Ico 1 (b1N - 1), v k := by
    have hmul := mul_le_mul hu_sum h1pT_le h1pT_nn (le_trans hS2_nn hu_sum)
    linarith only [hmul, hv_sum]
  have hsc := mul_le_mul_of_nonneg_left hcomb (le_of_lt hp_pos)
  linarith only [hps, hsc]
end

section
include xVDef hxVDef S hS toR htoR nmin hnmin nmax hnmax band nlt hnlt ngt hngt mkON hmkON fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi rprodT3NegE hrprodT3NegE
lemma rprodT3NegE_sound (d m : ℕ) (θ0 θW : ℝ)
    (hm : 1 ≤ m) (hb5 : m + 5 ≤ d) (hθ0W : θ0 ≤ θW) (hθW1 : θW ≤ 1)
    (hx0_gt1 : 1 < xVDef d m θ0) (hXW_lt1 : xVDef d m θW / ↑(d - 1) < 1)
    {pL pR wL wR r_w_lo c_lo XW_lo dXW_hi X1_gap_lo Xbm1_gap_lo t_top t_pos_lo t_pos_hi K_T1_lo base_S2 E_lo : Nat}
    (hpL : toR pL ≤ 1 / ((d - 1 : ℕ) : ℝ)) (hpR : 1 / ((d - 1 : ℕ) : ℝ) ≤ toR pR) (hpR1 : toR pR ≤ 1)
    (hwL : toR wL ≤ 1 / ((d - m : ℕ) : ℝ)) (hwR : 1 / ((d - m : ℕ) : ℝ) ≤ toR wR) (hwR3 : 3 * toR wR < 1)
    (hrwL : toR r_w_lo ≤ 1 / ((d - 1 - m : ℕ) : ℝ)) (hrwL1 : toR r_w_lo ≤ 1)
    (hcL : toR c_lo ≤ ((d - 1 - m - 1 : ℕ) : ℝ) / ((d - 1 - m : ℕ) : ℝ)) (hcL1 : toR c_lo ≤ 1)
    (hXWL : toR XW_lo ≤ xVDef d m θW / ↑(d - 1))
    (hdXW : xVDef d m θW / ↑(d - 1) - xVDef d m θ0 / ↑(d - 1) ≤ toR dXW_hi)
    (hX1g : toR X1_gap_lo ≤ xVDef d m θ0 / ↑(d - 1) + 1 / ((d - 1 - m : ℕ) : ℝ) * (1 - xVDef d m θ0 / ↑(d - 1)) - 1 / ↑(d - 1))
    (hXbg : toR Xbm1_gap_lo ≤ xVDef d m θ0 / ↑(d - 1) + ((d - 1 - m - 1 : ℕ) : ℝ) / ((d - 1 - m : ℕ) : ℝ) * (1 - xVDef d m θ0 / ↑(d - 1)) - 1 / ↑(d - 1))
    (ht_eq : ((d - m : ℕ) : ℝ) * (xVDef d m θW / ↑(d - 1) - xVDef d m θ0 / ↑(d - 1)) = toR t_top)
    (ht_le1 : toR t_top ≤ 1)
    (htposL : toR t_pos_lo ≤ (1 - xVDef d m θ0 / ↑(d - 1)) / (1 - 1 / ((d - m : ℕ) : ℝ)))
    (htposR : (1 - xVDef d m θ0 / ↑(d - 1)) / (1 - 1 / ((d - m : ℕ) : ℝ)) ≤ toR t_pos_hi)
    (hKT1 : let D1 : ℝ := ↑(d - 1); let p : ℝ := 1 / D1; let b : ℝ := ↑(d - m); let w : ℝ := 1 / b
            let b1N : ℕ := d - 1 - m; let X0 := xVDef d m θ0 / D1; let XW := xVDef d m θW / D1
            let X1 := X0 + (1 : ℝ) / (b1N : ℝ) * (1 - X0)
            let P_top := ((X1 - p) + XW) / 2; let Q_top := ((1 - X0) + (1 - XW)) / 2
            let L1 := P_top + (1 : ℝ) / (b1N : ℝ) * Q_top; let L2 := P_top + ((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ) * Q_top
            toR K_T1_lo ≤ (1 - 3 * w) / (L1 * L2))
    (hS2 : let D1 : ℝ := ↑(d - 1); let p : ℝ := 1 / D1; let b : ℝ := ↑(d - m); let w : ℝ := 1 / b
           let b1N : ℕ := d - 1 - m; let X0 := xVDef d m θ0 / D1; let XW := xVDef d m θW / D1
           let X1 := X0 + (1 : ℝ) / (b1N : ℝ) * (1 - X0)
           let P_top := ((X1 - p) + XW) / 2; let Q_top := ((1 - X0) + (1 - XW)) / 2
           let S2_val := ∑ k ∈ Finset.Ico 1 (b1N - 1), ((k : ℝ) / (b1N : ℝ)) * (1 / (b1N : ℝ)) / (P_top + ((k : ℝ) / (b1N : ℝ)) * Q_top) ^ 2
           toR base_S2 ≤ toR t_top * (1 - w) * S2_val)
    (hres : rprodT3NegE pL pR wL wR r_w_lo c_lo XW_lo dXW_hi X1_gap_lo Xbm1_gap_lo t_top t_pos_lo t_pos_hi K_T1_lo base_S2 = Option.some E_lo) :
    let D1 : ℝ := ↑(d - 1); let p : ℝ := 1 / D1; let b1N : ℕ := d - 1 - m
    let X0 := xVDef d m θ0 / D1; let XW := xVDef d m θW / D1
    let Xk : ℕ → ℝ := fun k => X0 + (k : ℝ) / (b1N : ℝ) * (1 - X0)
    let XWk : ℕ → ℝ := fun k => XW + (k : ℝ) / (b1N : ℝ) * (1 - XW)
    1 + p * toR E_lo ≤ ∏ k ∈ Finset.Ico 1 (b1N - 1), (1 + p * ((Xk (k + 1) - XWk k) / (Xk (k + 1) * (XWk k - p)))) := by
  intro D1 p b1N X0 XW Xk XWk
  set b : ℝ := ↑(d - m); set w : ℝ := 1 / b
  set t_pos : ℝ := (1 - X0) / (1 - w); set t_neg : ℝ := (XW - X0) / w
  have hb_pos : 0 < b := Nat.cast_pos.mpr (by omega)
  have hb1_pos : (0 : ℝ) < (b1N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD1_pos : 0 < D1 := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := div_pos one_pos hD1_pos
  have hw_pos : 0 < w := div_pos one_pos hb_pos
  have h1w_pos : 0 < 1 - w := by linarith only [hwR, hwR3]
  have htn_eq : t_neg = toR t_top := by
    dsimp only [t_neg, w, XW, X0, D1]; rw [← ht_eq]; field_simp [ne_of_gt hb_pos]
  have hX0W : X0 ≤ XW := by
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hD1_pos)
    simp only [hxVDef]; have : (0 : ℝ) ≤ (d : ℝ) - 1 - (m : ℝ) := by
      have : (m : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (show m + 1 ≤ d by omega)
      linarith only [this]
    nlinarith only [hθ0W, this]
  have hX0_lt1 : X0 < 1 := lt_of_le_of_lt hX0W hXW_lt1
  have hXk1_eq : Xk 1 = X0 + (1 : ℝ) / (b1N : ℝ) * (1 - X0) := by dsimp only [Xk]; rw [Nat.cast_one]
  set P_top : ℝ := ((Xk 1 - p) + XW) / 2
  set Q_top : ℝ := ((1 - X0) + (1 - XW)) / 2
  set L1 : ℝ := P_top + (1 : ℝ) / (b1N : ℝ) * Q_top
  set L2 : ℝ := P_top + ((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ) * Q_top
  set K_T1 : ℝ := (1 - 3 * w) / (L1 * L2)
  set S2_val : ℝ := ∑ k ∈ Finset.Ico 1 (b1N - 1), ((k : ℝ) / (b1N : ℝ)) * (1 / (b1N : ℝ)) / (P_top + ((k : ℝ) / (b1N : ℝ)) * Q_top) ^ 2
  set Rprod : ℝ := ∏ k ∈ Finset.Ico 1 (b1N - 1), (1 + p * ((Xk (k + 1) - XWk k) / (Xk (k + 1) * (XWk k - p))))
  have hKT1' : toR K_T1_lo ≤ K_T1 := by
    dsimp only [K_T1, L1, L2, P_top, Q_top]; rw [hXk1_eq]; exact hKT1
  have hS2' : toR base_S2 ≤ toR t_top * (1 - w) * S2_val := by
    dsimp only [S2_val, P_top, Q_top]; rw [hXk1_eq]; exact hS2
  have hX1g' : toR X1_gap_lo ≤ Xk 1 - p := by rw [hXk1_eq]; exact hX1g
  have hXbg' : toR Xbm1_gap_lo ≤ Xk (b1N - 1) - p := hXbg
  have hPR1 : t_neg ≤ t_pos → 1 + p * ((t_pos - t_neg) * K_T1 + t_neg * (1 - w) * S2_val) ≤ Rprod :=
    ((OMA.R_mo_264127_R1_H2_R1_H4_R1.P1_Rprod_bound xVDef hxVDef) d m θ0 θW hm hb5 hθ0W hθW1 hx0_gt1 hX0_lt1).1
  have hPR2 : t_pos < t_neg →
      let T1n_dir : ℝ := (1 - 3 * w) * (t_neg - t_pos) / ((Xk 1 - p) * (Xk (b1N - 1) - p))
      p * T1n_dir ≤ 1 → 1 + p * ((t_neg * (1 - w) * S2_val) * (1 - p * T1n_dir) - T1n_dir) ≤ Rprod :=
    ((OMA.R_mo_264127_R1_H2_R1_H4_R1.P1_Rprod_bound xVDef hxVDef) d m θ0 θW hm hb5 hθ0W hθW1 hx0_gt1 hX0_lt1).2.1
  have hPR3 : t_pos < t_neg → t_neg ≤ 1 / (1 - w) →
      let pos_b : ℝ := 1 / (1 - w) - t_neg
      let T1n_sp : ℝ := (1 - 3 * w) / ((1 - 2 * w) * (Xk (b1N - 1) - p))
      p * T1n_sp ≤ 1 → 1 + p * ((pos_b * K_T1 + t_neg * (1 - w) * S2_val) * (1 - p * T1n_sp) - T1n_sp) ≤ Rprod :=
    ((OMA.R_mo_264127_R1_H2_R1_H4_R1.P1_Rprod_bound xVDef hxVDef) d m θ0 θW hm hb5 hθ0W hθW1 hx0_gt1 hX0_lt1).2.2
  
  rw [hrprodT3NegE] at hres
  extract_lets om3wL den_sp T1n_sp pT3 extra_K lhs1 e1_val e1_opt th_den th_lo XW1g XWbg z1_lo zbm1_lo den_dir T1n_dir pT2 lhs2 e2_val at hres
  have hwL3 : 3 * wL ≤ 65536 := by
    have : 3 * toR wL < 1 := by linarith only [hwL, hwR, hwR3]
    simp only [htoR] at this; exact_mod_cast (show ((3 * wL : ℕ) : ℝ) ≤ 65536 by push_cast; linarith only [this])
  have hom3wL : 1 - 3 * w ≤ toR om3wL := by
    dsimp only [om3wL]; rw [(toR_sub_eq toR htoR) (show Nat.mul 3 wL ≤ 65536 from hwL3), (toR_mul_nat toR htoR), show toR 65536 = 1 by norm_num [htoR]]; push_cast; linarith only [hwL]
  have hpX0 : p < X0 := div_lt_div_of_pos_right hx0_gt1 hD1_pos
  have hKT1_nn_val : 0 ≤ K_T1 := by
    dsimp only [K_T1, L1, L2]
    have h13 : 0 ≤ 1 - 3 * w := by linarith only [hwR, hwR3]
    have hP : 0 < P_top := by
      dsimp only [P_top]; rw [hXk1_eq]
      have : 0 ≤ (1 : ℝ) / (b1N : ℝ) * (1 - X0) := mul_nonneg (by positivity) (by linarith only [hX0_lt1])
      linarith only [hpX0, hX0W, hp_pos, this]
    have hQ : 0 < Q_top := by dsimp only [Q_top]; linarith only [hX0_lt1, hXW_lt1]
    exact div_nonneg h13 (by positivity)
  have he1_ok : ∀ e1 : Nat, e1_opt = Option.some e1 → 1 + p * toR e1 ≤ Rprod := fun e1 he1 => by
    dsimp only [e1_opt] at he1
    cases hds : den_sp with
    | zero => rw [hds] at he1; cases he1
    | succ d0 =>
      rw [hds] at he1; simp -zeta -zetaDelta only at he1
      have hden_pos : 0 < den_sp := by rw [hds]; exact Nat.succ_pos d0
      cases hpt : nlt pT3 65536
      · rw [hpt] at he1; cases he1
      · rw [hpt] at he1; simp -zeta -zetaDelta only at he1
        have hpT3_lt : pT3 < 65536 := (nlt_eq_true nlt hnlt).mp hpt
        have hpT3_lt1 : toR pT3 < 1 := by simp only [htoR]; exact (div_lt_one (by norm_num)).mpr (by exact_mod_cast hpT3_lt)
        cases hle1 : Nat.ble T1n_sp lhs1
        · rw [hle1] at he1; cases he1
        · rw [hle1] at he1; simp -zeta -zetaDelta only at he1
          rw [(mkON_eq mkON hmkON)] at he1; injection he1 with h'; rw [← h']; dsimp only [e1_val]
          have hTle1 : T1n_sp ≤ lhs1 := Nat.le_of_ble_eq_true hle1
          rcases le_or_gt t_neg t_pos with hle | hlt
          · have hng : ngt t_top t_pos_hi = false := (ngt_eq_false ngt hngt).mpr (by
              have : toR t_top ≤ toR t_pos_hi := by rw [← htn_eq]; exact le_trans hle htposR
              simp only [htoR] at this; exact_mod_cast (show (t_top : ℝ) ≤ (t_pos_hi : ℝ) by linarith only [this]))
            have hek0 : extra_K = 0 := by dsimp only [extra_K]; rw [hng]
            have he1_le : toR (Nat.sub lhs1 T1n_sp) ≤ toR base_S2 := by
              have h1 : Nat.sub lhs1 T1n_sp ≤ lhs1 := Nat.sub_le _ _
              have h2 : toR lhs1 ≤ toR base_S2 * 1 := by
                dsimp only [lhs1]; rw [hek0, show Nat.add base_S2 0 = base_S2 from Nat.add_zero _]
                exact (fmulLo_sound S hS toR htoR fmulLo hfmulLo) (le_refl _) (by rw [(toR_sub_eq toR htoR) (le_of_lt hpT3_lt), show toR 65536 = 1 by norm_num [htoR]]; linarith only [(toR_nonneg toR htoR) pT3])
              exact le_trans ((toR_mono toR htoR) h1) (by linarith only [h2])
            have h1 := hPR1 hle
            rw [htn_eq] at h1
            have h2 := mul_nonneg (by linarith only [hle, htn_eq] : 0 ≤ t_pos - toR t_top) hKT1_nn_val
            have h3 : toR (Nat.sub lhs1 T1n_sp) ≤ (t_pos - toR t_top) * K_T1 + toR t_top * (1 - w) * S2_val := by
              linarith only [he1_le, hS2', h2]
            linarith only [h1, mul_le_mul_of_nonneg_left h3 (le_of_lt hp_pos)]
          · have htn_le1w : t_neg ≤ 1 / (1 - w) := by
              rw [htn_eq]; exact le_trans ht_le1 ((one_le_div h1w_pos).mpr (by linarith only [hw_pos]))
            have hTsp_le : (1 - 3 * w) / ((1 - 2 * w) * (Xk (b1N - 1) - p)) ≤ toR T1n_sp := by
              have hwR2 : 2 * wR ≤ 65536 := by
                have : 2 * toR wR < 1 := by linarith only [hwR3, (toR_nonneg toR htoR) wR]
                simp only [htoR] at this; exact_mod_cast (show ((2 * wR : ℕ) : ℝ) ≤ 65536 by push_cast; linarith only [this])
              have hden : toR den_sp ≤ (1 - 2 * w) * (Xk (b1N - 1) - p) := by
                have h1 : toR (Nat.sub 65536 (Nat.mul 2 wR)) ≤ 1 - 2 * w := by
                  rw [(toR_sub_eq toR htoR) (show Nat.mul 2 wR ≤ 65536 from hwR2), (toR_mul_nat toR htoR), show toR 65536 = 1 by norm_num [htoR]]; push_cast; linarith only [hwR]
                exact (fmulLo_sound S hS toR htoR fmulLo hfmulLo) h1 hXbg'
              exact (fdivHi_sound S hS toR htoR fdivHi hfdivHi) (by linarith only [hwR, hwR3]) hom3wL hden hden_pos
            have hpT_le : p * ((1 - 3 * w) / ((1 - 2 * w) * (Xk (b1N - 1) - p))) ≤ toR pT3 :=
              (fmulHi_sound S hS toR htoR fmulHi hfmulHi) (le_of_lt hp_pos) hpR (div_nonneg (by linarith only [hwR, hwR3]) (mul_nonneg (by linarith only [hwR, hwR3]) (le_trans ((toR_nonneg toR htoR) _) hXbg'))) hTsp_le
            have hPRsp := hPR3 hlt htn_le1w (le_trans hpT_le (le_of_lt hpT3_lt1))
            have hek_le : toR extra_K ≤ (1 / (1 - w) - t_neg) * K_T1 := by
              dsimp only [extra_K]
              cases ngt t_top t_pos_hi
              · rw [show toR 0 = 0 by norm_num [htoR]]; exact mul_nonneg (by linarith only [htn_le1w]) hKT1_nn_val
              · have hwL1 : wL ≤ 65536 := by omega
                have h1wL_ge : 1 - w ≤ toR (Nat.sub 65536 wL) := by
                  rw [(toR_sub_eq toR htoR) hwL1, show toR 65536 = 1 by norm_num [htoR]]; linarith only [hwL]
                have hfdiv : toR (fdivLo 65536 (Nat.sub 65536 wL)) ≤ 1 / (1 - w) :=
                  (fdivLo_sound S hS toR htoR fdivLo hfdivLo) (by norm_num [htoR]) h1w_pos h1wL_ge
                have hsub : toR (Nat.sub (fdivLo 65536 (Nat.sub 65536 wL)) t_top) ≤ 1 / (1 - w) - t_neg := by
                  rw [htn_eq]; rcases le_or_gt t_top (fdivLo 65536 (Nat.sub 65536 wL)) with h | h
                  · rw [(toR_sub_eq toR htoR) h]; linarith only [hfdiv]
                  · rw [(toR_sub_eq_zero toR htoR) (le_of_lt h)]; linarith only [htn_le1w, htn_eq]
                exact (fmulLo_sound S hS toR htoR fmulLo hfmulLo) hsub hKT1'
            have hsum_le : toR (Nat.add base_S2 extra_K) ≤ (1 / (1 - w) - t_neg) * K_T1 + t_neg * (1 - w) * S2_val := by
              rw [(toR_add toR htoR), htn_eq]; rw [htn_eq] at hek_le; linarith only [hS2', hek_le]
            have h1pT : toR (Nat.sub 65536 pT3) ≤ 1 - p * ((1 - 3 * w) / ((1 - 2 * w) * (Xk (b1N - 1) - p))) := by
              rw [(toR_sub_eq toR htoR) (le_of_lt hpT3_lt), show toR 65536 = 1 by norm_num [htoR]]; linarith only [hpT_le]
            have hmul : toR lhs1 ≤ ((1 / (1 - w) - t_neg) * K_T1 + t_neg * (1 - w) * S2_val) *
                (1 - p * ((1 - 3 * w) / ((1 - 2 * w) * (Xk (b1N - 1) - p)))) := (fmulLo_sound S hS toR htoR fmulLo hfmulLo) hsum_le h1pT
            have hsub' : toR (Nat.sub lhs1 T1n_sp) ≤
                ((1 / (1 - w) - t_neg) * K_T1 + t_neg * (1 - w) * S2_val) *
                (1 - p * ((1 - 3 * w) / ((1 - 2 * w) * (Xk (b1N - 1) - p)))) - (1 - 3 * w) / ((1 - 2 * w) * (Xk (b1N - 1) - p)) := by
              rw [(toR_sub_eq toR htoR) hTle1]; linarith only [hmul, hTsp_le]
            linarith only [hPRsp, mul_le_mul_of_nonneg_left hsub' (le_of_lt hp_pos)]
  
  cases hdd : den_dir with
  | zero => rw [hdd] at hres; simp -zeta -zetaDelta only at hres; exact he1_ok E_lo hres
  | succ d1 =>
    rw [hdd] at hres; simp -zeta -zetaDelta only at hres
    have hdd_pos : 0 < den_dir := by rw [hdd]; exact Nat.succ_pos d1
    cases hpt2 : nlt pT2 65536
    · rw [hpt2] at hres; simp -zeta -zetaDelta only at hres; exact he1_ok E_lo hres
    · rw [hpt2] at hres; simp -zeta -zetaDelta only at hres
      cases hle2 : Nat.ble T1n_dir lhs2
      · rw [hle2] at hres; simp -zeta -zetaDelta only at hres; exact he1_ok E_lo hres
      · rw [hle2] at hres; simp -zeta -zetaDelta only at hres
        have hTle2 : T1n_dir ≤ lhs2 := Nat.le_of_ble_eq_true hle2
        have hpT2_lt : pT2 < 65536 := (nlt_eq_true nlt hnlt).mp hpt2
        have hpT2_lt1 : toR pT2 < 1 := by simp only [htoR]; exact (div_lt_one (by norm_num)).mpr (by exact_mod_cast hpT2_lt)
        have he2_ok : 1 + p * toR e2_val ≤ Rprod := by
          dsimp only [e2_val]
          rcases le_or_gt t_neg t_pos with hle | hlt
          · have he2_le : toR (Nat.sub lhs2 T1n_dir) ≤ toR base_S2 := by
              have h1 : Nat.sub lhs2 T1n_dir ≤ lhs2 := Nat.sub_le _ _
              have h2 : toR lhs2 ≤ toR base_S2 * 1 :=
                (fmulLo_sound S hS toR htoR fmulLo hfmulLo) (le_refl _) (by rw [(toR_sub_eq toR htoR) (le_of_lt hpT2_lt), show toR 65536 = 1 by norm_num [htoR]]; linarith only [(toR_nonneg toR htoR) pT2])
              exact le_trans ((toR_mono toR htoR) h1) (by linarith only [h2])
            have h1 := hPR1 hle; rw [htn_eq] at h1
            have h2 := mul_nonneg (by linarith only [hle, htn_eq] : 0 ≤ t_pos - toR t_top) hKT1_nn_val
            have h3 : toR (Nat.sub lhs2 T1n_dir) ≤ (t_pos - toR t_top) * K_T1 + toR t_top * (1 - w) * S2_val := by
              linarith only [he2_le, hS2', h2]
            linarith only [h1, mul_le_mul_of_nonneg_left h3 (le_of_lt hp_pos)]
          · have htp_le : t_pos_lo ≤ t_top := by
              have : toR t_pos_lo ≤ toR t_top := by rw [← htn_eq]; exact le_trans htposL (le_of_lt hlt)
              simp only [htoR] at this; exact_mod_cast (show (t_pos_lo : ℝ) ≤ (t_top : ℝ) by linarith only [this])
            have hdt_ge : t_neg - t_pos ≤ toR (Nat.sub t_top t_pos_lo) := by
              rw [(toR_sub_eq toR htoR) htp_le, ← htn_eq]; linarith only [htposL]
            have hnum_ge : (1 - 3 * w) * (t_neg - t_pos) ≤ toR (fmulHi om3wL (Nat.sub t_top t_pos_lo)) :=
              (fmulHi_sound S hS toR htoR fmulHi hfmulHi) (by linarith only [hwR, hwR3]) hom3wL (by linarith only [hlt]) hdt_ge
            have hnum_nn : 0 ≤ (1 - 3 * w) * (t_neg - t_pos) := mul_nonneg (by linarith only [hwR, hwR3]) (by linarith only [hlt])
            have hfin : ∀ T1n_real : ℝ, 0 ≤ T1n_real → T1n_real ≤ toR T1n_dir →
                (p * T1n_real ≤ 1 → 1 + p * ((t_neg * (1 - w) * S2_val) * (1 - p * T1n_real) - T1n_real) ≤ Rprod) →
                1 + p * toR (Nat.sub lhs2 T1n_dir) ≤ Rprod := fun T1n_real hTnn hTle hB => by
              have hpT_le : p * T1n_real ≤ toR pT2 := (fmulHi_sound S hS toR htoR fmulHi hfmulHi) (le_of_lt hp_pos) hpR hTnn hTle
              have h1pT : toR (Nat.sub 65536 pT2) ≤ 1 - p * T1n_real := by
                rw [(toR_sub_eq toR htoR) (le_of_lt hpT2_lt), show toR 65536 = 1 by norm_num [htoR]]; linarith only [hpT_le]
              have hmul : toR lhs2 ≤ (t_neg * (1 - w) * S2_val) * (1 - p * T1n_real) := by
                dsimp only [lhs2]; rw [htn_eq]; exact (fmulLo_sound S hS toR htoR fmulLo hfmulLo) hS2' h1pT
              have hsub' : toR (Nat.sub lhs2 T1n_dir) ≤ (t_neg * (1 - w) * S2_val) * (1 - p * T1n_real) - T1n_real := by
                rw [(toR_sub_eq toR htoR) hTle2]; linarith only [hmul, hTle]
              linarith only [hB (le_trans hpT_le (le_of_lt hpT2_lt1)), mul_le_mul_of_nonneg_left hsub' (le_of_lt hp_pos)]
            cases hth_b : band (ngt z1_lo 0) (ngt zbm1_lo 0)
            · have hden_eq : den_dir = fmulLo X1_gap_lo Xbm1_gap_lo := by dsimp only [den_dir]; rw [hth_b]
              have hden_le : toR den_dir ≤ (Xk 1 - p) * (Xk (b1N - 1) - p) := by rw [hden_eq]; exact (fmulLo_sound S hS toR htoR fmulLo hfmulLo) hX1g' hXbg'
              have hTle : (1 - 3 * w) * (t_neg - t_pos) / ((Xk 1 - p) * (Xk (b1N - 1) - p)) ≤ toR T1n_dir :=
                (fdivHi_sound S hS toR htoR fdivHi hfdivHi) hnum_nn hnum_ge hden_le hdd_pos
              exact hfin _ (div_nonneg hnum_nn (mul_nonneg (le_trans ((toR_nonneg toR htoR) _) hX1g') (le_trans ((toR_nonneg toR htoR) _) hXbg'))) hTle (hPR2 hlt)
            · have hden_eq : den_dir = fmulLo z1_lo zbm1_lo := by dsimp only [den_dir]; rw [hth_b]
              set θ : ℝ := toR th_lo
              have hth_le65 : th_lo ≤ 65536 := by
                dsimp only [th_lo]; cases th_den with
                | zero => exact le_refl _
                | succ n =>
                  simp only [hnmin]; cases h : Nat.ble 65536 (fdivLo pL (n + 1))
                  · exact le_of_lt (nat_ble_false.mp h)
                  · exact le_refl _
              have hθ0 : 0 ≤ θ := (toR_nonneg toR htoR) th_lo
              have hθ1 : θ ≤ 1 := by dsimp only [θ]; rw [← show toR 65536 = 1 by norm_num [htoR]]; exact (toR_mono toR htoR) hth_le65
              have hθp : ((b1N - 2 : ℕ) : ℝ) / (b1N : ℝ) * (θ * (XW - X0)) ≤ p := by
                have hfrac : ((b1N - 2 : ℕ) : ℝ) / (b1N : ℝ) = (1 - 3 * w) / (1 - w) := by
                  have h1 : (b1N : ℝ) = b - 1 := by
                    have h : b1N + 1 = d - m := by omega
                    have h' : (b1N : ℝ) + 1 = b := by dsimp only [b]; exact_mod_cast h
                    linarith only [h']
                  have h2 : ((b1N - 2 : ℕ) : ℝ) = b - 3 := by
                    have h : (b1N - 2) + 3 = d - m := by omega
                    have h' : ((b1N - 2 : ℕ) : ℝ) + 3 = b := by dsimp only [b]; exact_mod_cast h
                    linarith only [h']
                  have hbm1 : 0 < b - 1 := by linarith only [hb1_pos, h1]
                  dsimp only [w]; rw [h1, h2]; field_simp [ne_of_gt hb_pos, ne_of_gt hbm1]
                rw [hfrac]
                have hwR_lt65 : wR < 65536 := by
                  have : toR wR < 1 := by linarith only [hwR3, (toR_nonneg toR htoR) wR]
                  simp only [htoR] at this; exact_mod_cast (show (wR : ℝ) < 65536 by linarith only [this])
                have h1wR_le : toR (Nat.sub 65536 wR) ≤ 1 - w := by
                  rw [(toR_sub_eq toR htoR) (le_of_lt hwR_lt65), show toR 65536 = 1 by norm_num [htoR]]; linarith only [hwR]
                have hq_ge : (1 - 3 * w) / (1 - w) ≤ toR (fdivHi om3wL (Nat.sub 65536 wR)) :=
                  (fdivHi_sound S hS toR htoR fdivHi hfdivHi) (by linarith only [hwR, hwR3]) hom3wL h1wR_le (Nat.sub_pos_of_lt hwR_lt65)
                have htd_ge : (1 - 3 * w) / (1 - w) * (XW - X0) ≤ toR th_den :=
                  (fmulHi_sound S hS toR htoR fmulHi hfmulHi) (div_nonneg (by linarith only [hwR, hwR3]) (le_of_lt h1w_pos)) hq_ge (by linarith only [hX0W]) hdXW
                cases htd0 : th_den with
                | zero =>
                  rw [htd0, show toR 0 = 0 by norm_num [htoR]] at htd_ge
                  have : (1 - 3 * w) / (1 - w) * (θ * (XW - X0)) = θ * ((1 - 3 * w) / (1 - w) * (XW - X0)) := by ring
                  rw [this]; exact le_trans (mul_nonpos_of_nonneg_of_nonpos hθ0 htd_ge) (le_of_lt hp_pos)
                | succ t0 =>
                  have htd_pos : 0 < toR th_den := (toR_pos toR htoR) (by rw [htd0]; exact Nat.succ_pos t0)
                  have hθ_le : θ ≤ toR pL / toR th_den := by
                    have h1 : th_lo ≤ fdivLo pL th_den := by
                      dsimp only [th_lo]; rw [htd0]; simp only [hnmin]
                      cases h : Nat.ble 65536 (fdivLo pL (t0 + 1))
                      · exact le_refl _
                      · exact Nat.le_of_ble_eq_true h
                    exact le_trans ((toR_mono toR htoR) h1) ((fdivLo_sound S hS toR htoR fdivLo hfdivLo) (le_refl _) htd_pos (le_refl _))
                  have hmul : θ * toR th_den ≤ toR pL := (le_div_iff₀ htd_pos).mp hθ_le
                  have h1 : (1 - 3 * w) / (1 - w) * (θ * (XW - X0)) = θ * ((1 - 3 * w) / (1 - w) * (XW - X0)) := by ring
                  rw [h1]; exact le_trans (mul_le_mul_of_nonneg_left htd_ge hθ0) (le_trans hmul hpL)
              have hXW_p : 0 < XW - p := by linarith only [hpX0, hX0W]
              have hXW_sub : toR (Nat.sub XW_lo pR) ≤ XW - p := by
                rcases le_or_gt pR XW_lo with h | h
                · rw [(toR_sub_eq toR htoR) h]; linarith only [hXWL, hpR]
                · rw [(toR_sub_eq_zero toR htoR) (le_of_lt h)]; exact le_of_lt hXW_p
              have hpR_le65 : pR ≤ 65536 := by simp only [htoR] at hpR1; exact_mod_cast (show (pR : ℝ) ≤ 65536 by linarith only [hpR1])
              have h1pR : toR (Nat.sub 65536 pR) ≤ 1 - p := by
                rw [(toR_sub_eq toR htoR) hpR_le65, show toR 65536 = 1 by norm_num [htoR]]; linarith only [hpR]
              have hrw_le65 : r_w_lo ≤ 65536 := by simp only [htoR] at hrwL1; exact_mod_cast (show (r_w_lo : ℝ) ≤ 65536 by linarith only [hrwL1])
              have hc_le65 : c_lo ≤ 65536 := by simp only [htoR] at hcL1; exact_mod_cast (show (c_lo : ℝ) ≤ 65536 by linarith only [hcL1])
              have hXW1g : toR XW1g ≤ XWk 1 - p := by
                dsimp only [XW1g, XWk]; rw [(toR_add toR htoR)]
                have h1 : toR (fmulLo (Nat.sub 65536 r_w_lo) (Nat.sub XW_lo pR)) ≤ (1 - toR r_w_lo) * (XW - p) :=
                  (fmulLo_sound S hS toR htoR fmulLo hfmulLo) (by rw [(toR_sub_eq toR htoR) hrw_le65, show toR 65536 = 1 by norm_num [htoR]]) hXW_sub
                have h2 : toR (fmulLo r_w_lo (Nat.sub 65536 pR)) ≤ toR r_w_lo * (1 - p) := (fmulLo_sound S hS toR htoR fmulLo hfmulLo) (le_refl _) h1pR
                have h3 : (1 - toR r_w_lo) * (XW - p) + toR r_w_lo * (1 - p) ≤ (1 - (1 : ℝ) / (b1N : ℝ)) * (XW - p) + ((1 : ℝ) / (b1N : ℝ)) * (1 - p) := by
                  have : (1 - (1 : ℝ) / (b1N : ℝ)) * (XW - p) + ((1 : ℝ) / (b1N : ℝ)) * (1 - p) - ((1 - toR r_w_lo) * (XW - p) + toR r_w_lo * (1 - p)) = ((1 : ℝ) / (b1N : ℝ) - toR r_w_lo) * (1 - XW) := by ring
                  have hnn : 0 ≤ ((1 : ℝ) / (b1N : ℝ) - toR r_w_lo) * (1 - XW) := mul_nonneg (by linarith only [hrwL]) (by linarith only [hXW_lt1])
                  linarith only [this, hnn]
                have h4 : (1 - (1 : ℝ) / (b1N : ℝ)) * (XW - p) + ((1 : ℝ) / (b1N : ℝ)) * (1 - p) = XW + ((1 : ℕ) : ℝ) / (b1N : ℝ) * (1 - XW) - p := by push_cast; ring
                linarith only [h1, h2, h3, h4]
              have hXWbg : toR XWbg ≤ XWk (b1N - 1) - p := by
                dsimp only [XWbg, XWk]; rw [(toR_add toR htoR)]
                have h1 : toR (fmulLo (Nat.sub 65536 c_lo) (Nat.sub XW_lo pR)) ≤ (1 - toR c_lo) * (XW - p) :=
                  (fmulLo_sound S hS toR htoR fmulLo hfmulLo) (by rw [(toR_sub_eq toR htoR) hc_le65, show toR 65536 = 1 by norm_num [htoR]]) hXW_sub
                have h2 : toR (fmulLo c_lo (Nat.sub 65536 pR)) ≤ toR c_lo * (1 - p) := (fmulLo_sound S hS toR htoR fmulLo hfmulLo) (le_refl _) h1pR
                have h3 : (1 - toR c_lo) * (XW - p) + toR c_lo * (1 - p) ≤ (1 - ((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ)) * (XW - p) + (((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ)) * (1 - p) := by
                  have : (1 - ((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ)) * (XW - p) + (((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ)) * (1 - p) - ((1 - toR c_lo) * (XW - p) + toR c_lo * (1 - p)) = (((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ) - toR c_lo) * (1 - XW) := by ring
                  have hnn : 0 ≤ (((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ) - toR c_lo) * (1 - XW) := mul_nonneg (by linarith only [hcL]) (by linarith only [hXW_lt1])
                  linarith only [this, hnn]
                have h4 : (1 - ((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ)) * (XW - p) + (((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ)) * (1 - p) = XW + ((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ) * (1 - XW) - p := by ring
                linarith only [h1, h2, h3, h4]
              have hz1_le : toR z1_lo ≤ (1 - θ) * (Xk 1 - p) + θ * (XWk 1 - p) := by
                dsimp only [z1_lo]; rw [(toR_add toR htoR)]
                have h1 := (fmulLo_sound S hS toR htoR fmulLo hfmulLo) (show toR (Nat.sub 65536 th_lo) ≤ 1 - θ by rw [(toR_sub_eq toR htoR) hth_le65, show toR 65536 = 1 by norm_num [htoR]]) hX1g'
                have h2 := (fmulLo_sound S hS toR htoR fmulLo hfmulLo) (le_refl θ) hXW1g
                linarith only [h1, h2]
              have hzbm1_le : toR zbm1_lo ≤ (1 - θ) * (Xk (b1N - 1) - p) + θ * (XWk (b1N - 1) - p) := by
                dsimp only [zbm1_lo]; rw [(toR_add toR htoR)]
                have h1 := (fmulLo_sound S hS toR htoR fmulLo hfmulLo) (show toR (Nat.sub 65536 th_lo) ≤ 1 - θ by rw [(toR_sub_eq toR htoR) hth_le65, show toR 65536 = 1 by norm_num [htoR]]) hXbg'
                have h2 := (fmulLo_sound S hS toR htoR fmulLo hfmulLo) (le_refl θ) hXWbg
                linarith only [h1, h2]
              have hden_le : toR den_dir ≤ ((1 - θ) * (Xk 1 - p) + θ * (XWk 1 - p)) * ((1 - θ) * (Xk (b1N - 1) - p) + θ * (XWk (b1N - 1) - p)) := by
                rw [hden_eq]; exact (fmulLo_sound S hS toR htoR fmulLo hfmulLo) hz1_le hzbm1_le
              have hTle : (1 - 3 * w) * (t_neg - t_pos) / (((1 - θ) * (Xk 1 - p) + θ * (XWk 1 - p)) * ((1 - θ) * (Xk (b1N - 1) - p) + θ * (XWk (b1N - 1) - p))) ≤ toR T1n_dir :=
                (fdivHi_sound S hS toR htoR fdivHi hfdivHi) hnum_nn hnum_ge hden_le hdd_pos
              exact hfin _ (div_nonneg hnum_nn (mul_nonneg (le_trans ((toR_nonneg toR htoR) _) hz1_le) (le_trans ((toR_nonneg toR htoR) _) hzbm1_le))) hTle
                ((P1_Rprod_neg_theta xVDef hxVDef) d m θ0 θW θ hm hb5 hθ0W hθW1 hx0_gt1 hXW_lt1 hθ0 hθ1 hθp hlt)
        cases he1 : e1_opt with
        | none =>
          rw [he1] at hres; simp -zeta -zetaDelta only at hres
          rw [(mkON_eq mkON hmkON)] at hres; injection hres with h'; rw [← h']; exact he2_ok
        | some e1 =>
          rw [he1] at hres; simp -zeta -zetaDelta only at hres
          extract_lets m_val at hres
          rw [(mkON_eq mkON hmkON)] at hres; injection hres with h'; rw [← h']
          have hm1 := he1_ok e1 he1
          dsimp only [m_val]; simp only [hnmax]; cases Nat.ble e1 e2_val
          · exact hm1
          · exact he2_ok
end

section
include S hS toR htoR nmin hnmin nmax hnmax fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi mulDivHi hmulDivHi
lemma rprodT3One_ratio_ge {X0 w : ℝ} {wL wR r_w_lo X0_lo X0_hi X1_lo t_top t_pos_lo : Nat}
    (hX0_pos : 0 < X0) (hX0_lt1 : X0 < 1) (hw_pos : 0 < w) (h1w_pos : 0 < 1 - w)
    (hwL : toR wL ≤ w) (hwR : w ≤ toR wR) (hwR3 : 3 * toR wR < 1)
    (hrwL_wL : toR r_w_lo ≤ toR wL / (1 - toR wL))
    (hX0L : toR X0_lo ≤ X0) (hX0R : X0 ≤ toR X0_hi) (hX0h_lt65 : X0_hi < 65536)
    (hX1_lo_eq : X1_lo = Nat.add X0_lo (fmulLo r_w_lo (Nat.sub 65536 X0_lo))) (hX1_lo_pos : 0 < X1_lo)
    (ht_le1 : toR t_top ≤ 1)
    (htpos_eq : t_pos_lo = fdivLo (Nat.sub 65536 X0_hi) (Nat.sub 65536 wL)) :
    (X0 + w * toR t_top) / (X0 + w / ((1 : ℝ) - w) * ((1 : ℝ) - X0)) ≤
      toR (match Nat.ble t_top t_pos_lo with
        | true =>
          let dXW_lhi := fmulHi wL t_top
          let rd_lo := fdivHi (Nat.add X0_lo dXW_lhi) X1_lo
          let rd_hi := fdivHi (Nat.add X0_hi dXW_lhi) (Nat.add X0_hi (fmulLo r_w_lo (Nat.sub 65536 X0_hi)))
          nmin 65536 (nmax rd_lo rd_hi)
        | false =>
          let r_inc := Nat.add 65536 (mulDivHi wR (Nat.sub t_top t_pos_lo) (Nat.add X0_hi (fmulLo wR (Nat.sub 65536 X0_hi))))
          let r_w := nmax 65536 (fdivHi (fmulHi (Nat.sub 65536 wL) t_top) (Nat.sub 65536 X0_hi))
          nmin r_inc r_w) := by
  have hwR_lt1 : toR wR < 1 := by linarith only [hwR3, (toR_nonneg toR htoR) wR]
  have hwL_le65 : wL ≤ 65536 := by
    have : toR wL ≤ 1 := by linarith only [hwL, hwR, hwR_lt1]
    simp only [htoR] at this; exact_mod_cast (show (wL : ℝ) ≤ 65536 by linarith only [this])
  have hX0L_le65 : X0_lo ≤ 65536 := by
    have : toR X0_lo < 1 := lt_of_le_of_lt hX0L hX0_lt1
    simp only [htoR] at this; exact_mod_cast (show (X0_lo : ℝ) ≤ 65536 by linarith only [this])
  have hX0h_pos : 0 < toR X0_hi := lt_of_lt_of_le hX0_pos hX0R
  have hX0h_lt1 : toR X0_hi < 1 := by simp only [htoR]; exact (div_lt_one (by norm_num)).mpr (by exact_mod_cast hX0h_lt65)
  have hd1 : 0 < X0 + w / (1 - w) * (1 - X0) := by
    have : 0 ≤ w / (1 - w) * (1 - X0) := mul_nonneg (div_nonneg (le_of_lt hw_pos) (le_of_lt h1w_pos)) (by linarith only [hX0_lt1])
    linarith only [hX0_pos, this]
  have htposL : toR t_pos_lo ≤ (1 - X0) / (1 - w) := by
    rw [htpos_eq]
    exact (fdivLo_sound S hS toR htoR fdivLo hfdivLo) (by rw [(toR_sub_eq toR htoR) (le_of_lt hX0h_lt65), show toR 65536 = 1 by norm_num [htoR]]; linarith only [hX0R])
      h1w_pos (by rw [(toR_sub_eq toR htoR) hwL_le65, show toR 65536 = 1 by norm_num [htoR]]; linarith only [hwL])
  cases htb : Nat.ble t_top t_pos_lo
  · 
    dsimp -zeta -zetaDelta only
    extract_lets r_inc r_w
    have htp_lt : t_pos_lo < t_top := nat_ble_false.mp htb
    have hd2 : 0 < toR X0_hi + w / (1 - w) * (1 - toR X0_hi) := by
      have : 0 ≤ w / (1 - w) * (1 - toR X0_hi) := mul_nonneg (div_nonneg (le_of_lt hw_pos) (le_of_lt h1w_pos)) (by linarith only [hX0h_lt1])
      linarith only [hX0h_pos, this]
    have hstep_X0 : (X0 + w * toR t_top) / (X0 + w / (1 - w) * (1 - X0)) ≤ (toR X0_hi + w * toR t_top) / (toR X0_hi + w / (1 - w) * (1 - toR X0_hi)) := by
      rw [div_le_div_iff₀ hd1 hd2]
      have hdiff : (toR X0_hi + w * toR t_top) * (X0 + w / (1 - w) * (1 - X0)) - (X0 + w * toR t_top) * (toR X0_hi + w / (1 - w) * (1 - toR X0_hi)) =
          (toR X0_hi - X0) * (w / (1 - w)) * (1 - toR t_top * (1 - 2 * w)) := by field_simp [ne_of_gt h1w_pos]; ring
      have h12 : 0 ≤ 1 - toR t_top * (1 - 2 * w) := by nlinarith only [ht_le1, hw_pos, hwR, hwR3, (toR_nonneg toR htoR) t_top]
      have hnn : 0 ≤ (toR X0_hi - X0) * (w / (1 - w)) * (1 - toR t_top * (1 - 2 * w)) :=
        mul_nonneg (mul_nonneg (by linarith only [hX0R]) (div_nonneg (le_of_lt hw_pos) (le_of_lt h1w_pos))) h12
      linarith only [hdiff, hnn]
    have h1 : (X0 + w * toR t_top) / (X0 + w / (1 - w) * (1 - X0)) ≤ toR r_inc := by
      refine le_trans hstep_X0 ?_
      rcases le_or_gt (toR t_top) ((1 - toR X0_hi) / (1 - w)) with hle | hgt
      · have hle1 : (toR X0_hi + w * toR t_top) / (toR X0_hi + w / (1 - w) * (1 - toR X0_hi)) ≤ 1 := by
          rw [div_le_one hd2]
          have : w * toR t_top ≤ w * ((1 - toR X0_hi) / (1 - w)) := mul_le_mul_of_nonneg_left hle (le_of_lt hw_pos)
          linarith only [this, show w * ((1 - toR X0_hi) / (1 - w)) = w / (1 - w) * (1 - toR X0_hi) by ring]
        dsimp only [r_inc]; rw [(toR_add toR htoR), show toR 65536 = 1 by norm_num [htoR]]
        linarith only [hle1, (toR_nonneg toR htoR) (mulDivHi wR (Nat.sub t_top t_pos_lo) (Nat.add X0_hi (fmulLo wR (Nat.sub 65536 X0_hi))))]
      · have hrew : (toR X0_hi + w * toR t_top) / (toR X0_hi + w / (1 - w) * (1 - toR X0_hi)) =
            1 + w * (toR t_top - (1 - toR X0_hi) / (1 - w)) / (toR X0_hi + w / (1 - w) * (1 - toR X0_hi)) := by
          have hnum_eq : toR X0_hi + w * toR t_top =
              (toR X0_hi + w / (1 - w) * (1 - toR X0_hi)) + w * (toR t_top - (1 - toR X0_hi) / (1 - w)) := by ring
          rw [hnum_eq, add_div, div_self (ne_of_gt hd2)]
        rw [hrew]; dsimp only [r_inc]; rw [(toR_add toR htoR), show toR 65536 = 1 by norm_num [htoR]]
        have hdt : toR t_top - (1 - toR X0_hi) / (1 - w) ≤ toR (Nat.sub t_top t_pos_lo) := by
          rw [(toR_sub_eq toR htoR) (le_of_lt htp_lt)]
          have htp_lo : toR t_pos_lo ≤ (1 - toR X0_hi) / (1 - w) := by
            rw [htpos_eq]
            exact (fdivLo_sound S hS toR htoR fdivLo hfdivLo) (by rw [(toR_sub_eq toR htoR) (le_of_lt hX0h_lt65), show toR 65536 = 1 by norm_num [htoR]]) h1w_pos
              (by rw [(toR_sub_eq toR htoR) hwL_le65, show toR 65536 = 1 by norm_num [htoR]]; linarith only [hwL])
          linarith only [htp_lo]
        have hd_w : toR X0_hi + w * (1 - toR X0_hi) ≤ toR X0_hi + w / (1 - w) * (1 - toR X0_hi) := by
          have : w ≤ w / (1 - w) := (le_div_iff₀ h1w_pos).mpr (by nlinarith only [hw_pos])
          nlinarith only [this, hX0h_lt1]
        have hdw_pos : 0 < toR X0_hi + w * (1 - toR X0_hi) := by nlinarith only [hX0h_pos, hw_pos, hX0h_lt1]
        have hdwR_pos : 0 < toR X0_hi + toR wR * (1 - toR X0_hi) := by nlinarith only [hX0h_pos, hwR, hw_pos, hX0h_lt1]
        have hmono_w : w / (toR X0_hi + w * (1 - toR X0_hi)) ≤ toR wR / (toR X0_hi + toR wR * (1 - toR X0_hi)) := by
          rw [div_le_div_iff₀ hdw_pos hdwR_pos]; nlinarith only [hwR, hX0h_pos]
        have hden_nat_pos : 0 < Nat.add X0_hi (fmulLo wR (Nat.sub 65536 X0_hi)) := by
          have hX0h_nat_pos : 0 < X0_hi := by
            simp only [htoR] at hX0h_pos; exact_mod_cast (show (0 : ℝ) < (X0_hi : ℝ) by linarith only [hX0h_pos])
          exact Nat.add_pos_left hX0h_nat_pos _
        have hden_le : toR (Nat.add X0_hi (fmulLo wR (Nat.sub 65536 X0_hi))) ≤ toR X0_hi + toR wR * (1 - toR X0_hi) := by
          rw [(toR_add toR htoR)]; have := (fmulLo_sound S hS toR htoR fmulLo hfmulLo) (le_refl (toR wR)) (by rw [(toR_sub_eq toR htoR) (le_of_lt hX0h_lt65), show toR 65536 = 1 by norm_num [htoR]]); linarith only [this]
        have hstep1 : w * (toR t_top - (1 - toR X0_hi) / (1 - w)) / (toR X0_hi + w / (1 - w) * (1 - toR X0_hi)) ≤
            toR wR * toR (Nat.sub t_top t_pos_lo) / toR (Nat.add X0_hi (fmulLo wR (Nat.sub 65536 X0_hi))) := by
          have ha : w * (toR t_top - (1 - toR X0_hi) / (1 - w)) / (toR X0_hi + w / (1 - w) * (1 - toR X0_hi)) ≤
              (w / (toR X0_hi + w * (1 - toR X0_hi))) * (toR t_top - (1 - toR X0_hi) / (1 - w)) := by
            rw [show (w / (toR X0_hi + w * (1 - toR X0_hi))) * (toR t_top - (1 - toR X0_hi) / (1 - w)) =
                w * (toR t_top - (1 - toR X0_hi) / (1 - w)) / (toR X0_hi + w * (1 - toR X0_hi)) by ring]
            exact div_le_div_of_nonneg_left (mul_nonneg (le_of_lt hw_pos) (sub_nonneg.mpr (le_of_lt hgt))) hdw_pos hd_w
          have hb : (w / (toR X0_hi + w * (1 - toR X0_hi))) * (toR t_top - (1 - toR X0_hi) / (1 - w)) ≤
              (toR wR / (toR X0_hi + toR wR * (1 - toR X0_hi))) * toR (Nat.sub t_top t_pos_lo) :=
            mul_le_mul hmono_w hdt (sub_nonneg.mpr (le_of_lt hgt)) (div_nonneg (le_trans (le_of_lt hw_pos) hwR) (le_of_lt hdwR_pos))
          have hc : (toR wR / (toR X0_hi + toR wR * (1 - toR X0_hi))) * toR (Nat.sub t_top t_pos_lo) ≤
              toR wR * toR (Nat.sub t_top t_pos_lo) / toR (Nat.add X0_hi (fmulLo wR (Nat.sub 65536 X0_hi))) := by
            rw [← mul_div_right_comm]
            exact div_le_div_of_nonneg_left (mul_nonneg (le_trans (le_of_lt hw_pos) hwR) ((toR_nonneg toR htoR) _)) ((toR_pos toR htoR) hden_nat_pos) hden_le
          exact le_trans ha (le_trans hb hc)
        have hmd := (toR_le_mulDivHi toR htoR mulDivHi hmulDivHi) wR (Nat.sub t_top t_pos_lo) (Nat.add X0_hi (fmulLo wR (Nat.sub 65536 X0_hi))) hden_nat_pos
        linarith only [hstep1, hmd]
    have h2 : (X0 + w * toR t_top) / (X0 + w / (1 - w) * (1 - X0)) ≤ toR r_w := by
      refine le_trans hstep_X0 ?_
      dsimp only [r_w]
      rcases le_or_gt (toR t_top) ((1 - toR X0_hi) / (1 - w)) with hle | hgt
      · have hle1 : (toR X0_hi + w * toR t_top) / (toR X0_hi + w / (1 - w) * (1 - toR X0_hi)) ≤ 1 := by
          rw [div_le_one hd2]
          have : w * toR t_top ≤ w * ((1 - toR X0_hi) / (1 - w)) := mul_le_mul_of_nonneg_left hle (le_of_lt hw_pos)
          linarith only [this, show w * ((1 - toR X0_hi) / (1 - w)) = w / (1 - w) * (1 - toR X0_hi) by ring]
        have hge1 : (1 : ℝ) ≤ toR (nmax 65536 (fdivHi (fmulHi (Nat.sub 65536 wL) t_top) (Nat.sub 65536 X0_hi))) := by
          rw [← show toR 65536 = 1 by norm_num [htoR]]; exact (toR_mono toR htoR) (by simp only [hnmax]; cases h : Nat.ble 65536 _; exact le_refl _; exact Nat.le_of_ble_eq_true h)
        exact le_trans hle1 hge1
      · have hle_rw : (toR X0_hi + w * toR t_top) / (toR X0_hi + w / (1 - w) * (1 - toR X0_hi)) ≤ (1 - w) * toR t_top / (1 - toR X0_hi) := by
          rw [div_le_div_iff₀ hd2 (by linarith only [hX0h_lt1])]
          have hgt' : 1 - toR X0_hi < toR t_top * (1 - w) := (div_lt_iff₀ h1w_pos).mp hgt
          have hdiff : (1 - w) * toR t_top * (toR X0_hi + w / (1 - w) * (1 - toR X0_hi)) - (toR X0_hi + w * toR t_top) * (1 - toR X0_hi) =
              toR X0_hi * ((1 - w) * toR t_top - (1 - toR X0_hi)) := by field_simp [ne_of_gt h1w_pos]; ring
          nlinarith only [hdiff, hX0h_pos, hgt']
        have hfd : (1 - w) * toR t_top / (1 - toR X0_hi) ≤ toR (fdivHi (fmulHi (Nat.sub 65536 wL) t_top) (Nat.sub 65536 X0_hi)) :=
          (fdivHi_sound S hS toR htoR fdivHi hfdivHi) (mul_nonneg (le_of_lt h1w_pos) ((toR_nonneg toR htoR) t_top))
            ((fmulHi_sound S hS toR htoR fmulHi hfmulHi) (le_of_lt h1w_pos) (by rw [(toR_sub_eq toR htoR) hwL_le65, show toR 65536 = 1 by norm_num [htoR]]; linarith only [hwL]) ((toR_nonneg toR htoR) t_top) (le_refl _))
            (by rw [(toR_sub_eq toR htoR) (le_of_lt hX0h_lt65), show toR 65536 = 1 by norm_num [htoR]])
            (Nat.sub_pos_of_lt hX0h_lt65)
        have hge2 : toR (fdivHi (fmulHi (Nat.sub 65536 wL) t_top) (Nat.sub 65536 X0_hi)) ≤ toR (nmax 65536 (fdivHi (fmulHi (Nat.sub 65536 wL) t_top) (Nat.sub 65536 X0_hi))) :=
          (toR_mono toR htoR) (by simp only [hnmax]; cases h : Nat.ble 65536 _; exact le_of_lt (nat_ble_false.mp h); exact le_refl _)
        exact le_trans hle_rw (le_trans hfd hge2)
    simp only [hnmin]; cases Nat.ble r_inc r_w
    · exact h2
    · exact h1
  · 
    dsimp -zeta -zetaDelta only
    extract_lets dXW_lhi rd_lo rd_hi
    have htp_le : toR t_top ≤ toR t_pos_lo := (toR_mono toR htoR) (Nat.le_of_ble_eq_true htb)
    have hle1 : (X0 + w * toR t_top) / (X0 + w / (1 - w) * (1 - X0)) ≤ 1 := by
      rw [div_le_one hd1]
      have : toR t_top ≤ (1 - X0) / (1 - w) := le_trans htp_le htposL
      have : w * toR t_top ≤ w * ((1 - X0) / (1 - w)) := mul_le_mul_of_nonneg_left this (le_of_lt hw_pos)
      linarith only [this, show w * ((1 - X0) / (1 - w)) = w / (1 - w) * (1 - X0) by ring]
    have hmax_ge : (X0 + w * toR t_top) / (X0 + w / (1 - w) * (1 - X0)) ≤ toR (nmax rd_lo rd_hi) := by
      have hanti : (X0 + w * toR t_top) / (X0 + w / (1 - w) * (1 - X0)) ≤ (X0 + toR wL * toR t_top) / (X0 + toR wL / (1 - toR wL) * (1 - X0)) := by
        have htp_wL : toR t_top ≤ (1 - X0) / (1 - toR wL) := by
          refine le_trans htp_le ?_; rw [htpos_eq]
          exact (fdivLo_sound S hS toR htoR fdivLo hfdivLo) (by rw [(toR_sub_eq toR htoR) (le_of_lt hX0h_lt65), show toR 65536 = 1 by norm_num [htoR]]; linarith only [hX0R])
            (by linarith only [hwL, hwR, hwR_lt1]) (by rw [(toR_sub_eq toR htoR) hwL_le65, show toR 65536 = 1 by norm_num [htoR]])
        exact OMA.R_mo_264127_R1_H2_R1_H4_R1.ratio_XW_X1_w_anti hX0_pos (le_of_lt hX0_lt1) ((toR_nonneg toR htoR) t_top) ((toR_nonneg toR htoR) wL) hwL (by linarith only [hwR, hwR_lt1]) htp_wL
      have hden_step : (X0 + toR wL * toR t_top) / (X0 + toR wL / (1 - toR wL) * (1 - X0)) ≤
          (X0 + toR dXW_lhi) / (X0 + toR r_w_lo * (1 - X0)) := by
        have hnum : X0 + toR wL * toR t_top ≤ X0 + toR dXW_lhi := by
          have := (fmulHi_sound S hS toR htoR fmulHi hfmulHi) ((toR_nonneg toR htoR) wL) (le_refl _) ((toR_nonneg toR htoR) t_top) (le_refl _)
          linarith only [this]
        have hden_pos : 0 < X0 + toR r_w_lo * (1 - X0) := by
          have : 0 ≤ toR r_w_lo * (1 - X0) := mul_nonneg ((toR_nonneg toR htoR) _) (by linarith only [hX0_lt1])
          linarith only [hX0_pos, this]
        have hden_le : X0 + toR r_w_lo * (1 - X0) ≤ X0 + toR wL / (1 - toR wL) * (1 - X0) := by
          nlinarith only [hrwL_wL, hX0_lt1]
        exact le_trans (div_le_div_of_nonneg_right hnum (le_of_lt (lt_of_lt_of_le hden_pos hden_le)))
          (div_le_div_of_nonneg_left (by linarith only [hX0_pos, (toR_nonneg toR htoR) dXW_lhi]) hden_pos hden_le)
      have hmob : (X0 + toR dXW_lhi) / (X0 + toR r_w_lo * (1 - X0)) ≤
          max ((toR X0_lo + toR dXW_lhi) / (toR X0_lo + toR r_w_lo * (1 - toR X0_lo)))
              ((toR X0_hi + toR dXW_lhi) / (toR X0_hi + toR r_w_lo * (1 - toR X0_hi))) := by
        have hdL_pos : 0 < toR X0_lo + toR r_w_lo * (1 - toR X0_lo) := by
          have h1 : toR X1_lo ≤ toR X0_lo + toR r_w_lo * (1 - toR X0_lo) := by
            rw [hX1_lo_eq, (toR_add toR htoR)]
            have := (fmulLo_sound S hS toR htoR fmulLo hfmulLo) (le_refl (toR r_w_lo)) (by rw [(toR_sub_eq toR htoR) hX0L_le65, show toR 65536 = 1 by norm_num [htoR]])
            linarith only [this]
          exact lt_of_lt_of_le ((toR_pos toR htoR) hX1_lo_pos) h1
        have hdR_pos : 0 < toR X0_hi + toR r_w_lo * (1 - toR X0_hi) := by
          have : 0 ≤ toR r_w_lo * (1 - toR X0_hi) := mul_nonneg ((toR_nonneg toR htoR) _) (by linarith only [hX0h_lt1])
          linarith only [hX0h_pos, this]
        have hd_pos : 0 < X0 + toR r_w_lo * (1 - X0) := by
          have : 0 ≤ toR r_w_lo * (1 - X0) := mul_nonneg ((toR_nonneg toR htoR) _) (by linarith only [hX0_lt1])
          linarith only [hX0_pos, this]
        rcases le_or_gt (toR dXW_lhi * (1 - toR r_w_lo)) (toR r_w_lo) with hinc | hdec
        · refine le_trans ?_ (le_max_right _ _)
          rw [div_le_div_iff₀ hd_pos hdR_pos]
          have hdiff : (toR X0_hi + toR dXW_lhi) * (X0 + toR r_w_lo * (1 - X0)) - (X0 + toR dXW_lhi) * (toR X0_hi + toR r_w_lo * (1 - toR X0_hi)) =
              (toR X0_hi - X0) * (toR r_w_lo - toR dXW_lhi * (1 - toR r_w_lo)) := by ring
          nlinarith only [hdiff, hX0R, hinc]
        · refine le_trans ?_ (le_max_left _ _)
          rw [div_le_div_iff₀ hd_pos hdL_pos]
          have hdiff : (toR X0_lo + toR dXW_lhi) * (X0 + toR r_w_lo * (1 - X0)) - (X0 + toR dXW_lhi) * (toR X0_lo + toR r_w_lo * (1 - toR X0_lo)) =
              (X0 - toR X0_lo) * (toR dXW_lhi * (1 - toR r_w_lo) - toR r_w_lo) := by ring
          nlinarith only [hdiff, hX0L, hdec]
      have hlo_le : (toR X0_lo + toR dXW_lhi) / (toR X0_lo + toR r_w_lo * (1 - toR X0_lo)) ≤ toR rd_lo :=
        (fdivHi_sound S hS toR htoR fdivHi hfdivHi) (by linarith only [(toR_nonneg toR htoR) X0_lo, (toR_nonneg toR htoR) dXW_lhi]) (by rw [(toR_add toR htoR)])
          (by rw [hX1_lo_eq, (toR_add toR htoR)]; have := (fmulLo_sound S hS toR htoR fmulLo hfmulLo) (le_refl (toR r_w_lo)) (by rw [(toR_sub_eq toR htoR) hX0L_le65, show toR 65536 = 1 by norm_num [htoR]]); linarith only [this])
          hX1_lo_pos
      have hhi_den_pos : 0 < Nat.add X0_hi (fmulLo r_w_lo (Nat.sub 65536 X0_hi)) := by
        have : 0 < X0_hi := by simp only [htoR] at hX0h_pos; exact_mod_cast (show (0 : ℝ) < (X0_hi : ℝ) by linarith only [hX0h_pos])
        exact Nat.add_pos_left this _
      have hhi_le : (toR X0_hi + toR dXW_lhi) / (toR X0_hi + toR r_w_lo * (1 - toR X0_hi)) ≤ toR rd_hi :=
        (fdivHi_sound S hS toR htoR fdivHi hfdivHi) (by linarith only [(toR_nonneg toR htoR) X0_hi, (toR_nonneg toR htoR) dXW_lhi]) (by rw [(toR_add toR htoR)])
          (by rw [(toR_add toR htoR)]; have := (fmulLo_sound S hS toR htoR fmulLo hfmulLo) (le_refl (toR r_w_lo)) (by rw [(toR_sub_eq toR htoR) (le_of_lt hX0h_lt65), show toR 65536 = 1 by norm_num [htoR]]); linarith only [this])
          hhi_den_pos
      have hnm : max (toR rd_lo) (toR rd_hi) ≤ toR (nmax rd_lo rd_hi) := by
        simp only [hnmax]; cases h : Nat.ble rd_lo rd_hi
        · exact max_le (le_refl _) ((toR_mono toR htoR) (le_of_lt (nat_ble_false.mp h)))
        · exact max_le ((toR_mono toR htoR) (Nat.le_of_ble_eq_true h)) (le_refl _)
      exact le_trans hanti (le_trans hden_step (le_trans hmob (le_trans (max_le_max hlo_le hhi_le) hnm)))
    simp only [hnmin]; cases Nat.ble 65536 (nmax rd_lo rd_hi)
    · exact hmax_ge
    · rw [show toR 65536 = 1 by norm_num [htoR]]; exact hle1
end

section
include S hS letNN hletNN toR htoR nmin hnmin fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi logLoFast hlogLoFast
lemma rprodT3One_S2_lo_le {b1N : ℕ} {P_top Q_top : ℝ} {P_hi Q_hi r_w_lo r_w_hi : Nat}
    (hb1N : 4 ≤ b1N) (hP_pos : 0 < P_top) (hQ_pos : 0 < Q_top)
    (hP_ge : P_top ≤ toR P_hi) (hQ_ge : Q_top ≤ toR Q_hi)
    (hPh_pos : 0 < P_hi) (hQh_pos : 0 < Q_hi)
    (hrwL : toR r_w_lo ≤ 1 / (b1N : ℝ)) (hrwL1 : toR r_w_lo ≤ 1)
    (hrwR : 1 / (b1N : ℝ) ≤ toR r_w_hi) (hrwR1 : toR r_w_hi ≤ 1)
    (hL1sl_pos : 0 < Nat.add P_hi (fmulLo r_w_hi Q_hi))
    (hL1_lt_L2s : Nat.add P_hi (fmulHi r_w_hi Q_hi) < Nat.add P_hi (fmulLo (Nat.sub 65536 r_w_hi) Q_hi)) :
    let c_lo := Nat.sub 65536 r_w_hi
    let L1_hi := Nat.add P_hi (fmulHi r_w_hi Q_hi)
    let L1_s_lo := Nat.add P_hi (fmulLo r_w_hi Q_hi)
    let L2_s_lo := Nat.add P_hi (fmulLo c_lo Q_hi)
    let L2_s_hi := Nat.add P_hi (fmulHi c_lo Q_hi)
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
    toR (Nat.sub I_lo err_S2) ≤
      ∑ k ∈ Finset.Ico 1 (b1N - 1), ((k : ℝ) / (b1N : ℝ)) * (1 / (b1N : ℝ)) / (P_top + ((k : ℝ) / (b1N : ℝ)) * Q_top) ^ 2 := by
  intro c_lo L1_hi L1_s_lo L2_s_lo L2_s_hi lg_S2 pen_I I_lo err_S2
  have hb1_pos : (0 : ℝ) < (b1N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hPh_r : 0 < toR P_hi := (toR_pos toR htoR) hPh_pos
  have hQh_r : 0 < toR Q_hi := (toR_pos toR htoR) hQh_pos
  have hrwL_le65 : r_w_lo ≤ 65536 := by simp only [htoR] at hrwL1; exact_mod_cast (show (r_w_lo : ℝ) ≤ 65536 by linarith only [hrwL1])
  have hrwR_le65 : r_w_hi ≤ 65536 := by simp only [htoR] at hrwR1; exact_mod_cast (show (r_w_hi : ℝ) ≤ 65536 by linarith only [hrwR1])
  set a_r : ℝ := 1 / (b1N : ℝ)
  set c_r : ℝ := ((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ)
  have ha_pos : 0 < a_r := div_pos one_pos hb1_pos
  have hc_pos : 0 < c_r := div_pos (Nat.cast_pos.mpr (by omega)) hb1_pos
  have hrwL' : toR r_w_lo ≤ a_r := hrwL
  have hrwR' : a_r ≤ toR r_w_hi := hrwR
  have hcL_eq : toR c_lo = 1 - toR r_w_hi := by dsimp only [c_lo]; rw [(toR_sub_eq toR htoR) hrwR_le65, show toR 65536 = 1 by norm_num [htoR]]
  have hcL_le : toR c_lo ≤ c_r := by
    dsimp only [c_r]
    rw [hcL_eq, show ((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ) = 1 - 1 / (b1N : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ b1N)]; push_cast; field_simp [ne_of_gt hb1_pos]]
    linarith only [hrwR]
  have hrw_lt_c : toR r_w_hi < toR c_lo := by
    have h1 : toR L1_hi < toR L2_s_lo := by simp only [htoR]; exact div_lt_div_of_pos_right (by exact_mod_cast hL1_lt_L2s) (by norm_num)
    have h2 : toR P_hi + toR r_w_hi * toR Q_hi ≤ toR L1_hi := by dsimp only [L1_hi]; rw [(toR_add toR htoR)]; linarith only [(toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) r_w_hi Q_hi]
    have h3 : toR L2_s_lo ≤ toR P_hi + toR c_lo * toR Q_hi := by dsimp only [L2_s_lo]; rw [(toR_add toR htoR)]; linarith only [(toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) c_lo Q_hi]
    nlinarith only [h1, h2, h3, hQh_r]
  set S2_hi_val : ℝ := ∑ k ∈ Finset.Ico 1 (b1N - 1), (1 / (b1N : ℝ)) * (((k : ℝ) / (b1N : ℝ)) / (toR P_hi + ((k : ℝ) / (b1N : ℝ)) * toR Q_hi) ^ 2)
  set S2_val : ℝ := ∑ k ∈ Finset.Ico 1 (b1N - 1), ((k : ℝ) / (b1N : ℝ)) * (1 / (b1N : ℝ)) / (P_top + ((k : ℝ) / (b1N : ℝ)) * Q_top) ^ 2
  have hS2_mono : S2_hi_val ≤ S2_val := by
    refine Finset.sum_le_sum fun k _ => ?_
    have hkn : 0 ≤ (k : ℝ) / (b1N : ℝ) := div_nonneg (Nat.cast_nonneg k) (le_of_lt hb1_pos)
    have hd1 : 0 < P_top + (k : ℝ) / (b1N : ℝ) * Q_top := by nlinarith only [hP_pos, hQ_pos, hkn]
    have hd_le : (P_top + (k : ℝ) / (b1N : ℝ) * Q_top) ^ 2 ≤ (toR P_hi + (k : ℝ) / (b1N : ℝ) * toR Q_hi) ^ 2 := by
      have : P_top + (k : ℝ) / (b1N : ℝ) * Q_top ≤ toR P_hi + (k : ℝ) / (b1N : ℝ) * toR Q_hi := by nlinarith only [hP_ge, hQ_ge, hkn]
      nlinarith only [hd1, this]
    rw [show (1 / (b1N : ℝ)) * (((k : ℝ) / (b1N : ℝ)) / (toR P_hi + ((k : ℝ) / (b1N : ℝ)) * toR Q_hi) ^ 2) =
        ((k : ℝ) / (b1N : ℝ)) * (1 / (b1N : ℝ)) / (toR P_hi + ((k : ℝ) / (b1N : ℝ)) * toR Q_hi) ^ 2 by ring]
    exact div_le_div_of_nonneg_left (mul_nonneg hkn (div_nonneg zero_le_one (le_of_lt hb1_pos))) (sq_pos_of_pos hd1) hd_le
  refine le_trans ?_ hS2_mono
  set I_hi : ℝ := (Real.log ((toR P_hi + c_r * toR Q_hi) / (toR P_hi + a_r * toR Q_hi)) -
      toR P_hi * (c_r - a_r) * toR Q_hi / ((toR P_hi + a_r * toR Q_hi) * (toR P_hi + c_r * toR Q_hi))) / toR Q_hi ^ 2
  have hI_lo_le : toR I_lo ≤ I_hi := by
    have hI_sub : (Real.log ((toR P_hi + toR c_lo * toR Q_hi) / (toR P_hi + toR r_w_hi * toR Q_hi)) -
        toR P_hi * (toR c_lo - toR r_w_hi) * toR Q_hi / ((toR P_hi + toR r_w_hi * toR Q_hi) * (toR P_hi + toR c_lo * toR Q_hi))) / toR Q_hi ^ 2 ≤ I_hi := by
      dsimp only [I_hi]
      rw [← OMA.R_mo_264127_R1_H2_R1_H4_R1.g_S2_integral hPh_r hQh_r ((toR_nonneg toR htoR) r_w_hi) (le_of_lt hrw_lt_c),
          ← OMA.R_mo_264127_R1_H2_R1_H4_R1.g_S2_integral hPh_r hQh_r (le_of_lt ha_pos) (le_trans hrwR' (le_trans (le_of_lt hrw_lt_c) hcL_le))]
      have hcont : ContinuousOn (fun t => t / (toR P_hi + t * toR Q_hi) ^ 2) (Set.Icc a_r c_r) := fun t ht =>
        continuousAt_id.div ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).pow 2)
          (ne_of_gt (sq_pos_of_pos (add_pos_of_pos_of_nonneg hPh_r (mul_nonneg (le_trans (le_of_lt ha_pos) ht.1) (le_of_lt hQh_r))))) |>.continuousWithinAt
      have h1 : IntervalIntegrable (fun t => t / (toR P_hi + t * toR Q_hi) ^ 2) MeasureTheory.volume a_r (toR r_w_hi) :=
        (hcont.mono (Set.Icc_subset_Icc_right (le_trans (le_of_lt hrw_lt_c) hcL_le))).intervalIntegrable_of_Icc hrwR'
      have h2 : IntervalIntegrable (fun t => t / (toR P_hi + t * toR Q_hi) ^ 2) MeasureTheory.volume (toR r_w_hi) (toR c_lo) :=
        (hcont.mono (Set.Icc_subset_Icc hrwR' hcL_le)).intervalIntegrable_of_Icc (le_of_lt hrw_lt_c)
      have h3 : IntervalIntegrable (fun t => t / (toR P_hi + t * toR Q_hi) ^ 2) MeasureTheory.volume (toR c_lo) c_r :=
        (hcont.mono (Set.Icc_subset_Icc_left (le_trans hrwR' (le_of_lt hrw_lt_c)))).intervalIntegrable_of_Icc hcL_le
      have hnn1 : 0 ≤ ∫ t in a_r..(toR r_w_hi), t / (toR P_hi + t * toR Q_hi) ^ 2 :=
        intervalIntegral.integral_nonneg hrwR' fun t ht => div_nonneg (le_trans (le_of_lt ha_pos) ht.1) (sq_nonneg _)
      have hnn3 : 0 ≤ ∫ t in (toR c_lo)..c_r, t / (toR P_hi + t * toR Q_hi) ^ 2 :=
        intervalIntegral.integral_nonneg hcL_le fun t ht => div_nonneg (le_trans ((toR_nonneg toR htoR) c_lo) ht.1) (sq_nonneg _)
      have hsp1 := intervalIntegral.integral_add_adjacent_intervals h1 h2
      have hsp2 := intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3
      linarith only [hsp1, hsp2, hnn1, hnn3]
    refine le_trans ?_ hI_sub
    have hd1 : 0 < toR P_hi + toR r_w_hi * toR Q_hi := by nlinarith only [hPh_r, hQh_r, (toR_nonneg toR htoR) r_w_hi]
    have hd2 : 0 < toR P_hi + toR c_lo * toR Q_hi := by nlinarith only [hPh_r, hQh_r, (toR_nonneg toR htoR) c_lo]
    have hlg_le : toR lg_S2 ≤ Real.log ((toR P_hi + toR c_lo * toR Q_hi) / (toR P_hi + toR r_w_hi * toR Q_hi)) := by
      have hrat : toR (fdivLo L2_s_lo L1_hi) ≤ (toR P_hi + toR c_lo * toR Q_hi) / (toR P_hi + toR r_w_hi * toR Q_hi) :=
        (fdivLo_sound S hS toR htoR fdivLo hfdivLo) (by dsimp only [L2_s_lo]; rw [(toR_add toR htoR)]; linarith only [(toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) c_lo Q_hi]) hd1
          (by dsimp only [L1_hi]; rw [(toR_add toR htoR)]; linarith only [(toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) r_w_hi Q_hi])
      have hge1 : 1 ≤ (toR P_hi + toR c_lo * toR Q_hi) / (toR P_hi + toR r_w_hi * toR Q_hi) :=
        (one_le_div hd1).mpr (by nlinarith only [hrw_lt_c, hQh_r])
      exact (logLoFast_sound S hS letNN hletNN toR htoR fmulLo hfmulLo fdivLo hfdivLo logLoFast hlogLoFast) hrat hge1
    have hpen_ge : toR P_hi * (toR c_lo - toR r_w_hi) * toR Q_hi / ((toR P_hi + toR r_w_hi * toR Q_hi) * (toR P_hi + toR c_lo * toR Q_hi)) ≤ toR pen_I := by
      have hdiff_eq : toR P_hi * (toR c_lo - toR r_w_hi) * toR Q_hi / ((toR P_hi + toR r_w_hi * toR Q_hi) * (toR P_hi + toR c_lo * toR Q_hi)) =
          toR P_hi / (toR P_hi + toR r_w_hi * toR Q_hi) - toR P_hi / (toR P_hi + toR c_lo * toR Q_hi) := by
        field_simp [ne_of_gt hd1, ne_of_gt hd2]; ring
      rw [hdiff_eq]
      have ha : toR P_hi / (toR P_hi + toR r_w_hi * toR Q_hi) ≤ toR (fdivHi P_hi L1_s_lo) :=
        (fdivHi_sound S hS toR htoR fdivHi hfdivHi) (le_of_lt hPh_r) (le_refl _)
          (by dsimp only [L1_s_lo]; rw [(toR_add toR htoR)]; linarith only [(toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) r_w_hi Q_hi])
          hL1sl_pos
      have hb : toR (fdivLo P_hi L2_s_hi) ≤ toR P_hi / (toR P_hi + toR c_lo * toR Q_hi) :=
        (fdivLo_sound S hS toR htoR fdivLo hfdivLo) (le_refl _) hd2 (by dsimp only [L2_s_hi]; rw [(toR_add toR htoR)]; linarith only [(toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) c_lo Q_hi])
      rcases le_or_gt (fdivLo P_hi L2_s_hi) (fdivHi P_hi L1_s_lo) with h | h
      · dsimp only [pen_I]; rw [(toR_sub_eq toR htoR) h]; linarith only [ha, hb]
      · have : toR (fdivHi P_hi L1_s_lo) ≤ toR (fdivLo P_hi L2_s_hi) := (toR_mono toR htoR) (le_of_lt h)
        linarith only [ha, hb, this, (toR_nonneg toR htoR) pen_I]
    have hnum_le : toR (Nat.sub lg_S2 pen_I) ≤
        Real.log ((toR P_hi + toR c_lo * toR Q_hi) / (toR P_hi + toR r_w_hi * toR Q_hi)) -
        toR P_hi * (toR c_lo - toR r_w_hi) * toR Q_hi / ((toR P_hi + toR r_w_hi * toR Q_hi) * (toR P_hi + toR c_lo * toR Q_hi)) := by
      rcases le_or_gt pen_I lg_S2 with h | h
      · rw [(toR_sub_eq toR htoR) h]; linarith only [hlg_le, hpen_ge]
      · rw [(toR_sub_eq_zero toR htoR) (le_of_lt h)]
        have hnn : 0 ≤ ∫ t in (toR r_w_hi)..(toR c_lo), t / (toR P_hi + t * toR Q_hi) ^ 2 :=
          intervalIntegral.integral_nonneg (le_of_lt hrw_lt_c) fun t ht => div_nonneg (le_trans ((toR_nonneg toR htoR) r_w_hi) ht.1) (sq_nonneg _)
        rw [OMA.R_mo_264127_R1_H2_R1_H4_R1.g_S2_integral hPh_r hQh_r ((toR_nonneg toR htoR) r_w_hi) (le_of_lt hrw_lt_c)] at hnn
        have hq2 := sq_pos_of_pos hQh_r
        exact (div_nonneg_iff.mp hnn).elim (fun x => x.1) (fun x => by linarith only [x.2, hq2])
    exact (fdivLo_sound S hS toR htoR fdivLo hfdivLo) hnum_le (sq_pos_of_pos hQh_r) (by have := (toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) Q_hi Q_hi; linarith only [this, sq (toR Q_hi)])
  have hrb := OMA.R_mo_264127_R1_H2_R1_H4_R1.S2_riemann_bound b1N (by omega) hPh_r hQh_r
  have hrb1 : toR P_hi ≤ a_r * toR Q_hi → I_hi ≤ S2_hi_val := hrb.1
  have hrb2 : I_hi + a_r * (a_r / (toR P_hi + a_r * toR Q_hi) ^ 2) - a_r * (1 / (4 * toR P_hi * toR Q_hi)) ≤ S2_hi_val := hrb.2.1
  have hrb3 : c_r * toR Q_hi ≤ toR P_hi → I_hi + a_r * (a_r / (toR P_hi + a_r * toR Q_hi) ^ 2) - a_r * (c_r / (toR P_hi + c_r * toR Q_hi) ^ 2) ≤ S2_hi_val := hrb.2.2
  have hS2_nn : 0 ≤ S2_hi_val := Finset.sum_nonneg fun k _ =>
    mul_nonneg (div_nonneg zero_le_one (le_of_lt hb1_pos)) (div_nonneg (div_nonneg (Nat.cast_nonneg k) (le_of_lt hb1_pos)) (sq_nonneg _))
  dsimp only [err_S2]
  cases hple : Nat.ble P_hi (fmulLo r_w_lo Q_hi)
  · 
    dsimp -zeta -zetaDelta only
    set ga_lo := fdivLo (fmulLo r_w_lo r_w_lo) (fmulHi L1_hi L1_hi)
    have hga_le : toR ga_lo ≤ a_r * (a_r / (toR P_hi + a_r * toR Q_hi) ^ 2) := by
      rw [show a_r * (a_r / (toR P_hi + a_r * toR Q_hi) ^ 2) = a_r ^ 2 / (toR P_hi + a_r * toR Q_hi) ^ 2 by ring]
      have hnum : toR (fmulLo r_w_lo r_w_lo) ≤ a_r ^ 2 := by
        have h1 := (fmulLo_sound S hS toR htoR fmulLo hfmulLo) hrwL' hrwL'; linarith only [h1, sq a_r]
      have hd_pos : 0 < toR P_hi + a_r * toR Q_hi := add_pos hPh_r (mul_pos ha_pos hQh_r)
      have hden : (toR P_hi + a_r * toR Q_hi) ^ 2 ≤ toR (fmulHi L1_hi L1_hi) := by
        have h1 : toR P_hi + a_r * toR Q_hi ≤ toR L1_hi := by
          dsimp only [L1_hi]; rw [(toR_add toR htoR)]
          have := (fmulHi_sound S hS toR htoR fmulHi hfmulHi) (le_of_lt ha_pos) hrwR' (le_of_lt hQh_r) (le_refl _)
          linarith only [this]
        have h2 := (toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) L1_hi L1_hi
        nlinarith only [h1, h2, hd_pos, sq (toR L1_hi)]
      exact (fdivLo_sound S hS toR htoR fdivLo hfdivLo) hnum (sq_pos_of_pos hd_pos) hden
    have hsub_of : ∀ e : Nat, (I_hi - S2_hi_val ≤ toR e ∨ I_lo ≤ e) → toR (Nat.sub I_lo e) ≤ S2_hi_val := fun e he => by
      rcases le_or_gt e I_lo with h | h
      · rcases he with h1 | h2
        · rw [(toR_sub_eq toR htoR) h]; linarith only [hI_lo_le, h1]
        · rw [(toR_sub_eq_zero toR htoR) h2]; exact hS2_nn
      · rw [(toR_sub_eq_zero toR htoR) (le_of_lt h)]; exact hS2_nn
    set d_pq := Nat.mul 4 (fmulLo P_hi Q_hi)
    set e1 := match d_pq with | 0 => I_lo | _ => Nat.sub (fdivHi r_w_hi d_pq) ga_lo
    have he1 : I_hi - S2_hi_val ≤ toR e1 ∨ I_lo ≤ e1 := by
      dsimp only [e1]; cases hdpq : d_pq with
      | zero => simp -zeta -zetaDelta only; exact Or.inr (le_refl _)
      | succ n =>
        simp -zeta -zetaDelta only; rw [← hdpq]
        refine Or.inl ?_
        have hdpq_pos : 0 < d_pq := by rw [hdpq]; exact Nat.succ_pos n
        have hfd : a_r * (1 / (4 * toR P_hi * toR Q_hi)) ≤ toR (fdivHi r_w_hi d_pq) := by
          rw [show a_r * (1 / (4 * toR P_hi * toR Q_hi)) = a_r / (4 * (toR P_hi * toR Q_hi)) by ring]
          exact (fdivHi_sound S hS toR htoR fdivHi hfdivHi) (le_of_lt ha_pos) hrwR'
            (by dsimp only [d_pq]; rw [(toR_mul_nat toR htoR)]; push_cast; linarith only [(toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) P_hi Q_hi])
            hdpq_pos
        rcases le_or_gt ga_lo (fdivHi r_w_hi d_pq) with h | h
        · rw [(toR_sub_eq toR htoR) h]; linarith only [hrb2, hfd, hga_le]
        · have : toR (fdivHi r_w_hi d_pq) ≤ toR ga_lo := (toR_mono toR htoR) (le_of_lt h)
          linarith only [hrb2, hfd, hga_le, this, (toR_nonneg toR htoR) (Nat.sub (fdivHi r_w_hi d_pq) ga_lo)]
    set d_qq := Nat.mul 16 (fmulLo Q_hi Q_hi)
    set e2 := match d_qq with | 0 => I_lo | _ => fdivHi 65536 d_qq
    have he2 : I_hi - S2_hi_val ≤ toR e2 ∨ I_lo ≤ e2 := by
      dsimp only [e2]; cases hdqq : d_qq with
      | zero => simp -zeta -zetaDelta only; exact Or.inr (le_refl _)
      | succ n =>
        simp -zeta -zetaDelta only; rw [← hdqq]
        refine Or.inl ?_
        have hdqq_pos : 0 < d_qq := by rw [hdqq]; exact Nat.succ_pos n
        have hfd : 1 / (16 * toR Q_hi ^ 2) ≤ toR (fdivHi 65536 d_qq) :=
          (fdivHi_sound S hS toR htoR fdivHi hfdivHi) zero_le_one (by norm_num [htoR])
            (by dsimp only [d_qq]; rw [(toR_mul_nat toR htoR)]; push_cast; linarith only [(toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) Q_hi Q_hi, sq (toR Q_hi)])
            hdqq_pos
        rcases le_or_gt (toR P_hi) (a_r * toR Q_hi) with hpq | hpq
        · have h1 := hrb1 hpq
          linarith only [h1, hfd, div_nonneg zero_le_one (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (sq_nonneg (toR Q_hi)))]
        · have h1 := OMA.R_mo_264127_R1_H2_R1_H4_R1.S2_err_le_inv16 ha_pos hQh_r (le_of_lt hpq)
          have heq1 : a_r * (1 / (4 * toR P_hi * toR Q_hi)) = a_r / (4 * toR P_hi * toR Q_hi) := by ring
          linarith only [h1, hrb2, hfd, heq1]
    set em := nmin e1 e2
    have hem : I_hi - S2_hi_val ≤ toR em ∨ I_lo ≤ em := by
      dsimp only [em]; simp only [hnmin]; cases Nat.ble e1 e2
      · exact he2
      · exact he1
    change toR (Nat.sub I_lo (match Nat.ble (fmulHi (Nat.sub 65536 r_w_lo) Q_hi) P_hi with
      | false => em
      | true =>
        let d_l2 := fmulLo L2_s_lo L2_s_lo
        match d_l2 with | 0 => em | _ => nmin em (Nat.sub (fdivHi (fmulHi r_w_hi (Nat.sub 65536 r_w_lo)) d_l2) ga_lo))) ≤ S2_hi_val
    cases hcP : Nat.ble (fmulHi (Nat.sub 65536 r_w_lo) Q_hi) P_hi
    · dsimp -zeta -zetaDelta only; exact hsub_of em hem
    · dsimp -zeta -zetaDelta only
      set d_l2 := fmulLo L2_s_lo L2_s_lo
      change toR (Nat.sub I_lo (match d_l2 with | 0 => em | _ => nmin em (Nat.sub (fdivHi (fmulHi r_w_hi (Nat.sub 65536 r_w_lo)) d_l2) ga_lo))) ≤ S2_hi_val
      cases hdl2 : d_l2 with
      | zero => simp -zeta -zetaDelta only; exact hsub_of em hem
      | succ n =>
        simp -zeta -zetaDelta only; rw [← hdl2]
        have hdl2_pos : 0 < d_l2 := by rw [hdl2]; exact Nat.succ_pos n
        have hcQ_le : c_r * toR Q_hi ≤ toR P_hi := by
          have h1 : toR (fmulHi (Nat.sub 65536 r_w_lo) Q_hi) ≤ toR P_hi := (toR_mono toR htoR) (Nat.le_of_ble_eq_true hcP)
          have hc_le : c_r ≤ 1 - toR r_w_lo := by
            dsimp only [c_r]; rw [Nat.cast_sub (by omega : 1 ≤ b1N)]; push_cast
            have : ((b1N : ℝ) - 1) / (b1N : ℝ) = 1 - 1 / (b1N : ℝ) := by field_simp [ne_of_gt hb1_pos]
            linarith only [this, hrwL]
          have h2 : c_r * toR Q_hi ≤ toR (fmulHi (Nat.sub 65536 r_w_lo) Q_hi) :=
            (fmulHi_sound S hS toR htoR fmulHi hfmulHi) (le_of_lt hc_pos) (by rw [(toR_sub_eq toR htoR) hrwL_le65, show toR 65536 = 1 by norm_num [htoR]]; exact hc_le)
              (le_of_lt hQh_r) (le_refl _)
          linarith only [h1, h2]
        have he3 : I_hi - S2_hi_val ≤ toR (Nat.sub (fdivHi (fmulHi r_w_hi (Nat.sub 65536 r_w_lo)) d_l2) ga_lo) := by
          have h3 := hrb3 hcQ_le
          have hnum : a_r * c_r ≤ toR (fmulHi r_w_hi (Nat.sub 65536 r_w_lo)) :=
            (fmulHi_sound S hS toR htoR fmulHi hfmulHi) (le_of_lt ha_pos) hrwR' (le_of_lt hc_pos)
              (by rw [(toR_sub_eq toR htoR) hrwL_le65, show toR 65536 = 1 by norm_num [htoR]]; dsimp only [c_r]; rw [Nat.cast_sub (by omega : 1 ≤ b1N)]; push_cast
                  have : ((b1N : ℝ) - 1) / (b1N : ℝ) = 1 - 1 / (b1N : ℝ) := by field_simp [ne_of_gt hb1_pos]
                  linarith only [this, hrwL])
          have hden : toR d_l2 ≤ (toR P_hi + c_r * toR Q_hi) ^ 2 := by
            have h1 : toR L2_s_lo ≤ toR P_hi + c_r * toR Q_hi := by
              dsimp only [L2_s_lo]; rw [(toR_add toR htoR)]
              have := (fmulLo_sound S hS toR htoR fmulLo hfmulLo) hcL_le (le_refl (toR Q_hi)); linarith only [this]
            have h2 := (fmulLo_sound S hS toR htoR fmulLo hfmulLo) h1 h1; linarith only [h2, sq (toR P_hi + c_r * toR Q_hi)]
          have hfd : a_r * (c_r / (toR P_hi + c_r * toR Q_hi) ^ 2) ≤ toR (fdivHi (fmulHi r_w_hi (Nat.sub 65536 r_w_lo)) d_l2) := by
            rw [show a_r * (c_r / (toR P_hi + c_r * toR Q_hi) ^ 2) = (a_r * c_r) / (toR P_hi + c_r * toR Q_hi) ^ 2 by ring]
            exact (fdivHi_sound S hS toR htoR fdivHi hfdivHi) (mul_nonneg (le_of_lt ha_pos) (le_of_lt hc_pos)) hnum hden hdl2_pos
          rcases le_or_gt ga_lo (fdivHi (fmulHi r_w_hi (Nat.sub 65536 r_w_lo)) d_l2) with h | h
          · rw [(toR_sub_eq toR htoR) h]; linarith only [h3, hfd, hga_le]
          · have : toR (fdivHi (fmulHi r_w_hi (Nat.sub 65536 r_w_lo)) d_l2) ≤ toR ga_lo := (toR_mono toR htoR) (le_of_lt h)
            linarith only [h3, hfd, hga_le, this, (toR_nonneg toR htoR) (Nat.sub (fdivHi (fmulHi r_w_hi (Nat.sub 65536 r_w_lo)) d_l2) ga_lo)]
        refine hsub_of _ ?_
        simp only [hnmin]; cases Nat.ble em (Nat.sub (fdivHi (fmulHi r_w_hi (Nat.sub 65536 r_w_lo)) d_l2) ga_lo)
        · exact Or.inl he3
        · exact hem
  · 
    dsimp -zeta -zetaDelta only
    rw [show Nat.sub I_lo 0 = I_lo from Nat.sub_zero _]
    have hPaQ : toR P_hi ≤ a_r * toR Q_hi :=
      le_trans ((toR_mono toR htoR) (Nat.le_of_ble_eq_true hple)) ((fmulLo_sound S hS toR htoR fmulLo hfmulLo) hrwL' (le_refl _))
    exact le_trans hI_lo_le (hrb1 hPaQ)
end

section
include S hS toR htoR nmax hnmax band hband ngt hngt fmulLo hfmulLo fdivLo hfdivLo
lemma rprodT3One_omp_le {d m : ℕ} {X0 : ℝ} {sR_r pR wL wR X1_gap_lo gL_i : Nat}
    (hm : 1 ≤ m) (hb5 : m + 5 ≤ d) (hX0_lt1 : X0 < 1)
    (hpX0 : 1 / ((d - 1 : ℕ) : ℝ) < X0)
    (hsR : ((d - m : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ) ≤ toR sR_r)
    (hpR : 1 / ((d - 1 : ℕ) : ℝ) ≤ toR pR) (hpR1 : toR pR ≤ 1)
    (hwL : toR wL ≤ 1 / ((d - m : ℕ) : ℝ)) (hwR : 1 / ((d - m : ℕ) : ℝ) ≤ toR wR) (hwR3 : 3 * toR wR < 1)
    (hX1g_le : toR X1_gap_lo ≤ X0 + (1 : ℝ) / ((d - 1 - m : ℕ) : ℝ) * (1 - X0) - 1 / ((d - 1 : ℕ) : ℝ))
    (hgL : toR gL_i ≤ (X0 - 1 / ((d - 1 : ℕ) : ℝ)) / (1 - 1 / ((d - 1 : ℕ) : ℝ))) :
    let D1 : ℝ := ↑(d - 1); let p : ℝ := 1 / D1; let b1N : ℕ := d - 1 - m
    let X1 : ℝ := X0 + (1 : ℝ) / (b1N : ℝ) * (1 - X0)
    let omp0 := nmax (fdivLo X1_gap_lo (Nat.add pR X1_gap_lo)) 32768
    let ompX1_lo := match band (ngt wR 0) (ngt sR_r 0) with
      | false => omp0
      | true =>
        let num_r := fmulLo (Nat.sub 65536 pR) (Nat.add (fdivLo gL_i wR) (fdivLo (Nat.sub 65536 gL_i) (Nat.sub 65536 wL)))
        nmax omp0 (fdivLo num_r (Nat.add num_r sR_r))
    toR ompX1_lo ≤ (X1 - p) / X1 := by
  intro D1 p b1N X1 omp0 ompX1_lo
  set b : ℝ := ↑(d - m); set w : ℝ := 1 / b
  have hb_ge5 : (5 : ℝ) ≤ b := by dsimp only [b]; exact_mod_cast (show 5 ≤ d - m by omega)
  have hb_pos : 0 < b := by linarith only [hb_ge5]
  have hb1_pos : (0 : ℝ) < (b1N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD1_pos : 0 < D1 := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := div_pos one_pos hD1_pos
  have hw_pos : 0 < w := div_pos one_pos hb_pos
  have h1w_pos : 0 < 1 - w := by dsimp only [w]; rw [sub_pos, div_lt_one hb_pos]; linarith only [hb_ge5]
  have hb1_eq : (b1N : ℝ) = b - 1 := by
    have h : b1N + 1 = d - m := by omega
    have h' : (b1N : ℝ) + 1 = b := by dsimp only [b]; exact_mod_cast h
    linarith only [h']
  have hrw_eq : 1 / (b1N : ℝ) = w / (1 - w) := by
    have hbm1 : 0 < b - 1 := by linarith only [hb1_pos, hb1_eq]
    dsimp only [w]; rw [hb1_eq]; field_simp [ne_of_gt hb_pos, ne_of_gt hbm1]
  have hps_eq : p = (((d - m : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ)) * w := by
    have hbm_ne : ((d - m : ℕ) : ℝ) ≠ 0 := ne_of_gt hb_pos
    dsimp only [p, w, D1, b]; field_simp [ne_of_gt hD1_pos, hbm_ne]
  have hX1_pos : 0 < X1 := by
    dsimp only [X1]
    have : 0 ≤ (1 : ℝ) / (b1N : ℝ) * (1 - X0) := mul_nonneg (div_nonneg zero_le_one (le_of_lt hb1_pos)) (by linarith only [hX0_lt1])
    linarith only [hp_pos, hpX0, this]
  have hpR_le65 : pR ≤ 65536 := by simp only [htoR] at hpR1; exact_mod_cast (show (pR : ℝ) ≤ 65536 by linarith only [hpR1])
  have hwL_le65 : wL ≤ 65536 := by
    have : toR wL ≤ 1 := by linarith only [hwL, hwR, hwR3, (toR_nonneg toR htoR) wR]
    simp only [htoR] at this; exact_mod_cast (show (wL : ℝ) ≤ 65536 by linarith only [this])
  have homp0_le : toR omp0 ≤ (X1 - p) / X1 := by
    have hhalf : (1 : ℝ) / 2 ≤ (X1 - p) / X1 := by
      rw [div_le_div_iff₀ (by norm_num) hX1_pos]
      have h2p : 2 * p ≤ X1 := by
        dsimp only [X1]
        have : p ≤ 1 / (b1N : ℝ) * (1 - p) := by
          have hb1_le : (b1N : ℝ) ≤ D1 - 1 := by
            have h : b1N + 1 ≤ d - 1 := by omega
            have h' : (b1N : ℝ) + 1 ≤ D1 := by dsimp only [D1]; exact_mod_cast h
            linarith only [h']
          have h1p : 1 - p = (D1 - 1) / D1 := by dsimp only [p]; field_simp [ne_of_gt hD1_pos]
          rw [h1p, show 1 / (b1N : ℝ) * ((D1 - 1) / D1) = ((D1 - 1) / (b1N : ℝ)) * (1 / D1) by ring]
          have hge1 : 1 ≤ (D1 - 1) / (b1N : ℝ) := (one_le_div hb1_pos).mpr hb1_le
          dsimp only [p]; nlinarith only [hge1, hp_pos]
        have hinc : p + 1 / (b1N : ℝ) * (1 - p) ≤ X0 + 1 / (b1N : ℝ) * (1 - X0) := by
          have : 1 / (b1N : ℝ) ≤ 1 := (div_le_one hb1_pos).mpr (by exact_mod_cast (show 1 ≤ b1N by omega))
          nlinarith only [hpX0, this]
        linarith only [this, hinc]
      linarith only [h2p]
    have hfrac : toR (fdivLo X1_gap_lo (Nat.add pR X1_gap_lo)) ≤ (X1 - p) / X1 := by
      have hX1g' : toR X1_gap_lo ≤ X1 - p := hX1g_le
      have hpR' : p ≤ toR pR := hpR
      have hd_pos : 0 < toR pR + toR X1_gap_lo := lt_of_lt_of_le hp_pos (by linarith only [hpR', (toR_nonneg toR htoR) X1_gap_lo])
      have h1 : toR (fdivLo X1_gap_lo (Nat.add pR X1_gap_lo)) ≤ toR X1_gap_lo / (toR pR + toR X1_gap_lo) :=
        (fdivLo_sound S hS toR htoR fdivLo hfdivLo) (le_refl _) hd_pos (by rw [(toR_add toR htoR)])
      have h2 : toR X1_gap_lo / (toR pR + toR X1_gap_lo) ≤ (X1 - p) / X1 := by
        rw [div_le_div_iff₀ hd_pos hX1_pos]; nlinarith only [hX1g', hpR', hp_pos, (toR_nonneg toR htoR) X1_gap_lo]
      exact le_trans h1 h2
    dsimp only [omp0]; simp only [hnmax]; cases Nat.ble (fdivLo X1_gap_lo (Nat.add pR X1_gap_lo)) 32768
    · exact hfrac
    · rw [show toR 32768 = 1 / 2 by norm_num [htoR]]; exact hhalf
  dsimp only [ompX1_lo]; cases hws : band (ngt wR 0) (ngt sR_r 0)
  · dsimp -zeta -zetaDelta only; exact homp0_le
  · dsimp -zeta -zetaDelta only
    have hws' := (band_eq_true' band hband).mp hws
    have hsR_pos : 0 < toR sR_r := (toR_pos toR htoR) ((ngt_eq_true ngt hngt).mp hws'.2)
    set num_r := fmulLo (Nat.sub 65536 pR) (Nat.add (fdivLo gL_i wR) (fdivLo (Nat.sub 65536 gL_i) (Nat.sub 65536 wL)))
    have hnum_le : toR num_r ≤ (X1 - p) / p * toR sR_r := by
      set g_r : ℝ := (X0 - p) / (1 - p)
      have hgL' : toR gL_i ≤ g_r := hgL
      have h1p_pos : 0 < 1 - p := by
        have h1lt : (1 : ℝ) < D1 := by dsimp only [D1]; exact_mod_cast (show 1 < d - 1 by omega)
        dsimp only [p]; rw [sub_pos, div_lt_one hD1_pos]; exact h1lt
      have hg_lt1 : g_r < 1 := (div_lt_one h1p_pos).mpr (by linarith only [hX0_lt1])
      have hgL_le65 : gL_i ≤ 65536 := by
        have : toR gL_i < 1 := lt_of_le_of_lt hgL' hg_lt1
        simp only [htoR] at this; exact_mod_cast (show (gL_i : ℝ) ≤ 65536 by linarith only [this])
      have hs_pos : 0 < ((d - m : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ) := div_pos hb_pos hD1_pos
      have hX1_id : (X1 - p) / p = (1 - p) * (g_r / w + (1 - g_r) / (1 - w)) / (((d - m : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ)) := by
        have hX0_g : X0 - p = (1 - p) * g_r := by dsimp only [g_r]; field_simp [ne_of_gt h1p_pos]
        have h1X0_g : 1 - X0 = (1 - p) * (1 - g_r) := by linarith only [hX0_g]
        dsimp only [X1]
        rw [hrw_eq, show X0 + w / (1 - w) * (1 - X0) - p = (X0 - p) + w / (1 - w) * (1 - X0) by ring, hX0_g, h1X0_g, hps_eq]
        field_simp [ne_of_gt hw_pos, ne_of_gt h1w_pos, ne_of_gt hs_pos]
      have hstep1 : toR (Nat.add (fdivLo gL_i wR) (fdivLo (Nat.sub 65536 gL_i) (Nat.sub 65536 wL))) ≤ g_r / w + (1 - g_r) / (1 - w) := by
        rw [(toR_add toR htoR)]
        have ha : toR (fdivLo gL_i wR) ≤ toR gL_i / w := (fdivLo_sound S hS toR htoR fdivLo hfdivLo) (le_refl _) hw_pos hwR
        have hb : toR (fdivLo (Nat.sub 65536 gL_i) (Nat.sub 65536 wL)) ≤ (1 - toR gL_i) / (1 - w) :=
          (fdivLo_sound S hS toR htoR fdivLo hfdivLo) (by rw [(toR_sub_eq toR htoR) hgL_le65, show toR 65536 = 1 by norm_num [htoR]]) h1w_pos
            (by rw [(toR_sub_eq toR htoR) hwL_le65, show toR 65536 = 1 by norm_num [htoR]]; linarith only [hwL])
        have hinc : toR gL_i / w + (1 - toR gL_i) / (1 - w) ≤ g_r / w + (1 - g_r) / (1 - w) := by
          have hdiff : (g_r / w + (1 - g_r) / (1 - w)) - (toR gL_i / w + (1 - toR gL_i) / (1 - w)) = (g_r - toR gL_i) * (1 - 2 * w) / (w * (1 - w)) := by
            field_simp [ne_of_gt hw_pos, ne_of_gt h1w_pos]; ring
          have h12 : 0 ≤ 1 - 2 * w := by linarith only [hwR, hwR3, hw_pos]
          have hnn : 0 ≤ (g_r - toR gL_i) * (1 - 2 * w) / (w * (1 - w)) := div_nonneg (mul_nonneg (by linarith only [hgL']) h12) (le_of_lt (mul_pos hw_pos h1w_pos))
          linarith only [hdiff, hnn]
        linarith only [ha, hb, hinc]
      have hnum1 : toR num_r ≤ (1 - p) * (g_r / w + (1 - g_r) / (1 - w)) :=
        (fmulLo_sound S hS toR htoR fmulLo hfmulLo) (by rw [(toR_sub_eq toR htoR) hpR_le65, show toR 65536 = 1 by norm_num [htoR]]; linarith only [hpR]) hstep1
      have hmul : (1 - p) * (g_r / w + (1 - g_r) / (1 - w)) ≤ (X1 - p) / p * toR sR_r := by
        rw [hX1_id, div_mul_eq_mul_div, le_div_iff₀ hs_pos]
        exact mul_le_mul_of_nonneg_left hsR (le_trans ((toR_nonneg toR htoR) num_r) hnum1)
      exact le_trans hnum1 hmul
    have hfrac2 : toR (fdivLo num_r (Nat.add num_r sR_r)) ≤ (X1 - p) / X1 := by
      have hd_pos : 0 < toR num_r + toR sR_r := by linarith only [(toR_nonneg toR htoR) num_r, hsR_pos]
      have h1 : toR (fdivLo num_r (Nat.add num_r sR_r)) ≤ toR num_r / (toR num_r + toR sR_r) :=
        (fdivLo_sound S hS toR htoR fdivLo hfdivLo) (le_refl _) hd_pos (by rw [(toR_add toR htoR)])
      have h2 : toR num_r / (toR num_r + toR sR_r) ≤ (X1 - p) / X1 := by
        rw [div_le_div_iff₀ hd_pos hX1_pos]
        have : toR num_r * p ≤ (X1 - p) * toR sR_r := by
          have := mul_le_mul_of_nonneg_right hnum_le (le_of_lt hp_pos)
          rwa [show (X1 - p) / p * toR sR_r * p = (X1 - p) * toR sR_r by field_simp [ne_of_gt hp_pos]] at this
        linarith only [this]
      exact le_trans h1 h2
    change toR (nmax omp0 (fdivLo num_r (Nat.add num_r sR_r))) ≤ (X1 - p) / X1
    simp only [hnmax]; cases Nat.ble omp0 (fdivLo num_r (Nat.add num_r sR_r))
    · exact homp0_le
    · exact hfrac2
end

section
include xVDef hxVDef S hS toR htoR band hband ngt hngt mkON2 hmkON2 fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo
lemma rprodT3One_final_le {d m : ℕ} {θ0 θW r0A : ℝ}
    {pL pR r_w_lo r_w_hi X0_lo XW_lo XW_hi E_lo ratio_XW_X1 ompX1_lo r0A_lo r0A_hi out cad : Nat}
    (hm : 1 ≤ m) (hb5 : m + 5 ≤ d) (hθ0W : θ0 ≤ θW) (hθW1 : θW ≤ 1)
    (hx0_gt1 : 1 < xVDef d m θ0) (hr0A_pos : 0 < r0A)
    (hpL : toR pL ≤ 1 / ((d - 1 : ℕ) : ℝ)) (hpR : 1 / ((d - 1 : ℕ) : ℝ) ≤ toR pR)
    (hrwL : toR r_w_lo ≤ 1 / ((d - 1 - m : ℕ) : ℝ)) (hrwR : 1 / ((d - 1 - m : ℕ) : ℝ) ≤ toR r_w_hi)
    (hX0L : toR X0_lo ≤ xVDef d m θ0 / ↑(d - 1))
    (hXWL : toR XW_lo ≤ xVDef d m θW / ↑(d - 1))
    (hXWR : xVDef d m θW / ↑(d - 1) ≤ toR XW_hi) (hXWh_lt65 : XW_hi < 65536)
    (hdXW_X0 : xVDef d m θ0 / ↑(d - 1) - toR X0_lo ≤ xVDef d m θW / ↑(d - 1) - toR XW_lo)
    (hr0A_lo : toR r0A_lo ≤ r0A) (hr0A_hi : r0A ≤ toR r0A_hi)
    (hrat_ge : let D1 : ℝ := ↑(d - 1); let b1N : ℕ := d - 1 - m
      let X0 := xVDef d m θ0 / D1; let XW := xVDef d m θW / D1
      XW / (X0 + ((1 : ℕ) : ℝ) / (b1N : ℝ) * (1 - X0)) ≤ toR ratio_XW_X1)
    (homp_le : let D1 : ℝ := ↑(d - 1); let p : ℝ := 1 / D1; let b1N : ℕ := d - 1 - m
      let X0 := xVDef d m θ0 / D1; let X1 := X0 + ((1 : ℕ) : ℝ) / (b1N : ℝ) * (1 - X0)
      toR ompX1_lo ≤ (X1 - p) / X1)
    (hRprod : let D1 : ℝ := ↑(d - 1); let p : ℝ := 1 / D1; let b1N : ℕ := d - 1 - m
      let X0 := xVDef d m θ0 / D1; let XW := xVDef d m θW / D1
      let Xk : ℕ → ℝ := fun k => X0 + (k : ℝ) / (b1N : ℝ) * (1 - X0)
      let XWk : ℕ → ℝ := fun k => XW + (k : ℝ) / (b1N : ℝ) * (1 - XW)
      1 + p * toR E_lo ≤ ∏ k ∈ Finset.Ico 1 (b1N - 1), (1 + p * ((Xk (k + 1) - XWk k) / (Xk (k + 1) * (XWk k - p)))))
    (hres :
      let xw_end_den := Nat.sub 65536 (Nat.add (fmulLo r_w_lo (Nat.sub 65536 XW_lo)) pL)
      let XW_end_lo := match xw_end_den with | 0 => XW_lo | _ => fdivLo XW_lo xw_end_den
      let end_den := Nat.sub 65536 (Nat.add (fmulLo r_w_lo (Nat.sub 65536 XW_hi)) pL)
      let end_lo := match end_den with | 0 => 65536 | _ => fdivLo 65536 end_den
      let XW_E_lo := fmulLo XW_lo E_lo
      let XW_comb_E := Nat.add (Nat.add XW_end_lo XW_E_lo) (fmulLo pL (fmulLo end_lo XW_E_lo))
      let sub_term := fmulLo ompX1_lo XW_comb_E
      let out_v := fmulHi r0A_hi (Nat.sub ratio_XW_X1 sub_term)
      let cad_v := match Nat.ble sub_term ratio_XW_X1 with
        | false => 0
        | true =>
          let omwp_lo := Nat.sub 65536 (Nat.add r_w_hi pR)
          let d_end_lo := match band (ngt end_den 0) (ngt xw_end_den 0) with
            | true => fdivLo omwp_lo (fmulHi end_den xw_end_den)
            | false => 0
          let C_E := Nat.add d_end_lo (Nat.add E_lo (fmulLo pL (fmulLo end_lo E_lo)))
          fmulLo r0A_lo (fmulLo ompX1_lo C_E)
      mkON2 out_v cad_v = Option.some (out, cad)) :
    let D1 : ℝ := ↑(d - 1); let p : ℝ := 1 / D1
    let X0 := xVDef d m θ0 / D1; let XW := xVDef d m θW / D1
    r0A * (XW * (1 - ∏ j ∈ Finset.Ico (m + 1) (d - 1),
      (xVDef d j θW * (xVDef d j θ0 - 1)) / (xVDef d j θ0 * (xVDef d j θW - 1))) / p) ≤
      toR out - toR cad * (X0 - toR X0_lo) := by
  intro D1 p X0 XW
  set b1N : ℕ := d - 1 - m
  set Xk : ℕ → ℝ := fun k => X0 + (k : ℝ) / (b1N : ℝ) * (1 - X0)
  set XWk : ℕ → ℝ := fun k => XW + (k : ℝ) / (b1N : ℝ) * (1 - XW)
  have hb1N_ge4 : 4 ≤ b1N := by omega
  have hb1_pos : (0 : ℝ) < (b1N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD1_pos : 0 < D1 := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := div_pos one_pos hD1_pos
  have hpX0 : p < X0 := div_lt_div_of_pos_right hx0_gt1 hD1_pos
  have hX0W : X0 ≤ XW := by
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hD1_pos)
    simp only [hxVDef]; have : (0 : ℝ) ≤ (d : ℝ) - 1 - (m : ℝ) := by
      have : (m : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (show m + 1 ≤ d by omega)
      linarith only [this]
    nlinarith only [hθ0W, this]
  have hXW_lt1 : XW < 1 := lt_of_le_of_lt hXWR (by simp only [htoR]; exact (div_lt_one (by norm_num)).mpr (by exact_mod_cast hXWh_lt65))
  have hX0_lt1 : X0 < 1 := lt_of_le_of_lt hX0W hXW_lt1
  have hXWL_le65 : XW_lo ≤ 65536 := by
    have : toR XW_lo < 1 := lt_of_le_of_lt hXWL hXW_lt1
    simp only [htoR] at this; exact_mod_cast (show (XW_lo : ℝ) ≤ 65536 by linarith only [this])
  have hX1_gt_p : p < Xk 1 := by
    dsimp only [Xk]; rw [Nat.cast_one]
    have : 0 ≤ (1 : ℝ) / (b1N : ℝ) * (1 - X0) := mul_nonneg (div_nonneg zero_le_one (le_of_lt hb1_pos)) (by linarith only [hX0_lt1])
    linarith only [hpX0, this]
  have hX1_pos : 0 < Xk 1 := lt_trans hp_pos hX1_gt_p
  have hrat_ge' : XW / Xk 1 ≤ toR ratio_XW_X1 := hrat_ge
  have homp_le' : toR ompX1_lo ≤ (Xk 1 - p) / Xk 1 := homp_le
  have hRprod' : 1 + p * toR E_lo ≤ ∏ k ∈ Finset.Ico 1 (b1N - 1), (1 + p * ((Xk (k + 1) - XWk k) / (Xk (k + 1) * (XWk k - p)))) := hRprod
  have hsh : ∏ j ∈ Finset.Ico (m + 1) (d - 1),
        (xVDef d j θW * (xVDef d j θ0 - 1)) / (xVDef d j θ0 * (xVDef d j θW - 1)) =
      ((Xk 1 - p) / Xk 1) * (XWk (b1N - 1) / (XWk (b1N - 1) - p)) *
        ∏ k ∈ Finset.Ico 1 (b1N - 1), (1 + p * ((Xk (k + 1) - XWk k) / (Xk (k + 1) * (XWk k - p)))) :=
    (OMA.R_mo_264127_R1_H2_R1_H4_R1.P1_shifted_id xVDef hxVDef) d m θ0 θW (by omega) hθ0W hθW1 hx0_gt1
  have hXW_bm1_eq : XWk (b1N - 1) - p = 1 - (1 / (b1N : ℝ)) * (1 - XW) - p := by
    dsimp only [XWk]; rw [Nat.cast_sub (by omega : 1 ≤ b1N)]; push_cast; field_simp [ne_of_gt hb1_pos]; ring
  have hXW_bm1_pos : 0 < XWk (b1N - 1) - p := by
    dsimp only [XWk]; have : 0 ≤ ((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ) * (1 - XW) := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hb1_pos)) (by linarith only [hXW_lt1]); linarith only [hpX0, hX0W, this]
  have hXW_bm1_lt1 : XWk (b1N - 1) - p < 1 := by
    rw [hXW_bm1_eq]; have : 0 < 1 / (b1N : ℝ) * (1 - XW) := mul_pos (div_pos one_pos hb1_pos) (by linarith only [hXW_lt1]); linarith only [hp_pos, this]
  have hP1_ge : ((Xk 1 - p) / Xk 1) * (XWk (b1N - 1) / (XWk (b1N - 1) - p)) * (1 + p * toR E_lo) ≤
      ∏ j ∈ Finset.Ico (m + 1) (d - 1), (xVDef d j θW * (xVDef d j θ0 - 1)) / (xVDef d j θ0 * (xVDef d j θW - 1)) := by
    rw [hsh]
    refine mul_le_mul_of_nonneg_left hRprod' ?_
    have hX1p_nn : 0 ≤ (Xk 1 - p) / Xk 1 := div_nonneg (by linarith only [hX1_gt_p]) (le_of_lt hX1_pos)
    have hXWb_nn : 0 ≤ XWk (b1N - 1) / (XWk (b1N - 1) - p) := div_nonneg (by linarith only [hXW_bm1_pos, hp_pos]) (le_of_lt hXW_bm1_pos)
    exact mul_nonneg hX1p_nn hXWb_nn
  have hT3_le_exact : XW * (1 - ∏ j ∈ Finset.Ico (m + 1) (d - 1),
        (xVDef d j θW * (xVDef d j θ0 - 1)) / (xVDef d j θ0 * (xVDef d j θW - 1))) / p ≤
      XW / Xk 1 - ((Xk 1 - p) / Xk 1) * (XW / (XWk (b1N - 1) - p) + XW * toR E_lo + p * toR E_lo * (XW / (XWk (b1N - 1) - p))) := by
    have h1 : 1 - ∏ j ∈ Finset.Ico (m + 1) (d - 1), (xVDef d j θW * (xVDef d j θ0 - 1)) / (xVDef d j θ0 * (xVDef d j θW - 1)) ≤
        1 - ((Xk 1 - p) / Xk 1) * (XWk (b1N - 1) / (XWk (b1N - 1) - p)) * (1 + p * toR E_lo) := by linarith only [hP1_ge]
    have hXW_nn : 0 ≤ XW := le_of_lt (lt_of_lt_of_le (lt_trans hp_pos hpX0) hX0W)
    have h2 : XW * (1 - ∏ j ∈ Finset.Ico (m + 1) (d - 1), (xVDef d j θW * (xVDef d j θ0 - 1)) / (xVDef d j θ0 * (xVDef d j θW - 1))) / p ≤
        XW * (1 - ((Xk 1 - p) / Xk 1) * (XWk (b1N - 1) / (XWk (b1N - 1) - p)) * (1 + p * toR E_lo)) / p :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hXW_nn) (le_of_lt hp_pos)
    have hid : XW * (1 - ((Xk 1 - p) / Xk 1) * (XWk (b1N - 1) / (XWk (b1N - 1) - p)) * (1 + p * toR E_lo)) / p =
        XW / Xk 1 - ((Xk 1 - p) / Xk 1) * (XW / (XWk (b1N - 1) - p) + XW * toR E_lo + p * toR E_lo * (XW / (XWk (b1N - 1) - p))) := by
      field_simp [ne_of_gt hp_pos, ne_of_gt hX1_pos, ne_of_gt hXW_bm1_pos]; ring
    linarith only [h2, hid]
  extract_lets xw_end_den XW_end_lo end_den end_lo XW_E_lo XW_comb_E sub_term out_v omwp_lo d_end_lo C_E cad_v at hres
  have hend_lo_le : toR end_lo ≤ 1 / (XWk (b1N - 1) - p) := by
    dsimp only [end_lo]; cases hed : end_den with
    | zero => simp -zeta -zetaDelta only; rw [show toR 65536 = 1 by norm_num [htoR]]; exact (one_le_div hXW_bm1_pos).mpr (le_of_lt hXW_bm1_lt1)
    | succ _ =>
      simp -zeta -zetaDelta only; rw [← hed]
      have hle_den : Nat.add (fmulLo r_w_lo (Nat.sub 65536 XW_hi)) pL ≤ 65536 := by
        by_contra h
        have : end_den = 0 := Nat.sub_eq_zero_of_le (le_of_lt (Nat.lt_of_not_le h))
        rw [this] at hed; exact Nat.noConfusion hed
      have hden_ge : XWk (b1N - 1) - p ≤ toR end_den := by
        rw [hXW_bm1_eq]; dsimp only [end_den]; rw [(toR_sub_eq toR htoR) hle_den, (toR_add toR htoR), show toR 65536 = 1 by norm_num [htoR]]
        have h1 : toR (fmulLo r_w_lo (Nat.sub 65536 XW_hi)) ≤ (1 / (b1N : ℝ)) * (1 - XW) :=
          (fmulLo_sound S hS toR htoR fmulLo hfmulLo) hrwL (by rw [(toR_sub_eq toR htoR) (le_of_lt hXWh_lt65), show toR 65536 = 1 by norm_num [htoR]]; linarith only [hXWR])
        linarith only [h1, hpL]
      exact (fdivLo_sound S hS toR htoR fdivLo hfdivLo) (by norm_num [htoR]) hXW_bm1_pos hden_ge
  have hD_lo_pos : 0 < 1 - (1 / (b1N : ℝ)) * (1 - toR XW_lo) - p := by
    have h0 : 0 ≤ (1 : ℝ) / (b1N : ℝ) := div_nonneg zero_le_one (le_of_lt hb1_pos)
    have h1 : (1 : ℝ) / (b1N : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hb1N_ge4)
    have h2 : p ≤ 1 / 5 := by dsimp only [p, D1]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 5 ≤ d - 1 by omega))
    nlinarith only [h0, h1, h2, (toR_nonneg toR htoR) XW_lo]
  have hXW_end_step : toR XW_end_lo + toR d_end_lo * (XW - toR XW_lo) ≤ XW / (XWk (b1N - 1) - p) := by
    have hid : XW / (XWk (b1N - 1) - p) - toR XW_lo / (1 - (1 / (b1N : ℝ)) * (1 - toR XW_lo) - p) =
        (XW - toR XW_lo) * (1 - 1 / (b1N : ℝ) - p) / ((XWk (b1N - 1) - p) * (1 - (1 / (b1N : ℝ)) * (1 - toR XW_lo) - p)) := by
      rw [div_sub_div _ _ (ne_of_gt hXW_bm1_pos) (ne_of_gt hD_lo_pos), hXW_bm1_eq]; ring
    have h1_le : toR XW_end_lo ≤ toR XW_lo / (1 - (1 / (b1N : ℝ)) * (1 - toR XW_lo) - p) := by
      dsimp only [XW_end_lo]; cases hxd : xw_end_den with
      | zero =>
        simp -zeta -zetaDelta only
        have hDlt1 : 1 - (1 / (b1N : ℝ)) * (1 - toR XW_lo) - p ≤ 1 := by
          have : 0 ≤ (1 / (b1N : ℝ)) * (1 - toR XW_lo) := mul_nonneg (div_nonneg zero_le_one (le_of_lt hb1_pos)) (by linarith only [hXWL, hXW_lt1])
          linarith only [this, hp_pos]
        exact (le_div_iff₀ hD_lo_pos).mpr (mul_le_of_le_one_right ((toR_nonneg toR htoR) XW_lo) hDlt1)
      | succ _ =>
        simp -zeta -zetaDelta only; rw [← hxd]
        have hle_xd : Nat.add (fmulLo r_w_lo (Nat.sub 65536 XW_lo)) pL ≤ 65536 := by
          by_contra h
          have : xw_end_den = 0 := Nat.sub_eq_zero_of_le (le_of_lt (Nat.lt_of_not_le h))
          rw [this] at hxd; exact Nat.noConfusion hxd
        have hxd_ge : 1 - (1 / (b1N : ℝ)) * (1 - toR XW_lo) - p ≤ toR xw_end_den := by
          dsimp only [xw_end_den]; rw [(toR_sub_eq toR htoR) hle_xd, (toR_add toR htoR), show toR 65536 = 1 by norm_num [htoR]]
          have h1 : toR (fmulLo r_w_lo (Nat.sub 65536 XW_lo)) ≤ (1 / (b1N : ℝ)) * (1 - toR XW_lo) :=
            (fmulLo_sound S hS toR htoR fmulLo hfmulLo) hrwL (by rw [(toR_sub_eq toR htoR) hXWL_le65, show toR 65536 = 1 by norm_num [htoR]])
          linarith only [h1, hpL]
        exact (fdivLo_sound S hS toR htoR fdivLo hfdivLo) (le_refl _) hD_lo_pos hxd_ge
    have h2_le : toR d_end_lo ≤ (1 - 1 / (b1N : ℝ) - p) / ((XWk (b1N - 1) - p) * (1 - (1 / (b1N : ℝ)) * (1 - toR XW_lo) - p)) := by
      have hnum_nn : 0 ≤ 1 - 1 / (b1N : ℝ) - p := by
        have h1 : (1 : ℝ) / (b1N : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hb1N_ge4)
        have h2 : p ≤ 1 / 5 := by dsimp only [p, D1]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 5 ≤ d - 1 by omega))
        linarith only [h1, h2]
      dsimp only [d_end_lo]; cases hbd : band (ngt end_den 0) (ngt xw_end_den 0)
      · dsimp -zeta -zetaDelta only; rw [show toR 0 = 0 by norm_num [htoR]]; exact div_nonneg hnum_nn (le_of_lt (mul_pos hXW_bm1_pos hD_lo_pos))
      · dsimp -zeta -zetaDelta only
        have hbd' := (band_eq_true' band hband).mp hbd
        have hed_pos : 0 < end_den := (ngt_eq_true ngt hngt).mp hbd'.1
        have hxd_pos : 0 < xw_end_den := (ngt_eq_true ngt hngt).mp hbd'.2
        have hle_ed : Nat.add (fmulLo r_w_lo (Nat.sub 65536 XW_hi)) pL ≤ 65536 := by
          by_contra h
          have : end_den = 0 := Nat.sub_eq_zero_of_le (le_of_lt (Nat.lt_of_not_le h))
          omega
        have hle_xd : Nat.add (fmulLo r_w_lo (Nat.sub 65536 XW_lo)) pL ≤ 65536 := by
          by_contra h
          have : xw_end_den = 0 := Nat.sub_eq_zero_of_le (le_of_lt (Nat.lt_of_not_le h))
          omega
        have hed_ge : XWk (b1N - 1) - p ≤ toR end_den := by
          rw [hXW_bm1_eq]; dsimp only [end_den]; rw [(toR_sub_eq toR htoR) hle_ed, (toR_add toR htoR), show toR 65536 = 1 by norm_num [htoR]]
          have h1 : toR (fmulLo r_w_lo (Nat.sub 65536 XW_hi)) ≤ (1 / (b1N : ℝ)) * (1 - XW) :=
            (fmulLo_sound S hS toR htoR fmulLo hfmulLo) hrwL (by rw [(toR_sub_eq toR htoR) (le_of_lt hXWh_lt65), show toR 65536 = 1 by norm_num [htoR]]; linarith only [hXWR])
          linarith only [h1, hpL]
        have hxd_ge : 1 - (1 / (b1N : ℝ)) * (1 - toR XW_lo) - p ≤ toR xw_end_den := by
          dsimp only [xw_end_den]; rw [(toR_sub_eq toR htoR) hle_xd, (toR_add toR htoR), show toR 65536 = 1 by norm_num [htoR]]
          have h1 : toR (fmulLo r_w_lo (Nat.sub 65536 XW_lo)) ≤ (1 / (b1N : ℝ)) * (1 - toR XW_lo) :=
            (fmulLo_sound S hS toR htoR fmulLo hfmulLo) hrwL (by rw [(toR_sub_eq toR htoR) hXWL_le65, show toR 65536 = 1 by norm_num [htoR]])
          linarith only [h1, hpL]
        have hom_le : toR omwp_lo ≤ 1 - 1 / (b1N : ℝ) - p := by
          dsimp only [omwp_lo]
          rcases le_or_gt (Nat.add r_w_hi pR) 65536 with h | h
          · rw [(toR_sub_eq toR htoR) h, (toR_add toR htoR), show toR 65536 = 1 by norm_num [htoR]]; linarith only [hrwR, hpR]
          · rw [(toR_sub_eq_zero toR htoR) (le_of_lt h)]; exact hnum_nn
        exact (fdivLo_sound S hS toR htoR fdivLo hfdivLo) hom_le (mul_pos hXW_bm1_pos hD_lo_pos) ((fmulHi_sound S hS toR htoR fmulHi hfmulHi) (le_of_lt hXW_bm1_pos) hed_ge (le_of_lt hD_lo_pos) hxd_ge)
    have hmul := mul_le_mul_of_nonneg_right h2_le (show 0 ≤ XW - toR XW_lo by linarith only [hXWL])
    rw [show (1 - 1 / (b1N : ℝ) - p) / ((XWk (b1N - 1) - p) * (1 - (1 / (b1N : ℝ)) * (1 - toR XW_lo) - p)) * (XW - toR XW_lo) =
        (XW - toR XW_lo) * (1 - 1 / (b1N : ℝ) - p) / ((XWk (b1N - 1) - p) * (1 - (1 / (b1N : ℝ)) * (1 - toR XW_lo) - p)) by ring] at hmul
    linarith only [hid, h1_le, hmul]
  have hcomb_step : toR XW_comb_E + toR C_E * (XW - toR XW_lo) ≤
      XW / (XWk (b1N - 1) - p) + XW * toR E_lo + p * toR E_lo * (XW / (XWk (b1N - 1) - p)) := by
    have h2 : toR XW_E_lo + toR E_lo * (XW - toR XW_lo) ≤ XW * toR E_lo := by
      have := (toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) XW_lo E_lo; nlinarith only [this]
    have h3 : toR (fmulLo pL (fmulLo end_lo XW_E_lo)) + toR (fmulLo pL (fmulLo end_lo E_lo)) * (XW - toR XW_lo) ≤
        p * toR E_lo * (XW / (XWk (b1N - 1) - p)) := by
      have ha : toR (fmulLo pL (fmulLo end_lo XW_E_lo)) ≤ p * (toR end_lo * (toR XW_lo * toR E_lo)) :=
        (fmulLo_sound S hS toR htoR fmulLo hfmulLo) hpL ((fmulLo_sound S hS toR htoR fmulLo hfmulLo) (le_refl _) ((toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) XW_lo E_lo))
      have hb : toR (fmulLo pL (fmulLo end_lo E_lo)) ≤ p * (toR end_lo * toR E_lo) :=
        (fmulLo_sound S hS toR htoR fmulLo hfmulLo) hpL ((toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) end_lo E_lo)
      have hc : p * (toR end_lo * (toR XW_lo * toR E_lo)) + p * (toR end_lo * toR E_lo) * (XW - toR XW_lo) =
          p * toR E_lo * (XW * toR end_lo) := by ring
      have hd : XW * toR end_lo ≤ XW / (XWk (b1N - 1) - p) := by
        rw [show XW / (XWk (b1N - 1) - p) = XW * (1 / (XWk (b1N - 1) - p)) by ring]
        exact mul_le_mul_of_nonneg_left hend_lo_le (le_of_lt (lt_of_lt_of_le (lt_trans hp_pos hpX0) hX0W))
      have he' := mul_le_mul_of_nonneg_left hd (mul_nonneg (le_of_lt hp_pos) ((toR_nonneg toR htoR) E_lo))
      have hbm := mul_le_mul_of_nonneg_right hb (show 0 ≤ XW - toR XW_lo by linarith only [hXWL])
      linarith only [ha, hbm, hc, he']
    dsimp only [XW_comb_E, C_E]; rw [(toR_add toR htoR), (toR_add toR htoR), (toR_add toR htoR), (toR_add toR htoR)]
    linarith only [hXW_end_step, h2, h3]
  have hsub_ge : toR sub_term + toR ompX1_lo * toR C_E * (X0 - toR X0_lo) ≤
      ((Xk 1 - p) / Xk 1) * (XW / (XWk (b1N - 1) - p) + XW * toR E_lo + p * toR E_lo * (XW / (XWk (b1N - 1) - p))) := by
    have h1 : toR sub_term + toR ompX1_lo * toR C_E * (X0 - toR X0_lo) ≤
        toR ompX1_lo * (toR XW_comb_E + toR C_E * (XW - toR XW_lo)) := by
      have ha := (toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) ompX1_lo XW_comb_E
      have hb := mul_le_mul_of_nonneg_left hdXW_X0 (mul_nonneg ((toR_nonneg toR htoR) ompX1_lo) ((toR_nonneg toR htoR) C_E))
      linarith only [ha, hb]
    have h2 : toR ompX1_lo * (toR XW_comb_E + toR C_E * (XW - toR XW_lo)) ≤
        ((Xk 1 - p) / Xk 1) * (XW / (XWk (b1N - 1) - p) + XW * toR E_lo + p * toR E_lo * (XW / (XWk (b1N - 1) - p))) :=
      mul_le_mul homp_le' hcomb_step (add_nonneg ((toR_nonneg toR htoR) _) (mul_nonneg ((toR_nonneg toR htoR) _) (by linarith only [hXWL])))
        (div_nonneg (by linarith only [hX1_gt_p]) (le_of_lt hX1_pos))
    exact le_trans h1 h2
  rw [(mkON2_eq mkON2 hmkON2)] at hres; injection hres with h_pair; injection h_pair with h_out h_cad
  rw [← h_out, ← h_cad]
  dsimp only [out_v, cad_v]
  cases hble : Nat.ble sub_term ratio_XW_X1
  · 
    dsimp -zeta -zetaDelta only
    have hlt : ratio_XW_X1 < sub_term := nat_ble_false.mp hble
    have hsub0 : Nat.sub ratio_XW_X1 sub_term = 0 := Nat.sub_eq_zero_of_le (le_of_lt hlt)
    rw [hsub0, show fmulHi r0A_hi 0 = 0 by simp [hfmulHi, hS], show toR 0 = 0 by norm_num [htoR], zero_mul, sub_zero]
    have hneg : XW / Xk 1 - ((Xk 1 - p) / Xk 1) * (XW / (XWk (b1N - 1) - p) + XW * toR E_lo + p * toR E_lo * (XW / (XWk (b1N - 1) - p))) ≤ 0 := by
      have hlt_r : toR ratio_XW_X1 < toR sub_term := by simp only [htoR]; exact div_lt_div_of_pos_right (by exact_mod_cast hlt) (by norm_num)
      have hnn : 0 ≤ toR ompX1_lo * toR C_E * (X0 - toR X0_lo) := mul_nonneg (mul_nonneg ((toR_nonneg toR htoR) _) ((toR_nonneg toR htoR) _)) (by linarith only [hX0L])
      linarith only [hrat_ge', hsub_ge, hlt_r, hnn]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hr0A_pos) (le_trans hT3_le_exact hneg)
  · 
    dsimp -zeta -zetaDelta only
    have hle_sr : sub_term ≤ ratio_XW_X1 := Nat.le_of_ble_eq_true hble
    have hinner : XW * (1 - ∏ j ∈ Finset.Ico (m + 1) (d - 1),
        (xVDef d j θW * (xVDef d j θ0 - 1)) / (xVDef d j θ0 * (xVDef d j θW - 1))) / p ≤
        toR (Nat.sub ratio_XW_X1 sub_term) - toR ompX1_lo * toR C_E * (X0 - toR X0_lo) := by
      rw [(toR_sub_eq toR htoR) hle_sr]; linarith only [hT3_le_exact, hrat_ge', hsub_ge]
    have hmul := mul_le_mul_of_nonneg_left hinner (le_of_lt hr0A_pos)
    have h1 : r0A * toR (Nat.sub ratio_XW_X1 sub_term) ≤ toR (fmulHi r0A_hi (Nat.sub ratio_XW_X1 sub_term)) :=
      (fmulHi_sound S hS toR htoR fmulHi hfmulHi) (le_of_lt hr0A_pos) hr0A_hi ((toR_nonneg toR htoR) _) (le_refl _)
    have h2 : toR (fmulLo r0A_lo (fmulLo ompX1_lo C_E)) ≤ r0A * (toR ompX1_lo * toR C_E) :=
      (fmulLo_sound S hS toR htoR fmulLo hfmulLo) hr0A_lo ((toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) ompX1_lo C_E)
    have h3 : toR (fmulLo r0A_lo (fmulLo ompX1_lo C_E)) * (X0 - toR X0_lo) ≤ r0A * (toR ompX1_lo * toR C_E * (X0 - toR X0_lo)) := by
      have := mul_le_mul_of_nonneg_right h2 (show 0 ≤ X0 - toR X0_lo by linarith only [hX0L])
      linarith only [this, show r0A * (toR ompX1_lo * toR C_E) * (X0 - toR X0_lo) = r0A * (toR ompX1_lo * toR C_E * (X0 - toR X0_lo)) by ring]
    linarith only [hmul, h1, h3]
end

section
include xVDef hxVDef S hS letNN hletNN toR htoR nmin hnmin nmax hnmax band hband nlt hnlt ngt hngt mkON hmkON mkON2 hmkON2 fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi mulDivHi hmulDivHi logLoFast hlogLoFast rprodT3NegE hrprodT3NegE rprodT3One hrprodT3One
lemma rprodT3One_sound (d m : ℕ) (θ0 θW r0A : ℝ)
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
      toR out - toR cad * (X0 - toR X0_lo) := by
  intro D1 p X0 XW
  set b : ℝ := ↑(d - m); set w : ℝ := 1 / b; set b1N : ℕ := d - 1 - m
  set Xk : ℕ → ℝ := fun k => X0 + (k : ℝ) / (b1N : ℝ) * (1 - X0)
  set XWk : ℕ → ℝ := fun k => XW + (k : ℝ) / (b1N : ℝ) * (1 - XW)
  have hb_ge5 : (5 : ℝ) ≤ b := by dsimp only [b]; exact_mod_cast (show 5 ≤ d - m by omega)
  have hb_pos : 0 < b := by linarith only [hb_ge5]
  have hb1N_ge4 : 4 ≤ b1N := by omega
  have hb1_pos : (0 : ℝ) < (b1N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD1_pos : 0 < D1 := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := div_pos one_pos hD1_pos
  have hw_pos : 0 < w := div_pos one_pos hb_pos
  have hb1_eq : (b1N : ℝ) = b - 1 := by
    have h : b1N + 1 = d - m := by omega
    have h' : (b1N : ℝ) + 1 = b := by dsimp only [b]; exact_mod_cast h
    linarith only [h']
  have hrw_eq : 1 / (b1N : ℝ) = w / (1 - w) := by
    have hbm1 : 0 < b - 1 := by linarith only [hb1_pos, hb1_eq]
    dsimp only [w]; rw [hb1_eq]; field_simp [ne_of_gt hb_pos, ne_of_gt hbm1]
  have h1w_pos : 0 < 1 - w := by dsimp only [w]; rw [sub_pos, div_lt_one hb_pos]; linarith only [hb_ge5]
  have hpX0 : p < X0 := div_lt_div_of_pos_right hx0_gt1 hD1_pos
  have hX0W : X0 ≤ XW := by
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hD1_pos)
    simp only [hxVDef]; have : (0 : ℝ) ≤ (d : ℝ) - 1 - (m : ℝ) := by
      have : (m : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (show m + 1 ≤ d by omega)
      linarith only [this]
    nlinarith only [hθ0W, this]
  have hXW_eq : XW = X0 + w * toR t_top := by
    dsimp only [w, XW, X0, D1]; rw [← ht_eq]; field_simp [ne_of_gt hb_pos]; ring
  have hps_eq : p = (((d - m : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ)) * w := by
    have hbm_ne : ((d - m : ℕ) : ℝ) ≠ 0 := ne_of_gt hb_pos
    dsimp only [p, w, D1, b]; field_simp [ne_of_gt hD1_pos, hbm_ne]
  have hXk1_eq : Xk 1 = X0 + (1 : ℝ) / (b1N : ℝ) * (1 - X0) := by dsimp only [Xk]; rw [Nat.cast_one]
  rw [hrprodT3One] at hres
  extract_lets dXW_hi dXW_lo XW_hi XW_lo X1_lo X1_hi X1_gap_lo t_pos_lo t_pos_hi
    _ _ _ _ _ ratio_XW_X1 dh X1_gap_hi P_hi Q_hi
    c_lo L1_hi L1_s_lo L2_s_lo _ L2_hi _ _ _
    _ _ _ _ _ _ _ _ S2_lo K_T1_lo Xbm1_gap_lo base_S2
    e_pos e_opt _ _ ompX1_lo _ _ _ _ _ _ at hres
  cases hg0 : band (band (nlt XW_hi 65536) (nlt X0_hi 65536)) (nlt (Nat.mul 3 wR) 65536)
  · rw [hg0] at hres; simp -zeta -zetaDelta only at hres; cases hres
  · rw [hg0] at hres; simp -zeta -zetaDelta only at hres
    have hg0' := (band_eq_true' band hband).mp hg0
    have hg0a := (band_eq_true' band hband).mp hg0'.1
    have hXWh_lt65 : XW_hi < 65536 := (nlt_eq_true nlt hnlt).mp hg0a.1
    have hX0h_lt65 : X0_hi < 65536 := (nlt_eq_true nlt hnlt).mp hg0a.2
    have hwR3_lt65 : 3 * wR < 65536 := (nlt_eq_true nlt hnlt).mp hg0'.2
    have hwR3 : 3 * toR wR < 1 := by
      have h : ((3 * wR : ℕ) : ℝ) < 65536 := by exact_mod_cast hwR3_lt65
      simp only [htoR]; push_cast at h; linarith only [h]
    have hwR_lt1 : toR wR < 1 := by linarith only [hwR3, (toR_nonneg toR htoR) wR]
    have hwR_lt65 : wR < 65536 := by omega
    have hwR_le65 : wR ≤ 65536 := le_of_lt hwR_lt65
    have hwL_le65 : wL ≤ 65536 := by
      have : toR wL ≤ 1 := by linarith only [hwL, hwR, hwR_lt1]
      simp only [htoR] at this; exact_mod_cast (show (wL : ℝ) ≤ 65536 by linarith only [this])
    have hrwL : toR r_w_lo ≤ 1 / ((d - 1 - m : ℕ) : ℝ) := by
      rw [show (1 : ℝ) / ((d - 1 - m : ℕ) : ℝ) = w / (1 - w) from hrw_eq]
      refine le_trans hrwL_wL ?_
      rw [div_le_div_iff₀ (by linarith only [hwL, hwR, hwR_lt1]) h1w_pos]; nlinarith only [hwL]
    have hpR_le65 : pR ≤ 65536 := by simp only [htoR] at hpR1; exact_mod_cast (show (pR : ℝ) ≤ 65536 by linarith only [hpR1])
    have hrwL1 : toR r_w_lo ≤ 1 := le_trans hrwL (le_trans hrwR hrwR1)
    have hrwL_le65 : r_w_lo ≤ 65536 := by simp only [htoR] at hrwL1; exact_mod_cast (show (r_w_lo : ℝ) ≤ 65536 by linarith only [hrwL1])
    have hrwR_le65 : r_w_hi ≤ 65536 := by simp only [htoR] at hrwR1; exact_mod_cast (show (r_w_hi : ℝ) ≤ 65536 by linarith only [hrwR1])
    have hdXW_ge : XW - X0 ≤ toR dXW_hi := by
      rw [show XW - X0 = w * toR t_top by linarith only [hXW_eq]]
      exact (fmulHi_sound S hS toR htoR fmulHi hfmulHi) (le_of_lt hw_pos) hwR ((toR_nonneg toR htoR) t_top) (le_refl _)
    have hdXW_le : toR dXW_lo ≤ XW - X0 := by
      rw [show XW - X0 = w * toR t_top by linarith only [hXW_eq]]
      exact (fmulLo_sound S hS toR htoR fmulLo hfmulLo) hwL (le_refl _)
    have hXWL : toR XW_lo ≤ XW := by dsimp only [XW_lo]; rw [(toR_add toR htoR)]; linarith only [hX0L, hdXW_le]
    have hXWR : XW ≤ toR XW_hi := by dsimp only [XW_hi]; rw [(toR_add toR htoR)]; linarith only [hX0R, hdXW_ge]
    have hXW_lt1 : XW < 1 := lt_of_le_of_lt hXWR (by simp only [htoR]; exact (div_lt_one (by norm_num)).mpr (by exact_mod_cast hXWh_lt65))
    have hX0_lt1 : X0 < 1 := lt_of_le_of_lt hX0W hXW_lt1
    have hX0L_le65 : X0_lo ≤ 65536 := by
      have : toR X0_lo < 1 := lt_of_le_of_lt hX0L hX0_lt1
      simp only [htoR] at this; exact_mod_cast (show (X0_lo : ℝ) ≤ 65536 by linarith only [this])
    have hXWL_le65 : XW_lo ≤ 65536 := by
      have : toR XW_lo < 1 := lt_of_le_of_lt hXWL hXW_lt1
      simp only [htoR] at this; exact_mod_cast (show (XW_lo : ℝ) ≤ 65536 by linarith only [this])
    cases hg1 : band (ngt X1_lo 0) (ngt X1_gap_lo 0)
    · rw [hg1] at hres; simp -zeta -zetaDelta only at hres; cases hres
    · rw [hg1] at hres; simp -zeta -zetaDelta only at hres
      have hX1_lo_pos : 0 < X1_lo := (ngt_eq_true ngt hngt).mp ((band_eq_true' band hband).mp hg1).1
      have hX1_hi_ge : Xk 1 ≤ toR X1_hi := by
        dsimp only [X1_hi]; simp only [hnmin]; cases Nat.ble 65536 (Nat.add X0_hi (fmulHi r_w_hi (Nat.sub 65536 X0_hi)))
        · rw [(toR_add toR htoR)]; rw [hXk1_eq]
          have h1 : 1 - toR X0_hi ≤ toR (Nat.sub 65536 X0_hi) := by rw [(toR_sub_eq toR htoR) (le_of_lt hX0h_lt65), show toR 65536 = 1 by norm_num [htoR]]
          have hX0h_lt1_r : 0 ≤ 1 - toR X0_hi := by
            simp only [htoR]; have hlt : (X0_hi : ℝ) < 65536 := by exact_mod_cast hX0h_lt65
            linarith only [hlt]
          have h2 : (1 / (b1N : ℝ)) * (1 - toR X0_hi) ≤ toR (fmulHi r_w_hi (Nat.sub 65536 X0_hi)) :=
            (fmulHi_sound S hS toR htoR fmulHi hfmulHi) (div_nonneg zero_le_one (le_of_lt hb1_pos)) hrwR hX0h_lt1_r h1
          have h3 : X0 + 1 / (b1N : ℝ) * (1 - X0) ≤ toR X0_hi + 1 / (b1N : ℝ) * (1 - toR X0_hi) := by
            have : (1 : ℝ) / (b1N : ℝ) ≤ 1 := (div_le_one hb1_pos).mpr (by exact_mod_cast (show 1 ≤ b1N by omega))
            nlinarith only [hX0R, this]
          linarith only [h2, h3]
        · rw [show toR 65536 = 1 by norm_num [htoR]]; rw [hXk1_eq]
          have : (1 : ℝ) / (b1N : ℝ) ≤ 1 := (div_le_one hb1_pos).mpr (by exact_mod_cast (show 1 ≤ b1N by omega))
          nlinarith only [hX0_lt1, this]
      have hX1g_le : toR X1_gap_lo ≤ Xk 1 - p := by
        dsimp only [X1_gap_lo]; rw [(toR_add toR htoR), hXk1_eq]
        have h1 : toR (fmulLo (Nat.sub 65536 r_w_lo) gap_lo) ≤ (1 - toR r_w_lo) * (X0 - p) :=
          (fmulLo_sound S hS toR htoR fmulLo hfmulLo) (by rw [(toR_sub_eq toR htoR) hrwL_le65, show toR 65536 = 1 by norm_num [htoR]]) hgapL
        have h2 : toR (fmulLo r_w_lo (Nat.sub 65536 pR)) ≤ toR r_w_lo * (1 - p) :=
          (fmulLo_sound S hS toR htoR fmulLo hfmulLo) (le_refl _) (by rw [(toR_sub_eq toR htoR) hpR_le65, show toR 65536 = 1 by norm_num [htoR]]; linarith only [hpR])
        have h3 : (1 - toR r_w_lo) * (X0 - p) + toR r_w_lo * (1 - p) ≤ (1 - 1 / (b1N : ℝ)) * (X0 - p) + 1 / (b1N : ℝ) * (1 - p) := by
          have : (1 - 1 / (b1N : ℝ)) * (X0 - p) + 1 / (b1N : ℝ) * (1 - p) - ((1 - toR r_w_lo) * (X0 - p) + toR r_w_lo * (1 - p)) = (1 / (b1N : ℝ) - toR r_w_lo) * (1 - X0) := by ring
          nlinarith only [this, hrwL, hX0_lt1]
        have h4 : (1 - 1 / (b1N : ℝ)) * (X0 - p) + 1 / (b1N : ℝ) * (1 - p) = X0 + 1 / (b1N : ℝ) * (1 - X0) - p := by ring
        linarith only [h1, h2, h3, h4]
      have htposL : toR t_pos_lo ≤ (1 - X0) / (1 - w) :=
        (fdivLo_sound S hS toR htoR fdivLo hfdivLo) (by rw [(toR_sub_eq toR htoR) (le_of_lt hX0h_lt65), show toR 65536 = 1 by norm_num [htoR]]; linarith only [hX0R])
          h1w_pos (by rw [(toR_sub_eq toR htoR) hwL_le65, show toR 65536 = 1 by norm_num [htoR]]; linarith only [hwL])
      have htposR : (1 - X0) / (1 - w) ≤ toR t_pos_hi :=
        (fdivHi_sound S hS toR htoR fdivHi hfdivHi) (by linarith only [hX0_lt1])
          (by rw [(toR_sub_eq toR htoR) hX0L_le65, show toR 65536 = 1 by norm_num [htoR]]; linarith only [hX0L])
          (by rw [(toR_sub_eq toR htoR) hwR_le65, show toR 65536 = 1 by norm_num [htoR]]; linarith only [hwR])
          (Nat.sub_pos_of_lt hwR_lt65)
      have hrat_ge : XW / Xk 1 ≤ toR ratio_XW_X1 := by
        rw [hXW_eq, show Xk 1 = X0 + w / (1 - w) * (1 - X0) by rw [hXk1_eq, hrw_eq]]
        exact (rprodT3One_ratio_ge S hS toR htoR nmin hnmin nmax hnmax fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi mulDivHi hmulDivHi) (lt_trans hp_pos hpX0) hX0_lt1 hw_pos h1w_pos hwL hwR hwR3 hrwL_wL hX0L hX0R hX0h_lt65 rfl hX1_lo_pos ht_le1 rfl
      cases hg2 : band (ngt P_hi 0) (ngt Q_hi 0)
      · rw [hg2] at hres; simp -zeta -zetaDelta only at hres; cases hres
      · rw [hg2] at hres; simp -zeta -zetaDelta only at hres
        have hPh_pos : 0 < P_hi := (ngt_eq_true ngt hngt).mp ((band_eq_true' band hband).mp hg2).1
        have hQh_pos : 0 < Q_hi := (ngt_eq_true ngt hngt).mp ((band_eq_true' band hband).mp hg2).2
        have hX1g_hi : Xk 1 - p ≤ toR X1_gap_hi := by
          dsimp only [X1_gap_hi]; simp only [hnmin]; cases Nat.ble (Nat.sub X1_hi pL) (Nat.add X0_hi (fmulHi wR dh))
          · have hX1_sub := OMA.R_mo_264127_R1_H2_R1_H4_R1.X1_sub_p_le hX0L hX0R (le_of_lt hX0_lt1) (le_of_lt hw_pos) hwR hwR_lt1 hsL
            rw [← hps_eq, ← hrw_eq] at hX1_sub
            have hdh_ge : max 0 ((1 - toR X0_lo) / (1 - toR wR) - toR sL_r) ≤ toR dh := by
              have hfd : (1 - toR X0_lo) / (1 - toR wR) ≤ toR (fdivHi (Nat.sub 65536 X0_lo) (Nat.sub 65536 wR)) :=
                (fdivHi_sound S hS toR htoR fdivHi hfdivHi) (by linarith only [hX0L, hX0_lt1]) (by rw [(toR_sub_eq toR htoR) hX0L_le65, show toR 65536 = 1 by norm_num [htoR]])
                  (by rw [(toR_sub_eq toR htoR) hwR_le65, show toR 65536 = 1 by norm_num [htoR]])
                  (Nat.sub_pos_of_lt hwR_lt65)
              refine max_le ((toR_nonneg toR htoR) dh) ?_
              rcases le_or_gt sL_r (fdivHi (Nat.sub 65536 X0_lo) (Nat.sub 65536 wR)) with h | h
              · dsimp only [dh]; rw [(toR_sub_eq toR htoR) h]; linarith only [hfd]
              · have : toR (fdivHi (Nat.sub 65536 X0_lo) (Nat.sub 65536 wR)) ≤ toR sL_r := (toR_mono toR htoR) (le_of_lt h)
                linarith only [hfd, this, (toR_nonneg toR htoR) dh]
            have hfm : toR wR * max 0 ((1 - toR X0_lo) / (1 - toR wR) - toR sL_r) ≤ toR (fmulHi wR dh) :=
              (fmulHi_sound S hS toR htoR fmulHi hfmulHi) ((toR_nonneg toR htoR) wR) (le_refl _) (le_max_left _ _) hdh_ge
            rw [(toR_add toR htoR), hXk1_eq]; linarith only [hX1_sub, hfm]
          · have hpL_le : pL ≤ X1_hi := by
              have : toR pL ≤ toR X1_hi := le_trans hpL (le_trans (by rw [hXk1_eq]; have : 0 ≤ 1 / (b1N : ℝ) * (1 - X0) := mul_nonneg (div_nonneg zero_le_one (le_of_lt hb1_pos)) (by linarith only [hX0_lt1]); linarith only [hpX0, this]) hX1_hi_ge)
              simp only [htoR] at this; exact_mod_cast (show (pL : ℝ) ≤ (X1_hi : ℝ) by linarith only [this])
            rw [(toR_sub_eq toR htoR) hpL_le]; linarith only [hX1_hi_ge, hpL]
        set P_top : ℝ := ((Xk 1 - p) + XW) / 2
        set Q_top : ℝ := ((1 - X0) + (1 - XW)) / 2
        have hP_pos : 0 < P_top := by
          dsimp only [P_top]; rw [hXk1_eq]
          have : 0 ≤ 1 / (b1N : ℝ) * (1 - X0) := mul_nonneg (div_nonneg zero_le_one (le_of_lt hb1_pos)) (by linarith only [hX0_lt1])
          linarith only [hpX0, hX0W, hp_pos, this]
        have hQ_pos : 0 < Q_top := by dsimp only [Q_top]; linarith only [hX0_lt1, hXW_lt1]
        have hP_ge : P_top ≤ toR P_hi := by
          dsimp only [P_top, P_hi]; simp only [htoR]
          have hdiv : ((X1_gap_hi + XW_hi : ℕ) : ℝ) / 2 ≤ (((X1_gap_hi + XW_hi + 1) / 2 : ℕ) : ℝ) := by
            have : X1_gap_hi + XW_hi ≤ 2 * ((X1_gap_hi + XW_hi + 1) / 2) := by omega
            have h' : ((X1_gap_hi + XW_hi : ℕ) : ℝ) ≤ 2 * (((X1_gap_hi + XW_hi + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
            linarith only [h']
          have h1 : Xk 1 - p + XW ≤ ((X1_gap_hi : ℝ) + (XW_hi : ℝ)) / 65536 := by
            simp only [htoR] at hX1g_hi hXWR; linarith only [hX1g_hi, hXWR]
          push_cast at hdiv
          change (Xk 1 - p + XW) / 2 ≤ (((X1_gap_hi + XW_hi + 1) / 2 : ℕ) : ℝ) / 65536
          linarith only [hdiv, h1]
        have hQ_ge : Q_top ≤ toR Q_hi := by
          dsimp only [Q_top, Q_hi]; simp only [htoR]
          have hdiv : (((65536 - X0_lo) + (65536 - XW_lo) : ℕ) : ℝ) / 2 ≤ ((((65536 - X0_lo) + (65536 - XW_lo) + 1) / 2 : ℕ) : ℝ) := by
            have : (65536 - X0_lo) + (65536 - XW_lo) ≤ 2 * (((65536 - X0_lo) + (65536 - XW_lo) + 1) / 2) := by omega
            have h' : (((65536 - X0_lo) + (65536 - XW_lo) : ℕ) : ℝ) ≤ 2 * ((((65536 - X0_lo) + (65536 - XW_lo) + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
            linarith only [h']
          have h1 : (1 - X0) + (1 - XW) ≤ (((65536 - X0_lo : ℕ) : ℝ) + ((65536 - XW_lo : ℕ) : ℝ)) / 65536 := by
            have ha : 1 - X0 ≤ toR (Nat.sub 65536 X0_lo) := by rw [(toR_sub_eq toR htoR) hX0L_le65, show toR 65536 = 1 by norm_num [htoR]]; linarith only [hX0L]
            have hb : 1 - XW ≤ toR (Nat.sub 65536 XW_lo) := by rw [(toR_sub_eq toR htoR) hXWL_le65, show toR 65536 = 1 by norm_num [htoR]]; linarith only [hXWL]
            rw [htoR] at ha hb; change 1 - X0 ≤ ((65536 - X0_lo : ℕ) : ℝ) / 65536 at ha
            change 1 - XW ≤ ((65536 - XW_lo : ℕ) : ℝ) / 65536 at hb
            linarith only [ha, hb]
          push_cast at hdiv
          change (1 - X0 + (1 - XW)) / 2 ≤ ((((65536 - X0_lo) + (65536 - XW_lo) + 1) / 2 : ℕ) : ℝ) / 65536
          linarith only [hdiv, h1]
        cases hg3 : band (band (ngt L1_hi 0) (ngt L1_s_lo 0)) (ngt L2_s_lo L1_hi)
        · rw [hg3] at hres; simp -zeta -zetaDelta only at hres; cases hres
        · rw [hg3] at hres; simp -zeta -zetaDelta only at hres
          have hg3' := (band_eq_true' band hband).mp hg3
          have hg3a := (band_eq_true' band hband).mp hg3'.1
          have hL1sl_pos : 0 < L1_s_lo := (ngt_eq_true ngt hngt).mp hg3a.2
          have hL1_lt_L2s : L1_hi < L2_s_lo := (ngt_eq_true ngt hngt).mp hg3'.2
          have hcL_eq : toR c_lo = 1 - toR r_w_hi := by dsimp only [c_lo]; rw [(toR_sub_eq toR htoR) hrwR_le65, show toR 65536 = 1 by norm_num [htoR]]
          have hcL_le : toR c_lo ≤ ((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ) := by
            rw [hcL_eq, show ((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ) = 1 - 1 / (b1N : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ b1N)]; push_cast; field_simp [ne_of_gt hb1_pos]]
            linarith only [hrwR]
          have hcL_le1 : toR c_lo ≤ 1 := by rw [hcL_eq]; linarith only [(toR_nonneg toR htoR) r_w_hi]
          set a_r : ℝ := 1 / (b1N : ℝ); set c_r : ℝ := ((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ)
          have ha_pos : 0 < a_r := div_pos one_pos hb1_pos
          have hc_pos : 0 < c_r := div_pos (Nat.cast_pos.mpr (by omega)) hb1_pos
          set S2_val : ℝ := ∑ k ∈ Finset.Ico 1 (b1N - 1), ((k : ℝ) / (b1N : ℝ)) * (1 / (b1N : ℝ)) / (P_top + ((k : ℝ) / (b1N : ℝ)) * Q_top) ^ 2
          have hS2_lo_le : toR S2_lo ≤ S2_val :=
            (rprodT3One_S2_lo_le S hS letNN hletNN toR htoR nmin hnmin fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi logLoFast hlogLoFast) hb1N_ge4 hP_pos hQ_pos hP_ge hQ_ge hPh_pos hQh_pos hrwL hrwL1 hrwR hrwR1 hL1sl_pos hL1_lt_L2s
          cases hxbm : Xbm1_gap_lo with
          | zero => rw [hxbm] at hres; simp -zeta -zetaDelta only at hres; cases hres
          | succ _ =>
            rw [hxbm] at hres; simp -zeta -zetaDelta only at hres
            have hXbg_le : toR Xbm1_gap_lo ≤ Xk (b1N - 1) - p := by
              dsimp only [Xbm1_gap_lo, Xk]; rw [(toR_add toR htoR)]
              have hc_le65 : c_lo ≤ 65536 := Nat.sub_le _ _
              have h1 : toR (fmulLo (Nat.sub 65536 c_lo) gap_lo) ≤ (1 - toR c_lo) * (X0 - p) :=
                (fmulLo_sound S hS toR htoR fmulLo hfmulLo) (by rw [(toR_sub_eq toR htoR) hc_le65, show toR 65536 = 1 by norm_num [htoR]]) hgapL
              have h2 : toR (fmulLo c_lo (Nat.sub 65536 pR)) ≤ toR c_lo * (1 - p) :=
                (fmulLo_sound S hS toR htoR fmulLo hfmulLo) (le_refl _) (by rw [(toR_sub_eq toR htoR) hpR_le65, show toR 65536 = 1 by norm_num [htoR]]; linarith only [hpR])
              have h3 : (1 - toR c_lo) * (X0 - p) + toR c_lo * (1 - p) ≤ (1 - c_r) * (X0 - p) + c_r * (1 - p) := by
                have : (1 - c_r) * (X0 - p) + c_r * (1 - p) - ((1 - toR c_lo) * (X0 - p) + toR c_lo * (1 - p)) = (c_r - toR c_lo) * (1 - X0) := by ring
                nlinarith only [this, hcL_le, hX0_lt1]
              have h4 : (1 - c_r) * (X0 - p) + c_r * (1 - p) = X0 + c_r * (1 - X0) - p := by ring
              linarith only [h1, h2, h3, h4]
            have hKT1_le : toR K_T1_lo ≤ (1 - 3 * w) / ((P_top + a_r * Q_top) * (P_top + c_r * Q_top)) := by
              have hL1_pos : 0 < P_top + a_r * Q_top := add_pos hP_pos (mul_pos ha_pos hQ_pos)
              have hL2_pos : 0 < P_top + c_r * Q_top := add_pos hP_pos (mul_pos hc_pos hQ_pos)
              have hL1_le : P_top + a_r * Q_top ≤ toR L1_hi := by
                dsimp only [L1_hi]; rw [(toR_add toR htoR)]
                have := (fmulHi_sound S hS toR htoR fmulHi hfmulHi) (le_of_lt ha_pos) hrwR (le_of_lt hQ_pos) hQ_ge
                linarith only [hP_ge, this]
              have hL2_le : P_top + c_r * Q_top ≤ toR L2_hi := by
                dsimp only [L2_hi]; simp only [hnmin]; cases Nat.ble 65536 (Nat.add P_hi (fmulHi (Nat.sub 65536 r_w_lo) Q_hi))
                · rw [(toR_add toR htoR)]
                  have hc_le : c_r ≤ 1 - toR r_w_lo := by
                    dsimp only [c_r]; rw [Nat.cast_sub (by omega : 1 ≤ b1N)]; push_cast
                    have : ((b1N : ℝ) - 1) / (b1N : ℝ) = 1 - 1 / (b1N : ℝ) := by field_simp [ne_of_gt hb1_pos]
                    linarith only [this, hrwL]
                  have := (fmulHi_sound S hS toR htoR fmulHi hfmulHi) (le_of_lt hc_pos) (by rw [(toR_sub_eq toR htoR) hrwL_le65, show toR 65536 = 1 by norm_num [htoR]]; exact hc_le) (le_of_lt hQ_pos) hQ_ge
                  linarith only [hP_ge, this]
                · rw [show toR 65536 = 1 by norm_num [htoR]]
                  have hc_eq : c_r = 1 - a_r := by
                    dsimp only [c_r, a_r]; rw [Nat.cast_sub (by omega : 1 ≤ b1N)]; push_cast; field_simp [ne_of_gt hb1_pos]
                  have hident : P_top + c_r * Q_top = 1 - (p + a_r * (1 - XW)) / 2 := by
                    dsimp only [P_top, Q_top]; rw [hXk1_eq, hc_eq]; dsimp only [a_r]; ring
                  have hnn : 0 ≤ a_r * (1 - XW) := mul_nonneg (le_of_lt ha_pos) (by linarith only [hXW_lt1])
                  linarith only [hident, hp_pos, hnn]
              exact (fdivLo_sound S hS toR htoR fdivLo hfdivLo)
                (by rw [(toR_sub_eq toR htoR) (show Nat.mul 3 wR ≤ 65536 from le_of_lt hwR3_lt65), (toR_mul_nat toR htoR), show toR 65536 = 1 by norm_num [htoR]]; push_cast; linarith only [hwR])
                (mul_pos hL1_pos hL2_pos)
                ((fmulHi_sound S hS toR htoR fmulHi hfmulHi) (le_of_lt hL1_pos) hL1_le (le_of_lt hL2_pos) hL2_le)
            have hbase_le : toR base_S2 ≤ toR t_top * (1 - w) * S2_val :=
              (fmulLo_sound S hS toR htoR fmulLo hfmulLo) ((fmulLo_sound S hS toR htoR fmulLo hfmulLo) (le_refl _) (by rw [(toR_sub_eq toR htoR) hwR_le65, show toR 65536 = 1 by norm_num [htoR]]; linarith only [hwR])) hS2_lo_le
            cases he : e_opt with
            | none => rw [he] at hres; simp -zeta -zetaDelta only at hres; cases hres
            | some E_lo =>
              rw [he] at hres; simp -zeta -zetaDelta only at hres
              have hRprod : 1 + p * toR E_lo ≤ ∏ k ∈ Finset.Ico 1 (b1N - 1), (1 + p * ((Xk (k + 1) - XWk k) / (Xk (k + 1) * (XWk k - p)))) := by
                dsimp only [e_opt] at he
                cases htb : Nat.ble t_top t_pos_lo
                · rw [htb] at he; simp -zeta -zetaDelta only at he
                  exact (rprodT3NegE_sound xVDef hxVDef S hS toR htoR nmin hnmin nmax hnmax band nlt hnlt ngt hngt mkON hmkON fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi rprodT3NegE hrprodT3NegE) d m θ0 θW hm hb5 hθ0W hθW1 hx0_gt1 hXW_lt1
                    hpL hpR hpR1 hwL hwR hwR3 hrwL hrwL1 hcL_le hcL_le1 hXWL hdXW_ge
                    (by rw [← hXk1_eq]; exact hX1g_le) hXbg_le
                    ht_eq ht_le1 htposL htposR
                    (by dsimp only; rw [← hXk1_eq]; exact hKT1_le)
                    (by dsimp only; rw [← hXk1_eq]; exact hbase_le) he
                · rw [htb] at he; simp -zeta -zetaDelta only at he
                  rw [(mkON_eq mkON hmkON)] at he; injection he with h'; rw [← h']; dsimp only [e_pos]
                  have ht_le_tp : toR t_top ≤ (1 - X0) / (1 - w) := le_trans ((toR_mono toR htoR) (Nat.le_of_ble_eq_true htb)) htposL
                  have htn_eq : (XW - X0) / w = toR t_top := by rw [hXW_eq]; field_simp [ne_of_gt hw_pos]; ring
                  have hPR : 1 + p * (((1 - X0) / (1 - w) - (XW - X0) / w) * ((1 - 3 * w) / ((P_top + a_r * Q_top) * (P_top + c_r * Q_top))) + (XW - X0) / w * (1 - w) * S2_val) ≤
                      ∏ k ∈ Finset.Ico 1 (b1N - 1), (1 + p * ((Xk (k + 1) - XWk k) / (Xk (k + 1) * (XWk k - p)))) :=
                    ((OMA.R_mo_264127_R1_H2_R1_H4_R1.P1_Rprod_bound xVDef hxVDef) d m θ0 θW hm hb5 hθ0W hθW1 hx0_gt1 hX0_lt1).1 (by rw [htn_eq]; exact ht_le_tp)
                  rw [htn_eq] at hPR
                  have h1 : toR (fmulLo (Nat.sub t_pos_lo t_top) K_T1_lo) ≤ ((1 - X0) / (1 - w) - toR t_top) * ((1 - 3 * w) / ((P_top + a_r * Q_top) * (P_top + c_r * Q_top))) :=
                    (fmulLo_sound S hS toR htoR fmulLo hfmulLo) (by rw [(toR_sub_eq toR htoR) (Nat.le_of_ble_eq_true htb)]; linarith only [htposL]) hKT1_le
                  have h2 : toR (Nat.add (fmulLo (Nat.sub t_pos_lo t_top) K_T1_lo) base_S2) ≤
                      ((1 - X0) / (1 - w) - toR t_top) * ((1 - 3 * w) / ((P_top + a_r * Q_top) * (P_top + c_r * Q_top))) + toR t_top * (1 - w) * S2_val := by
                    rw [(toR_add toR htoR)]; linarith only [h1, hbase_le]
                  linarith only [hPR, mul_le_mul_of_nonneg_left h2 (le_of_lt hp_pos)]
              have homp_le : toR ompX1_lo ≤ (Xk 1 - p) / Xk 1 := by
                rw [hXk1_eq]
                exact (rprodT3One_omp_le S hS toR htoR nmax hnmax band hband ngt hngt fmulLo hfmulLo fdivLo hfdivLo) hm hb5 hX0_lt1 hpX0 hsR hpR hpR1 hwL hwR hwR3 (by rw [← hXk1_eq]; exact hX1g_le) hgL
              have hdXW_X0 : X0 - toR X0_lo ≤ XW - toR XW_lo := by
                dsimp only [XW_lo]; rw [(toR_add toR htoR)]; linarith only [hdXW_le]
              exact (rprodT3One_final_le xVDef hxVDef S hS toR htoR band hband ngt hngt mkON2 hmkON2 fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo) hm hb5 hθ0W hθW1 hx0_gt1 hr0A_pos hpL hpR hrwL hrwR hX0L hXWL hXWR hXWh_lt65
                hdXW_X0 hr0A_lo hr0A_hi hrat_ge homp_le hRprod hres


end

end ContinuumS1

end OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1_H3_R1
