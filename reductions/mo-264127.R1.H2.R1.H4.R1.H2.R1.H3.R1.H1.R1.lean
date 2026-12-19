import OMAReductions.R_mo_264127_R1_H2_R1_H4_R1_H2_R1_H3_R1
import Mathlib

namespace OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1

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
 5*r0 ≤ (5+y)*e → 1 / 1024 < xV m (th m r1 r0 e) / ↑(d - 1) → 18 ≤ d - m → m = 1 → (5*(r0 : ℝ) / (5+y)) / (e : ℝ) ≤ 1 / 4 →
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
 5*r0 ≤ (5+y)*e → 1 / 1024 < xV m (th m r1 r0 e) / ↑(d - 1) → 18 ≤ d - m → m = 1 → 1 / 4 ≤ (5*(r0 : ℝ) / (5+y)) / (e : ℝ) → (5*(r0 : ℝ) / (5+y)) / (e : ℝ) ≤ 3 / 8 →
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
 5*r0 ≤ (5+y)*e → 1 / 1024 < xV m (th m r1 r0 e) / ↑(d - 1) → 18 ≤ d - m → m = 1 → 3 / 8 ≤ (5*(r0 : ℝ) / (5+y)) / (e : ℝ) → (5*(r0 : ℝ) / (5+y)) / (e : ℝ) ≤ 5 / 8 →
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

def H4 : Prop :=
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
 5*r0 ≤ (5+y)*e → 1 / 1024 < xV m (th m r1 r0 e) / ↑(d - 1) → 18 ≤ d - m → m = 1 → 5 / 8 ≤ (5*(r0 : ℝ) / (5+y)) / (e : ℝ) →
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 d m r1 r0 e hd hm hmd hr1 hr0 he hr1e srH th xV y h5 hX hb hm1
  rcases le_total ((5*(r0 : ℝ) / (5+y)) / (e : ℝ)) (1 / 4) with hv14 | hv14
  · exact h1 d m r1 r0 e hd hm hmd hr1 hr0 he hr1e h5 hX hb hm1 hv14
  · rcases le_total ((5*(r0 : ℝ) / (5+y)) / (e : ℝ)) (3 / 8) with hv38 | hv38
    · exact h2 d m r1 r0 e hd hm hmd hr1 hr0 he hr1e h5 hX hb hm1 hv14 hv38
    · rcases le_total ((5*(r0 : ℝ) / (5+y)) / (e : ℝ)) (5 / 8) with hv58 | hv58
      · exact h3 d m r1 r0 e hd hm hmd hr1 hr0 he hr1e h5 hX hb hm1 hv38 hv58
      · exact h4 d m r1 r0 e hd hm hmd hr1 hr0 he hr1e h5 hX hb hm1 hv58

section SoundS2b
variable (srR : ℝ → ℝ → ℝ)
variable (hsrR : ∀ A e, srR A e = if A + e = 0 then 0 else A * e * (A ^ 2 + 3 * A * e + e ^ 2) / (A + e) ^ 3)
variable (dRdA : ℝ → ℝ → ℝ)
variable (hdRdA : ∀ A e, dRdA A e = e ^ 3 * (4 * A + e) / (A + e) ^ 4)
variable (dRde : ℝ → ℝ → ℝ)
variable (hdRde : ∀ A e, dRde A e = A ^ 3 * (4 * e + A) / (A + e) ^ 4)
variable (srHY : ℝ → ℝ → ℝ → ℝ)
variable (hsrHY : ∀ ys a0 ae, srHY ys a0 ae = let A := 5 * a0 / (5 + ys); let β := 16 * ys / (16 * ys + 1); (1 - β) * min A ae + β * srR A ae)
variable (srHDef : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ)
variable (hsrHDef : ∀ d k a1 a0 ae, srHDef d k a1 a0 ae = if a1 ≤ d - k then min (a0 : ℝ) ae else let ys := ((a1 : ℝ) - ↑(d - k)) / (↑(d - 2) * ↑(d - k)); let A := 5 * (a0 : ℝ) / (5 + ys); let β := 16 * ys / (16 * ys + 1); (1 - β) * min A ae + β * srR A ae)
variable (thDef : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ)
variable (hthDef : ∀ d k a1 a0 ae, thDef d k a1 a0 ae = if k ≤ d - 2 then (((a1 : ℝ) + srHDef d k a1 a0 ae) / ↑(d - k) - k) / ↑(d - 1 - k) else 0)
variable (xVDef : ℕ → ℕ → ℝ → ℝ)
variable (hxVDef : ∀ d k θ, xVDef d k θ = (k : ℝ) + θ * ((d : ℝ) - 1 - k))
variable (cwY : ℝ → ℝ → ℝ → ℝ)
variable (hcwY : ∀ z A0 e, cwY z A0 e = let c := 5 / (5 + z); let β := 16 * z / (16 * z + 1); (1 - c) + β * (c * (1 - dRdA A0 e) + dRde A0 e))
variable (ValidAlpha : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → Prop)
variable (hValidAlpha : ∀ d m r1 r0 e α, ValidAlpha d m r1 r0 e α ↔ 0 ≤ α ∧ ∀ (a du w : Fin (d - m) → ℕ), (∑ r, a r = r1) → (∑ r, w r = e) → (∀ r, a r + du r + w r ≤ d - 1 ∧ du r ≤ d - m - 1 ∧ r1 - a r + du r + (e - w r) ≤ (d - 1) * (d - m - 1)) → -α ≤ ∑ r, (a r : ℝ) * (thDef d m r1 r0 e - thDef d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r)))
variable (om4_v : ℝ → ℝ)
variable (hom4_v : ∀ v, om4_v v = v ^ 2 * (v + 2) / (v + 1) ^ 3)
variable (omdA4_v : ℝ → ℝ)
variable (homdA4_v : ∀ v, omdA4_v v = v ^ 2 * (v ^ 2 + 4 * v + 6) / (v + 1) ^ 4)
variable (de4_v : ℝ → ℝ)
variable (hde4_v : ∀ v, de4_v v = v ^ 3 * (v + 4) / (v + 1) ^ 4)
variable (dA4_v : ℝ → ℝ)
variable (hdA4_v : ∀ v, dA4_v v = (4 * v + 1) / (v + 1) ^ 4)
variable (S : Nat)
variable (hS : S = 65536)
variable (toR : Nat → ℝ)
variable (htoR : ∀ n, toR n = (n : ℝ) / (65536 : ℝ))
variable (nmin : Nat → Nat → Nat)
variable (hnmin : ∀ a b, nmin a b = match Nat.ble a b with | true => a | false => b)
variable (nmax : Nat → Nat → Nat)
variable (hnmax : ∀ a b, nmax a b = match Nat.ble a b with | true => b | false => a)
variable (band : Bool → Bool → Bool)
variable (hband : ∀ a b, band a b = match a with | true => b | false => false)
variable (bor : Bool → Bool → Bool)
variable (nlt : Nat → Nat → Bool)
variable (hnlt : ∀ a b, nlt a b = Nat.ble (Nat.add a 1) b)
variable (ngt : Nat → Nat → Bool)
variable (hngt : ∀ a b, ngt a b = Nat.ble (Nat.add b 1) a)
variable (fmulLo : Nat → Nat → Nat)
variable (hfmulLo : ∀ a b, fmulLo a b = Nat.div (Nat.mul a b) S)
variable (fmulHi : Nat → Nat → Nat)
variable (hfmulHi : ∀ a b, fmulHi a b = Nat.div (Nat.add (Nat.mul a b) 65535) S)
variable (fdivLo : Nat → Nat → Nat)
variable (hfdivLo : ∀ a b, fdivLo a b = Nat.div (Nat.mul a S) b)
variable (fdivHi : Nat → Nat → Nat)
variable (hfdivHi : ∀ a b, fdivHi a b = Nat.div (Nat.sub (Nat.add (Nat.mul a S) b) 1) b)
variable (mulDivHi : Nat → Nat → Nat → Nat)
variable (hmulDivHi : ∀ a b c, mulDivHi a b c = match c with | 0 => 0 | n + 1 => Nat.div (Nat.add (Nat.mul a b) n) (Nat.succ n))
variable (betaLo : Nat → Nat)
variable (hbetaLo : ∀ yL, betaLo yL = let z := Nat.mul 16 yL; fdivLo z (Nat.add z 65536))
variable (betaHi : Nat → Nat)
variable (hbetaHi : ∀ yR, betaHi yR = let z := Nat.mul 16 yR; fdivHi z (Nat.add z 65536))
variable (c5Lo : Nat → Nat)
variable (hc5Lo : ∀ yR, c5Lo yR = fdivLo 327680 (Nat.add 327680 yR))
variable (c5Hi : Nat → Nat)
variable (hc5Hi : ∀ yL, c5Hi yL = fdivHi 327680 (Nat.add 327680 yL))
variable (VRow : Type)
variable (VRow_r0 : VRow → Nat)
variable (VRow_r1 : VRow → Nat)
variable (VRow_r2 : VRow → Nat)
variable (VRow_r3 : VRow → Nat)
variable (VRow_r4 : VRow → Nat)
variable (VRow_r5 : VRow → Nat)
variable (VRow_r6 : VRow → Nat)
variable (VTable : Type)
variable (VTable_mk : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → List VRow → VTable)
variable (Cand : Type)
variable (Cand_mk : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Cand)
variable (hCand_inj : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8, Cand_mk a0 a1 a2 a3 a4 a5 a6 a7 a8 = Cand_mk b0 b1 b2 b3 b4 b5 b6 b7 b8 → a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 ∧ a7 = b7 ∧ a8 = b8)
variable (SecBox : Type)
variable (SecBox_none : SecBox)
variable (SecBox_s0 : SecBox)
variable (SecBox_p1 : Nat → Nat → Nat → Nat → Nat → Nat → SecBox)
variable (SecBox_p2 : Nat → Nat → Nat → Nat → Nat → Nat → SecBox)
variable (SecBox_lc4 : Nat → Nat → Nat → SecBox)
variable (hSecBox_cases : ∀ (Q : SecBox → Prop), Q SecBox_none → Q SecBox_s0 → (∀ a0 a1 a2 a3 a4 a5, Q (SecBox_p1 a0 a1 a2 a3 a4 a5)) → (∀ a0 a1 a2 a3 a4 a5, Q (SecBox_p2 a0 a1 a2 a3 a4 a5)) → (∀ a0 a1 a2, Q (SecBox_lc4 a0 a1 a2)) → ∀ sb, Q sb)
variable (CandBox : Type)
variable (CandBox_none : CandBox)
variable (CandBox_lq : Nat → Nat → Nat → Nat → SecBox → CandBox)
variable (CandBox_q7 : Nat → Nat → Nat → CandBox)
variable (CandBox_a1 : Nat → CandBox)
variable (hCandBox_cases : ∀ (Q : CandBox → Prop), Q CandBox_none → (∀ a0 a1 a2 a3 sb, Q (CandBox_lq a0 a1 a2 a3 sb)) → (∀ a0 a1 a2, Q (CandBox_q7 a0 a1 a2)) → (∀ a0, Q (CandBox_a1 a0)) → ∀ cb, Q cb)
variable (OCandPair : Type)
variable (OCandPair_none : OCandPair)
variable (OCandPair_some : Cand → Cand → OCandPair)
variable (hOCandPair_ne : ∀ a b, OCandPair_none ≠ OCandPair_some a b)
variable (hOCandPair_inj : ∀ a b c d, OCandPair_some a b = OCandPair_some c d → a = c ∧ b = d)
variable (sbBranch : SecBox → (SecBox → CandBox) → CandBox)
variable (hsbBranch_elim : ∀ (Q : CandBox → Prop) (sb : SecBox) (f : SecBox → CandBox), Q CandBox_none → Q (f sb) → Q (sbBranch sb f))
variable (H4Prm : Type)
variable (P_d : H4Prm → ℕ)
variable (P_m : H4Prm → ℕ)
variable (P_r1 : H4Prm → ℕ)
variable (P_r0 : H4Prm → ℕ)
variable (P_e : H4Prm → ℕ)
variable (P_hd : ∀ P : H4Prm, 8 ≤ P_d P)
variable (P_hm : ∀ P : H4Prm, 1 ≤ P_m P)
variable (P_hmd : ∀ P : H4Prm, P_m P + 3 ≤ P_d P)
variable (P_hr1 : ∀ P : H4Prm, P_d P - P_m P < P_r1 P)
variable (P_hr0 : ∀ P : H4Prm, 1 ≤ P_r0 P)
variable (P_he : ∀ P : H4Prm, 1 ≤ P_e P)
variable (P_hr1e : ∀ P : H4Prm, P_r1 P + P_e P ≤ (P_d P - 1) * (P_d P - P_m P))
variable (P_hH4 : ∀ P : H4Prm, 5 * (P_r0 P : ℝ) ≤ (5 + ((P_r1 P : ℝ) - ↑(P_d P - P_m P)) / (↑(P_d P - 2) * ↑(P_d P - P_m P))) * (P_e P : ℝ))
variable (P_b : H4Prm → ℝ)
variable (hP_b : ∀ P, P_b P = ↑(P_d P - P_m P))
variable (P_b1 : H4Prm → ℝ)
variable (hP_b1 : ∀ P, P_b1 P = P_b P - 1)
variable (P_b2 : H4Prm → ℝ)
variable (hP_b2 : ∀ P, P_b2 P = P_b P - 2)
variable (P_D : H4Prm → ℝ)
variable (hP_D : ∀ P, P_D P = ↑(P_d P - 2))
variable (P_dm1 : H4Prm → ℝ)
variable (hP_dm1 : ∀ P, P_dm1 P = ↑(P_d P - 1))
variable (P_p : H4Prm → ℝ)
variable (hP_p : ∀ P, P_p P = 1 / P_dm1 P)
variable (P_w : H4Prm → ℝ)
variable (hP_w : ∀ P, P_w P = 1 / P_b P)
variable (P_y : H4Prm → ℝ)
variable (hP_y : ∀ P, P_y P = ((P_r1 P : ℝ) - P_b P) / (P_D P * P_b P))
variable (P_A0 : H4Prm → ℝ)
variable (hP_A0 : ∀ P, P_A0 P = 5 * (P_r0 P : ℝ) / (5 + P_y P))
variable (P_v : H4Prm → ℝ)
variable (hP_v : ∀ P, P_v P = P_A0 P / (P_e P : ℝ))
variable (P_H0 : H4Prm → ℝ)
variable (hP_H0 : ∀ P, P_H0 P = srHDef (P_d P) (P_m P) (P_r1 P) (P_r0 P) (P_e P))
variable (P_H0A : H4Prm → ℝ)
variable (hP_H0A : ∀ P, P_H0A P = P_H0 P / P_A0 P)
variable (P_β0 : H4Prm → ℝ)
variable (hP_β0 : ∀ P, P_β0 P = 16 * P_y P / (16 * P_y P + 1))
variable (P_aD : H4Prm → ℝ)
variable (hP_aD : ∀ P, P_aD P = P_y P + P_p P * (1 - P_y P))
variable (P_q : H4Prm → ℝ)
variable (hP_q : ∀ P, P_q P = P_A0 P / (P_D P * P_b P))
variable (P_ylo : H4Prm → ℝ)
variable (hP_ylo : ∀ P, P_ylo P = max 0 ((P_y P - P_w P) / (1 - P_w P)))
variable (P_yhi : H4Prm → ℝ)
variable (hP_yhi : ∀ P, P_yhi P = P_y P + (1 - P_y P) / P_b1 P)
variable (P_Ly : H4Prm → ℝ)
variable (hP_Ly : ∀ P, P_Ly P = P_A0 P * (1 - (16 * P_ylo P / (16 * P_ylo P + 1)) * (1 - dRdA (P_A0 P) (P_e P : ℝ))) / (5 + P_ylo P) + 16 * (P_A0 P - srR (P_A0 P) (P_e P : ℝ)) / ((16 * P_y P + 1) * (16 * P_ylo P + 1)))
variable (P_K : H4Prm → ℝ)
variable (hP_K : ∀ P, P_K P = P_Ly P / (P_D P * P_b1 P))
variable (VTableValid : ℝ → ℝ → VTable → Prop)
variable (hVTableValid : ∀ a b vL vR omL omR omdAL omdAR deL deR dAL dAR rows, VTableValid a b (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows) ↔ 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ toR vL ≤ a ∧ b ≤ toR vR ∧ toR omL ≤ om4_v a ∧ om4_v b ≤ toR omR ∧ toR omdAL ≤ omdA4_v a ∧ omdA4_v b ≤ toR omdAR ∧ toR deL ≤ de4_v a ∧ de4_v b ≤ toR deR ∧ toR dAL ≤ dA4_v b ∧ dA4_v a ≤ toR dAR ∧ ∃ D_sc : ℝ, 0 < D_sc ∧ ∀ v : ℝ, a ≤ v → v ≤ b → ∃ ws : List ℝ, ws.length = rows.length ∧ (∀ w ∈ ws, 0 ≤ w) ∧ (List.zipWith (fun w r => w * (VRow_r0 r : ℝ)) ws rows).sum = D_sc * (v * (v + 1) ^ 4) ∧ (List.zipWith (fun w r => w * (VRow_r1 r : ℝ)) ws rows).sum = D_sc * (v ^ 3 * (v + 2) * (v + 1)) ∧ (List.zipWith (fun w r => w * (VRow_r2 r : ℝ)) ws rows).sum = D_sc * (v ^ 3 * (v ^ 2 + 4 * v + 6)) ∧ (List.zipWith (fun w r => w * (VRow_r3 r : ℝ)) ws rows).sum = D_sc * (v ^ 4 * (v + 4)) ∧ (List.zipWith (fun w r => w * (VRow_r4 r : ℝ)) ws rows).sum = D_sc * ((v + 1) ^ 4) ∧ (List.zipWith (fun w r => w * (VRow_r5 r : ℝ)) ws rows).sum = D_sc * (v ^ 2 * (v ^ 2 + 4 * v + 6)) ∧ (List.zipWith (fun w r => w * (VRow_r6 r : ℝ)) ws rows).sum = D_sc * (v ^ 3 * (v + 4)))
variable (CandEval : ℝ → Cand → ℝ)
variable (hCandEval : ∀ v ap0 an0 ap1 an1 ap2 ap4 an4 an5 an6, CandEval v (Cand_mk ap0 an0 ap1 an1 ap2 ap4 an4 an5 an6) = (toR ap0 - toR an0) + (toR ap1 - toR an1) * om4_v v + toR ap2 * omdA4_v v + ((toR ap4 - toR an4) - toR an5 * omdA4_v v - toR an6 * de4_v v) / v)
variable (CandPairOk : H4Prm → ℝ → ℝ → ℝ → Cand → Cand → Prop)
variable (hCandPairOk : ∀ P b0_lo aD_lo aD_hi clo chi, CandPairOk P b0_lo aD_lo aD_hi clo chi ↔ ∃ α_raw : ℝ, ValidAlpha (P_d P) (P_m P) (P_r1 P) (P_r0 P) (P_e P) (max 0 α_raw) ∧ ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → P_aD P = (1 - θ) * aD_lo + θ * aD_hi → α_raw * (P_b1 P * P_b2 P) / (P_A0 P * P_dm1 P) ≤ (1 - θ) * (CandEval (P_v P) clo + 2 * aD_lo * (b0_lo - P_β0 P) * om4_v (P_v P)) + θ * (CandEval (P_v P) chi + 2 * aD_hi * (b0_lo - P_β0 P) * om4_v (P_v P)))
variable (fCand : Nat → (Nat → Cand) → Cand)
variable (hfCand : ∀ v k, fCand v k = match v with | 0 => k 0 | n + 1 => k (Nat.add n 1))
variable (fSB : Nat → (Nat → SecBox) → SecBox)
variable (hfSB : ∀ v k, fSB v k = match v with | 0 => k 0 | n + 1 => k (Nat.add n 1))
variable (fCB : Nat → (Nat → CandBox) → CandBox)
variable (hfCB : ∀ v k, fCB v k = match v with | 0 => k 0 | n + 1 => k (Nat.add n 1))
variable (mkCand : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Cand)
variable (hmkCand : ∀ a0 b0 a1 b1 a2 a4 b4 b5 b6, mkCand a0 b0 a1 b1 a2 a4 b4 b5 b6 = fCand a0 fun v0 => fCand b0 fun v1 => fCand a1 fun v2 => fCand b1 fun v3 => fCand a2 fun v4 => fCand a4 fun v5 => fCand b4 fun v6 => fCand b5 fun v7 => fCand b6 fun v8 => Cand_mk v0 v1 v2 v3 v4 v5 v6 v7 v8)
variable (mkSBp1 : Nat → Nat → Nat → Nat → Nat → Nat → SecBox)
variable (hmkSBp1 : ∀ a0 a1 a2 a3 a4 a5, mkSBp1 a0 a1 a2 a3 a4 a5 = fSB a0 fun v0 => fSB a1 fun v1 => fSB a2 fun v2 => fSB a3 fun v3 => fSB a4 fun v4 => fSB a5 fun v5 => SecBox_p1 v0 v1 v2 v3 v4 v5)
variable (mkSBp2 : Nat → Nat → Nat → Nat → Nat → Nat → SecBox)
variable (hmkSBp2 : ∀ a0 a1 a2 a3 a4 a5, mkSBp2 a0 a1 a2 a3 a4 a5 = fSB a0 fun v0 => fSB a1 fun v1 => fSB a2 fun v2 => fSB a3 fun v3 => fSB a4 fun v4 => fSB a5 fun v5 => SecBox_p2 v0 v1 v2 v3 v4 v5)
variable (mkSBlc4 : Nat → Nat → Nat → SecBox)
variable (hmkSBlc4 : ∀ a0 a1 a2, mkSBlc4 a0 a1 a2 = fSB a0 fun v0 => fSB a1 fun v1 => fSB a2 fun v2 => SecBox_lc4 v0 v1 v2)
variable (mkCBlq : Nat → Nat → Nat → Nat → SecBox → CandBox)
variable (hmkCBlq : ∀ a0 a1 a2 a3 sb, mkCBlq a0 a1 a2 a3 sb = fCB a0 fun v0 => fCB a1 fun v1 => fCB a2 fun v2 => fCB a3 fun v3 => CandBox_lq v0 v1 v2 v3 sb)
variable (mkCBq7 : Nat → Nat → Nat → CandBox)
variable (hmkCBq7 : ∀ a0 a1 a2, mkCBq7 a0 a1 a2 = fCB a0 fun v0 => fCB a1 fun v1 => fCB a2 fun v2 => CandBox_q7 v0 v1 v2)
variable (mkCBa1 : Nat → CandBox)
variable (hmkCBa1 : ∀ a0, mkCBa1 a0 = fCB a0 fun v0 => CandBox_a1 v0)
variable (mkPairWith : Cand → Cand → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → OCandPair)
variable (hmkPairWith : ∀ l0 l1 l2 l3 l4 la4 lb4 lb5 lb6 h0 h1 h2 h3 h4 ha4 hb4 hb5 hb6 ap4l an4l an5l an6l ap4h an4h an5h an6h, mkPairWith (Cand_mk l0 l1 l2 l3 l4 la4 lb4 lb5 lb6) (Cand_mk h0 h1 h2 h3 h4 ha4 hb4 hb5 hb6) ap4l an4l an5l an6l ap4h an4h an5h an6h = OCandPair_some (mkCand l0 l1 l2 l3 l4 ap4l an4l an5l an6l) (mkCand h0 h1 h2 h3 h4 ap4h an4h an5h an6h))
variable (mkM0t : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)
variable (hmkM0t : ∀ wL wR yL yR ylo_lo H0A_lo Ly_hi, mkM0t wL wR yL yR ylo_lo H0A_lo Ly_hi = (
  let ysw := match ngt wL 0 with | true => nmin (fdivHi yR wL) (fdivHi (Nat.sub 65536 yL) (Nat.sub 65536 wR)) | false => fdivHi (Nat.sub 65536 yL) (Nat.sub 65536 wR)
  nmin (fmulHi Ly_hi ysw) (match ngt wL 0 with | true => fdivHi (Nat.sub (fdivHi (Nat.add 327680 yR) (Nat.add 327680 ylo_lo)) H0A_lo) wL | false => 6553600)
))
variable (applySecBox : SecBox → Nat → Nat → Cand → Cand → OCandPair)
variable (happlySecBox_none : ∀ aD_lo aD_hi blo bhi, applySecBox SecBox_none aD_lo aD_hi blo bhi = OCandPair_none)
variable (happlySecBox_s0 : ∀ aD_lo aD_hi blo bhi, applySecBox SecBox_s0 aD_lo aD_hi blo bhi = OCandPair_some blo bhi)
variable (happlySecBox_p1 : ∀ s1_hi c1_lo lp0 ln0 lom lde aD_lo aD_hi blo bhi, applySecBox (SecBox_p1 s1_hi c1_lo lp0 ln0 lom lde) aD_lo aD_hi blo bhi = (
  let th_lo := fmulHi s1_hi (Nat.sub 65536 aD_lo)
  let th_hi := fmulHi s1_hi (Nat.sub 65536 aD_hi)
  match band (Nat.ble th_lo aD_lo) (Nat.ble th_hi aD_hi) with
  | false => OCandPair_none
  | true =>
    let net_lo := Nat.sub aD_lo th_lo
    let net_hi := Nat.sub aD_hi th_hi
    mkPairWith blo bhi
      (fmulHi net_lo ln0) (Nat.add (fmulLo net_lo lp0) (fmulLo c1_lo (Nat.sub 65536 aD_lo))) (fmulLo net_lo lom) (fmulLo net_lo lde)
      (fmulHi net_hi ln0) (Nat.add (fmulLo net_hi lp0) (fmulLo c1_lo (Nat.sub 65536 aD_hi))) (fmulLo net_hi lom) (fmulLo net_hi lde)
))
variable (happlySecBox_p2 : ∀ s2_hi c2_lo lp0 ln0 lom lde aD_lo aD_hi blo bhi, applySecBox (SecBox_p2 s2_hi c2_lo lp0 ln0 lom lde) aD_lo aD_hi blo bhi = (
  match band (Nat.ble s2_hi aD_lo) (Nat.ble s2_hi aD_hi) with
  | false => OCandPair_none
  | true =>
    let net_lo := Nat.sub aD_lo s2_hi
    let net_hi := Nat.sub aD_hi s2_hi
    mkPairWith blo bhi
      (fmulHi net_lo ln0) (Nat.add (fmulLo net_lo lp0) c2_lo) (fmulLo net_lo lom) (fmulLo net_lo lde)
      (fmulHi net_hi ln0) (Nat.add (fmulLo net_hi lp0) c2_lo) (fmulLo net_hi lom) (fmulLo net_hi lde)
))
variable (happlySecBox_lc4 : ∀ lc pen1_c pen2 aD_lo aD_hi blo bhi, applySecBox (SecBox_lc4 lc pen1_c pen2) aD_lo aD_hi blo bhi = (
  let p1_lo := fmulHi pen1_c (Nat.sub 65536 aD_lo)
  let p1_hi := fmulHi pen1_c (Nat.sub 65536 aD_hi)
  let use1 := Nat.ble p1_lo pen2
  let pen_lo := match use1 with | true => p1_lo | false => pen2
  let pen_hi := match use1 with | true => p1_hi | false => pen2
  match Nat.ble pen_lo (fmulLo lc aD_lo) with
  | false => OCandPair_none
  | true =>
    let gain_lo := Nat.sub (fmulLo lc aD_lo) pen_lo
    let gain_hi := Nat.sub (fmulLo lc aD_hi) pen_hi
    match bor (ngt gain_lo 0) (ngt gain_hi 0) with
    | false => OCandPair_none
    | true => mkPairWith blo bhi 0 gain_lo 0 0 0 gain_hi 0 0
))
variable (applyCandBox : CandBox → Nat → Nat → Nat → Nat → OCandPair)
variable (happlyCandBox_none : ∀ qR b0_lo_i aD_lo_i aD_hi_i, applyCandBox CandBox_none qR b0_lo_i aD_lo_i aD_hi_i = OCandPair_none)
variable (happlyCandBox_lq : ∀ g_c0 g_om g_omdA k_quad sb qR b0_lo_i aD_lo_i aD_hi_i, applyCandBox (CandBox_lq g_c0 g_om g_omdA k_quad sb) qR b0_lo_i aD_lo_i aD_hi_i = (
  let mkC (aD : Nat) : Cand :=
    mkCand
      (Nat.add (Nat.mul 2 aD) (fmulHi (fmulHi aD aD) k_quad))
      (match g_c0 with | 0 => 0 | _ => fmulLo aD g_c0)
      0
      (Nat.add (Nat.mul 2 (fmulLo aD b0_lo_i)) (match g_om with | 0 => 0 | _ => fmulLo aD g_om))
      (match g_omdA with | 0 => 0 | _ => fmulHi aD g_omdA)
      0 0 0 0
  applySecBox sb aD_lo_i aD_hi_i (mkC aD_lo_i) (mkC aD_hi_i)
))
variable (happlyCandBox_q7 : ∀ Ly_w exM den8 qR b0_lo_i aD_lo_i aD_hi_i, applyCandBox (CandBox_q7 Ly_w exM den8) qR b0_lo_i aD_lo_i aD_hi_i = (
  let tq_lo := Nat.add (fmulHi Ly_w aD_lo_i) exM
  let tq_hi := Nat.add (fmulHi Ly_w aD_hi_i) exM
  OCandPair_some
    (mkCand (Nat.add (Nat.mul 2 aD_lo_i) (mulDivHi qR (fmulHi tq_lo tq_lo) den8)) 0 0 (Nat.mul 2 (fmulLo aD_lo_i b0_lo_i)) 0 0 0 0 0)
    (mkCand (Nat.add (Nat.mul 2 aD_hi_i) (mulDivHi qR (fmulHi tq_hi tq_hi) den8)) 0 0 (Nat.mul 2 (fmulLo aD_hi_i b0_lo_i)) 0 0 0 0 0)
))
variable (happlyCandBox_a1 : ∀ M0t_hi qR b0_lo_i aD_lo_i aD_hi_i, applyCandBox (CandBox_a1 M0t_hi) qR b0_lo_i aD_lo_i aD_hi_i = (
  OCandPair_some
    (mkCand (Nat.add (Nat.mul 2 aD_lo_i) (fmulHi aD_lo_i M0t_hi)) 0 0 (Nat.mul 2 (fmulLo aD_lo_i b0_lo_i)) 0 0 0 0 0)
    (mkCand (Nat.add (Nat.mul 2 aD_hi_i) (fmulHi aD_hi_i M0t_hi)) 0 0 (Nat.mul 2 (fmulLo aD_hi_i b0_lo_i)) 0 0 0 0 0)
))
variable (prepSecBox : Nat → VTable → Nat → Nat → Nat → SecBox)
variable (hprepSecBox : ∀ sub vL vR omL omR omdAL omdAR deL deR dAL dAR rows z0_lo rh_lo K_sub, prepSecBox sub (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows) z0_lo rh_lo K_sub = (
  match sub, K_sub with
  | 0, 0 => SecBox_s0
  | _, _ =>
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
      | false => SecBox_none
      | true =>
        match sub with
        | 0 => SecBox_s0
        | _ =>
          fSB (Nat.sub lam_c0_raw K_sub) fun lam_pos0 =>
          fSB (Nat.sub K_sub lam_c0_raw) fun lam_neg0 =>
          fSB (Nat.sub cw_raw_lo K_sub) fun lam_v_lo =>
          fSB (Nat.sub (Nat.add (Nat.add lam_pos0 (fmulHi lam_omdA omdAR)) (fmulHi lam_de deR)) lam_neg0) fun lam_v_hi =>
          match sub with
          | 1 => match band (band (ngt lam_v_hi 0) (nlt lam_v_hi 131072)) (Nat.ble lam_v_lo lam_v_hi) with
            | false => SecBox_none
            | true =>
              fSB (Nat.sub 524288 (Nat.mul 3 lam_v_lo)) fun dL =>
              fSB (Nat.sub 524288 (Nat.mul 3 lam_v_hi)) fun dH =>
              match band (ngt dL 0) (ngt dH 0) with
              | false => SecBox_none
              | true =>
                fSB (fmulLo dL dH) fun den_lo =>
                fSB (fmulHi dL dH) fun den_hi =>
                fSB (fmulLo lam_v_lo lam_v_hi) fun lh_lo =>
                match den_lo with
                | 0 => SecBox_none
                | _ =>
                  fSB (fdivHi (Nat.sub (Nat.mul 8 (Nat.add lam_v_lo lam_v_hi)) (Nat.mul 3 lh_lo)) den_lo) fun s1_hi =>
                  fSB (match den_hi with | 0 => 0 | _ => fdivLo (Nat.mul 8 lh_lo) den_hi) fun c1_lo =>
                  mkSBp1 s1_hi c1_lo lam_pos0 lam_neg0 lam_omdA lam_de
          | 2 => match band (band (ngt lam_v_hi 0) (nlt lam_v_hi 131072)) (Nat.ble lam_v_lo lam_v_hi) with
            | false => SecBox_none
            | true =>
              fSB (Nat.div (Nat.add (Nat.add lam_v_lo lam_v_hi) 7) 8) fun s2_hi =>
              fSB (Nat.div (fmulLo lam_v_lo lam_v_hi) 8) fun c2_lo =>
              mkSBp2 s2_hi c2_lo lam_pos0 lam_neg0 lam_omdA lam_de
          | _ => match lam_v_lo with
            | 0 => SecBox_none
            | _ =>
              fSB (nmin lam_v_lo 131071) fun lc =>
              fSB (fmulHi lc lc) fun lc2 =>
              fSB (fdivHi lc2 (Nat.sub 524288 (Nat.mul 3 lc))) fun pen1_c =>
              fSB (Nat.add (Nat.div lc2 8) 1) fun pen2 =>
              mkSBlc4 lc pen1_c pen2
))
variable (prepCandBox : VTable → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → CandBox)
variable (hprepCandBox : ∀ vL vR omL omR omdAL omdAR deL deR dAL dAR rows b_exact cid wL wR pL pR yL yR ylo_lo yhi_lo yhi_hi bhi_hi H0A_lo qR Ly_hi K_hi, prepCandBox (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows) b_exact cid wL wR pL pR yL yR ylo_lo yhi_lo yhi_hi bhi_hi H0A_lo qR Ly_hi K_hi = (
  let is_b5 := bor (Nat.beq b_exact 0) (Nat.ble 5 b_exact)
  match Nat.ble cid 3 with
  | true => match band is_b5 (nlt K_hi 65536) with
    | false => CandBox_none
    | true =>
      fCB (fmulLo (Nat.mul 4 (Nat.sub 131072 (Nat.mul 2 K_hi))) (fmulLo (fmulLo (Nat.sub 65536 wR) (Nat.sub 65536 wR)) (Nat.sub 65536 pR))) fun den_K3 =>
      match den_K3 with
      | 0 => CandBox_none
      | _ =>
        fCB (fdivLo (Nat.add 327680 yL) (Nat.add 327680 yhi_hi)) fun rh_lo =>
        sbBranch (prepSecBox cid (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows) ylo_lo rh_lo K_hi) fun sb =>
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
        | false => CandBox_none
        | true =>
          let den_K := fmulLo (Nat.mul 4 (Nat.sub 131072 K_hi)) (fmulLo (fmulLo (Nat.sub 65536 wR) (Nat.sub 65536 wR)) (Nat.sub 65536 pR))
          match den_K with
          | 0 => CandBox_none
          | _ =>
            sbBranch (prepSecBox (Nat.sub cid 5) (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows) ylo_lo 65536 0) fun sb =>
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
        | false => CandBox_none
        | true =>
          fCB (fdivHi K_hi S_cw) fun yt1 =>
          fCB (match ngt W K_hi with | true => nmin yt1 (fdivHi K_hi (Nat.mul 16 (Nat.sub W K_hi))) | false => yt1) fun y_thr =>
          match ngt yL y_thr with
          | false => CandBox_none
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
            | false => CandBox_none
            | true =>
              fCB (fmulLo (Nat.mul 4 (Nat.sub 131072 cKK)) (fmulLo (fmulLo (Nat.sub 65536 wR) (Nat.sub 65536 wR)) (Nat.sub 65536 pR))) fun den_K3s =>
              match den_K3s with
              | 0 => CandBox_none
              | _ =>
                fCB (fdivLo (Nat.sub 65536 yR) (Nat.sub 65536 wL)) fun fac_g =>
                fCB (fmulLo fac_g (fdivLo 65536 (Nat.add 327680 yhi_hi))) fun g_c0 =>
                fCB (fmulHi (fdivHi (Nat.sub 65536 yL) (Nat.sub 65536 wR)) (fdivHi bhi_hi (Nat.add 327680 yhi_lo))) fun g_omdA =>
                fCB (fmulLo fac_g (fdivLo 1048576 (fmulHi (Nat.add (Nat.mul 16 yR) 65536) (Nat.add (Nat.mul 16 yhi_hi) 65536)))) fun g_om =>
                fCB (fmulHi cK Ly_hi) fun cKLy =>
                fCB (fdivHi (fmulHi (fmulHi cKLy cKLy) qR) den_K3s) fun K3s_fac =>
                mkCBlq g_c0 g_om g_omdA K3s_fac SecBox_s0
))
section
include Cand fCand hfCand
lemma fCand_eq_b (v : Nat) (k : Nat → Cand) : fCand v k = k v := by rw [hfCand]; cases v <;> rfl
end
section
include SecBox fSB hfSB
lemma fSB_eq_b (v : Nat) (k : Nat → SecBox) : fSB v k = k v := by rw [hfSB]; cases v <;> rfl
end
section
include SecBox fSB hfSB
lemma fSB_elim {P : SecBox → Prop} (v : Nat) (k : Nat → SecBox)
    (h : ∀ x : Nat, x = v → P (k x)) : P (fSB v k) := by rw [(fSB_eq_b SecBox fSB hfSB)]; exact h v rfl
end
section
include CandBox fCB hfCB
lemma fCB_eq_b (v : Nat) (k : Nat → CandBox) : fCB v k = k v := by rw [hfCB]; cases v <;> rfl
end
section
include CandBox fCB hfCB
lemma fCB_elim {P : CandBox → Prop} (v : Nat) (k : Nat → CandBox)
    (h : ∀ x : Nat, x = v → P (k x)) : P (fCB v k) := by rw [(fCB_eq_b CandBox fCB hfCB)]; exact h v rfl
end
section
include Cand Cand_mk fCand hfCand mkCand hmkCand
lemma mkCand_eq_b (a0 b0 a1 b1 a2 a4 b4 b5 b6 : Nat) :
    mkCand a0 b0 a1 b1 a2 a4 b4 b5 b6 = Cand_mk a0 b0 a1 b1 a2 a4 b4 b5 b6 := by simp only [hmkCand, (fCand_eq_b Cand fCand hfCand)]
end
section
include SecBox SecBox_p1 fSB hfSB mkSBp1 hmkSBp1
lemma mkSBp1_eq_b (a0 a1 a2 a3 a4 a5 : Nat) :
    mkSBp1 a0 a1 a2 a3 a4 a5 = SecBox_p1 a0 a1 a2 a3 a4 a5 := by simp only [hmkSBp1, (fSB_eq_b SecBox fSB hfSB)]
end
section
include SecBox SecBox_p2 fSB hfSB mkSBp2 hmkSBp2
lemma mkSBp2_eq_b (a0 a1 a2 a3 a4 a5 : Nat) :
    mkSBp2 a0 a1 a2 a3 a4 a5 = SecBox_p2 a0 a1 a2 a3 a4 a5 := by simp only [hmkSBp2, (fSB_eq_b SecBox fSB hfSB)]
end
section
include SecBox SecBox_lc4 fSB hfSB mkSBlc4 hmkSBlc4
lemma mkSBlc4_eq_b (a0 a1 a2 : Nat) :
    mkSBlc4 a0 a1 a2 = SecBox_lc4 a0 a1 a2 := by simp only [hmkSBlc4, (fSB_eq_b SecBox fSB hfSB)]
end
section
include SecBox CandBox CandBox_lq fCB hfCB mkCBlq hmkCBlq
lemma mkCBlq_eq_b (a0 a1 a2 a3 : Nat) (sb : SecBox) :
    mkCBlq a0 a1 a2 a3 sb = CandBox_lq a0 a1 a2 a3 sb := by simp only [hmkCBlq, (fCB_eq_b CandBox fCB hfCB)]
end
section
include CandBox CandBox_q7 fCB hfCB mkCBq7 hmkCBq7
lemma mkCBq7_eq_b (a0 a1 a2 : Nat) :
    mkCBq7 a0 a1 a2 = CandBox_q7 a0 a1 a2 := by simp only [hmkCBq7, (fCB_eq_b CandBox fCB hfCB)]
end
section
include CandBox CandBox_a1 fCB hfCB mkCBa1 hmkCBa1
lemma mkCBa1_eq_b (a0 : Nat) :
    mkCBa1 a0 = CandBox_a1 a0 := by simp only [hmkCBa1, (fCB_eq_b CandBox fCB hfCB)]
end
section
include nlt hnlt
lemma nlt_true_b {a b : Nat} (h : nlt a b = true) : a < b := by
  rw [hnlt] at h; have h1 := Nat.ble_eq.mp h; change a + 1 ≤ b at h1; omega
end
section
include ngt hngt
lemma ngt_true_b {a b : Nat} (h : ngt a b = true) : b < a := by
  rw [hngt] at h; have h1 := Nat.ble_eq.mp h; change b + 1 ≤ a at h1; omega
end
section
include ngt hngt
lemma ngt_of_lt_b {a b : Nat} (h : b < a) : ngt a b = true :=
  by rw [hngt]; exact Nat.ble_eq.mpr (by change b + 1 ≤ a; omega)
end
section
include band hband
lemma band_true_b {a b : Bool} (h : band a b = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp [hband] at h ⊢
end
lemma nat_3mul_le_524288_b {a : Nat} (h : a < 131072) : Nat.mul 3 a ≤ 524288 := by change 3 * a ≤ 524288; omega
lemma nat_sub_3mul_pos_b {a : Nat} (h : a ≤ 131071) : 0 < Nat.sub 524288 (Nat.mul 3 a) := by change 0 < 524288 - 3 * a; omega
lemma nat_3mul_le_524288_le_b {a : Nat} (h : a ≤ 131071) : Nat.mul 3 a ≤ 524288 := by change 3 * a ≤ 524288; omega
lemma nat_le_8_div8_add1_b (a : Nat) : a ≤ 8 * (a / 8 + 1) := by omega
lemma nat_mul16_sub_pos_b {a b : Nat} (h : b < a) : 0 < Nat.mul 16 (Nat.sub a b) := by change 0 < 16 * (a - b); omega
lemma nat_add_pos_327680_b (a : Nat) : 0 < Nat.add 327680 a := by change 0 < 327680 + a; omega
lemma nat_lt_of_ble_false_b {a b : Nat} (h : Nat.ble a b = false) : b < a :=
  Nat.lt_of_not_le fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h
lemma nat_sub_pos_65536_b {a : Nat} (h : a < 65536) : 0 < Nat.sub 65536 a := by change 0 < 65536 - a; omega
lemma nat_mul8_sub_pos_b {a : Nat} (h : a < 65536) : 0 < Nat.mul 8 (Nat.sub 65536 a) := by change 0 < 8 * (65536 - a); omega
lemma nat_2mul_le_131072_b {a : Nat} (h : a < 65536) : Nat.mul 2 a ≤ 131072 := by change 2 * a ≤ 131072; omega
lemma min_div_right_nn_b {a b c : ℝ} (hc : 0 ≤ c) :
    min a b / c = min (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hc)]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hc)]
section
include CandBox CandBox_none
lemma cand_bool_step (b : Bool) (cb_t : CandBox) {cb : CandBox} (hne : cb ≠ CandBox_none)
    (h : (match b with | false => CandBox_none | true => cb_t) = cb) :
    b = true ∧ cb_t = cb := by
  cases b
  · exact absurd h.symm hne
  · exact ⟨rfl, h⟩
end
section
include CandBox CandBox_none
lemma cand_nat_step (d : Nat) (cb_s : CandBox) {cb : CandBox} (hne : cb ≠ CandBox_none)
    (h : (match d with | 0 => CandBox_none | _ => cb_s) = cb) :
    0 < d ∧ cb_s = cb := by
  cases d with
  | zero => exact absurd h.symm hne
  | succ dn => exact ⟨Nat.succ_pos dn, h⟩
end
section
include SecBox CandBox CandBox_none sbBranch hsbBranch_elim
lemma cand_sb_step {cb : CandBox} (sb : SecBox) (f : SecBox → CandBox)
    (hne : cb ≠ CandBox_none) (h : sbBranch sb f = cb) : f sb = cb :=
  hsbBranch_elim (fun x => x = cb → f sb = cb) sb f (fun h0 => absurd h0.symm hne) (fun h1 => h1) h
end
section
include band hband fmulLo fmulHi Cand SecBox SecBox_p1 OCandPair OCandPair_none OCandPair_some hOCandPair_ne fSB hfSB mkSBp1 hmkSBp1 mkPairWith applySecBox happlySecBox_p1
lemma sb_p1_extract (s1_hi c1_lo lp0 ln0 lom lde aD_lo aD_hi : Nat) {blo bhi clo chi : Cand}
    (h : applySecBox (mkSBp1 s1_hi c1_lo lp0 ln0 lom lde) aD_lo aD_hi blo bhi = OCandPair_some clo chi) :
    fmulHi s1_hi (Nat.sub 65536 aD_lo) ≤ aD_lo ∧
    fmulHi s1_hi (Nat.sub 65536 aD_hi) ≤ aD_hi ∧
    mkPairWith blo bhi
      (fmulHi (Nat.sub aD_lo (fmulHi s1_hi (Nat.sub 65536 aD_lo))) ln0)
      (Nat.add (fmulLo (Nat.sub aD_lo (fmulHi s1_hi (Nat.sub 65536 aD_lo))) lp0) (fmulLo c1_lo (Nat.sub 65536 aD_lo)))
      (fmulLo (Nat.sub aD_lo (fmulHi s1_hi (Nat.sub 65536 aD_lo))) lom)
      (fmulLo (Nat.sub aD_lo (fmulHi s1_hi (Nat.sub 65536 aD_lo))) lde)
      (fmulHi (Nat.sub aD_hi (fmulHi s1_hi (Nat.sub 65536 aD_hi))) ln0)
      (Nat.add (fmulLo (Nat.sub aD_hi (fmulHi s1_hi (Nat.sub 65536 aD_hi))) lp0) (fmulLo c1_lo (Nat.sub 65536 aD_hi)))
      (fmulLo (Nat.sub aD_hi (fmulHi s1_hi (Nat.sub 65536 aD_hi))) lom)
      (fmulLo (Nat.sub aD_hi (fmulHi s1_hi (Nat.sub 65536 aD_hi))) lde) = OCandPair_some clo chi := by
  rw [(mkSBp1_eq_b SecBox SecBox_p1 fSB hfSB mkSBp1 hmkSBp1)] at h; rw [happlySecBox_p1] at h
  dsimp only [] at h
  cases hth : band (Nat.ble (fmulHi s1_hi (Nat.sub 65536 aD_lo)) aD_lo) (Nat.ble (fmulHi s1_hi (Nat.sub 65536 aD_hi)) aD_hi)
  · rw [hth] at h; exact absurd h (hOCandPair_ne _ _)
  · rw [hth] at h
    exact ⟨Nat.ble_eq.mp ((band_true_b band hband) hth).1, Nat.ble_eq.mp ((band_true_b band hband) hth).2, h⟩
end
section
include band hband fmulLo fmulHi Cand SecBox SecBox_p2 OCandPair OCandPair_none OCandPair_some hOCandPair_ne fSB hfSB mkSBp2 hmkSBp2 mkPairWith applySecBox happlySecBox_p2
lemma sb_p2_extract (s2_hi c2_lo lp0 ln0 lom lde aD_lo aD_hi : Nat) {blo bhi clo chi : Cand}
    (h : applySecBox (mkSBp2 s2_hi c2_lo lp0 ln0 lom lde) aD_lo aD_hi blo bhi = OCandPair_some clo chi) :
    s2_hi ≤ aD_lo ∧ s2_hi ≤ aD_hi ∧
    mkPairWith blo bhi
      (fmulHi (Nat.sub aD_lo s2_hi) ln0) (Nat.add (fmulLo (Nat.sub aD_lo s2_hi) lp0) c2_lo)
      (fmulLo (Nat.sub aD_lo s2_hi) lom) (fmulLo (Nat.sub aD_lo s2_hi) lde)
      (fmulHi (Nat.sub aD_hi s2_hi) ln0) (Nat.add (fmulLo (Nat.sub aD_hi s2_hi) lp0) c2_lo)
      (fmulLo (Nat.sub aD_hi s2_hi) lom) (fmulLo (Nat.sub aD_hi s2_hi) lde) = OCandPair_some clo chi := by
  rw [(mkSBp2_eq_b SecBox SecBox_p2 fSB hfSB mkSBp2 hmkSBp2)] at h; rw [happlySecBox_p2] at h
  dsimp only [] at h
  cases hth : band (Nat.ble s2_hi aD_lo) (Nat.ble s2_hi aD_hi)
  · rw [hth] at h; exact absurd h (hOCandPair_ne _ _)
  · rw [hth] at h; exact ⟨Nat.ble_eq.mp ((band_true_b band hband) hth).1, Nat.ble_eq.mp ((band_true_b band hband) hth).2, h⟩
end
section
include bor ngt fmulLo fmulHi Cand SecBox SecBox_lc4 OCandPair OCandPair_none OCandPair_some hOCandPair_ne mkPairWith applySecBox happlySecBox_lc4
lemma sb_lc4_extract (lc pen1_c pen2 aD_lo aD_hi : Nat) {blo bhi clo chi : Cand}
    (h : applySecBox (SecBox_lc4 lc pen1_c pen2) aD_lo aD_hi blo bhi = OCandPair_some clo chi) :
    let p1_lo := fmulHi pen1_c (Nat.sub 65536 aD_lo)
    let p1_hi := fmulHi pen1_c (Nat.sub 65536 aD_hi)
    (pen2 ≤ fmulLo lc aD_lo ∧
      mkPairWith blo bhi 0 (Nat.sub (fmulLo lc aD_lo) pen2) 0 0 0 (Nat.sub (fmulLo lc aD_hi) pen2) 0 0 = OCandPair_some clo chi) ∨
    (p1_lo ≤ fmulLo lc aD_lo ∧
      mkPairWith blo bhi 0 (Nat.sub (fmulLo lc aD_lo) p1_lo) 0 0 0 (Nat.sub (fmulLo lc aD_hi) p1_hi) 0 0 = OCandPair_some clo chi) := by
  intro p1_lo p1_hi
  rw [happlySecBox_lc4] at h; dsimp only [] at h
  cases hu : Nat.ble p1_lo pen2
  · rw [hu] at h; dsimp only [] at h
    cases hg : Nat.ble pen2 (fmulLo lc aD_lo)
    · rw [hg] at h; exact absurd h (hOCandPair_ne _ _)
    · rw [hg] at h; dsimp only [] at h
      cases hp : bor (ngt (Nat.sub (fmulLo lc aD_lo) pen2) 0) (ngt (Nat.sub (fmulLo lc aD_hi) pen2) 0)
      · rw [hp] at h; exact absurd h (hOCandPair_ne _ _)
      · rw [hp] at h; exact Or.inl ⟨Nat.ble_eq.mp hg, h⟩
  · rw [hu] at h; dsimp only [] at h
    cases hg : Nat.ble p1_lo (fmulLo lc aD_lo)
    · rw [hg] at h; exact absurd h (hOCandPair_ne _ _)
    · rw [hg] at h; dsimp only [] at h
      cases hp : bor (ngt (Nat.sub (fmulLo lc aD_lo) p1_lo) 0) (ngt (Nat.sub (fmulLo lc aD_hi) p1_hi) 0)
      · rw [hp] at h; exact absurd h (hOCandPair_ne _ _)
      · rw [hp] at h; exact Or.inr ⟨Nat.ble_eq.mp hg, h⟩
end
section
include Cand CandBox CandBox_none OCandPair OCandPair_none OCandPair_some hOCandPair_ne applyCandBox happlyCandBox_none
lemma applyCandBox_ne_none {cb : CandBox} {qR b0 aL aH : Nat} {clo chi : Cand}
    (h : applyCandBox cb qR b0 aL aH = OCandPair_some clo chi) : cb ≠ CandBox_none := by
  intro h0; rw [h0] at h; rw [happlyCandBox_none] at h; exact hOCandPair_ne _ _ h
end
section
include srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef thDef hthDef cwY hcwY ValidAlpha hValidAlpha H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_b1 hP_b1 P_b2 hP_b2 P_D hP_D P_w hP_w P_y hP_y P_A0 hP_A0 P_H0 hP_H0 P_ylo hP_ylo P_Ly hP_Ly P_K hP_K
set_option maxHeartbeats 800000 in
lemma validAlpha_of_q7_H4 (P : H4Prm) :
    let abar : ℝ := ((P_r1 P) : ℝ) / (P_b P)
    let M0t : ℝ := min ((P_Ly P) * ((P_y P) - (P_ylo P))) (5 * ((P_r0 P) : ℝ) / (5 + (P_ylo P)) - (P_H0 P))
    let t : ℝ := (P_K P) * abar + if 2 < (P_K P) then ((P_K P) - 2) / (P_K P) * M0t else 0
    ValidAlpha (P_d P) (P_m P) (P_r1 P) (P_r0 P) (P_e P) (max 0 ((2 * (P_H0 P) * abar + (P_b P) * (t ^ 2 / 8)) / ((P_b1 P) * (P_b2 P)))) := by
  intro abar M0t t
  have hb3 : (3 : ℝ) ≤ (P_b P) := by rw [hP_b]; exact_mod_cast (show 3 ≤ (P_d P) - (P_m P) by have := (P_hmd P); omega)
  have hb0 : 0 < (P_b P) := by linarith
  have hb10 : 0 < (P_b1 P) := by simp only [hP_b1]; linarith
  have hb20 : 0 < (P_b2 P) := by simp only [hP_b2]; linarith
  have hD0 : 0 < (P_D P) := by rw [hP_D]; exact Nat.cast_pos.mpr (by have := (P_hd P); omega)
  have hr0 : (0 : ℝ) < ((P_r0 P) : ℝ) := Nat.cast_pos.mpr (P_hr0 P)
  have he0 : (0 : ℝ) < ((P_e P) : ℝ) := Nat.cast_pos.mpr (P_he P)
  have hy0 : 0 < (P_y P) := by
    simp only [hP_y]; have : (P_b P) < ((P_r1 P) : ℝ) := by rw [hP_b]; exact_mod_cast (P_hr1 P)
    exact div_pos (by linarith) (mul_pos hD0 hb0)
  have hy1 : (P_y P) ≤ 1 := by
    simp only [hP_y]; rw [div_le_one (mul_pos hD0 hb0)]
    have h1 : (((P_r1 P) + (P_e P) : ℕ) : ℝ) ≤ ((((P_d P) - 1) * ((P_d P) - (P_m P)) : ℕ) : ℝ) := Nat.cast_le.mpr (P_hr1e P)
    have hdm1 : (((P_d P) - 1 : ℕ) : ℝ) = (P_D P) + 1 := by
      simp only [hP_D]; rw [show (P_d P) - 1 = (P_d P) - 2 + 1 by have := (P_hd P); omega, Nat.cast_add, Nat.cast_one]
    push_cast at h1; rw [hdm1, ← hP_b] at h1
    have hmul : ((P_D P) + 1) * (P_b P) = (P_D P) * (P_b P) + (P_b P) := by ring
    linarith only [h1, he0, hmul]
  have hylo0 : 0 ≤ (P_ylo P) := by rw [hP_ylo]; exact le_max_left _ _
  have hylo_le : (P_ylo P) ≤ (P_y P) := by
    simp only [hP_ylo]; refine max_le (le_of_lt hy0) ?_
    have h1w : 0 < 1 - (P_w P) := by simp only [hP_w]; rw [sub_pos, div_lt_one hb0]; linarith
    rw [div_le_iff₀ h1w]
    have : 0 ≤ (1 - (P_y P)) * (P_w P) := mul_nonneg (by linarith) (by simp only [hP_w]; positivity)
    linarith
  have hA0 : 0 < (P_A0 P) := by rw [hP_A0]; exact div_pos (by linarith only [hr0]) (by linarith only [hy0])
  have hA0e : (P_A0 P) ≤ ((P_e P) : ℝ) := by simp only [hP_A0]; rw [div_le_iff₀ (by linarith), mul_comm ((P_e P) : ℝ), hP_y, hP_D, hP_b]; exact (P_hH4 P)
  have hH0_eq : (P_H0 P) = srHY (P_y P) ((P_r0 P) : ℝ) ((P_e P) : ℝ) := by
    simp only [hP_H0, hsrHDef]; rw [if_neg (by have := (P_hr1 P); omega)]; simp only [hsrHY, ← hP_b, ← hP_D, ← hP_y]
  have hLy0 : 0 ≤ (P_Ly P) := by
    simp only [hP_Ly]
    have hβ1 : 16 * (P_ylo P) / (16 * (P_ylo P) + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hdA0 : 0 ≤ dRdA (P_A0 P) ((P_e P) : ℝ) := by simp only [hdRdA]; positivity
    have hdA1 : dRdA (P_A0 P) ((P_e P) : ℝ) ≤ 1 := (OMA.R_mo_264127_R1_H2_R1_H4_R1.dRdA_le_one dRdA hdRdA) (le_of_lt hA0) (le_of_lt he0) (by linarith)
    have hAR : 0 ≤ (P_A0 P) - srR (P_A0 P) ((P_e P) : ℝ) := by linarith [le_trans ((OMA.R_mo_264127_R1_H2_R1_H4_R1.srR_le_min' srR hsrR) (le_of_lt hA0) (le_of_lt he0)) (min_le_left _ _)]
    have hβ0 : 0 ≤ 16 * (P_ylo P) / (16 * (P_ylo P) + 1) := div_nonneg (by linarith only [hylo0]) (by linarith only [hylo0])
    have h1 : 0 ≤ 1 - 16 * (P_ylo P) / (16 * (P_ylo P) + 1) * (1 - dRdA (P_A0 P) ((P_e P) : ℝ)) := by nlinarith only [hβ0, hβ1, hdA0, hdA1]
    positivity
  have hK0 : 0 ≤ (P_K P) := by rw [hP_K]; exact div_nonneg hLy0 (mul_nonneg (le_of_lt hD0) (le_of_lt hb10))
  have hM0t0 : 0 ≤ M0t := by
    dsimp only [M0t]; refine le_min (mul_nonneg hLy0 (by linarith)) ?_
    have hH0A : (P_H0 P) ≤ (P_A0 P) := by
      rw [hH0_eq]; simp only [hsrHY, ← hP_A0]; rw [min_eq_left hA0e]
      have hR : srR (P_A0 P) ((P_e P) : ℝ) ≤ (P_A0 P) := le_trans ((OMA.R_mo_264127_R1_H2_R1_H4_R1.srR_le_min' srR hsrR) (le_of_lt hA0) (le_of_lt he0)) (min_le_left _ _)
      have hβ0 : 0 ≤ 16 * (P_y P) / (16 * (P_y P) + 1) := by positivity
      nlinarith only [hR, hβ0]
    have hA_le : (P_A0 P) ≤ 5 * ((P_r0 P) : ℝ) / (5 + (P_ylo P)) := by rw [hP_A0]; exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
    linarith
  rw [hValidAlpha]; refine ⟨le_max_left _ _, fun a du w ha_sum hw_sum hvec => ?_⟩
  have hr1_eq : ((P_r1 P) : ℝ) = (P_b P) * abar := by dsimp only [abar]; field_simp [ne_of_gt hb0]
  have ha_r : ∑ r : Fin ((P_d P) - (P_m P)), (a r : ℝ) = (P_b P) * abar := by rw [← hr1_eq]; exact_mod_cast ha_sum
  have hsum_δ : ∑ r : Fin ((P_d P) - (P_m P)), ((a r : ℝ) - abar) = 0 := by
    rw [Finset.sum_sub_distrib, ha_r, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hP_b]; ring
  have hquad : ∑ r : Fin ((P_d P) - (P_m P)), (a r : ℝ) * (2 * (((P_r1 P) : ℝ) - (P_b P) * (a r : ℝ))) =
      (P_b P) * ∑ r : Fin ((P_d P) - (P_m P)), (-2 * ((a r : ℝ) - abar) ^ 2) := by
    rw [Finset.mul_sum]
    have h1 : ∀ r : Fin ((P_d P) - (P_m P)), (a r : ℝ) * (2 * (((P_r1 P) : ℝ) - (P_b P) * (a r : ℝ))) =
        (P_b P) * (-2 * ((a r : ℝ) - abar) ^ 2) + (-2 * ((P_r1 P) : ℝ)) * ((a r : ℝ) - abar) := fun r => by rw [hr1_eq]; ring
    simp_rw [h1]
    have h0 : ∑ r : Fin ((P_d P) - (P_m P)), (-2 * ((P_r1 P) : ℝ)) * ((a r : ℝ) - abar) = 0 := by
      rw [← Finset.mul_sum, hsum_δ, mul_zero]
    rw [Finset.sum_add_distrib, h0, add_zero, ← Finset.mul_sum]
  have hstep : ∀ r : Fin ((P_d P) - (P_m P)),
      (a r : ℝ) * (2 * (P_H0 P) + (P_b P) * (srHDef (P_d P) ((P_m P) + 1) ((P_r1 P) - a r + du r) ((P_r0 P) + w r) ((P_e P) - w r) - (P_H0 P) - (w r : ℝ) -
        ((((P_d P) - 1 : ℕ) : ℝ) - (a r : ℝ) - (du r : ℝ) - (w r : ℝ)))) ≤
      (a r : ℝ) * (2 * (P_H0 P)) + (P_b P) * (if (a r : ℝ) - abar ≤ 0 then 0 else (a r : ℝ) * min M0t ((P_K P) * ((a r : ℝ) - abar))) := by
    intro r
    have har : a r ≤ (P_r1 P) := by rw [← ha_sum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    have hwr : w r ≤ (P_e P) := by rw [← hw_sum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    have hf := OMA.R_mo_264127_R1_H2_R1_H4_R1.dual_ys_facts_H4 (P_d P) (P_m P) (P_r1 P) (P_hd P) (P_hmd P) (P_hr1 P) (by have := (P_hr1e P); omega) (a r) (du r) (w r) har (hvec r).1
    dsimp only at hf; simp only [← hP_b, ← hP_b1, ← hP_D, ← hP_w, ← hP_y, ← hP_ylo] at hf
    rcases hf with ⟨_, _, _, _, _, hs_nn, hy_sub, _, hylo_le_max⟩
    set ys' := ((((P_r1 P) - a r + du r : ℕ) : ℝ) - (((P_d P) - ((P_m P) + 1) : ℕ) : ℝ)) / ((P_D P) * (((P_d P) - ((P_m P) + 1) : ℕ) : ℝ))
    set y_eff := max 0 ys'
    set δ := (a r : ℝ) - abar
    have hH_eq : srHDef (P_d P) ((P_m P) + 1) ((P_r1 P) - a r + du r) ((P_r0 P) + w r) ((P_e P) - w r) =
        srHY y_eff (((P_r0 P) : ℝ) + (w r : ℝ)) (((P_e P) : ℝ) - (w r : ℝ)) := by
      rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1.srHDef_eq_srHY srR srHY hsrHY srHDef hsrHDef) (by have := (P_hd P); omega) (by have := (P_hmd P); omega), Nat.cast_add (P_r0 P) (w r), Nat.cast_sub hwr, ← hP_D]
    have hye0 : 0 ≤ y_eff := le_max_left _ _
    have hdiff : srHDef (P_d P) ((P_m P) + 1) ((P_r1 P) - a r + du r) ((P_r0 P) + w r) ((P_e P) - w r) - (P_H0 P) - (w r : ℝ) ≤
        if δ ≤ 0 then 0 else min M0t ((P_K P) * δ) := by
      rw [hH_eq]
      rcases le_total y_eff (P_y P) with hye | hye
      · have hw1 := (OMA.R_mo_264127_R1_H2_R1_H4_R1.srHY_w_step_H4 srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY cwY hcwY) hye0 hye hr0 he0 (Nat.cast_nonneg _) (Nat.cast_le.mpr hwr); simp only [← hP_A0] at hw1
        have hcw0 : 0 ≤ cwY y_eff (P_A0 P) ((P_e P) : ℝ) := (OMA.R_mo_264127_R1_H2_R1_H4_R1.cwY_nonneg dRdA hdRdA dRde hdRde cwY hcwY) hye0 hA0 he0
        have hw_le0 : srHY y_eff (((P_r0 P) : ℝ) + (w r : ℝ)) (((P_e P) : ℝ) - (w r : ℝ)) - srHY y_eff ((P_r0 P) : ℝ) ((P_e P) : ℝ) - (w r : ℝ) ≤ 0 := by
          have hwr0 : (0 : ℝ) ≤ (w r : ℝ) := Nat.cast_nonneg _
          nlinarith only [hw1, hcw0, hwr0]
        split_ifs with hδ
        · have hy_le_ys : (P_y P) ≤ ys' := by
            have : (δ - (du r : ℝ)) / ((P_D P) * (P_b1 P)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (du r)]) (mul_nonneg (le_of_lt hD0) (le_of_lt hb10))
            linarith [hy_sub]
          have hye_eq : y_eff = (P_y P) := le_antisymm hye (le_trans hy_le_ys (le_max_right _ _))
          rw [hye_eq] at hw_le0 ⊢; rw [hH0_eq]; linarith
        · have hlip := (OMA.R_mo_264127_R1_H2_R1_H4_R1.srHY_lip_y_H4 srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY) hylo0 hylo_le_max hye hr0 he0 (by simpa only [← hP_b, ← hP_D, ← hP_y] using (P_hH4 P))
          dsimp only at hlip; simp only [← hP_A0, ← hP_Ly] at hlip
          have h1 : (P_y P) - y_eff ≤ (P_y P) - (P_ylo P) := by linarith
          have h2 : (P_y P) - y_eff ≤ δ / ((P_D P) * (P_b1 P)) := by
            have ha : (P_y P) - y_eff ≤ (P_y P) - ys' := by linarith [le_max_right (0 : ℝ) ys']
            have hb : (δ - (du r : ℝ)) / ((P_D P) * (P_b1 P)) ≤ δ / ((P_D P) * (P_b1 P)) :=
              div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (du r)]) (mul_nonneg (le_of_lt hD0) (le_of_lt hb10))
            linarith [hy_sub]
          have h3 : srHY y_eff ((P_r0 P) : ℝ) ((P_e P) : ℝ) - (P_H0 P) ≤ (P_Ly P) * ((P_y P) - (P_ylo P)) := by
            rw [hH0_eq]; exact le_trans hlip (mul_le_mul_of_nonneg_left h1 hLy0)
          have h4 : srHY y_eff ((P_r0 P) : ℝ) ((P_e P) : ℝ) - (P_H0 P) ≤ 5 * ((P_r0 P) : ℝ) / (5 + (P_ylo P)) - (P_H0 P) := by
            have ha : srHY y_eff ((P_r0 P) : ℝ) ((P_e P) : ℝ) ≤ 5 * ((P_r0 P) : ℝ) / (5 + y_eff) := by
              simp only [hsrHY]; set Ae := 5 * ((P_r0 P) : ℝ) / (5 + y_eff)
              have hAe0 : 0 ≤ Ae := div_nonneg (by linarith) (by linarith)
              have hR : srR Ae ((P_e P) : ℝ) ≤ Ae := le_trans ((OMA.R_mo_264127_R1_H2_R1_H4_R1.srR_le_min' srR hsrR) hAe0 (le_of_lt he0)) (min_le_left _ _)
              have hβ1 : 16 * y_eff / (16 * y_eff + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
              have hβ0 : 0 ≤ 16 * y_eff / (16 * y_eff + 1) := by positivity
              nlinarith only [min_le_left Ae ((P_e P) : ℝ), hR, hβ0, hβ1]
            have hb : 5 * ((P_r0 P) : ℝ) / (5 + y_eff) ≤ 5 * ((P_r0 P) : ℝ) / (5 + (P_ylo P)) := div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
            linarith
          have h5 : srHY y_eff ((P_r0 P) : ℝ) ((P_e P) : ℝ) - (P_H0 P) ≤ (P_K P) * δ := by
            rw [hH0_eq]; have := le_trans hlip (mul_le_mul_of_nonneg_left h2 hLy0)
            simp only [hP_K]; linarith [show (P_Ly P) * (δ / ((P_D P) * (P_b1 P))) = (P_Ly P) / ((P_D P) * (P_b1 P)) * δ by ring]
          have h6 : srHY y_eff ((P_r0 P) : ℝ) ((P_e P) : ℝ) - (P_H0 P) ≤ min M0t ((P_K P) * δ) := le_min (le_min h3 h4) h5
          rw [hH0_eq] at h6 ⊢; linarith
      · have ha := OMA.R_mo_264127_R1_H2_R1_H4_R1.srHY_antitone srR hsrR srHY hsrHY (a0 := ((P_r0 P) : ℝ) + (w r : ℝ)) (le_of_lt hy0) hye (by positivity) (sub_nonneg.mpr (Nat.cast_le.mpr hwr))
        have hw1 := (OMA.R_mo_264127_R1_H2_R1_H4_R1.srHY_w_step_H4 srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY cwY hcwY) (le_of_lt hy0) (le_refl (P_y P)) hr0 he0 (Nat.cast_nonneg _) (Nat.cast_le.mpr hwr); simp only [← hP_A0] at hw1
        have hcw0 : 0 ≤ cwY (P_y P) (P_A0 P) ((P_e P) : ℝ) := (OMA.R_mo_264127_R1_H2_R1_H4_R1.cwY_nonneg dRdA hdRdA dRde hdRde cwY hcwY) (le_of_lt hy0) hA0 he0
        have hw_le0 : srHY y_eff (((P_r0 P) : ℝ) + (w r : ℝ)) (((P_e P) : ℝ) - (w r : ℝ)) - (P_H0 P) - (w r : ℝ) ≤ 0 := by
          rw [hH0_eq]; have hwr0 : (0 : ℝ) ≤ (w r : ℝ) := Nat.cast_nonneg _
          nlinarith only [ha, hw1, hcw0, hwr0]
        split_ifs with hδ
        · exact hw_le0
        · linarith only [hw_le0, le_min hM0t0 (mul_nonneg hK0 (show 0 ≤ δ by linarith only [hδ]))]
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (show srHDef (P_d P) ((P_m P) + 1) ((P_r1 P) - a r + du r) ((P_r0 P) + w r) ((P_e P) - w r) - (P_H0 P) - (w r : ℝ) -
        ((((P_d P) - 1 : ℕ) : ℝ) - (a r : ℝ) - (du r : ℝ) - (w r : ℝ)) ≤ if δ ≤ 0 then 0 else min M0t ((P_K P) * δ) by linarith only [hdiff, hs_nn]) (le_of_lt hb0)) (Nat.cast_nonneg (α := ℝ) (a r))
    rw [mul_add]; split_ifs at hmul ⊢
    · simp only [mul_zero] at hmul; linarith only [hmul]
    · have hid : (a r : ℝ) * ((P_b P) * min M0t ((P_K P) * δ)) = (P_b P) * ((a r : ℝ) * min M0t ((P_K P) * δ)) := by ring
      linarith only [hmul, hid]
  set S_th := ∑ r : Fin ((P_d P) - (P_m P)), (a r : ℝ) * (thDef (P_d P) ((P_m P) + 1) ((P_r1 P) - a r + du r) ((P_r0 P) + w r) ((P_e P) - w r) - thDef (P_d P) (P_m P) (P_r1 P) (P_r0 P) (P_e P))
  have hS_eq : (P_b P) * (P_b1 P) * (P_b2 P) * S_th =
      ∑ r : Fin ((P_d P) - (P_m P)), (a r : ℝ) * (2 * (((P_r1 P) : ℝ) - (P_b P) * (a r : ℝ))) +
      ∑ r : Fin ((P_d P) - (P_m P)), (a r : ℝ) * (2 * (P_H0 P) + (P_b P) * (srHDef (P_d P) ((P_m P) + 1) ((P_r1 P) - a r + du r) ((P_r0 P) + w r) ((P_e P) - w r) - (P_H0 P) - (w r : ℝ) -
        ((((P_d P) - 1 : ℕ) : ℝ) - (a r : ℝ) - (du r : ℝ) - (w r : ℝ)))) := by
    dsimp only [S_th]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hce := (OMA.R_mo_264127_R1_H2_R1_H4_R1.dual_coord_exact_H4 srR srHY hsrHY srHDef hsrHDef thDef hthDef) (P_d P) (P_m P) (P_r1 P) (P_r0 P) (P_e P) (P_hd P) (P_hmd P) (P_hr1 P) a du w ha_sum r
    dsimp only at hce; simp only [← hP_b, ← hP_b1, ← hP_b2, ← hP_D, ← hP_y] at hce; rw [← hH0_eq] at hce
    have hmul : (P_b P) * (P_b1 P) * (P_b2 P) * ((a r : ℝ) * (thDef (P_d P) ((P_m P) + 1) ((P_r1 P) - a r + du r) ((P_r0 P) + w r) ((P_e P) - w r) - thDef (P_d P) (P_m P) (P_r1 P) (P_r0 P) (P_e P))) =
        (a r : ℝ) * ((P_b P) * (P_b1 P) * (P_b2 P) * (thDef (P_d P) ((P_m P) + 1) ((P_r1 P) - a r + du r) ((P_r0 P) + w r) ((P_e P) - w r) - thDef (P_d P) (P_m P) (P_r1 P) (P_r0 P) (P_e P))) := by ring
    rw [hmul, hce]; ring
  have hsum_step := Finset.sum_le_sum (s := Finset.univ) fun r _ => hstep r
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ha_r, ← Finset.mul_sum] at hsum_step
  have hlag := OMA.R_mo_264127_R1_H2_R1_H4_R1.dual_quad_lagrange_H4 (show 0 < (P_d P) - (P_m P) by have := (P_hmd P); omega)
    (fun r => (a r : ℝ)) (P_b P) abar M0t (P_K P) (hP_b P) (fun r => Nat.cast_nonneg _) ha_r hM0t0 hK0
  dsimp only at hlag
  have htot : (P_b P) * (P_b1 P) * (P_b2 P) * S_th ≤ (P_b P) * (2 * (P_H0 P) * abar + (P_b P) * (t ^ 2 / 8)) := by
    rw [hS_eq, hquad]
    have hcomb : (P_b P) * ∑ r : Fin ((P_d P) - (P_m P)), (-2 * ((a r : ℝ) - abar) ^ 2) +
        (P_b P) * ∑ r : Fin ((P_d P) - (P_m P)), (if (a r : ℝ) - abar ≤ 0 then 0 else (a r : ℝ) * min M0t ((P_K P) * ((a r : ℝ) - abar))) =
        (P_b P) * ∑ r : Fin ((P_d P) - (P_m P)), (-2 * ((a r : ℝ) - abar) ^ 2 +
          if (a r : ℝ) - abar ≤ 0 then 0 else (a r : ℝ) * min M0t ((P_K P) * ((a r : ℝ) - abar))) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
    have hmul_lag := mul_le_mul_of_nonneg_left hlag (le_of_lt hb0)
    dsimp only [t]
    have hid : (P_b P) * (2 * (P_H0 P) * abar + (P_b P) * (((P_K P) * abar + if 2 < (P_K P) then ((P_K P) - 2) / (P_K P) * M0t else 0) ^ 2 / 8)) =
        (P_b P) * abar * (2 * (P_H0 P)) + (P_b P) * ((P_b P) * (((P_K P) * abar + if 2 < (P_K P) then ((P_K P) - 2) / (P_K P) * M0t else 0) ^ 2 / 8)) := by ring
    linarith only [hsum_step, hcomb, hmul_lag, hid]
  have hS_le : S_th ≤ (2 * (P_H0 P) * abar + (P_b P) * (t ^ 2 / 8)) / ((P_b1 P) * (P_b2 P)) := by
    rw [le_div_iff₀ (mul_pos hb10 hb20)]
    exact le_of_mul_le_mul_left (show (P_b P) * (S_th * ((P_b1 P) * (P_b2 P))) ≤ (P_b P) * (2 * (P_H0 P) * abar + (P_b P) * (t ^ 2 / 8)) by linarith) hb0
  have hneg : ∑ r : Fin ((P_d P) - (P_m P)), (a r : ℝ) * (thDef (P_d P) (P_m P) (P_r1 P) (P_r0 P) (P_e P) - thDef (P_d P) ((P_m P) + 1) ((P_r1 P) - a r + du r) ((P_r0 P) + w r) ((P_e P) - w r)) = -S_th := by
    dsimp only [S_th]; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun r _ => by ring
  rw [hneg]; linarith [le_max_right (0 : ℝ) ((2 * (P_H0 P) * abar + (P_b P) * (t ^ 2 / 8)) / ((P_b1 P) * (P_b2 P)))]
end
section
include dRdA hdRdA dRde hdRde cwY hcwY omdA4_v homdA4_v de4_v hde4_v S hS toR htoR fmulLo hfmulLo fdivLo hfdivLo fdivHi hfdivHi betaLo hbetaLo c5Lo hc5Lo c5Hi hc5Hi H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hmd P_hr1 P_hr0 P_he P_b hP_b P_D hP_D P_y hP_y P_A0 hP_A0 P_v hP_v
lemma cwY_scale_lower (P : H4Prm) {z0 r : ℝ} {z0_lo rh_lo : Nat}
    (hz0 : toR z0_lo ≤ z0) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hr_lo : toR rh_lo ≤ r) :
    let c0_hi := c5Hi z0_lo; let c0_lo := c5Lo z0_lo; let bz_lo := betaLo z0_lo
    let rh2 := fmulLo rh_lo rh_lo; let rh3 := fmulLo rh2 rh_lo
    let lam_c0_raw := Nat.sub 65536 c0_hi
    let lam_omdA := fmulLo (fmulLo bz_lo c0_lo) rh2
    let lam_de := fmulLo bz_lo rh3
    toR lam_c0_raw + toR lam_omdA * omdA4_v (P_v P) + toR lam_de * de4_v (P_v P) ≤ cwY z0 (r * (P_A0 P)) (P_e P) := by
  have hA0 : 0 < (P_A0 P) := by
    have hb0 : 0 < (P_b P) := by rw [hP_b]; exact_mod_cast (show 0 < (P_d P) - (P_m P) by have := (P_hmd P); omega)
    have hD0 : 0 < (P_D P) := by rw [hP_D]; exact Nat.cast_pos.mpr (by have := (P_hd P); omega)
    have hr0' : (0 : ℝ) < ((P_r0 P) : ℝ) := Nat.cast_pos.mpr (P_hr0 P)
    have hy0 : 0 < (P_y P) := by simp only [hP_y]; have hlt : (P_b P) < ((P_r1 P) : ℝ) := (by rw [hP_b]; exact_mod_cast (P_hr1 P)); exact div_pos (by linarith only [hlt]) (mul_pos hD0 hb0)
    rw [hP_A0]; exact div_pos (by linarith) (by linarith)
  have he0 : (0 : ℝ) < ((P_e P) : ℝ) := Nat.cast_pos.mpr (P_he P)
  have hv0 : 0 < (P_v P) := by rw [hP_v]; exact div_pos hA0 he0
  have hz_nn : 0 ≤ toR z0_lo := (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) z0_lo
  have hdA0 : dRdA 0 ((P_e P) : ℝ) = 1 := by simp only [hdRdA]; field_simp [ne_of_gt he0]; ring
  have hde0 : dRde 0 ((P_e P) : ℝ) = 0 := by simp only [hdRde]; simp
  have hmono : cwY (toR z0_lo) (r * (P_A0 P)) ((P_e P) : ℝ) ≤ cwY z0 (r * (P_A0 P)) ((P_e P) : ℝ) := by
    by_cases hrp : r = 0
    · subst hrp; simp only [hcwY]; simp only [zero_mul, hdA0, hde0, sub_self, mul_zero, add_zero]
      have h1 : 5 / (5 + z0) ≤ 5 / (5 + toR z0_lo) := div_le_div_of_nonneg_left (by norm_num) (by linarith only [hz_nn]) (by linarith only [hz0])
      linarith only [h1]
    · exact (OMA.R_mo_264127_R1_H2_R1_H4_R1.cwY_mono dRdA hdRdA dRde hdRde cwY hcwY) hz_nn hz0 (mul_pos (lt_of_le_of_ne hr0 (Ne.symm hrp)) hA0) he0
  refine le_trans ?_ hmono
  simp only [hcwY]
  have hc0_hi : 5 / (5 + toR z0_lo) ≤ toR (c5Hi z0_lo) := (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.le_c5Hi S hS toR htoR fdivHi hfdivHi c5Hi hc5Hi) (le_refl _)
  have hc0_lo : toR (c5Lo z0_lo) ≤ 5 / (5 + toR z0_lo) := (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.c5Lo_le S hS toR htoR fdivLo hfdivLo c5Lo hc5Lo) hz_nn (le_refl _)
  have hbz_lo : toR (betaLo z0_lo) ≤ 16 * toR z0_lo / (16 * toR z0_lo + 1) := (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.betaLo_le S hS toR htoR fdivLo hfdivLo betaLo hbetaLo) (le_refl _)
  have hc0_le1 : toR (c5Hi z0_lo) ≤ 1 := by
    simp only [hc5Hi, hfdivHi, hS, htoR]
    have hnat : (327680 * 65536 + (327680 + z0_lo) - 1) / (327680 + z0_lo) ≤ 65536 :=
      Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega))
    have : (((327680 * 65536 + (327680 + z0_lo) - 1) / (327680 + z0_lo) : ℕ) : ℝ) ≤ 65536 := by exact_mod_cast hnat
    change (((327680 * 65536 + (327680 + z0_lo) - 1) / (327680 + z0_lo) : ℕ) : ℝ) / 65536 ≤ 1; linarith
  have hraw : toR (Nat.sub 65536 (c5Hi z0_lo)) ≤ 1 - 5 / (5 + toR z0_lo) := by
    have hle : c5Hi z0_lo ≤ 65536 := by simp only [htoR] at hc0_le1; exact_mod_cast (show (c5Hi z0_lo : ℝ) ≤ 65536 by linarith)
    rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) hle, show toR 65536 = 1 by norm_num [htoR]]; linarith
  have hrh2 : toR (fmulLo rh_lo rh_lo) ≤ r ^ 2 := by rw [sq]; exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulLo_sound S hS toR htoR fmulLo hfmulLo) hr_lo hr_lo
  have hrh3 : toR (fmulLo (fmulLo rh_lo rh_lo) rh_lo) ≤ r ^ 3 := by rw [show r ^ 3 = r ^ 2 * r by ring]; exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulLo_sound S hS toR htoR fmulLo hfmulLo) hrh2 hr_lo
  have homd_sc : r ^ 2 * omdA4_v (P_v P) ≤ 1 - dRdA (r * (P_A0 P)) ((P_e P) : ℝ) := by
    by_cases hrp : r = 0
    · subst hrp; rw [zero_mul, hdA0]; norm_num
    · have h1 := (OMA.R_mo_264127_R1_H2_R1_H4_R1.omdA4_eq dRdA hdRdA omdA4_v homdA4_v) (mul_pos (lt_of_le_of_ne hr0 (Ne.symm hrp)) hA0) he0
      rw [mul_div_assoc, ← hP_v] at h1; rw [h1]; simp only [homdA4_v]; exact OMA.R_mo_264127_R1_H2_R1_H4_R1.omdA4_scale_ge hr0 hr1 (le_of_lt hv0)
  have hde_sc : r ^ 3 * de4_v (P_v P) ≤ dRde (r * (P_A0 P)) ((P_e P) : ℝ) := by
    by_cases hrp : r = 0
    · subst hrp; simp only [hdRde]; simp
    · have h1 := (OMA.R_mo_264127_R1_H2_R1_H4_R1.de4_eq dRde hdRde de4_v hde4_v) (mul_pos (lt_of_le_of_ne hr0 (Ne.symm hrp)) hA0) he0
      rw [mul_div_assoc, ← hP_v] at h1; rw [h1]; simp only [hde4_v]; exact OMA.R_mo_264127_R1_H2_R1_H4_R1.de4_scale_ge hr0 hr1 (le_of_lt hv0)
  have hterm1 : toR (fmulLo (fmulLo (betaLo z0_lo) (c5Lo z0_lo)) (fmulLo rh_lo rh_lo)) * omdA4_v (P_v P) ≤
      16 * toR z0_lo / (16 * toR z0_lo + 1) * (5 / (5 + toR z0_lo) * (1 - dRdA (r * (P_A0 P)) ((P_e P) : ℝ))) := by
    have h1 : toR (fmulLo (fmulLo (betaLo z0_lo) (c5Lo z0_lo)) (fmulLo rh_lo rh_lo)) ≤
        (16 * toR z0_lo / (16 * toR z0_lo + 1) * (5 / (5 + toR z0_lo))) * r ^ 2 :=
      (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulLo_sound S hS toR htoR fmulLo hfmulLo) ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulLo_sound S hS toR htoR fmulLo hfmulLo) hbz_lo hc0_lo) hrh2
    have h2 : toR (fmulLo (fmulLo (betaLo z0_lo) (c5Lo z0_lo)) (fmulLo rh_lo rh_lo)) * omdA4_v (P_v P) ≤
        (16 * toR z0_lo / (16 * toR z0_lo + 1) * (5 / (5 + toR z0_lo))) * (r ^ 2 * omdA4_v (P_v P)) := by
      have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ omdA4_v (P_v P) by simp only [homdA4_v]; positivity); linarith
    have h3 : (16 * toR z0_lo / (16 * toR z0_lo + 1) * (5 / (5 + toR z0_lo))) * (r ^ 2 * omdA4_v (P_v P)) ≤
        (16 * toR z0_lo / (16 * toR z0_lo + 1) * (5 / (5 + toR z0_lo))) * (1 - dRdA (r * (P_A0 P)) ((P_e P) : ℝ)) :=
      mul_le_mul_of_nonneg_left homd_sc (by positivity)
    linarith
  have hterm2 : toR (fmulLo (betaLo z0_lo) (fmulLo (fmulLo rh_lo rh_lo) rh_lo)) * de4_v (P_v P) ≤
      16 * toR z0_lo / (16 * toR z0_lo + 1) * dRde (r * (P_A0 P)) ((P_e P) : ℝ) := by
    have h1 : toR (fmulLo (betaLo z0_lo) (fmulLo (fmulLo rh_lo rh_lo) rh_lo)) ≤
        (16 * toR z0_lo / (16 * toR z0_lo + 1)) * r ^ 3 := (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulLo_sound S hS toR htoR fmulLo hfmulLo) hbz_lo hrh3
    have h2 : toR (fmulLo (betaLo z0_lo) (fmulLo (fmulLo rh_lo rh_lo) rh_lo)) * de4_v (P_v P) ≤
        (16 * toR z0_lo / (16 * toR z0_lo + 1)) * (r ^ 3 * de4_v (P_v P)) := by
      have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ de4_v (P_v P) by simp only [hde4_v]; positivity); linarith
    have h3 : (16 * toR z0_lo / (16 * toR z0_lo + 1)) * (r ^ 3 * de4_v (P_v P)) ≤
        (16 * toR z0_lo / (16 * toR z0_lo + 1)) * dRde (r * (P_A0 P)) ((P_e P) : ℝ) :=
      mul_le_mul_of_nonneg_left hde_sc (by positivity)
    linarith
  rw [mul_add]; linarith only [hraw, hterm1, hterm2]
end
section
include dRdA hdRdA dRde hdRde cwY hcwY om4_v omdA4_v homdA4_v de4_v hde4_v dA4_v hdA4_v S hS toR htoR nmin hnmin band hband bor nlt hnlt ngt fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi betaLo hbetaLo c5Lo hc5Lo c5Hi hc5Hi VRow VRow_r0 VRow_r1 VRow_r2 VRow_r3 VRow_r4 VRow_r5 VRow_r6 VTable VTable_mk Cand Cand_mk SecBox SecBox_none SecBox_s0 SecBox_p1 SecBox_p2 SecBox_lc4 OCandPair OCandPair_none OCandPair_some hOCandPair_ne hOCandPair_inj H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hmd P_hr1 P_hr0 P_he P_b hP_b P_D hP_D P_y hP_y P_A0 hP_A0 P_v hP_v P_aD VTableValid hVTableValid CandEval hCandEval fCand hfCand fSB hfSB mkCand hmkCand mkSBp1 hmkSBp1 mkSBp2 hmkSBp2 mkSBlc4 hmkSBlc4 mkPairWith hmkPairWith applySecBox happlySecBox_none happlySecBox_s0 happlySecBox_p1 happlySecBox_p2 happlySecBox_lc4 prepSecBox hprepSecBox
lemma prepSecBox_apply_sound (P : H4Prm) {a_v b_v : ℝ} {vL vR omL omR omdAL omdAR deL deR dAL dAR : Nat} {rows : List VRow}
    (hvt : VTableValid a_v b_v (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows)) (hva : a_v ≤ (P_v P)) (hvb : (P_v P) ≤ b_v)
    {sub z0_lo rh_lo K_sub aD_lo aD_hi : Nat} {blo bhi clo chi : Cand}
    {z0 r K_r : ℝ}
    (hz0 : toR z0_lo ≤ z0) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hr_lo : toR rh_lo ≤ r)
    (hKr : K_r ≤ toR K_sub) (hKr0 : K_sub = 0 → K_r = 0)
    (haD_le : aD_lo ≤ aD_hi) (haD_hi1 : aD_hi ≤ 65536)
    (hblo4 : ∃ l0 l1 l2 l3 l4, blo = Cand_mk l0 l1 l2 l3 l4 0 0 0 0)
    (hbhi4 : ∃ h0 h1 h2 h3 h4, bhi = Cand_mk h0 h1 h2 h3 h4 0 0 0 0)
    (happly : applySecBox (prepSecBox sub (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows) z0_lo rh_lo K_sub) aD_lo aD_hi blo bhi = OCandPair_some clo chi) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 2 ∧ lam ≤ cwY z0 (r * (P_A0 P)) (P_e P) - K_r ∧
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → (P_aD P) = (1 - θ) * toR aD_lo + θ * toR aD_hi →
        (-(lam * (P_aD P) - min (lam ^ 2 / (8 - 3 * lam) * (1 - (P_aD P))) (lam ^ 2 / 8))) / (P_v P) ≤
          (1 - θ) * (CandEval (P_v P) clo - CandEval (P_v P) blo) + θ * (CandEval (P_v P) chi - CandEval (P_v P) bhi) := by
  have hA0 : 0 < (P_A0 P) := by
    have hb0 : 0 < (P_b P) := by rw [hP_b]; exact_mod_cast (show 0 < (P_d P) - (P_m P) by have := (P_hmd P); omega)
    have hD0 : 0 < (P_D P) := by rw [hP_D]; exact Nat.cast_pos.mpr (by have := (P_hd P); omega)
    have hr0' : (0 : ℝ) < ((P_r0 P) : ℝ) := Nat.cast_pos.mpr (P_hr0 P)
    have hy0 : 0 < (P_y P) := by simp only [hP_y]; have hlt : (P_b P) < ((P_r1 P) : ℝ) := (by rw [hP_b]; exact_mod_cast (P_hr1 P)); exact div_pos (by linarith only [hlt]) (mul_pos hD0 hb0)
    rw [hP_A0]; exact div_pos (by linarith) (by linarith)
  have he0 : (0 : ℝ) < ((P_e P) : ℝ) := Nat.cast_pos.mpr (P_he P)
  have hv0 : 0 < (P_v P) := by rw [hP_v]; exact div_pos hA0 he0
  have homd_nn : 0 ≤ omdA4_v (P_v P) := by simp only [homdA4_v]; positivity
  have hde_nn : 0 ≤ de4_v (P_v P) := by simp only [hde4_v]; positivity
  have hpair_diff : ∀ (ap4l an4l an5l an6l ap4h an4h an5h an6h : Nat),
      mkPairWith blo bhi ap4l an4l an5l an6l ap4h an4h an5h an6h = OCandPair_some clo chi →
      CandEval (P_v P) clo - CandEval (P_v P) blo = ((toR ap4l - toR an4l) - toR an5l * omdA4_v (P_v P) - toR an6l * de4_v (P_v P)) / (P_v P) ∧
      CandEval (P_v P) chi - CandEval (P_v P) bhi = ((toR ap4h - toR an4h) - toR an5h * omdA4_v (P_v P) - toR an6h * de4_v (P_v P)) / (P_v P) := by
    intro ap4l an4l an5l an6l ap4h an4h an5h an6h hmk
    obtain ⟨l0, l1, l2, l3, l4, rfl⟩ := hblo4
    obtain ⟨h0, h1, h2, h3, h4, rfl⟩ := hbhi4
    rw [hmkPairWith, (mkCand_eq_b Cand Cand_mk fCand hfCand mkCand hmkCand), (mkCand_eq_b Cand Cand_mk fCand hfCand mkCand hmkCand)] at hmk
    obtain ⟨rfl, rfl⟩ := hOCandPair_inj _ _ _ _ hmk
    simp only [hCandEval]; rw [show toR 0 = 0 by norm_num [htoR]]; constructor <;> ring
  rw [hVTableValid] at hvt
  rcases hvt with ⟨ha0, _, _, _, _, _, _, homdL, homdR, hdeL, hdeR, _, _, _⟩
  have hv_omdL : toR omdAL ≤ omdA4_v (P_v P) := le_trans homdL ((OMA.R_mo_264127_R1_H2_R1_H4_R1.omdA4_v_mono omdA4_v homdA4_v dA4_v hdA4_v) ha0 hva)
  have hv_omdR : omdA4_v (P_v P) ≤ toR omdAR := le_trans ((OMA.R_mo_264127_R1_H2_R1_H4_R1.omdA4_v_mono omdA4_v homdA4_v dA4_v hdA4_v) (le_trans ha0 hva) hvb) homdR
  have hv_deL : toR deL ≤ de4_v (P_v P) := le_trans hdeL ((OMA.R_mo_264127_R1_H2_R1_H4_R1.de4_v_mono de4_v hde4_v) ha0 hva)
  have hv_deR : de4_v (P_v P) ≤ toR deR := le_trans ((OMA.R_mo_264127_R1_H2_R1_H4_R1.de4_v_mono de4_v hde4_v) (le_trans ha0 hva) hvb) hdeR
  have hcw_low := (cwY_scale_lower dRdA hdRdA dRde hdRde cwY hcwY omdA4_v homdA4_v de4_v hde4_v S hS toR htoR fmulLo hfmulLo fdivLo hfdivLo fdivHi hfdivHi betaLo hbetaLo c5Lo hc5Lo c5Hi hc5Hi H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hmd P_hr1 P_hr0 P_he P_b hP_b P_D hP_D P_y hP_y P_A0 hP_A0 P_v hP_v) P hz0 hr0 hr1 hr_lo
  dsimp only at hcw_low
  cases sub with
  | zero =>
    cases K_sub with
    | zero =>
      rw [hprepSecBox] at happly; change applySecBox SecBox_s0 aD_lo aD_hi blo bhi = OCandPair_some clo chi at happly; rw [happlySecBox_s0] at happly
      obtain ⟨rfl, rfl⟩ := hOCandPair_inj _ _ _ _ happly
      refine ⟨0, le_refl 0, by norm_num, ?_, fun θ _ _ _ => ?_⟩
      · rw [hKr0 rfl, sub_zero]
        have hnn : 0 ≤ toR (Nat.sub 65536 (c5Hi z0_lo)) +
            toR (fmulLo (fmulLo (betaLo z0_lo) (c5Lo z0_lo)) (fmulLo rh_lo rh_lo)) * omdA4_v (P_v P) +
            toR (fmulLo (betaLo z0_lo) (fmulLo (fmulLo rh_lo rh_lo) rh_lo)) * de4_v (P_v P) :=
          add_nonneg (add_nonneg ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) _) (mul_nonneg ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) _) homd_nn)) (mul_nonneg ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) _) hde_nn)
        exact le_trans hnn hcw_low
      · simp only [zero_mul, zero_pow (by norm_num : 2 ≠ 0), zero_div, min_self, sub_self, neg_zero, mul_zero, add_zero, le_refl]
    | succ kn =>
      let GoalP : SecBox → Prop := fun sb => applySecBox sb aD_lo aD_hi blo bhi = OCandPair_some clo chi →
          ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 2 ∧ lam ≤ cwY z0 (r * (P_A0 P)) (P_e P) - K_r ∧
            ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → (P_aD P) = (1 - θ) * toR aD_lo + θ * toR aD_hi →
              (-(lam * (P_aD P) - min (lam ^ 2 / (8 - 3 * lam) * (1 - (P_aD P))) (lam ^ 2 / 8))) / (P_v P) ≤
                (1 - θ) * (CandEval (P_v P) clo - CandEval (P_v P) blo) + θ * (CandEval (P_v P) chi - CandEval (P_v P) bhi)
      suffices h : GoalP (prepSecBox 0 (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows) z0_lo rh_lo (kn + 1)) from h happly
      clear happly
      conv => arg 1; rw [hprepSecBox]
      refine (fSB_elim SecBox fSB hfSB) _ _ fun c0_hi hc0_hi_e => ?_
      refine (fSB_elim SecBox fSB hfSB) _ _ fun c0_lo hc0_lo_e => ?_
      refine (fSB_elim SecBox fSB hfSB) _ _ fun bz_lo hbz_lo_e => ?_
      refine (fSB_elim SecBox fSB hfSB) _ _ fun rh2 hrh2_e => ?_
      refine (fSB_elim SecBox fSB hfSB) _ _ fun rh3 hrh3_e => ?_
      refine (fSB_elim SecBox fSB hfSB) _ _ fun lam_c0_raw hlam_c0_raw_e => ?_
      refine (fSB_elim SecBox fSB hfSB) _ _ fun lam_omdA hlam_omdA_e => ?_
      refine (fSB_elim SecBox fSB hfSB) _ _ fun lam_de hlam_de_e => ?_
      refine (fSB_elim SecBox fSB hfSB) _ _ fun cw_raw_lo hcw_raw_lo_e => ?_
      cases hble : Nat.ble (kn + 1) cw_raw_lo
      · intro happly; change applySecBox SecBox_none aD_lo aD_hi blo bhi = OCandPair_some clo chi at happly; rw [happlySecBox_none] at happly; exact absurd happly (hOCandPair_ne _ _)
      · intro happly; change applySecBox SecBox_s0 aD_lo aD_hi blo bhi = OCandPair_some clo chi at happly; rw [happlySecBox_s0] at happly
        obtain ⟨rfl, rfl⟩ := hOCandPair_inj _ _ _ _ happly
        have hK_le_cw : toR (kn + 1) ≤ toR cw_raw_lo := by
          simp only [htoR]; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.ble_eq.mp hble)) (by norm_num)
        have hcw_le : toR cw_raw_lo ≤ cwY z0 (r * (P_A0 P)) (P_e P) := by
          rw [hcw_raw_lo_e, (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR), (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR)]
          have h1 := (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulLo_sound S hS toR htoR fmulLo hfmulLo) (le_refl (toR lam_omdA)) hv_omdL
          have h2 := (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulLo_sound S hS toR htoR fmulLo hfmulLo) (le_refl (toR lam_de)) hv_deL
          simp only [hlam_c0_raw_e, hlam_omdA_e, hlam_de_e, hc0_hi_e, hc0_lo_e, hbz_lo_e, hrh3_e, hrh2_e] at h1 h2 ⊢
          linarith only [h1, h2, hcw_low]
        refine ⟨0, le_refl 0, by norm_num, by linarith, fun θ _ _ _ => ?_⟩
        simp only [zero_mul, zero_pow (by norm_num : 2 ≠ 0), zero_div, min_self, sub_self, neg_zero, mul_zero, add_zero, le_refl]
  | succ s' =>
    let GoalP : SecBox → Prop := fun sb => applySecBox sb aD_lo aD_hi blo bhi = OCandPair_some clo chi →
        ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 2 ∧ lam ≤ cwY z0 (r * (P_A0 P)) (P_e P) - K_r ∧
          ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → (P_aD P) = (1 - θ) * toR aD_lo + θ * toR aD_hi →
            (-(lam * (P_aD P) - min (lam ^ 2 / (8 - 3 * lam) * (1 - (P_aD P))) (lam ^ 2 / 8))) / (P_v P) ≤
              (1 - θ) * (CandEval (P_v P) clo - CandEval (P_v P) blo) + θ * (CandEval (P_v P) chi - CandEval (P_v P) bhi)
    suffices h : GoalP (prepSecBox (s' + 1) (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows) z0_lo rh_lo K_sub) from h happly
    clear happly
    conv => arg 1; rw [hprepSecBox]
    refine (fSB_elim SecBox fSB hfSB) _ _ fun c0_hi hc0_hi_e => ?_
    refine (fSB_elim SecBox fSB hfSB) _ _ fun c0_lo hc0_lo_e => ?_
    refine (fSB_elim SecBox fSB hfSB) _ _ fun bz_lo hbz_lo_e => ?_
    refine (fSB_elim SecBox fSB hfSB) _ _ fun rh2 hrh2_e => ?_
    refine (fSB_elim SecBox fSB hfSB) _ _ fun rh3 hrh3_e => ?_
    refine (fSB_elim SecBox fSB hfSB) _ _ fun lam_c0_raw hlam_c0_raw_e => ?_
    refine (fSB_elim SecBox fSB hfSB) _ _ fun lam_omdA hlam_omdA_e => ?_
    refine (fSB_elim SecBox fSB hfSB) _ _ fun lam_de hlam_de_e => ?_
    refine (fSB_elim SecBox fSB hfSB) _ _ fun cw_raw_lo hcw_raw_lo_e => ?_
    cases hble : Nat.ble K_sub cw_raw_lo
    · intro happly; change applySecBox SecBox_none aD_lo aD_hi blo bhi = OCandPair_some clo chi at happly; rw [happlySecBox_none] at happly; exact absurd happly (hOCandPair_ne _ _)
    · refine (fSB_elim SecBox fSB hfSB) _ _ fun lam_pos0 hlam_pos0_e => ?_
      refine (fSB_elim SecBox fSB hfSB) _ _ fun lam_neg0 hlam_neg0_e => ?_
      refine (fSB_elim SecBox fSB hfSB) _ _ fun lam_v_lo hlam_v_lo_e => ?_
      refine (fSB_elim SecBox fSB hfSB) _ _ fun lam_v_hi hlam_v_hi_e => ?_
      set lam_v : ℝ := (toR lam_pos0 - toR lam_neg0) + toR lam_omdA * omdA4_v (P_v P) + toR lam_de * de4_v (P_v P)
      have hpos_neg : toR lam_pos0 - toR lam_neg0 = toR lam_c0_raw - toR K_sub := by
        rw [hlam_pos0_e, hlam_neg0_e]
        rcases le_total K_sub lam_c0_raw with hle | hle
        · rw [show Nat.sub K_sub lam_c0_raw = 0 from Nat.sub_eq_zero_of_le hle, (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) hle, (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_zero toR htoR), sub_zero]
        · rw [show Nat.sub lam_c0_raw K_sub = 0 from Nat.sub_eq_zero_of_le hle, (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) hle, (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_zero toR htoR), zero_sub]; ring
      have hlam_v_cw : lam_v ≤ cwY z0 (r * (P_A0 P)) (P_e P) - K_r := by
        dsimp only [lam_v]; simp only [hpos_neg, hlam_c0_raw_e, hlam_omdA_e, hlam_de_e, hc0_hi_e, hc0_lo_e, hbz_lo_e, hrh3_e, hrh2_e]
        linarith only [hcw_low, hKr]
      have hlam_v_lo : toR lam_v_lo ≤ lam_v := by
        dsimp only [lam_v]; rw [hlam_v_lo_e, (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) (Nat.ble_eq.mp hble), hpos_neg, hcw_raw_lo_e, (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR), (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR)]
        linarith only [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulLo_sound S hS toR htoR fmulLo hfmulLo) (le_refl (toR lam_omdA)) hv_omdL, (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulLo_sound S hS toR htoR fmulLo hfmulLo) (le_refl (toR lam_de)) hv_deL]
      have hlam_v_hi : lam_v ≤ toR lam_v_hi := by
        dsimp only [lam_v]; rw [hlam_v_hi_e]
        rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq_max toR htoR) (Nat.add (Nat.add lam_pos0 (fmulHi lam_omdA omdAR)) (fmulHi lam_de deR)) lam_neg0, (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR), (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR)]
        have h1 := (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulHi_sound S hS toR htoR fmulHi hfmulHi) ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) lam_omdA) (le_refl _) homd_nn hv_omdR
        have h2 := (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulHi_sound S hS toR htoR fmulHi hfmulHi) ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) lam_de) (le_refl _) hde_nn hv_deR
        exact le_trans (by linarith only [h1, h2]) (le_max_right _ _)
      have hlam_v_nn : 0 ≤ lam_v := le_trans ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) lam_v_lo) hlam_v_lo
      cases s' with
      | zero =>
        cases hchk : band (band (ngt lam_v_hi 0) (nlt lam_v_hi 131072)) (Nat.ble lam_v_lo lam_v_hi)
        · intro happly; change applySecBox SecBox_none aD_lo aD_hi blo bhi = OCandPair_some clo chi at happly; rw [happlySecBox_none] at happly; exact absurd happly (hOCandPair_ne _ _)
        · refine (fSB_elim SecBox fSB hfSB) _ _ fun dL hdL_e => ?_
          refine (fSB_elim SecBox fSB hfSB) _ _ fun dH hdH_e => ?_
          cases hdh : band (ngt dL 0) (ngt dH 0)
          · intro happly; change applySecBox SecBox_none aD_lo aD_hi blo bhi = OCandPair_some clo chi at happly; rw [happlySecBox_none] at happly; exact absurd happly (hOCandPair_ne _ _)
          · refine (fSB_elim SecBox fSB hfSB) _ _ fun den_lo hden_lo_e => ?_
            refine (fSB_elim SecBox fSB hfSB) _ _ fun den_hi hden_hi_e => ?_
            refine (fSB_elim SecBox fSB hfSB) _ _ fun lh_lo hlh_lo_e => ?_
            cases hden : den_lo with
            | zero => intro happly; change applySecBox SecBox_none aD_lo aD_hi blo bhi = OCandPair_some clo chi at happly; rw [happlySecBox_none] at happly; exact absurd happly (hOCandPair_ne _ _)
            | succ dn =>
              refine (fSB_elim SecBox fSB hfSB) _ _ fun s1_hi hs1_hi_e => ?_
              refine (fSB_elim SecBox fSB hfSB) _ _ fun c1_lo hc1_lo_e => ?_
              intro happly
              have hden_pos : 0 < den_lo := by rw [hden]; exact Nat.succ_pos dn
              obtain ⟨hthL, hthH, happly1⟩ := (sb_p1_extract band hband fmulLo fmulHi Cand SecBox SecBox_p1 OCandPair OCandPair_none OCandPair_some hOCandPair_ne fSB hfSB mkSBp1 hmkSBp1 mkPairWith applySecBox happlySecBox_p1) s1_hi c1_lo lam_pos0 lam_neg0 lam_omdA lam_de aD_lo aD_hi happly
              have hhi_lt2 : toR lam_v_hi < 2 := by
                have hlt : lam_v_hi < 131072 := (nlt_true_b nlt hnlt) ((band_true_b band hband) ((band_true_b band hband) hchk).1).2
                simp only [htoR]; have : (lam_v_hi : ℝ) < 131072 := by exact_mod_cast hlt
                linarith only [this]
              have hlam_lt2 : lam_v < 2 := lt_of_le_of_lt hlam_v_hi hhi_lt2
              have hsec := OMA.R_mo_264127_R1_H2_R1_H4_R1.secant_lam_pen1 hlam_v_lo hlam_v_hi (by linarith only [hhi_lt2])
              have hlo_le_hi : lam_v_lo ≤ lam_v_hi := Nat.ble_eq.mp ((band_true_b band hband) hchk).2
              have hdL_eq : toR dL = 8 - 3 * toR lam_v_lo := by
                have hlt : lam_v_hi < 131072 := (nlt_true_b nlt hnlt) ((band_true_b band hband) ((band_true_b band hband) hchk).1).2
                have hle : Nat.mul 3 lam_v_lo ≤ 524288 := nat_3mul_le_524288_b (Nat.lt_of_le_of_lt hlo_le_hi hlt)
                rw [hdL_e, (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) hle, (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_mul_nat toR htoR), show toR 524288 = 8 by norm_num [htoR]]; push_cast; ring
              have hdH_eq : toR dH = 8 - 3 * toR lam_v_hi := by
                have hlt : lam_v_hi < 131072 := (nlt_true_b nlt hnlt) ((band_true_b band hband) ((band_true_b band hband) hchk).1).2
                have hle : Nat.mul 3 lam_v_hi ≤ 524288 := nat_3mul_le_524288_b hlt
                rw [hdH_e, (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) hle, (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_mul_nat toR htoR), show toR 524288 = 8 by norm_num [htoR]]; push_cast; ring
              have hden_lo_le : toR den_lo ≤ (8 - 3 * toR lam_v_lo) * (8 - 3 * toR lam_v_hi) := by
                rw [hden_lo_e, ← hdL_eq, ← hdH_eq]; exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) dL dH
              have hden_hi_ge : (8 - 3 * toR lam_v_lo) * (8 - 3 * toR lam_v_hi) ≤ toR den_hi := by
                rw [hden_hi_e, ← hdL_eq, ← hdH_eq]; exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) dL dH
              have hlh_le : toR lh_lo ≤ toR lam_v_lo * toR lam_v_hi := by rw [hlh_lo_e]; exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) lam_v_lo lam_v_hi
              have hs1_ge : (8 * (toR lam_v_lo + toR lam_v_hi) - 3 * toR lam_v_lo * toR lam_v_hi) / ((8 - 3 * toR lam_v_lo) * (8 - 3 * toR lam_v_hi)) ≤ toR s1_hi := by
                rw [hs1_hi_e, ← hden]
                have hnum_nn : 0 ≤ 8 * (toR lam_v_lo + toR lam_v_hi) - 3 * toR lam_v_lo * toR lam_v_hi := by
                  nlinarith only [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) lam_v_lo, (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) lam_v_hi, hhi_lt2]
                refine (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fdivHi_sound S hS toR htoR fdivHi hfdivHi) hnum_nn ?_ hden_lo_le hden_pos
                rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq_max toR htoR) (Nat.mul 8 (Nat.add lam_v_lo lam_v_hi)) (Nat.mul 3 lh_lo), (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_mul_nat toR htoR), (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR), (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_mul_nat toR htoR)]; push_cast
                exact le_trans (by linarith only [hlh_le]) (le_max_right _ _)
              have hc1_le : toR c1_lo ≤ 8 * toR lam_v_lo * toR lam_v_hi / ((8 - 3 * toR lam_v_lo) * (8 - 3 * toR lam_v_hi)) := by
                rw [hc1_lo_e]
                have haux : ∀ dh : Nat, (8 - 3 * toR lam_v_lo) * (8 - 3 * toR lam_v_hi) ≤ toR dh →
                    toR (match dh with | 0 => 0 | _ => fdivLo (Nat.mul 8 lh_lo) dh) ≤
                    8 * toR lam_v_lo * toR lam_v_hi / ((8 - 3 * toR lam_v_lo) * (8 - 3 * toR lam_v_hi)) := fun dh hdh' => by
                  cases dh with
                  | zero =>
                    change toR 0 ≤ _
                    rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_zero toR htoR)]
                    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) _)) ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) _))
                      (mul_nonneg (by linarith only [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) lam_v_lo, hlam_v_lo, hlam_lt2]) (by linarith only [hhi_lt2]))
                  | succ dn' =>
                    change toR (fdivLo (Nat.mul 8 lh_lo) (Nat.succ dn')) ≤ _
                    exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fdivLo_sound S hS toR htoR fdivLo hfdivLo) (by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_mul_nat toR htoR)]; push_cast; linarith only [hlh_le])
                      (mul_pos (by linarith only [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) lam_v_lo, hlam_v_lo, hlam_lt2]) (by linarith only [hhi_lt2])) hdh'
                exact haux den_hi hden_hi_ge
              have hpen_lin : lam_v ^ 2 / (8 - 3 * lam_v) ≤ toR s1_hi * lam_v - toR c1_lo := by
                have hmul := mul_le_mul_of_nonneg_right hs1_ge hlam_v_nn; linarith only [hsec, hc1_le, hmul]
              have ⟨hdiffL, hdiffH⟩ := hpair_diff _ _ _ _ _ _ _ _ happly1
              have hpt : ∀ aDN : Nat, aDN ≤ 65536 → fmulHi s1_hi (Nat.sub 65536 aDN) ≤ aDN →
                  -(lam_v * toR aDN - (toR s1_hi * lam_v - toR c1_lo) * (1 - toR aDN)) ≤
                    (toR (fmulHi (Nat.sub aDN (fmulHi s1_hi (Nat.sub 65536 aDN))) lam_neg0) -
                     toR (Nat.add (fmulLo (Nat.sub aDN (fmulHi s1_hi (Nat.sub 65536 aDN))) lam_pos0) (fmulLo c1_lo (Nat.sub 65536 aDN)))) -
                    toR (fmulLo (Nat.sub aDN (fmulHi s1_hi (Nat.sub 65536 aDN))) lam_omdA) * omdA4_v (P_v P) -
                    toR (fmulLo (Nat.sub aDN (fmulHi s1_hi (Nat.sub 65536 aDN))) lam_de) * de4_v (P_v P) := fun aDN ha1 htle => by
                let net := Nat.sub aDN (fmulHi s1_hi (Nat.sub 65536 aDN))
                have h1a : toR (Nat.sub 65536 aDN) = 1 - toR aDN := by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) ha1, show toR 65536 = 1 by norm_num [htoR]]
                have hnet_le : toR net ≤ toR aDN - toR s1_hi * (1 - toR aDN) := by
                  dsimp only [net]; rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) htle]; have hle := (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) s1_hi (Nat.sub 65536 aDN); rw [h1a] at hle; linarith only [hle]
                have hmul_lam : -(toR aDN - toR s1_hi * (1 - toR aDN)) * lam_v ≤ -toR net * lam_v := by nlinarith only [hlam_v_nn, hnet_le]
                have hneg : toR net * toR lam_neg0 ≤ toR (fmulHi net lam_neg0) := (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) net lam_neg0
                have hpos : toR (fmulLo net lam_pos0) ≤ toR net * toR lam_pos0 := (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) net lam_pos0
                have hom : toR (fmulLo net lam_omdA) * omdA4_v (P_v P) ≤ toR net * toR lam_omdA * omdA4_v (P_v P) :=
                  mul_le_mul_of_nonneg_right ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) net lam_omdA) homd_nn
                have hde : toR (fmulLo net lam_de) * de4_v (P_v P) ≤ toR net * toR lam_de * de4_v (P_v P) :=
                  mul_le_mul_of_nonneg_right ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) net lam_de) hde_nn
                have hc1a : toR (fmulLo c1_lo (Nat.sub 65536 aDN)) ≤ toR c1_lo * (1 - toR aDN) := by rw [← h1a]; exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) _ _
                have hid1 : -(lam_v * toR aDN - (toR s1_hi * lam_v - toR c1_lo) * (1 - toR aDN)) =
                    -(toR aDN - toR s1_hi * (1 - toR aDN)) * lam_v - toR c1_lo * (1 - toR aDN) := by ring
                have hid2 : -toR net * lam_v =
                    toR net * toR lam_neg0 - toR net * toR lam_pos0 - toR net * toR lam_omdA * omdA4_v (P_v P) - toR net * toR lam_de * de4_v (P_v P) := by
                  dsimp only [lam_v]; ring
                rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR)]; change _ ≤ (toR (fmulHi net lam_neg0) - (toR (fmulLo net lam_pos0) + toR (fmulLo c1_lo (Nat.sub 65536 aDN)))) -
                  toR (fmulLo net lam_omdA) * omdA4_v (P_v P) - toR (fmulLo net lam_de) * de4_v (P_v P)
                linarith only [hid1, hid2, hmul_lam, hneg, hpos, hom, hde, hc1a]
              refine ⟨lam_v, hlam_v_nn, le_of_lt hlam_lt2, hlam_v_cw, fun θ hθ0 hθ1 haD_θ => ?_⟩
              have hmin_le : min (lam_v ^ 2 / (8 - 3 * lam_v) * (1 - (P_aD P))) (lam_v ^ 2 / 8) ≤ (toR s1_hi * lam_v - toR c1_lo) * (1 - (P_aD P)) := by
                have h1aD : 0 ≤ 1 - (P_aD P) := by
                  have ha1 : (P_aD P) ≤ toR aD_hi := by rw [haD_θ]; nlinarith only [hθ0, hθ1, (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_mono toR htoR) haD_le]
                  have ha2 : toR aD_hi ≤ 1 := by rw [← show toR 65536 = 1 by norm_num [htoR]]; exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_mono toR htoR) haD_hi1
                  linarith only [ha1, ha2]
                exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hpen_lin h1aD)
              have haff : -(lam_v * (P_aD P) - (toR s1_hi * lam_v - toR c1_lo) * (1 - (P_aD P))) =
                  (1 - θ) * (-(lam_v * toR aD_lo - (toR s1_hi * lam_v - toR c1_lo) * (1 - toR aD_lo))) +
                  θ * (-(lam_v * toR aD_hi - (toR s1_hi * lam_v - toR c1_lo) * (1 - toR aD_hi))) := by rw [haD_θ]; ring
              have hL := hpt aD_lo (le_trans haD_le haD_hi1) hthL
              have hH := hpt aD_hi haD_hi1 hthH
              rw [hdiffL, hdiffH, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
              exact div_le_div_of_nonneg_right (by nlinarith only [hmin_le, haff, hL, hH, hθ0, hθ1]) (le_of_lt hv0)
      | succ s2 =>
        cases s2 with
        | zero =>
          cases hchk : band (band (ngt lam_v_hi 0) (nlt lam_v_hi 131072)) (Nat.ble lam_v_lo lam_v_hi)
          · intro happly; change applySecBox SecBox_none aD_lo aD_hi blo bhi = OCandPair_some clo chi at happly; rw [happlySecBox_none] at happly; exact absurd happly (hOCandPair_ne _ _)
          · refine (fSB_elim SecBox fSB hfSB) _ _ fun s2_hi hs2_hi_e => ?_
            refine (fSB_elim SecBox fSB hfSB) _ _ fun c2_lo hc2_lo_e => ?_
            intro happly
            obtain ⟨hthL, hthH, happly2⟩ := (sb_p2_extract band hband fmulLo fmulHi Cand SecBox SecBox_p2 OCandPair OCandPair_none OCandPair_some hOCandPair_ne fSB hfSB mkSBp2 hmkSBp2 mkPairWith applySecBox happlySecBox_p2) s2_hi c2_lo lam_pos0 lam_neg0 lam_omdA lam_de aD_lo aD_hi happly
            have hhi_lt2 : toR lam_v_hi < 2 := by
              have hlt : lam_v_hi < 131072 := (nlt_true_b nlt hnlt) ((band_true_b band hband) ((band_true_b band hband) hchk).1).2
              simp only [htoR]; have : (lam_v_hi : ℝ) < 131072 := by exact_mod_cast hlt
              linarith only [this]
            have hsec := OMA.R_mo_264127_R1_H2_R1_H4_R1.secant_lam_pen2 hlam_v_lo hlam_v_hi
            have hs2_ge : (toR lam_v_lo + toR lam_v_hi) / 8 ≤ toR s2_hi := by
              rw [hs2_hi_e, ← (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR)]
              have h := OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_div_ceil_const toR htoR (c := 8) (by norm_num) (le_refl (toR (Nat.add lam_v_lo lam_v_hi)))
              simpa using h
            have hc2_le : toR c2_lo ≤ toR lam_v_lo * toR lam_v_hi / 8 := by
              rw [hc2_lo_e]
              have h := OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_div_floor_const toR htoR (c := 8) (by norm_num) (le_refl (toR (fmulLo lam_v_lo lam_v_hi)))
              have h' : toR (Nat.div (fmulLo lam_v_lo lam_v_hi) 8) ≤ toR (fmulLo lam_v_lo lam_v_hi) / 8 := by simpa using h
              exact le_trans h' (div_le_div_of_nonneg_right ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) lam_v_lo lam_v_hi) (by norm_num))
            have hpen_lin : lam_v ^ 2 / 8 ≤ toR s2_hi * lam_v - toR c2_lo := by
              have hmul := mul_le_mul_of_nonneg_right hs2_ge hlam_v_nn; linarith only [hsec, hc2_le, hmul]
            have ⟨hdiffL, hdiffH⟩ := hpair_diff _ _ _ _ _ _ _ _ happly2
            have hpt : ∀ aDN : Nat, s2_hi ≤ aDN →
                -(lam_v * toR aDN - (toR s2_hi * lam_v - toR c2_lo)) ≤
                  (toR (fmulHi (Nat.sub aDN s2_hi) lam_neg0) - toR (Nat.add (fmulLo (Nat.sub aDN s2_hi) lam_pos0) c2_lo)) -
                  toR (fmulLo (Nat.sub aDN s2_hi) lam_omdA) * omdA4_v (P_v P) - toR (fmulLo (Nat.sub aDN s2_hi) lam_de) * de4_v (P_v P) := fun aDN hle => by
              let net := Nat.sub aDN s2_hi
              have hnet : toR net = toR aDN - toR s2_hi := (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) hle
              have hneg := (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) net lam_neg0
              have hpos := (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) net lam_pos0
              have hom := mul_le_mul_of_nonneg_right ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) net lam_omdA) homd_nn
              have hde := mul_le_mul_of_nonneg_right ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) net lam_de) hde_nn
              have hid : -(lam_v * toR aDN - (toR s2_hi * lam_v - toR c2_lo)) =
                  (toR net * toR lam_neg0 - (toR net * toR lam_pos0 + toR c2_lo)) -
                  toR net * toR lam_omdA * omdA4_v (P_v P) - toR net * toR lam_de * de4_v (P_v P) := by
                rw [hnet]; dsimp only [lam_v]; ring
              rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR)]
              change _ ≤ (toR (fmulHi net lam_neg0) - (toR (fmulLo net lam_pos0) + toR c2_lo)) -
                toR (fmulLo net lam_omdA) * omdA4_v (P_v P) - toR (fmulLo net lam_de) * de4_v (P_v P)
              linarith only [hid, hneg, hpos, hom, hde]
            refine ⟨lam_v, hlam_v_nn, le_of_lt (lt_of_le_of_lt hlam_v_hi hhi_lt2), hlam_v_cw, fun θ hθ0 hθ1 haD_θ => ?_⟩
            have hmin_le : min (lam_v ^ 2 / (8 - 3 * lam_v) * (1 - (P_aD P))) (lam_v ^ 2 / 8) ≤ toR s2_hi * lam_v - toR c2_lo :=
              le_trans (min_le_right _ _) hpen_lin
            have haff : -(lam_v * (P_aD P) - (toR s2_hi * lam_v - toR c2_lo)) =
                (1 - θ) * (-(lam_v * toR aD_lo - (toR s2_hi * lam_v - toR c2_lo))) +
                θ * (-(lam_v * toR aD_hi - (toR s2_hi * lam_v - toR c2_lo))) := by rw [haD_θ]; ring
            rw [hdiffL, hdiffH, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
            exact div_le_div_of_nonneg_right (by nlinarith only [hmin_le, haff, hpt aD_lo hthL, hpt aD_hi hthH, hθ0, hθ1]) (le_of_lt hv0)
        | succ _ =>
          cases hl0 : lam_v_lo with
          | zero => intro happly; change applySecBox SecBox_none aD_lo aD_hi blo bhi = OCandPair_some clo chi at happly; rw [happlySecBox_none] at happly; exact absurd happly (hOCandPair_ne _ _)
          | succ lpred =>
            refine (fSB_elim SecBox fSB hfSB) _ _ fun lc hlc_eq => ?_
            refine (fSB_elim SecBox fSB hfSB) _ _ fun lc2 hlc2_eq => ?_
            refine (fSB_elim SecBox fSB hfSB) _ _ fun pen1_c hpen1_eq => ?_
            refine (fSB_elim SecBox fSB hfSB) _ _ fun pen2 hpen2_eq => ?_
            intro happly4
            rw [(mkSBlc4_eq_b SecBox SecBox_lc4 fSB hfSB mkSBlc4 hmkSBlc4)] at happly4
            let p1_lo := fmulHi pen1_c (Nat.sub 65536 aD_lo)
            let p1_hi := fmulHi pen1_c (Nat.sub 65536 aD_hi)
            have hlc_le_lam : toR lc ≤ lam_v := by
              rw [hlc_eq, (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nmin toR htoR nmin hnmin)]; exact le_trans (min_le_left _ _) (by rw [← hl0]; exact hlam_v_lo)
            have hlc_le131 : lc ≤ 131071 := by
              rw [hlc_eq]; simp only [hnmin]; cases h : Nat.ble (lpred + 1) 131071
              · exact le_refl _
              · exact Nat.ble_eq.mp h
            have hlc_lt2 : toR lc < 2 := by
              simp only [htoR]; have : (lc : ℝ) ≤ 131071 := Nat.cast_le.mpr hlc_le131; linarith only [this]
            have hlc2_ge : (toR lc) ^ 2 ≤ toR lc2 := by rw [hlc2_eq, sq]; exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) lc lc
            have hpen1_ge : (toR lc) ^ 2 / (8 - 3 * toR lc) ≤ toR pen1_c := by
              rw [hpen1_eq]
              have hden_pos : 0 < Nat.sub 524288 (Nat.mul 3 lc) := nat_sub_3mul_pos_b hlc_le131
              have hden_eq : toR (Nat.sub 524288 (Nat.mul 3 lc)) = 8 - 3 * toR lc := by
                have hle : Nat.mul 3 lc ≤ 524288 := nat_3mul_le_524288_le_b hlc_le131
                rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) hle, (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_mul_nat toR htoR), show toR 524288 = 8 by norm_num [htoR]]; push_cast; ring
              exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fdivHi_sound S hS toR htoR fdivHi hfdivHi) (sq_nonneg _) hlc2_ge (by rw [hden_eq]) hden_pos
            have hpen2_ge : (toR lc) ^ 2 / 8 ≤ toR pen2 := by
              rw [hpen2_eq]
              have hnat : lc2 ≤ 8 * (lc2 / 8 + 1) := nat_le_8_div8_add1_b lc2
              have hcast : (lc2 : ℝ) ≤ 8 * (((lc2 / 8 + 1 : ℕ) : ℝ)) := by exact_mod_cast hnat
              simp only [htoR] at hlc2_ge ⊢; change ((lc : ℝ) / 65536) ^ 2 / 8 ≤ ((lc2 / 8 + 1 : ℕ) : ℝ) / 65536; linarith only [hlc2_ge, hcast]
            have hfmul_mono : fmulLo lc aD_lo ≤ fmulLo lc aD_hi := by
              simp only [hfmulLo]; exact Nat.div_le_div_right (Nat.mul_le_mul_left lc haD_le)
            have h1aL : toR (Nat.sub 65536 aD_lo) = 1 - toR aD_lo := by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) (le_trans haD_le haD_hi1), show toR 65536 = 1 by norm_num [htoR]]
            have h1aH : toR (Nat.sub 65536 aD_hi) = 1 - toR aD_hi := by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) haD_hi1, show toR 65536 = 1 by norm_num [htoR]]
            rcases (sb_lc4_extract bor ngt fmulLo fmulHi Cand SecBox SecBox_lc4 OCandPair OCandPair_none OCandPair_some hOCandPair_ne mkPairWith applySecBox happlySecBox_lc4) lc pen1_c pen2 aD_lo aD_hi happly4 with ⟨hgrd_lo, hmk⟩ | ⟨hgrd_lo, hmk⟩
            · have ⟨hdiffL, hdiffH⟩ := hpair_diff _ _ _ _ _ _ _ _ hmk
              have hgrd_hi : pen2 ≤ fmulLo lc aD_hi := le_trans hgrd_lo hfmul_mono
              have hgain_lo_eq : toR (Nat.sub (fmulLo lc aD_lo) pen2) = toR (fmulLo lc aD_lo) - toR pen2 := (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) hgrd_lo
              have hgain_hi_eq : toR (Nat.sub (fmulLo lc aD_hi) pen2) = toR (fmulLo lc aD_hi) - toR pen2 := (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) hgrd_hi
              refine ⟨toR lc, (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) lc, le_of_lt hlc_lt2, le_trans hlc_le_lam hlam_v_cw, fun θ hθ0 hθ1 haD_θ => ?_⟩
              rw [hdiffL, hdiffH, (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_zero toR htoR)]; simp only [zero_sub, zero_mul, sub_zero]
              rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
              refine div_le_div_of_nonneg_right ?_ (le_of_lt hv0)
              have hmin : min ((toR lc) ^ 2 / (8 - 3 * toR lc) * (1 - (P_aD P))) ((toR lc) ^ 2 / 8) ≤ toR pen2 := le_trans (min_le_right _ _) hpen2_ge
              have haff : -(toR lc * (P_aD P) - toR pen2) = (1 - θ) * (-(toR lc * toR aD_lo - toR pen2)) + θ * (-(toR lc * toR aD_hi - toR pen2)) := by rw [haD_θ]; ring
              have hL : -(toR lc * toR aD_lo - toR pen2) ≤ -toR (Nat.sub (fmulLo lc aD_lo) pen2) := by rw [hgain_lo_eq]; linarith only [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) lc aD_lo]
              have hH : -(toR lc * toR aD_hi - toR pen2) ≤ -toR (Nat.sub (fmulLo lc aD_hi) pen2) := by rw [hgain_hi_eq]; linarith only [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) lc aD_hi]
              nlinarith only [hmin, haff, hL, hH, hθ0, hθ1]
            · have ⟨hdiffL, hdiffH⟩ := hpair_diff _ _ _ _ _ _ _ _ hmk
              have hp1_le : p1_hi ≤ p1_lo := by
                dsimp only [p1_hi, p1_lo]; simp only [hfmulHi]
                exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left pen1_c (Nat.sub_le_sub_left haD_le 65536)) 65535)
              have hgrd_hi : p1_hi ≤ fmulLo lc aD_hi := le_trans hp1_le (le_trans hgrd_lo hfmul_mono)
              have hgain_lo_eq : toR (Nat.sub (fmulLo lc aD_lo) p1_lo) = toR (fmulLo lc aD_lo) - toR p1_lo := (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) hgrd_lo
              have hgain_hi_eq : toR (Nat.sub (fmulLo lc aD_hi) p1_hi) = toR (fmulLo lc aD_hi) - toR p1_hi := (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) hgrd_hi
              refine ⟨toR lc, (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) lc, le_of_lt hlc_lt2, le_trans hlc_le_lam hlam_v_cw, fun θ hθ0 hθ1 haD_θ => ?_⟩
              rw [hdiffL, hdiffH, (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_zero toR htoR)]; simp only [zero_sub, zero_mul, sub_zero]
              rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
              refine div_le_div_of_nonneg_right ?_ (le_of_lt hv0)
              have h1aD : 0 ≤ 1 - (P_aD P) := by
                have ha1 : (P_aD P) ≤ toR aD_hi := by rw [haD_θ]; nlinarith only [hθ0, hθ1, (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_mono toR htoR) haD_le]
                have ha2 : toR aD_hi ≤ 1 := by rw [← show toR 65536 = 1 by norm_num [htoR]]; exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_mono toR htoR) haD_hi1
                linarith only [ha1, ha2]
              have hmin : min ((toR lc) ^ 2 / (8 - 3 * toR lc) * (1 - (P_aD P))) ((toR lc) ^ 2 / 8) ≤ toR pen1_c * (1 - (P_aD P)) :=
                le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hpen1_ge h1aD)
              have haff : -(toR lc * (P_aD P) - toR pen1_c * (1 - (P_aD P))) =
                  (1 - θ) * (-(toR lc * toR aD_lo - toR pen1_c * (1 - toR aD_lo))) + θ * (-(toR lc * toR aD_hi - toR pen1_c * (1 - toR aD_hi))) := by rw [haD_θ]; ring
              have hp1L : toR pen1_c * (1 - toR aD_lo) ≤ toR p1_lo := by dsimp only [p1_lo]; rw [← h1aL]; exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) _ _
              have hp1H : toR pen1_c * (1 - toR aD_hi) ≤ toR p1_hi := by dsimp only [p1_hi]; rw [← h1aH]; exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) _ _
              have hL : -(toR lc * toR aD_lo - toR pen1_c * (1 - toR aD_lo)) ≤ -toR (Nat.sub (fmulLo lc aD_lo) p1_lo) := by rw [hgain_lo_eq]; linarith only [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) lc aD_lo, hp1L]
              have hH : -(toR lc * toR aD_hi - toR pen1_c * (1 - toR aD_hi)) ≤ -toR (Nat.sub (fmulLo lc aD_hi) p1_hi) := by rw [hgain_hi_eq]; linarith only [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) lc aD_hi, hp1H]
              nlinarith only [hmin, haff, hL, hH, hθ0, hθ1]
end
section
include srR hsrR dRdA hdRdA srHY hsrHY srHDef hsrHDef thDef hthDef xVDef hxVDef om4_v hom4_v S hS toR htoR nmin hnmin ngt hngt fmulHi hfmulHi fdivHi hfdivHi H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hm P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_D hP_D P_w hP_w P_y hP_y P_A0 hP_A0 P_v hP_v P_H0 hP_H0 P_H0A hP_H0A P_ylo hP_ylo P_Ly hP_Ly mkM0t hmkM0t
lemma mkM0t_sound (P : H4Prm) {wL wR yL yR ylo_lo H0A_lo Ly_hi : Nat}
    (hwR_lt : wR < 65536) (hyL_le : yL ≤ 65536)
    (hwL : toR wL ≤ (P_w P)) (hwR : (P_w P) ≤ toR wR)
    (hyL : toR yL ≤ (P_y P)) (hyR : (P_y P) ≤ toR yR)
    (hyloL : toR ylo_lo ≤ (P_ylo P)) (hH0AL : toR H0A_lo ≤ (P_H0A P)) (hLy : (P_Ly P) / (P_A0 P) ≤ toR Ly_hi) :
    let M0t : ℝ := min ((P_Ly P) * ((P_y P) - (P_ylo P))) (5 * ((P_r0 P) : ℝ) / (5 + (P_ylo P)) - (P_H0 P))
    (P_b P) * M0t / (P_A0 P) ≤ toR (mkM0t wL wR yL yR ylo_lo H0A_lo Ly_hi) := by
  intro M0t
  have hb3 : (3 : ℝ) ≤ (P_b P) := by rw [hP_b]; exact_mod_cast (show 3 ≤ (P_d P) - (P_m P) by have := (P_hmd P); omega)
  have hb0 : 0 < (P_b P) := by linarith only [hb3]
  have hw0 : 0 < (P_w P) := by simp only [hP_w]; exact div_pos one_pos hb0
  have h1w : 0 < 1 - (P_w P) := by simp only [hP_w]; rw [sub_pos, div_lt_one hb0]; linarith only [hb3]
  have hD0 : 0 < (P_D P) := by rw [hP_D]; exact Nat.cast_pos.mpr (by have := (P_hd P); omega)
  have hr0 : (0 : ℝ) < ((P_r0 P) : ℝ) := Nat.cast_pos.mpr (P_hr0 P)
  have he0 : (0 : ℝ) < ((P_e P) : ℝ) := Nat.cast_pos.mpr (P_he P)
  have hy0 : 0 < (P_y P) := by simp only [hP_y]; have hlt : (P_b P) < ((P_r1 P) : ℝ) := (by rw [hP_b]; exact_mod_cast (P_hr1 P)); exact div_pos (by linarith only [hlt]) (mul_pos hD0 hb0)
  have hy1 : (P_y P) ≤ 1 := by
    simp only [hP_y]; rw [div_le_one (mul_pos hD0 hb0)]
    have h1 : (((P_r1 P) + (P_e P) : ℕ) : ℝ) ≤ ((((P_d P) - 1) * ((P_d P) - (P_m P)) : ℕ) : ℝ) := Nat.cast_le.mpr (P_hr1e P)
    have hdm1 : (((P_d P) - 1 : ℕ) : ℝ) = (P_D P) + 1 := by simp only [hP_D]; rw [show (P_d P) - 1 = (P_d P) - 2 + 1 by have := (P_hd P); omega, Nat.cast_add, Nat.cast_one]
    push_cast at h1; rw [hdm1, ← hP_b] at h1
    have hmul : ((P_D P) + 1) * (P_b P) = (P_D P) * (P_b P) + (P_b P) := by ring
    linarith only [h1, he0, hmul]
  have hA0 : 0 < (P_A0 P) := by rw [hP_A0]; exact div_pos (by linarith only [hr0]) (by linarith only [hy0])
  have hylo0 : 0 ≤ (P_ylo P) := by rw [hP_ylo]; exact le_max_left _ _
  have hylo_le : (P_ylo P) ≤ (P_y P) := by
    simp only [hP_ylo]; refine max_le (le_of_lt hy0) ?_
    rw [div_le_iff₀ h1w]
    have hnn := mul_nonneg (sub_nonneg.mpr hy1) (le_of_lt hw0)
    nlinarith only [hnn]
  have hM0t_1 : (P_b P) * ((P_Ly P) * ((P_y P) - (P_ylo P))) / (P_A0 P) = ((P_Ly P) / (P_A0 P)) * (((P_y P) - (P_ylo P)) / (P_w P)) := by
    simp only [hP_w]
    have aux : ∀ (b Ly y ylo A0 : ℝ), b ≠ 0 → A0 ≠ 0 → b * (Ly * (y - ylo)) / A0 = (Ly / A0) * ((y - ylo) / (1 / b)) := by
      intros; field_simp
    exact aux (P_b P) (P_Ly P) (P_y P) (P_ylo P) (P_A0 P) (ne_of_gt hb0) (ne_of_gt hA0)
  have hysw_le1 : ((P_y P) - (P_ylo P)) / (P_w P) ≤ (1 - (P_y P)) / (1 - (P_w P)) := by
    have hge : ((P_y P) - (P_w P)) / (1 - (P_w P)) ≤ (P_ylo P) := by rw [hP_ylo]; exact le_max_right _ _
    have hsub : (P_y P) - (P_ylo P) ≤ (P_w P) * (1 - (P_y P)) / (1 - (P_w P)) := by
      have hid : (P_y P) - ((P_y P) - (P_w P)) / (1 - (P_w P)) = (P_w P) * (1 - (P_y P)) / (1 - (P_w P)) := by
        rw [sub_div' (ne_of_gt h1w)]; ring
      linarith only [hge, hid]
    rw [div_le_iff₀ hw0]; linarith only [hsub, show (1 - (P_y P)) / (1 - (P_w P)) * (P_w P) = (P_w P) * (1 - (P_y P)) / (1 - (P_w P)) by ring]
  have hysw_le2 : ((P_y P) - (P_ylo P)) / (P_w P) ≤ (P_y P) / (P_w P) := div_le_div_of_nonneg_right (by linarith only [hylo0]) (le_of_lt hw0)
  have hysw_nn : 0 ≤ ((P_y P) - (P_ylo P)) / (P_w P) := div_nonneg (by linarith only [hylo_le]) (le_of_lt hw0)
  have hLy0 : 0 ≤ (P_Ly P) / (P_A0 P) := by
    refine div_nonneg ?_ (le_of_lt hA0)
    simp only [hP_Ly]
    have hβ1 : 16 * (P_ylo P) / (16 * (P_ylo P) + 1) ≤ 1 := by rw [div_le_one (by linarith only [hylo0])]; linarith only [hylo0]
    have hdA0 : 0 ≤ dRdA (P_A0 P) ((P_e P) : ℝ) := by simp only [hdRdA]; positivity
    have hdA1 : dRdA (P_A0 P) ((P_e P) : ℝ) ≤ 1 := (OMA.R_mo_264127_R1_H2_R1_H4_R1.dRdA_le_one dRdA hdRdA) (le_of_lt hA0) (le_of_lt he0) (by linarith only [hA0, he0])
    have hAR : 0 ≤ (P_A0 P) - srR (P_A0 P) ((P_e P) : ℝ) := by linarith only [le_trans ((OMA.R_mo_264127_R1_H2_R1_H4_R1.srR_le_min' srR hsrR) (le_of_lt hA0) (le_of_lt he0)) (min_le_left _ _)]
    have hβ0 : 0 ≤ 16 * (P_ylo P) / (16 * (P_ylo P) + 1) := div_nonneg (by linarith only [hylo0]) (by linarith only [hylo0])
    have h1 : 0 ≤ 1 - 16 * (P_ylo P) / (16 * (P_ylo P) + 1) * (1 - dRdA (P_A0 P) ((P_e P) : ℝ)) := by nlinarith only [hβ0, hβ1, hdA0, hdA1]
    exact add_nonneg (div_nonneg (mul_nonneg (le_of_lt hA0) h1) (by linarith only [hylo0]))
      (div_nonneg (mul_nonneg (by norm_num) hAR) (mul_nonneg (by linarith only [hy0]) (by linarith only [hylo0])))
  rw [hmkM0t]; rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nmin toR htoR nmin hnmin)]
  refine le_min ?_ ?_
  · refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) (le_of_lt hb0)) (le_of_lt hA0)) ?_
    rw [hM0t_1]
    refine (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulHi_sound S hS toR htoR fmulHi hfmulHi) hLy0 hLy hysw_nn ?_
    have h1w_eq : toR (Nat.sub 65536 wR) = 1 - toR wR := by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) (le_of_lt hwR_lt), show toR 65536 = 1 by norm_num [htoR]]
    have h1y_eq : toR (Nat.sub 65536 yL) = 1 - toR yL := by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) hyL_le, show toR 65536 = 1 by norm_num [htoR]]
    have hbound1 : ((P_y P) - (P_ylo P)) / (P_w P) ≤ toR (fdivHi (Nat.sub 65536 yL) (Nat.sub 65536 wR)) :=
      le_trans hysw_le1 ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fdivHi_sound S hS toR htoR fdivHi hfdivHi) (by linarith only [hy1]) (by rw [h1y_eq]; linarith only [hyL]) (by rw [h1w_eq]; linarith only [hwR]) (nat_sub_pos_65536_b hwR_lt))
    cases hwg : ngt wL 0
    · exact hbound1
    · rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nmin toR htoR nmin hnmin)]; refine le_min ?_ hbound1
      have hwLp : 0 < wL := (ngt_true_b ngt hngt) hwg
      exact le_trans hysw_le2 ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fdivHi_sound S hS toR htoR fdivHi hfdivHi) (le_of_lt hy0) hyR hwL hwLp)
  · cases hwg : ngt wL 0
    · have h1 : (P_b P) * M0t / (P_A0 P) ≤ ((P_Ly P) / (P_A0 P)) * ((1 - (P_y P)) / (1 - (P_w P))) := by
        refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) (le_of_lt hb0)) (le_of_lt hA0)) ?_
        rw [hM0t_1]
        exact mul_le_mul_of_nonneg_left hysw_le1 hLy0
      have hLy_le : (P_Ly P) / (P_A0 P) ≤ 7 := by
        have hA0e : (P_A0 P) ≤ ((P_e P) : ℝ) := by simp only [hP_A0]; rw [div_le_iff₀ (by linarith only [hy0]), mul_comm ((P_e P) : ℝ), hP_y, hP_D, hP_b]; exact (P_hH4 P)
        have hv1 : (P_v P) ≤ 1 := by rw [hP_v]; exact (div_le_one he0).mpr hA0e
        have hv0 : 0 ≤ (P_v P) := by rw [hP_v]; exact div_nonneg (le_of_lt hA0) (le_of_lt he0)
        have hom : ((P_A0 P) - srR (P_A0 P) ((P_e P) : ℝ)) / (P_A0 P) = om4_v (P_v P) := by rw [hP_v]; exact (OMA.R_mo_264127_R1_H2_R1_H4_R1.om4_eq srR hsrR om4_v hom4_v) hA0 he0
        have hom_le : om4_v (P_v P) ≤ 3 / 8 := (OMA.R_mo_264127_R1_H2_R1_H4_R1.om4_v_le_3_8 om4_v hom4_v) hv0 hv1
        have h1 : (1 - (16 * (P_ylo P) / (16 * (P_ylo P) + 1)) * (1 - dRdA (P_A0 P) ((P_e P) : ℝ))) / (5 + (P_ylo P)) ≤ 1 / 5 := by
          have hdA1 : dRdA (P_A0 P) ((P_e P) : ℝ) ≤ 1 := (OMA.R_mo_264127_R1_H2_R1_H4_R1.dRdA_le_one dRdA hdRdA) (le_of_lt hA0) (le_of_lt he0) (by linarith only [hA0, he0])
          have hβ0 : 0 ≤ 16 * (P_ylo P) / (16 * (P_ylo P) + 1) := div_nonneg (by linarith only [hylo0]) (by linarith only [hylo0])
          have hnum : 1 - (16 * (P_ylo P) / (16 * (P_ylo P) + 1)) * (1 - dRdA (P_A0 P) ((P_e P) : ℝ)) ≤ 1 := by nlinarith only [hβ0, hdA1]
          exact le_trans (div_le_div_of_nonneg_right hnum (by linarith only [hylo0])) (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hylo0]))
        have h2 : 16 * om4_v (P_v P) / ((16 * (P_y P) + 1) * (16 * (P_ylo P) + 1)) ≤ 6 := by
          have hden : 1 ≤ (16 * (P_y P) + 1) * (16 * (P_ylo P) + 1) := by nlinarith only [hy0, hylo0]
          have hom_nn : 0 ≤ om4_v (P_v P) := by simp only [hom4_v]; positivity
          have hdiv : 16 * om4_v (P_v P) / ((16 * (P_y P) + 1) * (16 * (P_ylo P) + 1)) ≤ 16 * om4_v (P_v P) / 1 :=
            div_le_div_of_nonneg_left (by linarith only [hom_nn]) (by norm_num) hden
          linarith only [hdiv, hom_le]
        have hrew : (P_Ly P) / (P_A0 P) = (1 - (16 * (P_ylo P) / (16 * (P_ylo P) + 1)) * (1 - dRdA (P_A0 P) ((P_e P) : ℝ))) / (5 + (P_ylo P)) +
            16 * om4_v (P_v P) / ((16 * (P_y P) + 1) * (16 * (P_ylo P) + 1)) := by
          simp only [hP_Ly]; rw [add_div, mul_div_assoc, mul_div_cancel_left₀ _ (ne_of_gt hA0)]
          congr 1; rw [← hom]
          have aux : ∀ (A0 R d : ℝ), A0 ≠ 0 → d ≠ 0 → 16 * (A0 - R) / d / A0 = 16 * ((A0 - R) / A0) / d := by
            intros; field_simp
          exact aux (P_A0 P) (srR (P_A0 P) ((P_e P) : ℝ)) ((16 * (P_y P) + 1) * (16 * (P_ylo P) + 1)) (ne_of_gt hA0) (ne_of_gt (mul_pos (by linarith only [hy0]) (by linarith only [hylo0])))
        linarith only [hrew, h1, h2]
      have h1w_le : (1 - (P_y P)) / (1 - (P_w P)) ≤ 3 / 2 := by
        have hw3 : (P_w P) ≤ 1 / 3 := by simp only [hP_w]; rw [div_le_div_iff₀ hb0 (by norm_num)]; linarith only [hb3]
        rw [div_le_iff₀ h1w]; linarith only [hy0, hw3]
      have h100 : (100 : ℝ) = toR 6553600 := by norm_num [htoR]
      nlinarith only [h1, hLy_le, h1w_le, h100, div_nonneg (sub_nonneg.mpr hy1) (le_of_lt h1w)]
    · have hwLp : 0 < wL := (ngt_true_b ngt hngt) hwg
      refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hb0)) (le_of_lt hA0)) ?_
      have heq2 : (P_b P) * (5 * ((P_r0 P) : ℝ) / (5 + (P_ylo P)) - (P_H0 P)) / (P_A0 P) = ((5 + (P_y P)) / (5 + (P_ylo P)) - (P_H0A P)) / (P_w P) := by
        simp only [hP_w, hP_H0A, hP_A0]
        have aux : ∀ (b r0 y ylo H0 : ℝ), b ≠ 0 → r0 ≠ 0 → 5 + y ≠ 0 → 5 + ylo ≠ 0 →
            b * (5 * r0 / (5 + ylo) - H0) / (5 * r0 / (5 + y)) = ((5 + y) / (5 + ylo) - H0 / (5 * r0 / (5 + y))) / (1 / b) := by
          intros; field_simp
        exact aux (P_b P) ((P_r0 P) : ℝ) (P_y P) (P_ylo P) (P_H0 P) (ne_of_gt hb0) (ne_of_gt hr0) (by linarith only [hy0]) (by linarith only [hylo0])
      rw [heq2]
      have hnn : 0 ≤ (5 + (P_y P)) / (5 + (P_ylo P)) - (P_H0A P) := by
        have hH0A : (P_H0A P) ≤ 1 := by
          have hbf := (OMA.R_mo_264127_R1_H2_R1_H4_R1.H4_base_facts srR hsrR srHY hsrHY srHDef hsrHDef thDef hthDef xVDef hxVDef) (P_d P) (P_m P) (P_r1 P) (P_r0 P) (P_e P) (P_hd P) (P_hm P) (P_hmd P) (P_hr1 P) (P_hr0 P) (P_he P) (P_hr1e P) (P_hH4 P)
          dsimp only at hbf; rw [hP_H0A, hP_H0]; exact (div_le_one hA0).mpr (by rw [hP_A0, hP_y, hP_D, hP_b]; exact hbf.2.2.2.2.2.2.1)
        have h1 : 1 ≤ (5 + (P_y P)) / (5 + (P_ylo P)) := (one_le_div (by linarith only [hylo0])).mpr (by linarith only [hylo_le])
        exact sub_nonneg.mpr (le_trans hH0A h1)
      refine (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fdivHi_sound S hS toR htoR fdivHi hfdivHi) hnn ?_ hwL hwLp
      rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq_max toR htoR)]; refine le_trans ?_ (le_max_right _ _)
      have hrat : (5 + (P_y P)) / (5 + (P_ylo P)) ≤ toR (fdivHi (Nat.add 327680 yR) (Nat.add 327680 ylo_lo)) :=
        (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fdivHi_sound S hS toR htoR fdivHi hfdivHi) (by linarith only [hy0]) (by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR), show toR 327680 = 5 by norm_num [htoR]]; linarith only [hyR])
          (by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR), show toR 327680 = 5 by norm_num [htoR]]; linarith only [hyloL]) (nat_add_pos_327680_b ylo_lo)
      exact sub_le_sub hrat hH0AL
end
section
include srR hsrR dRdA hdRdA srHY hsrHY srHDef hsrHDef om4_v hom4_v omdA4_v homdA4_v H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_b1 hP_b1 P_b2 hP_b2 P_D hP_D P_dm1 hP_dm1 P_p hP_p P_w hP_w P_y hP_y P_A0 hP_A0 P_v hP_v P_H0 hP_H0 P_H0A hP_H0A P_β0 hP_β0 P_aD hP_aD P_q hP_q P_ylo hP_ylo P_yhi hP_yhi P_Ly hP_Ly P_K hP_K
lemma H4Facts_of (P : H4Prm) : ((3 : ℝ) ≤ (P_b P) ∧ 0 < (P_b P) ∧ 0 < (P_b1 P) ∧ 0 < (P_b2 P) ∧ 0 < (P_D P) ∧ (P_dm1 P) = (P_D P) + 1 ∧ 0 < (P_dm1 P) ∧ (0 : ℝ) < ((P_r0 P) : ℝ) ∧ (0 : ℝ) < ((P_e P) : ℝ) ∧ 0 < (P_w P) ∧ 0 < 1 - (P_w P) ∧ 1 - (P_p P) = (P_D P) / (P_dm1 P) ∧ 0 < 1 - (P_p P) ∧ 0 < (P_y P) ∧ (P_y P) ≤ 1 ∧ 0 < (P_A0 P) ∧ (P_A0 P) ≤ ((P_e P) : ℝ) ∧ 0 < (P_v P) ∧ (P_H0 P) = srHY (P_y P) ((P_r0 P) : ℝ) ((P_e P) : ℝ) ∧ (P_H0A P) = 1 - (P_β0 P) * om4_v (P_v P) ∧ (P_aD P) = (((P_r1 P) : ℝ) / (P_b P)) / (P_dm1 P) ∧ ((P_r1 P) : ℝ) / (P_b P) = (P_dm1 P) * (P_aD P) ∧ 0 ≤ (P_ylo P) ∧ (P_ylo P) ≤ (P_y P) ∧ (P_y P) ≤ (P_yhi P) ∧ 0 ≤ (P_yhi P) ∧ (P_b1 P) = (P_b P) * (1 - (P_w P)) ∧ (P_K P) = ((P_Ly P) / (P_A0 P)) * (P_q P) / (1 - (P_w P)) ∧ 0 ≤ (P_Ly P) / (P_A0 P) ∧ 0 ≤ (P_K P) ∧ 0 < (P_q P) ∧ 0 ≤ (P_aD P) ∧ 0 ≤ om4_v (P_v P) ∧ 0 ≤ omdA4_v (P_v P)) := by
  have hb3 : (3 : ℝ) ≤ (P_b P) := by rw [hP_b]; exact_mod_cast (show 3 ≤ (P_d P) - (P_m P) by have := (P_hmd P); omega)
  have hb0 : 0 < (P_b P) := by linarith only [hb3]
  have hb10 : 0 < (P_b1 P) := by simp only [hP_b1]; linarith only [hb3]
  have hb20 : 0 < (P_b2 P) := by simp only [hP_b2]; linarith only [hb3]
  have hD0 : 0 < (P_D P) := by rw [hP_D]; exact Nat.cast_pos.mpr (by have := (P_hd P); omega)
  have hdm1 : (P_dm1 P) = (P_D P) + 1 := by simp only [hP_dm1, hP_D]; rw [show (P_d P) - 1 = (P_d P) - 2 + 1 by have := (P_hd P); omega, Nat.cast_add, Nat.cast_one]
  have hdm10 : 0 < (P_dm1 P) := by linarith only [hD0, hdm1]
  have hr0 : (0 : ℝ) < ((P_r0 P) : ℝ) := Nat.cast_pos.mpr (P_hr0 P)
  have he0 : (0 : ℝ) < ((P_e P) : ℝ) := Nat.cast_pos.mpr (P_he P)
  have hw0 : 0 < (P_w P) := by simp only [hP_w]; positivity
  have h1w : 0 < 1 - (P_w P) := by simp only [hP_w]; rw [sub_pos, div_lt_one hb0]; linarith only [hb3]
  have h1p : 1 - (P_p P) = (P_D P) / (P_dm1 P) := by simp only [hP_p]; rw [hdm1]; field_simp [show (P_D P) + 1 ≠ 0 by linarith only [hD0]]; ring
  have h1p0 : 0 < 1 - (P_p P) := by rw [h1p]; exact div_pos hD0 hdm10
  have hy0 : 0 < (P_y P) := by simp only [hP_y]; have hlt : (P_b P) < ((P_r1 P) : ℝ) := (by rw [hP_b]; exact_mod_cast (P_hr1 P)); exact div_pos (by linarith only [hlt]) (mul_pos hD0 hb0)
  have hy1 : (P_y P) ≤ 1 := by
    simp only [hP_y]; rw [div_le_one (mul_pos hD0 hb0)]
    have h1 : (((P_r1 P) + (P_e P) : ℕ) : ℝ) ≤ ((((P_d P) - 1) * ((P_d P) - (P_m P)) : ℕ) : ℝ) := Nat.cast_le.mpr (P_hr1e P)
    push_cast at h1; rw [← hP_dm1, ← hP_b] at h1; rw [hdm1] at h1
    have hmul : ((P_D P) + 1) * (P_b P) = (P_D P) * (P_b P) + (P_b P) := by ring
    linarith only [h1, he0, hmul]
  have hA0 : 0 < (P_A0 P) := by rw [hP_A0]; exact div_pos (by linarith only [hr0]) (by linarith only [hy0])
  have hA0e : (P_A0 P) ≤ ((P_e P) : ℝ) := by simp only [hP_A0]; rw [div_le_iff₀ (by linarith only [hy0]), mul_comm ((P_e P) : ℝ), hP_y, hP_D, hP_b]; exact (P_hH4 P)
  have hv0 : 0 < (P_v P) := by rw [hP_v]; exact div_pos hA0 he0
  have hH0_eq : (P_H0 P) = srHY (P_y P) ((P_r0 P) : ℝ) ((P_e P) : ℝ) := by simp only [hP_H0, hsrHDef]; rw [if_neg (by have := (P_hr1 P); omega)]; simp only [hsrHY, ← hP_b, ← hP_D, ← hP_y]
  have hH0A_eq : (P_H0A P) = 1 - (P_β0 P) * om4_v (P_v P) := by
    simp only [hP_H0A]; rw [hH0_eq]; simp only [hsrHY, ← hP_A0, ← hP_β0, min_eq_left hA0e]
    have hom := (OMA.R_mo_264127_R1_H2_R1_H4_R1.om4_eq srR hsrR om4_v hom4_v) hA0 he0; rw [← hP_v] at hom
    have hR : srR (P_A0 P) ((P_e P) : ℝ) = (1 - om4_v (P_v P)) * (P_A0 P) := by
      have : ((P_A0 P) - srR (P_A0 P) ((P_e P) : ℝ)) / (P_A0 P) = 1 - srR (P_A0 P) ((P_e P) : ℝ) / (P_A0 P) := by rw [sub_div, div_self (ne_of_gt hA0)]
      exact (div_eq_iff (ne_of_gt hA0)).mp (by linarith only [hom, this])
    change ((1 - (P_β0 P)) * (P_A0 P) + (P_β0 P) * srR (P_A0 P) ((P_e P) : ℝ)) / (P_A0 P) = 1 - (P_β0 P) * om4_v (P_v P)
    rw [hR, add_div, mul_div_cancel_right₀ _ (ne_of_gt hA0), ← mul_assoc, mul_div_cancel_right₀ _ (ne_of_gt hA0)]; ring
  have haD_eq : (P_aD P) = (((P_r1 P) : ℝ) / (P_b P)) / (P_dm1 P) := by
    have hr1_eq : ((P_r1 P) : ℝ) = (P_b P) * (1 + (P_D P) * (P_y P)) := by
      simp only [hP_y]
      have aux : ∀ (r1 b D : ℝ), b ≠ 0 → D ≠ 0 → r1 = b * (1 + D * ((r1 - b) / (D * b))) := by intros; field_simp; ring
      exact aux ((P_r1 P) : ℝ) (P_b P) (P_D P) (ne_of_gt hb0) (ne_of_gt hD0)
    simp only [hP_aD, hP_p]; rw [hr1_eq, hdm1]
    have aux : ∀ (b D y : ℝ), b ≠ 0 → D + 1 ≠ 0 → y + 1 / (D + 1) * (1 - y) = b * (1 + D * y) / b / (D + 1) := by intros; field_simp; ring
    exact aux (P_b P) (P_D P) (P_y P) (ne_of_gt hb0) (by linarith only [hD0])
  have habar_eq : ((P_r1 P) : ℝ) / (P_b P) = (P_dm1 P) * (P_aD P) := by
    rw [haD_eq]
    have aux : ∀ (a d : ℝ), d ≠ 0 → a = d * (a / d) := by intros; field_simp
    exact aux (((P_r1 P) : ℝ) / (P_b P)) (P_dm1 P) (ne_of_gt hdm10)
  have hylo0 : 0 ≤ (P_ylo P) := by rw [hP_ylo]; exact le_max_left _ _
  have hylo_le : (P_ylo P) ≤ (P_y P) := by
    simp only [hP_ylo]; refine max_le (le_of_lt hy0) ?_; rw [div_le_iff₀ h1w]
    have hnn := mul_nonneg (sub_nonneg.mpr hy1) (le_of_lt hw0); nlinarith only [hnn]
  have hyhi_ge : (P_y P) ≤ (P_yhi P) := by simp only [hP_yhi]; linarith only [div_nonneg (sub_nonneg.mpr hy1) (le_of_lt hb10)]
  have hyhi_nn : 0 ≤ (P_yhi P) := le_trans (le_of_lt hy0) hyhi_ge
  have hb1_w : (P_b1 P) = (P_b P) * (1 - (P_w P)) := by simp only [hP_b1, hP_w]; field_simp [ne_of_gt hb0]
  have hK_eq : (P_K P) = ((P_Ly P) / (P_A0 P)) * (P_q P) / (1 - (P_w P)) := by
    simp only [hP_K, hP_q]; rw [hb1_w]
    have aux : ∀ (L A D b w1 : ℝ), A ≠ 0 → D ≠ 0 → b ≠ 0 → w1 ≠ 0 → L / (D * (b * w1)) = (L / A) * (A / (D * b)) / w1 := by
      intros; field_simp
    exact aux (P_Ly P) (P_A0 P) (P_D P) (P_b P) (1 - (P_w P)) (ne_of_gt hA0) (ne_of_gt hD0) (ne_of_gt hb0) (ne_of_gt h1w)
  have hLy0 : 0 ≤ (P_Ly P) / (P_A0 P) := by
    refine div_nonneg ?_ (le_of_lt hA0); simp only [hP_Ly]
    have hβ1 : 16 * (P_ylo P) / (16 * (P_ylo P) + 1) ≤ 1 := by rw [div_le_one (by linarith only [hylo0])]; linarith only [hylo0]
    have hdA0 : 0 ≤ dRdA (P_A0 P) ((P_e P) : ℝ) := by simp only [hdRdA]; positivity
    have hdA1 : dRdA (P_A0 P) ((P_e P) : ℝ) ≤ 1 := (OMA.R_mo_264127_R1_H2_R1_H4_R1.dRdA_le_one dRdA hdRdA) (le_of_lt hA0) (le_of_lt he0) (by linarith only [hA0, he0])
    have hAR : 0 ≤ (P_A0 P) - srR (P_A0 P) ((P_e P) : ℝ) := by linarith only [le_trans ((OMA.R_mo_264127_R1_H2_R1_H4_R1.srR_le_min' srR hsrR) (le_of_lt hA0) (le_of_lt he0)) (min_le_left _ _)]
    have hβ0 : 0 ≤ 16 * (P_ylo P) / (16 * (P_ylo P) + 1) := div_nonneg (by linarith only [hylo0]) (by linarith only [hylo0])
    have h1 : 0 ≤ 1 - 16 * (P_ylo P) / (16 * (P_ylo P) + 1) * (1 - dRdA (P_A0 P) ((P_e P) : ℝ)) := by nlinarith only [hβ0, hβ1, hdA0, hdA1]
    positivity
  have hK0 : 0 ≤ (P_K P) := by rw [hK_eq]; exact div_nonneg (mul_nonneg hLy0 (by simp only [hP_q]; positivity)) (le_of_lt h1w)
  have hq0 : 0 < (P_q P) := by rw [hP_q]; exact div_pos hA0 (mul_pos hD0 hb0)
  have haD_nn : 0 ≤ (P_aD P) := by rw [haD_eq]; positivity
  have hom_nn : 0 ≤ om4_v (P_v P) := by simp only [hom4_v]; positivity
  have homd_nn : 0 ≤ omdA4_v (P_v P) := by simp only [homdA4_v]; positivity
  exact ⟨hb3, hb0, hb10, hb20, hD0, hdm1, hdm10, hr0, he0, hw0, h1w, h1p, h1p0, hy0, hy1, hA0, hA0e, hv0,
    hH0_eq, hH0A_eq, haD_eq, habar_eq, hylo0, hylo_le, hyhi_ge, hyhi_nn, hb1_w, hK_eq, hLy0, hK0, hq0, haD_nn, hom_nn, homd_nn⟩
end
section S2bInternal
variable (H4Facts : H4Prm → Prop)
variable (hH4Facts : ∀ P, H4Facts P ↔ ((3 : ℝ) ≤ (P_b P) ∧ 0 < (P_b P) ∧ 0 < (P_b1 P) ∧ 0 < (P_b2 P) ∧ 0 < (P_D P) ∧ (P_dm1 P) = (P_D P) + 1 ∧ 0 < (P_dm1 P) ∧ (0 : ℝ) < ((P_r0 P) : ℝ) ∧ (0 : ℝ) < ((P_e P) : ℝ) ∧ 0 < (P_w P) ∧ 0 < 1 - (P_w P) ∧ 1 - (P_p P) = (P_D P) / (P_dm1 P) ∧ 0 < 1 - (P_p P) ∧ 0 < (P_y P) ∧ (P_y P) ≤ 1 ∧ 0 < (P_A0 P) ∧ (P_A0 P) ≤ ((P_e P) : ℝ) ∧ 0 < (P_v P) ∧ (P_H0 P) = srHY (P_y P) ((P_r0 P) : ℝ) ((P_e P) : ℝ) ∧ (P_H0A P) = 1 - (P_β0 P) * om4_v (P_v P) ∧ (P_aD P) = (((P_r1 P) : ℝ) / (P_b P)) / (P_dm1 P) ∧ ((P_r1 P) : ℝ) / (P_b P) = (P_dm1 P) * (P_aD P) ∧ 0 ≤ (P_ylo P) ∧ (P_ylo P) ≤ (P_y P) ∧ (P_y P) ≤ (P_yhi P) ∧ 0 ≤ (P_yhi P) ∧ (P_b1 P) = (P_b P) * (1 - (P_w P)) ∧ (P_K P) = ((P_Ly P) / (P_A0 P)) * (P_q P) / (1 - (P_w P)) ∧ 0 ≤ (P_Ly P) / (P_A0 P) ∧ 0 ≤ (P_K P) ∧ 0 < (P_q P) ∧ 0 ≤ (P_aD P) ∧ 0 ≤ om4_v (P_v P) ∧ 0 ≤ omdA4_v (P_v P)))
variable (nzMulLo : Nat → Nat → Nat)
variable (hnzMulLo : ∀ aD g, nzMulLo aD g = match g with | 0 => 0 | _ => fmulLo aD g)
variable (nzMulHi : Nat → Nat → Nat)
variable (hnzMulHi : ∀ aD g, nzMulHi aD g = match g with | 0 => 0 | _ => fmulHi aD g)
variable (mkLqCand : Nat → Nat → Nat → Nat → Nat → Nat → Cand)
variable (hmkLqCand : ∀ b0_lo_i g_c0 g_om g_omdA k_quad aD, mkLqCand b0_lo_i g_c0 g_om g_omdA k_quad aD = mkCand (Nat.add (Nat.mul 2 aD) (fmulHi (fmulHi aD aD) k_quad)) (nzMulLo aD g_c0) 0 (Nat.add (Nat.mul 2 (fmulLo aD b0_lo_i)) (nzMulLo aD g_om)) (nzMulHi aD g_omdA) 0 0 0 0)
variable (cid9_y_thr : Nat → Nat → Nat → Nat)
variable (hcid9_y_thr : ∀ W K_hi yt1, cid9_y_thr W K_hi yt1 = match ngt W K_hi with | true => nmin yt1 (fdivHi K_hi (Nat.mul 16 (Nat.sub W K_hi))) | false => yt1)
variable (cid9_ylo_hi : Nat → Nat → Nat → Nat)
variable (hcid9_ylo_hi : ∀ wL wR yR, cid9_ylo_hi wL wR yR = match Nat.ble yR wL with | true => 0 | false => fdivHi (Nat.sub yR wL) (Nat.sub 65536 wR))
variable (cid9_gr : Nat → Nat → Nat)
variable (hcid9_gr : ∀ gy_hi Ly_lo, cid9_gr gy_hi Ly_lo = match Ly_lo with | 0 => 65536 | _ => nmin 65536 (fdivHi gy_hi Ly_lo))
section
include fmulLo fmulHi Cand Cand_mk fCand hfCand mkCand hmkCand nzMulLo nzMulHi mkLqCand hmkLqCand
lemma mkLqCand_eq (b0_lo_i g_c0 g_om g_omdA k_quad aD : Nat) :
    mkLqCand b0_lo_i g_c0 g_om g_omdA k_quad aD =
    Cand_mk (Nat.add (Nat.mul 2 aD) (fmulHi (fmulHi aD aD) k_quad))
      (nzMulLo aD g_c0) 0
      (Nat.add (Nat.mul 2 (fmulLo aD b0_lo_i)) (nzMulLo aD g_om))
      (nzMulHi aD g_omdA) 0 0 0 0 :=
  by rw [hmkLqCand, (mkCand_eq_b Cand Cand_mk fCand hfCand mkCand hmkCand)]
end
section
include fmulLo fmulHi Cand SecBox CandBox CandBox_lq OCandPair mkCand applySecBox applyCandBox happlyCandBox_lq nzMulLo hnzMulLo nzMulHi hnzMulHi mkLqCand hmkLqCand
lemma applyCandBox_lq_eq (g_c0 g_om g_omdA k_quad : Nat) (sb : SecBox) (qR b0_lo aD_lo aD_hi : Nat) :
    applyCandBox (CandBox_lq g_c0 g_om g_omdA k_quad sb) qR b0_lo aD_lo aD_hi =
    applySecBox sb aD_lo aD_hi
      (mkLqCand b0_lo g_c0 g_om g_omdA k_quad aD_lo)
      (mkLqCand b0_lo g_c0 g_om g_omdA k_quad aD_hi) := by rw [happlyCandBox_lq]; simp only [hmkLqCand, hnzMulLo, hnzMulHi]
end
section
include fmulLo fmulHi mulDivHi Cand Cand_mk CandBox CandBox_q7 OCandPair OCandPair_some fCand hfCand mkCand hmkCand applyCandBox happlyCandBox_q7
lemma applyCandBox_q7_eq (Ly_w exM den8 qR b0_lo aD_lo aD_hi : Nat) :
    applyCandBox (CandBox_q7 Ly_w exM den8) qR b0_lo aD_lo aD_hi =
    OCandPair_some
      (Cand_mk (Nat.add (Nat.mul 2 aD_lo) (mulDivHi qR (fmulHi (Nat.add (fmulHi Ly_w aD_lo) exM) (Nat.add (fmulHi Ly_w aD_lo) exM)) den8))
        0 0 (Nat.mul 2 (fmulLo aD_lo b0_lo)) 0 0 0 0 0)
      (Cand_mk (Nat.add (Nat.mul 2 aD_hi) (mulDivHi qR (fmulHi (Nat.add (fmulHi Ly_w aD_hi) exM) (Nat.add (fmulHi Ly_w aD_hi) exM)) den8))
        0 0 (Nat.mul 2 (fmulLo aD_hi b0_lo)) 0 0 0 0 0) := by
  rw [happlyCandBox_q7]; dsimp only []; rw [(mkCand_eq_b Cand Cand_mk fCand hfCand mkCand hmkCand), (mkCand_eq_b Cand Cand_mk fCand hfCand mkCand hmkCand)]
end
section
include fmulLo fmulHi Cand Cand_mk CandBox CandBox_a1 OCandPair OCandPair_some fCand hfCand mkCand hmkCand applyCandBox happlyCandBox_a1
lemma applyCandBox_a1_eq (M0t_hi qR b0_lo aD_lo aD_hi : Nat) :
    applyCandBox (CandBox_a1 M0t_hi) qR b0_lo aD_lo aD_hi =
    OCandPair_some
      (Cand_mk (Nat.add (Nat.mul 2 aD_lo) (fmulHi aD_lo M0t_hi)) 0 0 (Nat.mul 2 (fmulLo aD_lo b0_lo)) 0 0 0 0 0)
      (Cand_mk (Nat.add (Nat.mul 2 aD_hi) (fmulHi aD_hi M0t_hi)) 0 0 (Nat.mul 2 (fmulLo aD_hi b0_lo)) 0 0 0 0 0) := by
  rw [happlyCandBox_a1]; rw [(mkCand_eq_b Cand Cand_mk fCand hfCand mkCand hmkCand), (mkCand_eq_b Cand Cand_mk fCand hfCand mkCand hmkCand)]
end
section
include srHY om4_v omdA4_v de4_v S hS toR htoR fmulLo hfmulLo fmulHi hfmulHi Cand Cand_mk H4Prm P_r1 P_r0 P_e P_b P_b1 P_b2 P_D P_dm1 P_p P_w P_y P_A0 P_v P_H0 P_H0A hP_H0A P_β0 P_aD P_q hP_q P_ylo P_yhi P_Ly P_K CandEval hCandEval fCand hfCand mkCand hmkCand H4Facts hH4Facts nzMulLo hnzMulLo nzMulHi hnzMulHi mkLqCand hmkLqCand
lemma hlq_base_H4 (P : H4Prm) (F : H4Facts P) {b0_lo_i aD_lo_i aD_hi_i : Nat}
    (g_c0 g_om g_omdA k_quad : Nat) (g_r : ℝ) (cK_r : ℝ)
    (_hcK0 : 0 ≤ cK_r) (hcKK : cK_r * (P_K P) < 2)
    (hg_le : toR g_c0 + toR g_om * om4_v (P_v P) - toR g_omdA * omdA4_v (P_v P) ≤ g_r)
    (hk_le : (cK_r * ((P_Ly P) / (P_A0 P))) ^ 2 * (P_q P) / (4 * (2 - cK_r * (P_K P)) * (1 - (P_w P)) ^ 2 * (1 - (P_p P))) ≤ toR k_quad) :
    ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → (P_aD P) = (1 - θ) * toR aD_lo_i + θ * toR aD_hi_i →
      ((2 * (P_H0 P) - (P_A0 P) * g_r) * (((P_r1 P) : ℝ) / (P_b P)) + (P_b P) * (((((P_r1 P) : ℝ) / (P_b P)) * (cK_r * (P_K P))) ^ 2 / (4 * (2 - cK_r * (P_K P))))) / ((P_A0 P) * (P_dm1 P)) ≤
        (1 - θ) * (CandEval (P_v P) (mkLqCand b0_lo_i g_c0 g_om g_omdA k_quad aD_lo_i) + 2 * toR aD_lo_i * (toR b0_lo_i - (P_β0 P)) * om4_v (P_v P)) +
        θ * (CandEval (P_v P) (mkLqCand b0_lo_i g_c0 g_om g_omdA k_quad aD_hi_i) + 2 * toR aD_hi_i * (toR b0_lo_i - (P_β0 P)) * om4_v (P_v P)) := by
  obtain ⟨F_hb3, F_hb0, F_hb10, F_hb20, F_hD0, F_hdm1, F_hdm10, F_hr0, F_he0, F_hw0, F_h1w, F_h1p, F_h1p0, F_hy0, F_hy1, F_hA0, F_hA0e, F_hv0, F_hH0_eq, F_hH0A_eq, F_haD_eq, F_habar_eq, F_hylo0, F_hylo_le, F_hyhi_ge, F_hyhi_nn, F_hb1_w, F_hK_eq, F_hLy0, F_hK0, F_hq0, F_haD_nn, F_hom_nn, F_homd_nn⟩ := (hH4Facts P).mp F
  intro θ hθ0 hθ1 haD_θ
  have hquad_eq : (P_b P) * (((((P_r1 P) : ℝ) / (P_b P)) * (cK_r * (P_K P))) ^ 2 / (4 * (2 - cK_r * (P_K P)))) / ((P_A0 P) * (P_dm1 P)) =
      (P_aD P) ^ 2 * ((cK_r * ((P_Ly P) / (P_A0 P))) ^ 2 * (P_q P) / (4 * (2 - cK_r * (P_K P)) * (1 - (P_w P)) ^ 2 * (1 - (P_p P)))) := by
    have h2ne : 2 - cK_r * (P_K P) ≠ 0 := by linarith only [hcKK]
    rw [F_habar_eq, F_h1p]
    have aux : ∀ (b A0 D dm1 w1 Ly aD q K : ℝ), A0 ≠ 0 → D ≠ 0 → b ≠ 0 → dm1 ≠ 0 → w1 ≠ 0 → 2 - cK_r * K ≠ 0 →
        q = A0 / (D * b) → K = (Ly / A0) * q / w1 →
        b * ((dm1 * aD * (cK_r * K)) ^ 2 / (4 * (2 - cK_r * K))) / (A0 * dm1) =
        aD ^ 2 * ((cK_r * (Ly / A0)) ^ 2 * q / (4 * (2 - cK_r * K) * w1 ^ 2 * (D / dm1))) := by
      intro b A0 D dm1 w1 Ly aD q K hA hD hb hdm hw h2 hq hK; subst hK; subst hq; field_simp
    exact aux (P_b P) (P_A0 P) (P_D P) (P_dm1 P) (1 - (P_w P)) (P_Ly P) (P_aD P) (P_q P) (P_K P)
      (ne_of_gt F_hA0) (ne_of_gt F_hD0) (ne_of_gt F_hb0) (ne_of_gt F_hdm10) (ne_of_gt F_h1w) h2ne (hP_q P) F_hK_eq
  have hlead_eq : (2 * (P_H0 P) - (P_A0 P) * g_r) * (((P_r1 P) : ℝ) / (P_b P)) / ((P_A0 P) * (P_dm1 P)) =
      (2 * (1 - (P_β0 P) * om4_v (P_v P)) - g_r) * (P_aD P) := by
    rw [F_habar_eq, show (P_H0 P) = (P_A0 P) * (P_H0A P) by simp only [hP_H0A]; rw [mul_div_cancel₀ _ (ne_of_gt F_hA0)], F_hH0A_eq]
    have aux : ∀ (A0 dm1 aD x : ℝ), A0 ≠ 0 → dm1 ≠ 0 → (2 * (A0 * x) - A0 * g_r) * (dm1 * aD) / (A0 * dm1) = (2 * x - g_r) * aD := by
      intros; field_simp
    exact aux (P_A0 P) (P_dm1 P) (P_aD P) (1 - (P_β0 P) * om4_v (P_v P)) (ne_of_gt F_hA0) (ne_of_gt F_hdm10)
  have htot_le : ((2 * (P_H0 P) - (P_A0 P) * g_r) * (((P_r1 P) : ℝ) / (P_b P)) + (P_b P) * (((((P_r1 P) : ℝ) / (P_b P)) * (cK_r * (P_K P))) ^ 2 / (4 * (2 - cK_r * (P_K P))))) / ((P_A0 P) * (P_dm1 P)) ≤
      (2 * (1 - (P_β0 P) * om4_v (P_v P)) - (toR g_c0 + toR g_om * om4_v (P_v P) - toR g_omdA * omdA4_v (P_v P))) * (P_aD P) + (P_aD P) ^ 2 * toR k_quad := by
    rw [add_div, hlead_eq, hquad_eq]
    have h1 := mul_le_mul_of_nonneg_left hk_le (sq_nonneg (P_aD P))
    have h2 := mul_le_mul_of_nonneg_right hg_le F_haD_nn
    have hid1 : (2 * (1 - (P_β0 P) * om4_v (P_v P)) - g_r) * (P_aD P) = 2 * (1 - (P_β0 P) * om4_v (P_v P)) * (P_aD P) - g_r * (P_aD P) := by ring
    have hid2 : (2 * (1 - (P_β0 P) * om4_v (P_v P)) - (toR g_c0 + toR g_om * om4_v (P_v P) - toR g_omdA * omdA4_v (P_v P))) * (P_aD P) =
        2 * (1 - (P_β0 P) * om4_v (P_v P)) * (P_aD P) - (toR g_c0 + toR g_om * om4_v (P_v P) - toR g_omdA * omdA4_v (P_v P)) * (P_aD P) := by ring
    linarith only [h1, h2, hid1, hid2]
  have hconv : (P_aD P) ^ 2 ≤ (1 - θ) * (toR aD_lo_i) ^ 2 + θ * (toR aD_hi_i) ^ 2 := by
    rw [haD_θ]; nlinarith only [mul_nonneg (mul_nonneg hθ0 (sub_nonneg.mpr hθ1)) (sq_nonneg (toR aD_hi_i - toR aD_lo_i))]
  have hpt : ∀ aDN : Nat,
      (2 * (1 - (P_β0 P) * om4_v (P_v P)) - (toR g_c0 + toR g_om * om4_v (P_v P) - toR g_omdA * omdA4_v (P_v P))) * toR aDN + (toR aDN) ^ 2 * toR k_quad ≤
        CandEval (P_v P) (mkLqCand b0_lo_i g_c0 g_om g_omdA k_quad aDN) + 2 * toR aDN * (toR b0_lo_i - (P_β0 P)) * om4_v (P_v P) := fun aDN => by
    rw [(mkLqCand_eq fmulLo fmulHi Cand Cand_mk fCand hfCand mkCand hmkCand nzMulLo nzMulHi mkLqCand hmkLqCand)]; simp only [hCandEval]
    rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR), (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR), (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_mul_nat toR htoR) 2 aDN, (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_mul_nat toR htoR) 2 (fmulLo aDN b0_lo_i), (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_zero toR htoR)]
    push_cast
    have hq : (toR aDN) ^ 2 * toR k_quad ≤ toR (fmulHi (fmulHi aDN aDN) k_quad) := by
      rw [sq]; exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulHi_sound S hS toR htoR fmulHi hfmulHi) (mul_nonneg ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) _) ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) _)) ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) aDN aDN) ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) _) (le_refl _)
    have hb0 : toR (fmulLo aDN b0_lo_i) ≤ toR aDN * toR b0_lo_i := (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) aDN b0_lo_i
    have hgc0 : toR (nzMulLo aDN g_c0) ≤ toR aDN * toR g_c0 := by
      simp only [hnzMulLo]; cases g_c0 with
      | zero => change toR 0 ≤ _; rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_zero toR htoR), mul_zero]
      | succ g => change toR (fmulLo aDN (Nat.succ g)) ≤ _; exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) aDN _
    have hgom : toR (nzMulLo aDN g_om) ≤ toR aDN * toR g_om := by
      simp only [hnzMulLo]; cases g_om with
      | zero => change toR 0 ≤ _; rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_zero toR htoR), mul_zero]
      | succ g => change toR (fmulLo aDN (Nat.succ g)) ≤ _; exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) aDN _
    have hgomd : toR aDN * toR g_omdA ≤ toR (nzMulHi aDN g_omdA) := by
      simp only [hnzMulHi]; cases g_omdA with
      | zero => change _ ≤ toR 0; rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_zero toR htoR), mul_zero]
      | succ g => change _ ≤ toR (fmulHi aDN (Nat.succ g)); exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) aDN _
    have h1 := mul_le_mul_of_nonneg_right hb0 F_hom_nn
    have h2 := mul_le_mul_of_nonneg_right hgom F_hom_nn
    have h3 := mul_le_mul_of_nonneg_right hgomd F_homd_nn
    simp only [zero_sub, zero_mul, sub_zero, zero_div, add_zero]
    have hidL : (2 * (1 - (P_β0 P) * om4_v (P_v P)) - (toR g_c0 + toR g_om * om4_v (P_v P) - toR g_omdA * omdA4_v (P_v P))) * toR aDN =
        2 * toR aDN - toR aDN * toR g_c0 - 2 * toR aDN * (P_β0 P) * om4_v (P_v P) - toR aDN * toR g_om * om4_v (P_v P) + toR aDN * toR g_omdA * omdA4_v (P_v P) := by ring
    have hidR : -(2 * toR (fmulLo aDN b0_lo_i) + toR (nzMulLo aDN g_om)) * om4_v (P_v P) +
        2 * toR aDN * (toR b0_lo_i - (P_β0 P)) * om4_v (P_v P) =
        -2 * (toR (fmulLo aDN b0_lo_i) * om4_v (P_v P)) - toR (nzMulLo aDN g_om) * om4_v (P_v P) +
        2 * (toR aDN * toR b0_lo_i * om4_v (P_v P)) - 2 * toR aDN * (P_β0 P) * om4_v (P_v P) := by ring
    linarith only [hidL, hidR, hq, hgc0, h1, h2, h3]
  have hmul_c := mul_le_mul_of_nonneg_right hconv ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) k_quad)
  have hlinC : (2 * (1 - (P_β0 P) * om4_v (P_v P)) - (toR g_c0 + toR g_om * om4_v (P_v P) - toR g_omdA * omdA4_v (P_v P))) * (P_aD P) =
      (1 - θ) * ((2 * (1 - (P_β0 P) * om4_v (P_v P)) - (toR g_c0 + toR g_om * om4_v (P_v P) - toR g_omdA * omdA4_v (P_v P))) * toR aD_lo_i) +
      θ * ((2 * (1 - (P_β0 P) * om4_v (P_v P)) - (toR g_c0 + toR g_om * om4_v (P_v P) - toR g_omdA * omdA4_v (P_v P))) * toR aD_hi_i) := by rw [haD_θ]; ring
  have hL := mul_le_mul_of_nonneg_left (hpt aD_lo_i) (sub_nonneg.mpr hθ1)
  have hH := mul_le_mul_of_nonneg_left (hpt aD_hi_i) hθ0
  linarith only [htot_le, hmul_c, hlinC, hL, hH]
end
section
include srR hsrR dRdA hdRdA srHY om4_v hom4_v omdA4_v homdA4_v S hS toR htoR fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi H4Prm P_r1 P_r0 P_e P_b P_b1 P_b2 P_D P_dm1 P_p P_w P_y P_A0 P_v hP_v P_H0 P_H0A P_β0 P_aD P_q P_ylo P_yhi P_Ly P_K H4Facts hH4Facts
lemma hgy_lower_H4 (P : H4Prm) (F : H4Facts P)
    {wL wR yL yR yhi_lo yhi_hi bhi_hi : Nat}
    (hwR_lt : wR < 65536) (hyL_le : yL ≤ 65536) (hyR_le : yR ≤ 65536) (hwL_le : wL ≤ wR)
    (hwL : toR wL ≤ (P_w P)) (hwR : (P_w P) ≤ toR wR) (hyL : toR yL ≤ (P_y P)) (hyR : (P_y P) ≤ toR yR)
    (hyhiL : toR yhi_lo ≤ (P_yhi P)) (hyhiR : (P_yhi P) ≤ toR yhi_hi)
    (hbhiR : 16 * (P_yhi P) / (16 * (P_yhi P) + 1) ≤ toR bhi_hi) :
    let fac_g := fdivLo (Nat.sub 65536 yR) (Nat.sub 65536 wL)
    let g_c0 := fmulLo fac_g (fdivLo 65536 (Nat.add 327680 yhi_hi))
    let g_omdA := fmulHi (fdivHi (Nat.sub 65536 yL) (Nat.sub 65536 wR)) (fdivHi bhi_hi (Nat.add 327680 yhi_lo))
    let g_om := fmulLo fac_g (fdivLo 1048576 (fmulHi (Nat.add (Nat.mul 16 yR) 65536) (Nat.add (Nat.mul 16 yhi_hi) 65536)))
    let g_y : ℝ := (P_A0 P) * (1 - (16 * (P_yhi P) / (16 * (P_yhi P) + 1)) * (1 - dRdA (P_A0 P) ((P_e P) : ℝ))) / (5 + (P_yhi P)) +
      16 * ((P_A0 P) - srR (P_A0 P) ((P_e P) : ℝ)) / ((16 * (P_y P) + 1) * (16 * (P_yhi P) + 1))
    toR g_c0 + toR g_om * om4_v (P_v P) - toR g_omdA * omdA4_v (P_v P) ≤ (P_b P) * (g_y / (P_A0 P)) * ((1 - (P_y P)) / (P_b1 P)) := by
  obtain ⟨F_hb3, F_hb0, F_hb10, F_hb20, F_hD0, F_hdm1, F_hdm10, F_hr0, F_he0, F_hw0, F_h1w, F_h1p, F_h1p0, F_hy0, F_hy1, F_hA0, F_hA0e, F_hv0, F_hH0_eq, F_hH0A_eq, F_haD_eq, F_habar_eq, F_hylo0, F_hylo_le, F_hyhi_ge, F_hyhi_nn, F_hb1_w, F_hK_eq, F_hLy0, F_hK0, F_hq0, F_haD_nn, F_hom_nn, F_homd_nn⟩ := (hH4Facts P).mp F
  intro fac_g g_c0 g_omdA g_om g_y
  have h1wR_eq : toR (Nat.sub 65536 wR) = 1 - toR wR := by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) (le_of_lt hwR_lt), show toR 65536 = 1 by norm_num [htoR]]
  have h1wL_eq : toR (Nat.sub 65536 wL) = 1 - toR wL := by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) (le_trans hwL_le (le_of_lt hwR_lt)), show toR 65536 = 1 by norm_num [htoR]]
  have hrew : (P_b P) * (g_y / (P_A0 P)) * ((1 - (P_y P)) / (P_b1 P)) =
      ((1 - (P_y P)) / (1 - (P_w P))) * ((1 - (16 * (P_yhi P) / (16 * (P_yhi P) + 1)) * omdA4_v (P_v P)) / (5 + (P_yhi P)) +
        16 * om4_v (P_v P) / ((16 * (P_y P) + 1) * (16 * (P_yhi P) + 1))) := by
    have homd := (OMA.R_mo_264127_R1_H2_R1_H4_R1.omdA4_eq dRdA hdRdA omdA4_v homdA4_v) F_hA0 F_he0; rw [← hP_v] at homd
    have hom := (OMA.R_mo_264127_R1_H2_R1_H4_R1.om4_eq srR hsrR om4_v hom4_v) F_hA0 F_he0; rw [← hP_v] at hom
    have hR : (P_A0 P) - srR (P_A0 P) ((P_e P) : ℝ) = (P_A0 P) * om4_v (P_v P) := by rw [mul_comm]; exact (div_eq_iff (ne_of_gt F_hA0)).mp hom
    dsimp only [g_y]; rw [homd, hR, F_hb1_w]
    have aux : ∀ (A0 b w1 y n1 d1 om d2 : ℝ), A0 ≠ 0 → b ≠ 0 → w1 ≠ 0 →
        b * ((A0 * n1 / d1 + 16 * (A0 * om) / d2) / A0) * ((1 - y) / (b * w1)) =
        ((1 - y) / w1) * (n1 / d1 + 16 * om / d2) := by
      intro A0 b w1 y n1 d1 om d2 hA hb hw
      have hdiv : (A0 * n1 / d1 + 16 * (A0 * om) / d2) / A0 = n1 / d1 + 16 * om / d2 := by
        rw [add_div, mul_div_assoc, mul_div_cancel_left₀ _ hA]; congr 1
        rw [← mul_assoc 16 A0 om, mul_comm 16 A0, mul_assoc A0 16 om, mul_div_assoc A0 (16 * om) d2, mul_div_cancel_left₀ _ hA]
      rw [hdiv]; field_simp
    exact aux (P_A0 P) (P_b P) (1 - (P_w P)) (P_y P) (1 - 16 * (P_yhi P) / (16 * (P_yhi P) + 1) * omdA4_v (P_v P)) (5 + (P_yhi P)) (om4_v (P_v P)) ((16 * (P_y P) + 1) * (16 * (P_yhi P) + 1))
      (ne_of_gt F_hA0) (ne_of_gt F_hb0) (ne_of_gt F_h1w)
  rw [hrew]
  have hfac_lo : toR fac_g ≤ (1 - (P_y P)) / (1 - (P_w P)) := by
    dsimp only [fac_g]; refine (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fdivLo_sound S hS toR htoR fdivLo hfdivLo) ?_ F_h1w (by rw [h1wL_eq]; linarith only [hwL])
    rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) hyR_le, show toR 65536 = 1 by norm_num [htoR]]; linarith only [hyR]
  have hfac_hi : (1 - (P_y P)) / (1 - (P_w P)) ≤ toR (fdivHi (Nat.sub 65536 yL) (Nat.sub 65536 wR)) :=
    (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fdivHi_sound S hS toR htoR fdivHi hfdivHi) (sub_nonneg.mpr F_hy1) (by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) hyL_le, show toR 65536 = 1 by norm_num [htoR]]; linarith only [hyL])
      (by rw [h1wR_eq]; linarith only [hwR]) (by change 0 < 65536 - wR; omega)
  have ht1 : toR g_c0 ≤ ((1 - (P_y P)) / (1 - (P_w P))) * (1 / (5 + (P_yhi P))) :=
    (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulLo_sound S hS toR htoR fmulLo hfmulLo) hfac_lo ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fdivLo_sound S hS toR htoR fdivLo hfdivLo) (by norm_num [htoR]) (by linarith only [F_hyhi_nn]) (by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR), show toR 327680 = 5 by norm_num [htoR]]; linarith only [hyhiR]))
  have ht2 : toR g_om ≤ ((1 - (P_y P)) / (1 - (P_w P))) * (16 / ((16 * (P_y P) + 1) * (16 * (P_yhi P) + 1))) := by
    refine (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulLo_sound S hS toR htoR fmulLo hfmulLo) hfac_lo ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fdivLo_sound S hS toR htoR fdivLo hfdivLo) (by norm_num [htoR]) (by have := F_hy0; have := F_hyhi_nn; positivity) ?_)
    exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulHi_sound S hS toR htoR fmulHi hfmulHi) (by linarith only [F_hy0])
      (by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR), (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_mul_nat toR htoR), show toR 65536 = 1 by norm_num [htoR]]; push_cast; linarith only [hyR])
      (by linarith only [F_hyhi_nn])
      (by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR), (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_mul_nat toR htoR), show toR 65536 = 1 by norm_num [htoR]]; push_cast; linarith only [hyhiR])
  have ht3 : ((1 - (P_y P)) / (1 - (P_w P))) * ((16 * (P_yhi P) / (16 * (P_yhi P) + 1)) / (5 + (P_yhi P))) ≤ toR g_omdA :=
    (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulHi_sound S hS toR htoR fmulHi hfmulHi) (div_nonneg (sub_nonneg.mpr F_hy1) (le_of_lt F_h1w)) hfac_hi (by have := F_hyhi_nn; positivity)
      ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fdivHi_sound S hS toR htoR fdivHi hfdivHi) (by have := F_hyhi_nn; positivity) hbhiR (by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR), show toR 327680 = 5 by norm_num [htoR]]; linarith only [hyhiL]) (by change 0 < 327680 + yhi_lo; omega))
  have hm2 := mul_le_mul_of_nonneg_right ht2 F_hom_nn
  have hm3 := mul_le_mul_of_nonneg_right ht3 F_homd_nn
  have hid : ((1 - (P_y P)) / (1 - (P_w P))) * ((1 - (16 * (P_yhi P) / (16 * (P_yhi P) + 1)) * omdA4_v (P_v P)) / (5 + (P_yhi P)) +
      16 * om4_v (P_v P) / ((16 * (P_y P) + 1) * (16 * (P_yhi P) + 1))) =
    ((1 - (P_y P)) / (1 - (P_w P))) * (1 / (5 + (P_yhi P))) + ((1 - (P_y P)) / (1 - (P_w P))) * (16 / ((16 * (P_y P) + 1) * (16 * (P_yhi P) + 1))) * om4_v (P_v P) -
    ((1 - (P_y P)) / (1 - (P_w P))) * ((16 * (P_yhi P) / (16 * (P_yhi P) + 1)) / (5 + (P_yhi P))) * omdA4_v (P_v P) := by ring
  linarith only [ht1, hm2, hm3, hid]
end
section
include srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef thDef hthDef xVDef hxVDef cwY hcwY ValidAlpha hValidAlpha om4_v hom4_v omdA4_v de4_v S hS toR htoR nmin hnmin ngt hngt fmulLo hfmulLo fmulHi hfmulHi fdivHi hfdivHi Cand Cand_mk CandBox CandBox_a1 OCandPair OCandPair_some hOCandPair_inj H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hm P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_b1 hP_b1 P_b2 hP_b2 P_D hP_D P_dm1 P_p P_w hP_w P_y hP_y P_A0 hP_A0 P_v hP_v P_H0 hP_H0 P_H0A hP_H0A P_β0 P_aD P_q P_ylo hP_ylo P_yhi P_Ly hP_Ly P_K CandEval hCandEval CandPairOk hCandPairOk fCand hfCand mkCand hmkCand mkM0t hmkM0t applyCandBox happlyCandBox_a1 H4Facts hH4Facts
lemma prepCandBox_cid10_sound (P : H4Prm) (F : H4Facts P)
    {wL wR yL yR ylo_lo H0A_lo qR Ly_hi b0_lo_i aD_lo_i aD_hi_i : Nat} {clo chi : Cand}
    (hwR_lt : wR < 65536) (hyL_le : yL ≤ 65536)
    (hwL : toR wL ≤ (P_w P)) (hwR : (P_w P) ≤ toR wR) (hyL : toR yL ≤ (P_y P)) (hyR : (P_y P) ≤ toR yR)
    (hyloL : toR ylo_lo ≤ (P_ylo P)) (hH0AL : toR H0A_lo ≤ (P_H0A P)) (hLy : (P_Ly P) / (P_A0 P) ≤ toR Ly_hi)
    (happly : applyCandBox (CandBox_a1 (mkM0t wL wR yL yR ylo_lo H0A_lo Ly_hi)) qR b0_lo_i aD_lo_i aD_hi_i = OCandPair_some clo chi) :
    CandPairOk P (toR b0_lo_i) (toR aD_lo_i) (toR aD_hi_i) clo chi := by
  obtain ⟨F_hb3, F_hb0, F_hb10, F_hb20, F_hD0, F_hdm1, F_hdm10, F_hr0, F_he0, F_hw0, F_h1w, F_h1p, F_h1p0, F_hy0, F_hy1, F_hA0, F_hA0e, F_hv0, F_hH0_eq, F_hH0A_eq, F_haD_eq, F_habar_eq, F_hylo0, F_hylo_le, F_hyhi_ge, F_hyhi_nn, F_hb1_w, F_hK_eq, F_hLy0, F_hK0, F_hq0, F_haD_nn, F_hom_nn, F_homd_nn⟩ := (hH4Facts P).mp F
  rw [(applyCandBox_a1_eq fmulLo fmulHi Cand Cand_mk CandBox CandBox_a1 OCandPair OCandPair_some fCand hfCand mkCand hmkCand applyCandBox happlyCandBox_a1)] at happly
  obtain ⟨rfl, rfl⟩ := hOCandPair_inj _ _ _ _ happly
  have hval := ((OMA.R_mo_264127_R1_H2_R1_H4_R1.validAlpha_of_a1_H4 srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef thDef hthDef cwY hcwY ValidAlpha hValidAlpha) (P_d P) (P_m P) (P_r1 P) (P_r0 P) (P_e P) (P_hd P) (P_hmd P) (P_hr1 P) (P_hr0 P) (P_he P) (P_hr1e P) (P_hH4 P) 0 (le_refl 0) (by norm_num) (by simpa only [← hP_b, ← hP_D, ← hP_y, ← hP_w, ← hP_ylo, ← hP_A0] using (OMA.R_mo_264127_R1_H2_R1_H4_R1.cwY_nonneg dRdA hdRdA dRde hdRde cwY hcwY) F_hylo0 F_hA0 F_he0)).1
  let M0t := min ((P_Ly P) * ((P_y P) - (P_ylo P))) (5 * ((P_r0 P) : ℝ) / (5 + (P_ylo P)) - (P_H0 P))
  have hM0t := (mkM0t_sound srR hsrR dRdA hdRdA srHY hsrHY srHDef hsrHDef thDef hthDef xVDef hxVDef om4_v hom4_v S hS toR htoR nmin hnmin ngt hngt fmulHi hfmulHi fdivHi hfdivHi H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hm P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_D hP_D P_w hP_w P_y hP_y P_A0 hP_A0 P_v hP_v P_H0 hP_H0 P_H0A hP_H0A P_ylo hP_ylo P_Ly hP_Ly mkM0t hmkM0t) P hwR_lt hyL_le hwL hwR hyL hyR hyloL hH0AL hLy
  rw [hCandPairOk]; refine ⟨(2 * (P_H0 P) * (((P_r1 P) : ℝ) / (P_b P)) + (P_b P) * ((((P_r1 P) : ℝ) / (P_b P)) * M0t)) / ((P_b1 P) * (P_b2 P)), ?_, fun θ hθ0 hθ1 haD_θ => ?_⟩
  · dsimp only [M0t]; rw [F_hH0_eq]
    simpa only [zero_mul, zero_pow (by norm_num : 2 ≠ 0), zero_div, min_self, sub_zero, ← hP_b, ← hP_D, ← hP_y, ← hP_b1, ← hP_b2, ← hP_w, ← hP_ylo, ← hP_A0, ← hP_Ly] using hval
  · rw [div_mul_cancel₀ _ (ne_of_gt (mul_pos F_hb10 F_hb20))]
    have heq : (2 * (P_H0 P) * (((P_r1 P) : ℝ) / (P_b P)) + (P_b P) * ((((P_r1 P) : ℝ) / (P_b P)) * M0t)) / ((P_A0 P) * (P_dm1 P)) =
        (2 * (1 - (P_β0 P) * om4_v (P_v P)) + (P_b P) * M0t / (P_A0 P)) * (P_aD P) := by
      rw [F_habar_eq, show (P_H0 P) = (P_A0 P) * (P_H0A P) by simp only [hP_H0A]; rw [mul_div_cancel₀ _ (ne_of_gt F_hA0)], F_hH0A_eq]
      have aux : ∀ (A0 dm1 aD b m x : ℝ), A0 ≠ 0 → dm1 ≠ 0 →
          (2 * (A0 * x) * (dm1 * aD) + b * (dm1 * aD * m)) / (A0 * dm1) = (2 * x + b * m / A0) * aD := by
        intros; field_simp
      exact aux (P_A0 P) (P_dm1 P) (P_aD P) (P_b P) M0t (1 - (P_β0 P) * om4_v (P_v P)) (ne_of_gt F_hA0) (ne_of_gt F_hdm10)
    rw [heq]
    have hpt : ∀ aDN : Nat,
        (2 * (1 - (P_β0 P) * om4_v (P_v P)) + (P_b P) * M0t / (P_A0 P)) * toR aDN ≤
          CandEval (P_v P) (Cand_mk (Nat.add (Nat.mul 2 aDN) (fmulHi aDN (mkM0t wL wR yL yR ylo_lo H0A_lo Ly_hi))) 0 0 (Nat.mul 2 (fmulLo aDN b0_lo_i)) 0 0 0 0 0) +
          2 * toR aDN * (toR b0_lo_i - (P_β0 P)) * om4_v (P_v P) := fun aDN => by
      simp only [hCandEval]
      rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR), (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_mul_nat toR htoR), (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_mul_nat toR htoR), (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_zero toR htoR)]; push_cast
      simp only [sub_zero, zero_sub, zero_mul, zero_div, add_zero]
      have h1 : (P_b P) * M0t / (P_A0 P) * toR aDN ≤ toR (fmulHi aDN (mkM0t wL wR yL yR ylo_lo H0A_lo Ly_hi)) := by
        rw [mul_comm]; exact le_trans (mul_le_mul_of_nonneg_left hM0t ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) aDN)) ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) _ _)
      have h2 := mul_le_mul_of_nonneg_right ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) aDN b0_lo_i) F_hom_nn
      have hidL : (2 * (1 - (P_β0 P) * om4_v (P_v P)) + (P_b P) * M0t / (P_A0 P)) * toR aDN =
          2 * toR aDN - 2 * toR aDN * (P_β0 P) * om4_v (P_v P) + (P_b P) * M0t / (P_A0 P) * toR aDN := by ring
      have hidR : -(2 * toR (fmulLo aDN b0_lo_i)) * om4_v (P_v P) + 2 * toR aDN * (toR b0_lo_i - (P_β0 P)) * om4_v (P_v P) =
          -2 * (toR (fmulLo aDN b0_lo_i) * om4_v (P_v P)) + 2 * (toR aDN * toR b0_lo_i * om4_v (P_v P)) - 2 * toR aDN * (P_β0 P) * om4_v (P_v P) := by ring
      linarith only [hidL, hidR, h1, h2]
    have hlin : (2 * (1 - (P_β0 P) * om4_v (P_v P)) + (P_b P) * M0t / (P_A0 P)) * (P_aD P) =
        (1 - θ) * ((2 * (1 - (P_β0 P) * om4_v (P_v P)) + (P_b P) * M0t / (P_A0 P)) * toR aD_lo_i) +
        θ * ((2 * (1 - (P_β0 P) * om4_v (P_v P)) + (P_b P) * M0t / (P_A0 P)) * toR aD_hi_i) := by rw [haD_θ]; ring
    nlinarith only [hlin, hpt aD_lo_i, hpt aD_hi_i, hθ0, hθ1]
end
section
include nmin nmax band bor nlt ngt fmulLo fmulHi fdivLo fdivHi betaLo betaHi c5Lo VRow VTable VTable_mk SecBox SecBox_s0 CandBox CandBox_none CandBox_lq sbBranch fCB hfCB mkCBlq hmkCBlq mkCBq7 mkCBa1 mkM0t prepSecBox prepCandBox hprepCandBox cid9_y_thr hcid9_y_thr cid9_ylo_hi hcid9_ylo_hi cid9_gr hcid9_gr
lemma prepCandBox_cid9_extract
    {vL vR omL omR omdAL omdAR deL deR dAL dAR : Nat} {rows : List VRow}
    {b_exact cid wL wR pL pR yL yR ylo_lo yhi_lo yhi_hi bhi_hi H0A_lo qR Ly_hi K_hi : Nat}
    {cb : CandBox}
    (hc3 : Nat.ble cid 3 = false) (hc4 : Nat.beq cid 4 = false)
    (hc8 : Nat.ble cid 8 = false) (hc9 : Nat.beq cid 9 = true)
    (hcb : prepCandBox (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows)
      b_exact cid wL wR pL pR yL yR ylo_lo yhi_lo yhi_hi bhi_hi H0A_lo qR Ly_hi K_hi = cb)
    (hne : cb ≠ CandBox_none)
    {PropG : Prop}
    (k : ∀ (is_b5 : Bool) (rh_lo rh2 rh3 W S_cw yt1 y_thr y_gap r_w_hi gy_hi ylo_hi Ly_lo gr cK cKK den_K3s fac_g g_c0 g_omdA g_om cKLy K3s_fac : Nat),
      is_b5 = bor (Nat.beq b_exact 0) (Nat.ble 5 b_exact) →
      rh_lo = fdivLo (Nat.add 327680 yL) (Nat.add 327680 yhi_hi) →
      rh2 = fmulLo rh_lo rh_lo →
      rh3 = fmulLo rh2 rh_lo →
      W = Nat.add (fmulLo (fmulLo (c5Lo yhi_hi) rh2) omdAL) (fmulLo rh3 deL) →
      S_cw = Nat.add (fdivLo 65536 (Nat.add 327680 yR)) (fdivLo (Nat.mul 16 W) (Nat.add (Nat.mul 16 yR) 65536)) →
      yt1 = fdivHi K_hi S_cw →
      y_thr = cid9_y_thr W K_hi yt1 →
      y_gap = Nat.sub yL y_thr →
      r_w_hi = fdivHi wR (Nat.sub 65536 wR) →
      gy_hi = Nat.add (fdivHi (Nat.sub 65536 (fmulLo (betaLo yhi_lo) omdAL)) (Nat.add 327680 yhi_lo))
                (fdivHi (Nat.mul 16 omR) (fmulLo (Nat.add (Nat.mul 16 yL) 65536) (Nat.add (Nat.mul 16 yhi_lo) 65536))) →
      ylo_hi = cid9_ylo_hi wL wR yR →
      Ly_lo = Nat.add (fdivLo (Nat.sub 65536 (fmulHi (betaHi ylo_hi) omdAR)) (Nat.add 327680 ylo_hi))
                (fdivLo (Nat.mul 16 omL) (fmulHi (Nat.add (Nat.mul 16 yR) 65536) (Nat.add (Nat.mul 16 ylo_hi) 65536))) →
      gr = cid9_gr gy_hi Ly_lo →
      cK = nmax 131072 (Nat.add 65536 (fdivHi (fmulHi gr (fmulHi r_w_hi (Nat.sub 65536 yL))) y_gap)) →
      cKK = fmulHi cK K_hi →
      den_K3s = fmulLo (Nat.mul 4 (Nat.sub 131072 cKK)) (fmulLo (fmulLo (Nat.sub 65536 wR) (Nat.sub 65536 wR)) (Nat.sub 65536 pR)) →
      fac_g = fdivLo (Nat.sub 65536 yR) (Nat.sub 65536 wL) →
      g_c0 = fmulLo fac_g (fdivLo 65536 (Nat.add 327680 yhi_hi)) →
      g_omdA = fmulHi (fdivHi (Nat.sub 65536 yL) (Nat.sub 65536 wR)) (fdivHi bhi_hi (Nat.add 327680 yhi_lo)) →
      g_om = fmulLo fac_g (fdivLo 1048576 (fmulHi (Nat.add (Nat.mul 16 yR) 65536) (Nat.add (Nat.mul 16 yhi_hi) 65536))) →
      cKLy = fmulHi cK Ly_hi →
      K3s_fac = fdivHi (fmulHi (fmulHi cKLy cKLy) qR) den_K3s →
      band is_b5 (ngt S_cw 0) = true →
      ngt yL y_thr = true →
      nlt cKK 131072 = true →
      0 < den_K3s →
      cb = CandBox_lq g_c0 g_om g_omdA K3s_fac SecBox_s0 → PropG) : PropG := by
  let GoalP : CandBox → Prop := fun cb' => cb' = cb → PropG
  suffices h : GoalP (prepCandBox (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows)
      b_exact cid wL wR pL pR yL yR ylo_lo yhi_lo yhi_hi bhi_hi H0A_lo qR Ly_hi K_hi) from h hcb
  clear hcb
  conv => arg 1; rw [hprepCandBox]
  rw [hc3]; dsimp (config := { zeta := false, zetaHave := false, zetaDelta := false }) only []
  rw [hc4]; dsimp (config := { zeta := false, zetaHave := false, zetaDelta := false }) only []
  rw [hc8]; dsimp (config := { zeta := false, zetaHave := false, zetaDelta := false }) only []
  rw [hc9]; dsimp only []
  refine (fCB_elim CandBox fCB hfCB) _ _ fun rh_lo hrh_lo_e => ?_
  refine (fCB_elim CandBox fCB hfCB) _ _ fun rh2 hrh2_e => ?_
  refine (fCB_elim CandBox fCB hfCB) _ _ fun rh3 hrh3_e => ?_
  refine (fCB_elim CandBox fCB hfCB) _ _ fun W hW_e => ?_
  refine (fCB_elim CandBox fCB hfCB) _ _ fun S_cw hS_cw_e => ?_
  cases h1 : band (bor (Nat.beq b_exact 0) (Nat.ble 5 b_exact)) (ngt S_cw 0)
  · intro hcb; exact absurd hcb.symm hne
  · refine (fCB_elim CandBox fCB hfCB) _ _ fun yt1 hyt1_e => ?_
    refine (fCB_elim CandBox fCB hfCB) _ _ fun y_thr hy_thr_e => ?_
    cases h2 : ngt yL y_thr
    · intro hcb; exact absurd hcb.symm hne
    · refine (fCB_elim CandBox fCB hfCB) _ _ fun y_gap hy_gap_e => ?_
      refine (fCB_elim CandBox fCB hfCB) _ _ fun r_w_hi hr_w_hi_e => ?_
      refine (fCB_elim CandBox fCB hfCB) _ _ fun gy_hi hgy_hi_e => ?_
      refine (fCB_elim CandBox fCB hfCB) _ _ fun ylo_hi hylo_hi_e => ?_
      refine (fCB_elim CandBox fCB hfCB) _ _ fun Ly_lo hLy_lo_e => ?_
      refine (fCB_elim CandBox fCB hfCB) _ _ fun gr hgr_e => ?_
      refine (fCB_elim CandBox fCB hfCB) _ _ fun cK hcK_e => ?_
      refine (fCB_elim CandBox fCB hfCB) _ _ fun cKK hcKK_e => ?_
      cases h3 : nlt cKK 131072
      · intro hcb; exact absurd hcb.symm hne
      · refine (fCB_elim CandBox fCB hfCB) _ _ fun den_K3s hden_K3s_e => ?_
        cases h4 : den_K3s with
        | zero => intro hcb; exact absurd hcb.symm hne
        | succ dn =>
          refine (fCB_elim CandBox fCB hfCB) _ _ fun fac_g hfac_g_e => ?_
          refine (fCB_elim CandBox fCB hfCB) _ _ fun g_c0 hg_c0_e => ?_
          refine (fCB_elim CandBox fCB hfCB) _ _ fun g_omdA hg_omdA_e => ?_
          refine (fCB_elim CandBox fCB hfCB) _ _ fun g_om hg_om_e => ?_
          refine (fCB_elim CandBox fCB hfCB) _ _ fun cKLy hcKLy_e => ?_
          refine (fCB_elim CandBox fCB hfCB) _ _ fun K3s_fac hK3s_fac_e => ?_
          intro hcb
          rw [(mkCBlq_eq_b SecBox CandBox CandBox_lq fCB hfCB mkCBlq hmkCBlq)] at hcb
          rw [← h4] at hK3s_fac_e; rw [← hcid9_y_thr] at hy_thr_e; rw [← hcid9_ylo_hi] at hylo_hi_e; rw [← hcid9_gr] at hgr_e
          exact k (bor (Nat.beq b_exact 0) (Nat.ble 5 b_exact))
            rh_lo rh2 rh3 W S_cw yt1 y_thr y_gap r_w_hi gy_hi ylo_hi Ly_lo gr cK cKK den_K3s fac_g g_c0 g_omdA g_om cKLy K3s_fac
            rfl hrh_lo_e hrh2_e hrh3_e hW_e hS_cw_e hyt1_e hy_thr_e hy_gap_e hr_w_hi_e hgy_hi_e hylo_hi_e hLy_lo_e hgr_e hcK_e hcKK_e hden_K3s_e hfac_g_e hg_c0_e hg_omdA_e hg_om_e hcKLy_e hK3s_fac_e
            h1 h2 h3 (h4 ▸ Nat.succ_pos dn) hcb.symm
end
section
include srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef thDef hthDef cwY hcwY ValidAlpha hValidAlpha om4_v hom4_v omdA4_v homdA4_v de4_v hde4_v dA4_v hdA4_v S hS toR htoR nmin hnmin nmax hnmax band hband nlt hnlt ngt hngt fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi betaLo hbetaLo betaHi hbetaHi c5Lo hc5Lo VRow VRow_r0 VRow_r1 VRow_r2 VRow_r3 VRow_r4 VRow_r5 VRow_r6 VTable VTable_mk Cand Cand_mk SecBox SecBox_s0 CandBox CandBox_lq OCandPair OCandPair_some hOCandPair_inj H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_b1 hP_b1 P_b2 hP_b2 P_D hP_D P_dm1 P_p P_w hP_w P_y hP_y P_A0 hP_A0 P_v hP_v P_H0 P_H0A hP_H0A P_β0 P_aD P_q hP_q P_ylo hP_ylo P_yhi hP_yhi P_Ly hP_Ly P_K hP_K VTableValid hVTableValid CandEval hCandEval CandPairOk hCandPairOk fCand hfCand mkCand hmkCand applySecBox happlySecBox_s0 applyCandBox happlyCandBox_lq H4Facts hH4Facts nzMulLo hnzMulLo nzMulHi hnzMulHi mkLqCand hmkLqCand cid9_y_thr hcid9_y_thr cid9_ylo_hi hcid9_ylo_hi cid9_gr hcid9_gr
set_option maxHeartbeats 600000 in
lemma prepCandBox_cid9_sound (P : H4Prm) (F : H4Facts P)
    {a_v b_v : ℝ} {vL vR omL omR omdAL omdAR deL deR dAL dAR : Nat} {rows : List VRow}
    (hvt : VTableValid a_v b_v (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows))
    (hva : a_v ≤ (P_v P)) (hvb : (P_v P) ≤ b_v)
    {wL wR pR yL yR yhi_lo yhi_hi bhi_hi qR Ly_hi K_hi b0_lo_i aD_lo_i aD_hi_i : Nat}
    {clo chi : Cand}
    (hwR_lt : wR < 65536) (hpR_lt : pR < 65536) (hyL_le : yL ≤ 65536) (hyR_le : yR ≤ 65536) (hwL_le : wL ≤ wR)
    (hwL : toR wL ≤ (P_w P)) (hwR : (P_w P) ≤ toR wR) (hpR : (P_p P) ≤ toR pR)
    (hyL : toR yL ≤ (P_y P)) (hyR : (P_y P) ≤ toR yR)
    (hyhiL : toR yhi_lo ≤ (P_yhi P)) (hyhiR : (P_yhi P) ≤ toR yhi_hi)
    (hbhiR : 16 * (P_yhi P) / (16 * (P_yhi P) + 1) ≤ toR bhi_hi)
    (hqR : (P_q P) ≤ toR qR) (hLy : (P_Ly P) / (P_A0 P) ≤ toR Ly_hi) (hK : (P_K P) ≤ toR K_hi)
    {is_b5 : Bool} {rh_lo rh2 rh3 W S_cw yt1 y_thr y_gap r_w_hi gy_hi ylo_hi Ly_lo gr cK cKK den_K3s fac_g g_c0 g_omdA g_om cKLy K3s_fac : Nat}
    (hrh_lo_def : rh_lo = fdivLo (Nat.add 327680 yL) (Nat.add 327680 yhi_hi))
    (hrh2_def : rh2 = fmulLo rh_lo rh_lo)
    (hrh3_def : rh3 = fmulLo rh2 rh_lo)
    (hW_def : W = Nat.add (fmulLo (fmulLo (c5Lo yhi_hi) rh2) omdAL) (fmulLo rh3 deL))
    (hScw_def : S_cw = Nat.add (fdivLo 65536 (Nat.add 327680 yR)) (fdivLo (Nat.mul 16 W) (Nat.add (Nat.mul 16 yR) 65536)))
    (hyt1_def : yt1 = fdivHi K_hi S_cw)
    (hy_thr_def : y_thr = cid9_y_thr W K_hi yt1)
    (hy_gap_def : y_gap = Nat.sub yL y_thr)
    (hr_w_hi_def : r_w_hi = fdivHi wR (Nat.sub 65536 wR))
    (hgy_hi_def : gy_hi = Nat.add (fdivHi (Nat.sub 65536 (fmulLo (betaLo yhi_lo) omdAL)) (Nat.add 327680 yhi_lo))
                    (fdivHi (Nat.mul 16 omR) (fmulLo (Nat.add (Nat.mul 16 yL) 65536) (Nat.add (Nat.mul 16 yhi_lo) 65536))))
    (hylo_hi_def : ylo_hi = cid9_ylo_hi wL wR yR)
    (hLy_lo_def : Ly_lo = Nat.add (fdivLo (Nat.sub 65536 (fmulHi (betaHi ylo_hi) omdAR)) (Nat.add 327680 ylo_hi))
                    (fdivLo (Nat.mul 16 omL) (fmulHi (Nat.add (Nat.mul 16 yR) 65536) (Nat.add (Nat.mul 16 ylo_hi) 65536))))
    (hgr_def : gr = cid9_gr gy_hi Ly_lo)
    (hcK_def : cK = nmax 131072 (Nat.add 65536 (fdivHi (fmulHi gr (fmulHi r_w_hi (Nat.sub 65536 yL))) y_gap)))
    (hcKK_def : cKK = fmulHi cK K_hi)
    (hden_K3s_def : den_K3s = fmulLo (Nat.mul 4 (Nat.sub 131072 cKK)) (fmulLo (fmulLo (Nat.sub 65536 wR) (Nat.sub 65536 wR)) (Nat.sub 65536 pR)))
    (hfac_g_def : fac_g = fdivLo (Nat.sub 65536 yR) (Nat.sub 65536 wL))
    (hg_c0_def : g_c0 = fmulLo fac_g (fdivLo 65536 (Nat.add 327680 yhi_hi)))
    (hg_omdA_def : g_omdA = fmulHi (fdivHi (Nat.sub 65536 yL) (Nat.sub 65536 wR)) (fdivHi bhi_hi (Nat.add 327680 yhi_lo)))
    (hg_om_def : g_om = fmulLo fac_g (fdivLo 1048576 (fmulHi (Nat.add (Nat.mul 16 yR) 65536) (Nat.add (Nat.mul 16 yhi_hi) 65536))))
    (hcKLy_def : cKLy = fmulHi cK Ly_hi)
    (hK3s_fac_def : K3s_fac = fdivHi (fmulHi (fmulHi cKLy cKLy) qR) den_K3s)
    (hband' : band is_b5 (ngt S_cw 0) = true) (hygt : ngt yL y_thr = true)
    (hlt2 : nlt cKK 131072 = true) (hden_pos : 0 < den_K3s)
    (happly9 : applyCandBox (CandBox_lq g_c0 g_om g_omdA K3s_fac SecBox_s0) qR b0_lo_i aD_lo_i aD_hi_i = OCandPair_some clo chi) :
    CandPairOk P (toR b0_lo_i) (toR aD_lo_i) (toR aD_hi_i) clo chi := by
  obtain ⟨F_hb3, F_hb0, F_hb10, F_hb20, F_hD0, F_hdm1, F_hdm10, F_hr0, F_he0, F_hw0, F_h1w, F_h1p, F_h1p0, F_hy0, F_hy1, F_hA0, F_hA0e, F_hv0, F_hH0_eq, F_hH0A_eq, F_haD_eq, F_habar_eq, F_hylo0, F_hylo_le, F_hyhi_ge, F_hyhi_nn, F_hb1_w, F_hK_eq, F_hLy0, F_hK0, F_hq0, F_haD_nn, F_hom_nn, F_homd_nn⟩ := (hH4Facts P).mp F
  rw [(applyCandBox_lq_eq fmulLo fmulHi Cand SecBox CandBox CandBox_lq OCandPair mkCand applySecBox applyCandBox happlyCandBox_lq nzMulLo hnzMulLo nzMulHi hnzMulHi mkLqCand hmkLqCand)] at happly9
  rw [happlySecBox_s0] at happly9
  obtain ⟨rfl, rfl⟩ := hOCandPair_inj _ _ _ _ happly9
  have h1wR_eq : toR (Nat.sub 65536 wR) = 1 - toR wR := by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) (le_of_lt hwR_lt), show toR 65536 = 1 by norm_num [htoR]]
  have h1pR_eq : toR (Nat.sub 65536 pR) = 1 - toR pR := by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) (le_of_lt hpR_lt), show toR 65536 = 1 by norm_num [htoR]]
  have hScw_pos : 0 < S_cw := (ngt_true_b ngt hngt) ((band_true_b band hband) hband').2
  have hy_thr_lt : y_thr < yL := (ngt_true_b ngt hngt) hygt
  have hy_thr_le_y : toR y_thr ≤ (P_y P) := le_trans ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_mono toR htoR) (le_of_lt hy_thr_lt)) hyL
  have hcK_ge2 : 2 ≤ toR cK := by
    rw [hcK_def, (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nmax toR htoR nmax hnmax), show toR 131072 = 2 by norm_num [htoR]]; exact le_max_left _ _
  have hcKK_lt : cKK < 131072 := (nlt_true_b nlt hnlt) hlt2
  have hcKK_lt2 : toR cK * (P_K P) < 2 := by
    have h1 : toR cK * (P_K P) ≤ toR cKK := by rw [hcKK_def]; exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulHi_sound S hS toR htoR fmulHi hfmulHi) ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) cK) (le_refl _) F_hK0 hK
    have h3 : toR cKK < 2 := by simp only [htoR]; have : (cKK : ℝ) < 131072 := (by exact_mod_cast hcKK_lt); linarith only [this]
    exact lt_of_le_of_lt h1 h3
  have hcw_ge : ∀ z, toR y_thr ≤ z → z ≤ (P_yhi P) → (P_K P) ≤ cwY z (5 * ((P_r0 P) : ℝ) / (5 + z)) ((P_e P) : ℝ) := by
    intro z hzL hzR
    have hAz_ge : 5 * ((P_r0 P) : ℝ) / (5 + (P_yhi P)) ≤ 5 * ((P_r0 P) : ℝ) / (5 + z) := div_le_div_of_nonneg_left (by linarith only [F_hr0]) (by linarith only [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) y_thr, hzL]) (by linarith only [hzR])
    have hAz_pos : 0 < 5 * ((P_r0 P) : ℝ) / (5 + (P_yhi P)) := div_pos (by linarith only [F_hr0]) (by linarith only [F_hyhi_nn])
    have hcw_A : cwY z (5 * ((P_r0 P) : ℝ) / (5 + (P_yhi P))) ((P_e P) : ℝ) ≤ cwY z (5 * ((P_r0 P) : ℝ) / (5 + z)) ((P_e P) : ℝ) := by
      simp only [hcwY]
      have h1 := (OMA.R_mo_264127_R1_H2_R1_H4_R1.omdA4_eq dRdA hdRdA omdA4_v homdA4_v) hAz_pos F_he0
      have h2 := (OMA.R_mo_264127_R1_H2_R1_H4_R1.omdA4_eq dRdA hdRdA omdA4_v homdA4_v) (lt_of_lt_of_le hAz_pos hAz_ge) F_he0
      have h3 := (OMA.R_mo_264127_R1_H2_R1_H4_R1.de4_eq dRde hdRde de4_v hde4_v) hAz_pos F_he0
      have h4 := (OMA.R_mo_264127_R1_H2_R1_H4_R1.de4_eq dRde hdRde de4_v hde4_v) (lt_of_lt_of_le hAz_pos hAz_ge) F_he0
      have hv_le : 5 * ((P_r0 P) : ℝ) / (5 + (P_yhi P)) / ((P_e P) : ℝ) ≤ 5 * ((P_r0 P) : ℝ) / (5 + z) / ((P_e P) : ℝ) := div_le_div_of_nonneg_right hAz_ge (le_of_lt F_he0)
      have ho_m := (OMA.R_mo_264127_R1_H2_R1_H4_R1.omdA4_v_mono omdA4_v homdA4_v dA4_v hdA4_v) (div_nonneg (le_of_lt hAz_pos) (le_of_lt F_he0)) hv_le
      have hd_m := (OMA.R_mo_264127_R1_H2_R1_H4_R1.de4_v_mono de4_v hde4_v) (div_nonneg (le_of_lt hAz_pos) (le_of_lt F_he0)) hv_le
      rw [h1, h2, h3, h4]
      have hbz : 0 ≤ 16 * z / (16 * z + 1) := div_nonneg (by linarith only [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) y_thr, hzL]) (by linarith only [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) y_thr, hzL])
      have hc5 : 0 ≤ 5 / (5 + z) := div_nonneg (by norm_num) (by linarith only [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) y_thr, hzL])
      have hmul1 := mul_le_mul_of_nonneg_left ho_m hc5
      have hmul2 := mul_le_mul_of_nonneg_left (by linarith only [hmul1, hd_m] : 5 / (5 + z) * omdA4_v (5 * ((P_r0 P) : ℝ) / (5 + (P_yhi P)) / ((P_e P) : ℝ)) + de4_v (5 * ((P_r0 P) : ℝ) / (5 + (P_yhi P)) / ((P_e P) : ℝ)) ≤ 5 / (5 + z) * omdA4_v (5 * ((P_r0 P) : ℝ) / (5 + z) / ((P_e P) : ℝ)) + de4_v (5 * ((P_r0 P) : ℝ) / (5 + z) / ((P_e P) : ℝ))) hbz
      linarith only [hmul2]
    have hcw_z := (OMA.R_mo_264127_R1_H2_R1_H4_R1.cwY_mono dRdA hdRdA dRde hdRde cwY hcwY) ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) y_thr) hzL hAz_pos F_he0
    refine le_trans ?_ (le_trans hcw_z hcw_A)
    let r_hi := (5 + (P_y P)) / (5 + (P_yhi P))
    have hA_eq : 5 * ((P_r0 P) : ℝ) / (5 + (P_yhi P)) = r_hi * (P_A0 P) := by
      simp only [r_hi, hP_A0]
      have aux : ∀ (r d1 d2 : ℝ), d1 ≠ 0 → r / d2 = d1 / d2 * (r / d1) := by intros; field_simp
      exact aux (5 * ((P_r0 P) : ℝ)) (5 + (P_y P)) (5 + (P_yhi P)) (by linarith only [F_hy0])
    have hr_lo_le : toR rh_lo ≤ r_hi := by
      rw [hrh_lo_def]; exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fdivLo_sound S hS toR htoR fdivLo hfdivLo) (by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR), show toR 327680 = 5 by norm_num [htoR]]; linarith only [hyL]) (by linarith only [F_hyhi_nn]) (by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR), show toR 327680 = 5 by norm_num [htoR]]; linarith only [hyhiR])
    have hr_le1 : r_hi ≤ 1 := (div_le_one (by linarith only [F_hyhi_nn])).mpr (by linarith only [F_hyhi_ge])
    have hr_pos : 0 < r_hi := div_pos (by linarith only [F_hy0]) (by linarith only [F_hyhi_nn])
    rw [hA_eq]; simp only [hcwY]
    have hW_le : toR W ≤ 5 / (5 + toR y_thr) * (1 - dRdA (r_hi * (P_A0 P)) ((P_e P) : ℝ)) + dRde (r_hi * (P_A0 P)) ((P_e P) : ℝ) := by
      rw [hVTableValid] at hvt; rcases hvt with ⟨ha0, _, _, _, _, _, _, homdL, _, hdeL, _, _, _, _⟩
      have hv_omdL : toR omdAL ≤ omdA4_v (P_v P) := le_trans homdL ((OMA.R_mo_264127_R1_H2_R1_H4_R1.omdA4_v_mono omdA4_v homdA4_v dA4_v hdA4_v) ha0 hva)
      have hv_deL : toR deL ≤ de4_v (P_v P) := le_trans hdeL ((OMA.R_mo_264127_R1_H2_R1_H4_R1.de4_v_mono de4_v hde4_v) ha0 hva)
      have hc5 : toR (c5Lo yhi_hi) ≤ 5 / (5 + toR y_thr) := le_trans ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.c5Lo_le S hS toR htoR fdivLo hfdivLo c5Lo hc5Lo) F_hyhi_nn hyhiR) (div_le_div_of_nonneg_left (by norm_num) (by linarith only [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) y_thr]) (by linarith only [hy_thr_le_y, F_hyhi_ge]))
      have hrh2 : toR rh2 ≤ r_hi ^ 2 := by rw [hrh2_def, sq]; exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulLo_sound S hS toR htoR fmulLo hfmulLo) hr_lo_le hr_lo_le
      have hrh3 : toR rh3 ≤ r_hi ^ 3 := by rw [hrh3_def, show r_hi ^ 3 = r_hi ^ 2 * r_hi by ring]; exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulLo_sound S hS toR htoR fmulLo hfmulLo) hrh2 hr_lo_le
      have homd_sc : r_hi ^ 2 * omdA4_v (P_v P) ≤ 1 - dRdA (r_hi * (P_A0 P)) ((P_e P) : ℝ) := by
        have h1 := (OMA.R_mo_264127_R1_H2_R1_H4_R1.omdA4_eq dRdA hdRdA omdA4_v homdA4_v) (mul_pos hr_pos F_hA0) F_he0; rw [mul_div_assoc, ← hP_v] at h1; rw [h1]; simp only [homdA4_v]; exact OMA.R_mo_264127_R1_H2_R1_H4_R1.omdA4_scale_ge (le_of_lt hr_pos) hr_le1 (le_of_lt F_hv0)
      have hde_sc : r_hi ^ 3 * de4_v (P_v P) ≤ dRde (r_hi * (P_A0 P)) ((P_e P) : ℝ) := by
        have h1 := (OMA.R_mo_264127_R1_H2_R1_H4_R1.de4_eq dRde hdRde de4_v hde4_v) (mul_pos hr_pos F_hA0) F_he0; rw [mul_div_assoc, ← hP_v] at h1; rw [h1]; simp only [hde4_v]; exact OMA.R_mo_264127_R1_H2_R1_H4_R1.de4_scale_ge (le_of_lt hr_pos) hr_le1 (le_of_lt F_hv0)
      have h1 : toR (fmulLo (fmulLo (c5Lo yhi_hi) rh2) omdAL) ≤ 5 / (5 + toR y_thr) * (1 - dRdA (r_hi * (P_A0 P)) ((P_e P) : ℝ)) := by
        have ha := (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulLo_sound S hS toR htoR fmulLo hfmulLo) ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulLo_sound S hS toR htoR fmulLo hfmulLo) hc5 hrh2) hv_omdL
        have hb : 5 / (5 + toR y_thr) * (r_hi ^ 2 * omdA4_v (P_v P)) ≤ 5 / (5 + toR y_thr) * (1 - dRdA (r_hi * (P_A0 P)) ((P_e P) : ℝ)) :=
          mul_le_mul_of_nonneg_left homd_sc (div_nonneg (by norm_num) (by linarith only [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) y_thr]))
        linarith only [ha, hb, show 5 / (5 + toR y_thr) * r_hi ^ 2 * omdA4_v (P_v P) = 5 / (5 + toR y_thr) * (r_hi ^ 2 * omdA4_v (P_v P)) by ring]
      have h2 : toR (fmulLo rh3 deL) ≤ dRde (r_hi * (P_A0 P)) ((P_e P) : ℝ) := le_trans ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulLo_sound S hS toR htoR fmulLo hfmulLo) hrh3 hv_deL) hde_sc
      rw [hW_def, (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR)]; linarith only [h1, h2]
    have h1_c5 : 1 - 5 / (5 + toR y_thr) = toR y_thr / (5 + toR y_thr) := by field_simp [show 5 + toR y_thr ≠ 0 by linarith only [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) y_thr]]; ring
    have hcw_yt : toR y_thr * toR S_cw ≤ 1 - 5 / (5 + toR y_thr) + 16 * toR y_thr / (16 * toR y_thr + 1) * toR W := by
      rw [h1_c5, hScw_def, (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR)]
      have hyt_le_yR : toR y_thr ≤ toR yR := le_trans hy_thr_le_y hyR
      have h1 : toR (fdivLo 65536 (Nat.add 327680 yR)) ≤ 1 / (5 + toR y_thr) :=
        (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fdivLo_sound S hS toR htoR fdivLo hfdivLo) (by norm_num [htoR]) (by linarith only [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) y_thr]) (by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR), show toR 327680 = 5 by norm_num [htoR]]; linarith only [hyt_le_yR])
      have h2 : toR (fdivLo (Nat.mul 16 W) (Nat.add (Nat.mul 16 yR) 65536)) ≤ 16 * toR W / (16 * toR y_thr + 1) :=
        (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fdivLo_sound S hS toR htoR fdivLo hfdivLo) (by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_mul_nat toR htoR)]; push_cast; linarith only []) (by linarith only [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) y_thr])
          (by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR), (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_mul_nat toR htoR), show toR 65536 = 1 by norm_num [htoR]]; push_cast; linarith only [hyt_le_yR])
      have hmul1 := mul_le_mul_of_nonneg_left h1 ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) y_thr)
      have hmul2 := mul_le_mul_of_nonneg_left h2 ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) y_thr)
      have hid : toR y_thr * (toR (fdivLo 65536 (Nat.add 327680 yR)) + toR (fdivLo (Nat.mul 16 W) (Nat.add (Nat.mul 16 yR) 65536))) =
          toR y_thr * toR (fdivLo 65536 (Nat.add 327680 yR)) + toR y_thr * toR (fdivLo (Nat.mul 16 W) (Nat.add (Nat.mul 16 yR) 65536)) := by ring
      linarith only [hid, hmul1, hmul2,
        show toR y_thr * (1 / (5 + toR y_thr)) = toR y_thr / (5 + toR y_thr) by ring,
        show toR y_thr * (16 * toR W / (16 * toR y_thr + 1)) = 16 * toR y_thr / (16 * toR y_thr + 1) * toR W by ring]
    have hW_mul : 16 * toR y_thr / (16 * toR y_thr + 1) * toR W ≤
        16 * toR y_thr / (16 * toR y_thr + 1) * (5 / (5 + toR y_thr) * (1 - dRdA (r_hi * (P_A0 P)) ((P_e P) : ℝ)) + dRde (r_hi * (P_A0 P)) ((P_e P) : ℝ)) :=
      mul_le_mul_of_nonneg_left hW_le (div_nonneg (by linarith only [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) y_thr]) (by linarith only [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) y_thr]))
    have hyt1_ok : toR yt1 ≤ toR y_thr → (P_K P) ≤ toR y_thr * toR S_cw := fun hle => by
      have h1 : toR K_hi / toR S_cw ≤ toR yt1 := by rw [hyt1_def]; exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_le_fdivHi S hS toR htoR fdivHi hfdivHi) K_hi S_cw hScw_pos
      have hScw_r : 0 < toR S_cw := (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_pos toR htoR) hScw_pos
      have h2 := (div_le_iff₀ hScw_r).mp (le_trans h1 hle); linarith only [hK, h2]
    have hkey : (P_K P) ≤ toR y_thr * toR S_cw ∨ toR K_hi ≤ 16 * toR y_thr / (16 * toR y_thr + 1) * toR W := by
      simp only [hcid9_y_thr] at hy_thr_def
      cases hb : ngt W K_hi
      · rw [hb] at hy_thr_def; dsimp only at hy_thr_def
        exact Or.inl (hyt1_ok (by rw [hy_thr_def]))
      · rw [hb] at hy_thr_def; dsimp only at hy_thr_def
        have hWgt : K_hi < W := (ngt_true_b ngt hngt) hb
        rcases le_total yt1 (fdivHi K_hi (Nat.mul 16 (Nat.sub W K_hi))) with hmin | hmin
        · have hy_eq : y_thr = yt1 := by rw [hy_thr_def]; simp only [hnmin]; rw [Nat.ble_eq.mpr hmin]
          exact Or.inl (hyt1_ok (by rw [hy_eq]))
        · have hy_eq : y_thr = fdivHi K_hi (Nat.mul 16 (Nat.sub W K_hi)) := by
            rw [hy_thr_def]; simp only [hnmin]; cases h : Nat.ble yt1 (fdivHi K_hi (Nat.mul 16 (Nat.sub W K_hi)))
            · rfl
            · have := Nat.ble_eq.mp h; exact Nat.le_antisymm this hmin
          have hyt_ge : toR K_hi / (16 * (toR W - toR K_hi)) ≤ toR y_thr := by
            rw [hy_eq]
            have hsub_eq : toR (Nat.mul 16 (Nat.sub W K_hi)) = 16 * (toR W - toR K_hi) := by
              rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_mul_nat toR htoR), (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) (le_of_lt hWgt)]; push_cast; ring
            rw [← hsub_eq]; exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_le_fdivHi S hS toR htoR fdivHi hfdivHi) K_hi _ (nat_mul16_sub_pos_b hWgt)
          have hWK_pos : 0 < toR W - toR K_hi := by simp only [htoR]; have : (K_hi : ℝ) < (W : ℝ) := Nat.cast_lt.mpr hWgt; linarith only [this]
          have h16 := (div_le_iff₀ (by linarith only [hWK_pos] : 0 < 16 * (toR W - toR K_hi))).mp hyt_ge
          refine Or.inr ?_
          rw [mul_comm, ← mul_div_assoc, le_div_iff₀ (by linarith only [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) y_thr])]
          have hid : toR K_hi * (16 * toR y_thr + 1) - toR W * (16 * toR y_thr) = toR K_hi - toR y_thr * (16 * (toR W - toR K_hi)) := by ring
          linarith only [h16, hid]
    rcases hkey with h1 | h2
    · linarith only [h1, hcw_yt, hW_mul]
    · have hc5_nn : 0 ≤ 1 - 5 / (5 + toR y_thr) := by rw [h1_c5]; exact div_nonneg ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) _) (by linarith only [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) y_thr])
      linarith only [hK, h2, hc5_nn, hW_mul]
  have hgy_cond :
      let g_y : ℝ := (P_A0 P) * (1 - (16 * (P_yhi P) / (16 * (P_yhi P) + 1)) * (1 - dRdA (P_A0 P) ((P_e P) : ℝ))) / (5 + (P_yhi P)) +
        16 * ((P_A0 P) - srR (P_A0 P) ((P_e P) : ℝ)) / ((16 * (P_y P) + 1) * (16 * (P_yhi P) + 1))
      g_y * ((1 - (P_y P)) / (P_b1 P)) ≤ (toR cK - 1) * (P_Ly P) * ((P_y P) - toR y_thr) := by
    intro g_y
    have hgy_A0 : g_y / (P_A0 P) ≤ (P_Ly P) / (P_A0 P) := by
      have homd := (OMA.R_mo_264127_R1_H2_R1_H4_R1.omdA4_eq dRdA hdRdA omdA4_v homdA4_v) F_hA0 F_he0; rw [← hP_v] at homd
      have hom := (OMA.R_mo_264127_R1_H2_R1_H4_R1.om4_eq srR hsrR om4_v hom4_v) F_hA0 F_he0; rw [← hP_v] at hom
      have hR : (P_A0 P) - srR (P_A0 P) ((P_e P) : ℝ) = (P_A0 P) * om4_v (P_v P) := by rw [mul_comm]; exact (div_eq_iff (ne_of_gt F_hA0)).mp hom
      have hgy_rw : g_y / (P_A0 P) = (1 - (16 * (P_yhi P) / (16 * (P_yhi P) + 1)) * omdA4_v (P_v P)) / (5 + (P_yhi P)) +
          16 * om4_v (P_v P) / ((16 * (P_y P) + 1) * (16 * (P_yhi P) + 1)) := by
        dsimp only [g_y]; rw [homd, hR]
        have aux : ∀ (A n1 d1 om d2 : ℝ), A ≠ 0 → (A * n1 / d1 + 16 * (A * om) / d2) / A = n1 / d1 + 16 * om / d2 := by
          intro A n1 d1 om d2 hA; rw [add_div, mul_div_assoc, mul_div_cancel_left₀ _ hA]; congr 1
          rw [← mul_assoc 16 A om, mul_comm 16 A, mul_assoc A 16 om, mul_div_assoc A (16 * om) d2, mul_div_cancel_left₀ _ hA]
        exact aux (P_A0 P) _ _ _ _ (ne_of_gt F_hA0)
      have hLy_rw : (P_Ly P) / (P_A0 P) = (1 - (16 * (P_ylo P) / (16 * (P_ylo P) + 1)) * omdA4_v (P_v P)) / (5 + (P_ylo P)) +
          16 * om4_v (P_v P) / ((16 * (P_y P) + 1) * (16 * (P_ylo P) + 1)) := by
        simp only [hP_Ly]; rw [homd, hR]
        have aux : ∀ (A n1 d1 om d2 : ℝ), A ≠ 0 → (A * n1 / d1 + 16 * (A * om) / d2) / A = n1 / d1 + 16 * om / d2 := by
          intro A n1 d1 om d2 hA; rw [add_div, mul_div_assoc, mul_div_cancel_left₀ _ hA]; congr 1
          rw [← mul_assoc 16 A om, mul_comm 16 A, mul_assoc A 16 om, mul_div_assoc A (16 * om) d2, mul_div_cancel_left₀ _ hA]
        exact aux (P_A0 P) _ _ _ _ (ne_of_gt F_hA0)
      rw [hgy_rw, hLy_rw]
      have hβ_le : 16 * (P_ylo P) / (16 * (P_ylo P) + 1) ≤ 16 * (P_yhi P) / (16 * (P_yhi P) + 1) := by
        rw [div_le_div_iff₀ (by linarith only [F_hylo0]) (by linarith only [F_hyhi_nn])]; nlinarith only [F_hylo_le, F_hyhi_ge]
      have hnum_le : 1 - 16 * (P_yhi P) / (16 * (P_yhi P) + 1) * omdA4_v (P_v P) ≤ 1 - 16 * (P_ylo P) / (16 * (P_ylo P) + 1) * omdA4_v (P_v P) := by
        nlinarith only [hβ_le, F_homd_nn]
      have hnum_nn : 0 ≤ 1 - 16 * (P_yhi P) / (16 * (P_yhi P) + 1) * omdA4_v (P_v P) := by
        have hb1 : 16 * (P_yhi P) / (16 * (P_yhi P) + 1) ≤ 1 := by rw [div_le_one (by linarith only [F_hyhi_nn])]; linarith only [F_hyhi_nn]
        have ho1 : omdA4_v (P_v P) ≤ 1 := by simp only [homdA4_v]; rw [div_le_one (pow_pos (by linarith only [F_hv0]) 4)]; nlinarith only [F_hv0, sq_nonneg (P_v P)]
        have hb0 : 0 ≤ 16 * (P_yhi P) / (16 * (P_yhi P) + 1) := div_nonneg (by linarith only [F_hyhi_nn]) (by linarith only [F_hyhi_nn])
        nlinarith only [hb0, hb1, F_homd_nn, ho1]
      have h1 : (1 - 16 * (P_yhi P) / (16 * (P_yhi P) + 1) * omdA4_v (P_v P)) / (5 + (P_yhi P)) ≤
          (1 - 16 * (P_ylo P) / (16 * (P_ylo P) + 1) * omdA4_v (P_v P)) / (5 + (P_ylo P)) :=
        le_trans (div_le_div_of_nonneg_left hnum_nn (by linarith only [F_hylo0]) (by linarith only [F_hylo_le, F_hyhi_ge])) (div_le_div_of_nonneg_right hnum_le (by linarith only [F_hylo0]))
      have h2 := div_le_div_of_nonneg_left (by linarith only [F_hom_nn] : 0 ≤ 16 * om4_v (P_v P)) (by have := F_hy0; have := F_hylo0; positivity) (by nlinarith only [F_hy0, F_hylo_le, F_hyhi_ge] : (16 * (P_y P) + 1) * (16 * (P_ylo P) + 1) ≤ (16 * (P_y P) + 1) * (16 * (P_yhi P) + 1))
      linarith only [h1, h2]
    have hgr_ge : g_y ≤ toR gr * (P_Ly P) := by
      rw [hVTableValid] at hvt; rcases hvt with ⟨ha0, _, _, _, _, homL, homR, homdL, homdR, _, _, _, _, _⟩
      have hv_omL : toR omL ≤ om4_v (P_v P) := le_trans homL ((OMA.R_mo_264127_R1_H2_R1_H4_R1.om4_v_mono om4_v hom4_v) ha0 hva)
      have hv_omR : om4_v (P_v P) ≤ toR omR := le_trans ((OMA.R_mo_264127_R1_H2_R1_H4_R1.om4_v_mono om4_v hom4_v) (le_trans ha0 hva) hvb) homR
      have hv_omdL : toR omdAL ≤ omdA4_v (P_v P) := le_trans homdL ((OMA.R_mo_264127_R1_H2_R1_H4_R1.omdA4_v_mono omdA4_v homdA4_v dA4_v hdA4_v) ha0 hva)
      have hv_omdR : omdA4_v (P_v P) ≤ toR omdAR := le_trans ((OMA.R_mo_264127_R1_H2_R1_H4_R1.omdA4_v_mono omdA4_v homdA4_v dA4_v hdA4_v) (le_trans ha0 hva) hvb) homdR
      have hgy_ub : g_y / (P_A0 P) ≤ toR gy_hi := by
        have homd := (OMA.R_mo_264127_R1_H2_R1_H4_R1.omdA4_eq dRdA hdRdA omdA4_v homdA4_v) F_hA0 F_he0; rw [← hP_v] at homd; have hom := (OMA.R_mo_264127_R1_H2_R1_H4_R1.om4_eq srR hsrR om4_v hom4_v) F_hA0 F_he0; rw [← hP_v] at hom
        have hR : (P_A0 P) - srR (P_A0 P) ((P_e P) : ℝ) = (P_A0 P) * om4_v (P_v P) := by rw [mul_comm]; exact (div_eq_iff (ne_of_gt F_hA0)).mp hom
        have hgy_rw : g_y / (P_A0 P) = (1 - (16 * (P_yhi P) / (16 * (P_yhi P) + 1)) * omdA4_v (P_v P)) / (5 + (P_yhi P)) +
            16 * om4_v (P_v P) / ((16 * (P_y P) + 1) * (16 * (P_yhi P) + 1)) := by
          dsimp only [g_y]; rw [homd, hR]
          have aux : ∀ (A n1 d1 om d2 : ℝ), A ≠ 0 → (A * n1 / d1 + 16 * (A * om) / d2) / A = n1 / d1 + 16 * om / d2 := by
            intro A n1 d1 om d2 hA; rw [add_div, mul_div_assoc, mul_div_cancel_left₀ _ hA]; congr 1
            rw [← mul_assoc 16 A om, mul_comm 16 A, mul_assoc A 16 om, mul_div_assoc A (16 * om) d2, mul_div_cancel_left₀ _ hA]
          exact aux (P_A0 P) _ _ _ _ (ne_of_gt F_hA0)
        rw [hgy_rw, hgy_hi_def, (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR)]
        have h1 : (1 - (16 * (P_yhi P) / (16 * (P_yhi P) + 1)) * omdA4_v (P_v P)) / (5 + (P_yhi P)) ≤
            toR (fdivHi (Nat.sub 65536 (fmulLo (betaLo yhi_lo) omdAL)) (Nat.add 327680 yhi_lo)) := by
          have hnum_nn : 0 ≤ 1 - 16 * (P_yhi P) / (16 * (P_yhi P) + 1) * omdA4_v (P_v P) := by
            have hb1 : 16 * (P_yhi P) / (16 * (P_yhi P) + 1) ≤ 1 := by rw [div_le_one (by linarith only [F_hyhi_nn])]; linarith only [F_hyhi_nn]
            have ho1 : omdA4_v (P_v P) ≤ 1 := by simp only [homdA4_v]; rw [div_le_one (pow_pos (by linarith only [F_hv0]) 4)]; nlinarith only [F_hv0, sq_nonneg (P_v P)]
            have hb0 : 0 ≤ 16 * (P_yhi P) / (16 * (P_yhi P) + 1) := div_nonneg (by linarith only [F_hyhi_nn]) (by linarith only [F_hyhi_nn])
            nlinarith only [hb0, hb1, F_homd_nn, ho1]
          refine (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fdivHi_sound S hS toR htoR fdivHi hfdivHi) hnum_nn ?_ (by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR), show toR 327680 = 5 by norm_num [htoR]]; linarith only [hyhiL]) (nat_add_pos_327680_b yhi_lo)
          rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq_max toR htoR), show toR 65536 = 1 by norm_num [htoR]]
          exact le_trans (by linarith only [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulLo_sound S hS toR htoR fmulLo hfmulLo) ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.betaLo_le S hS toR htoR fdivLo hfdivLo betaLo hbetaLo) hyhiL) hv_omdL]) (le_max_right _ _)
        have h2 : 16 * om4_v (P_v P) / ((16 * (P_y P) + 1) * (16 * (P_yhi P) + 1)) ≤
            toR (fdivHi (Nat.mul 16 omR) (fmulLo (Nat.add (Nat.mul 16 yL) 65536) (Nat.add (Nat.mul 16 yhi_lo) 65536))) := by
          have hd_pos : 0 < fmulLo (Nat.add (Nat.mul 16 yL) 65536) (Nat.add (Nat.mul 16 yhi_lo) 65536) := by
            simp only [hfmulLo, hS]; change 0 < (16 * yL + 65536) * (16 * yhi_lo + 65536) / 65536
            exact Nat.div_pos (Nat.le_trans (by norm_num : 65536 ≤ 65536 * 65536) (Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.le_add_left _ _))) (by norm_num)
          refine (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fdivHi_sound S hS toR htoR fdivHi hfdivHi) (by linarith only [F_hom_nn]) (by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_mul_nat toR htoR)]; push_cast; linarith only [hv_omR]) ?_ hd_pos
          exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulLo_sound S hS toR htoR fmulLo hfmulLo)
            (by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR), (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_mul_nat toR htoR), show toR 65536 = 1 by norm_num [htoR]]; push_cast; linarith only [hyL])
            (by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR), (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_mul_nat toR htoR), show toR 65536 = 1 by norm_num [htoR]]; push_cast; linarith only [hyhiL])
        linarith only [h1, h2]
      have hylo_hi_ge : (P_ylo P) ≤ toR ylo_hi := by
        rw [hylo_hi_def]; simp only [hcid9_ylo_hi]
        cases hb : Nat.ble yR wL
        · rw [hP_ylo]; refine max_le ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) _) ?_
          have hlt : wL < yR := nat_lt_of_ble_false_b hb
          rcases le_total (P_y P) (P_w P) with hyw | hyw
          · exact le_trans (div_nonpos_of_nonpos_of_nonneg (by linarith only [hyw]) (le_of_lt F_h1w)) ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) _)
          · exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fdivHi_sound S hS toR htoR fdivHi hfdivHi) (by linarith only [hyw]) (by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) (le_of_lt hlt)]; linarith only [hyR, hwL]) (by rw [h1wR_eq]; linarith only [hwR]) (nat_sub_pos_65536_b hwR_lt)
        · rw [hP_ylo, (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_zero toR htoR)]
          have hle : yR ≤ wL := Nat.ble_eq.mp hb
          have hyw : (P_y P) ≤ (P_w P) := le_trans hyR (le_trans ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_mono toR htoR) hle) hwL)
          exact max_le (le_refl 0) (div_nonpos_of_nonpos_of_nonneg (by linarith only [hyw]) (le_of_lt F_h1w))
      have hLy_lb : toR Ly_lo ≤ (P_Ly P) / (P_A0 P) := by
        have homd := (OMA.R_mo_264127_R1_H2_R1_H4_R1.omdA4_eq dRdA hdRdA omdA4_v homdA4_v) F_hA0 F_he0; rw [← hP_v] at homd; have hom := (OMA.R_mo_264127_R1_H2_R1_H4_R1.om4_eq srR hsrR om4_v hom4_v) F_hA0 F_he0; rw [← hP_v] at hom
        have hR : (P_A0 P) - srR (P_A0 P) ((P_e P) : ℝ) = (P_A0 P) * om4_v (P_v P) := by rw [mul_comm]; exact (div_eq_iff (ne_of_gt F_hA0)).mp hom
        have hLy_rw : (P_Ly P) / (P_A0 P) = (1 - (16 * (P_ylo P) / (16 * (P_ylo P) + 1)) * omdA4_v (P_v P)) / (5 + (P_ylo P)) +
            16 * om4_v (P_v P) / ((16 * (P_y P) + 1) * (16 * (P_ylo P) + 1)) := by
          simp only [hP_Ly]; rw [homd, hR]
          have aux : ∀ (A n1 d1 om d2 : ℝ), A ≠ 0 → (A * n1 / d1 + 16 * (A * om) / d2) / A = n1 / d1 + 16 * om / d2 := by
            intro A n1 d1 om d2 hA; rw [add_div, mul_div_assoc, mul_div_cancel_left₀ _ hA]; congr 1
            rw [← mul_assoc 16 A om, mul_comm 16 A, mul_assoc A 16 om, mul_div_assoc A (16 * om) d2, mul_div_cancel_left₀ _ hA]
          exact aux (P_A0 P) _ _ _ _ (ne_of_gt F_hA0)
        rw [hLy_rw, hLy_lo_def, (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR)]
        have h1 : toR (fdivLo (Nat.sub 65536 (fmulHi (betaHi ylo_hi) omdAR)) (Nat.add 327680 ylo_hi)) ≤
            (1 - (16 * (P_ylo P) / (16 * (P_ylo P) + 1)) * omdA4_v (P_v P)) / (5 + (P_ylo P)) := by
          refine (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fdivLo_sound S hS toR htoR fdivLo hfdivLo) ?_ (by linarith only [F_hylo0]) (by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR), show toR 327680 = 5 by norm_num [htoR]]; linarith only [hylo_hi_ge])
          rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq_max toR htoR), show toR 65536 = 1 by norm_num [htoR]]
          have hbm : (16 * (P_ylo P) / (16 * (P_ylo P) + 1)) * omdA4_v (P_v P) ≤ toR (fmulHi (betaHi ylo_hi) omdAR) :=
            (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulHi_sound S hS toR htoR fmulHi hfmulHi) (by have := F_hylo0; positivity) ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.le_betaHi S hS toR htoR fdivHi hfdivHi betaHi hbetaHi) F_hylo0 hylo_hi_ge) F_homd_nn hv_omdR
          have hnn : 0 ≤ 1 - (16 * (P_ylo P) / (16 * (P_ylo P) + 1)) * omdA4_v (P_v P) := by
            have hb1 : 16 * (P_ylo P) / (16 * (P_ylo P) + 1) ≤ 1 := by rw [div_le_one (by linarith only [F_hylo0])]; linarith only [F_hylo0]
            have ho1 : omdA4_v (P_v P) ≤ 1 := by simp only [homdA4_v]; rw [div_le_one (pow_pos (by linarith only [F_hv0]) 4)]; nlinarith only [F_hv0, sq_nonneg (P_v P)]
            have hb0 : 0 ≤ 16 * (P_ylo P) / (16 * (P_ylo P) + 1) := div_nonneg (by linarith only [F_hylo0]) (by linarith only [F_hylo0])
            nlinarith only [hb0, hb1, F_homd_nn, ho1]
          exact max_le hnn (by linarith only [hbm])
        have h2 : toR (fdivLo (Nat.mul 16 omL) (fmulHi (Nat.add (Nat.mul 16 yR) 65536) (Nat.add (Nat.mul 16 ylo_hi) 65536))) ≤
            16 * om4_v (P_v P) / ((16 * (P_y P) + 1) * (16 * (P_ylo P) + 1)) := by
          refine (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fdivLo_sound S hS toR htoR fdivLo hfdivLo) (by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_mul_nat toR htoR)]; push_cast; linarith only [hv_omL]) (by have := F_hy0; have := F_hylo0; positivity) ?_
          exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulHi_sound S hS toR htoR fmulHi hfmulHi) (by linarith only [F_hy0])
            (by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR), (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_mul_nat toR htoR), show toR 65536 = 1 by norm_num [htoR]]; push_cast; linarith only [hyR])
            (by linarith only [F_hylo0])
            (by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR), (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_mul_nat toR htoR), show toR 65536 = 1 by norm_num [htoR]]; push_cast; linarith only [hylo_hi_ge])
        linarith only [h1, h2]
      rw [hgr_def]; simp only [hcid9_gr]
      cases hlo : Ly_lo with
      | zero => change g_y ≤ toR 65536 * (P_Ly P); rw [show toR 65536 = 1 by norm_num [htoR], one_mul]; exact (div_le_div_iff_of_pos_right F_hA0).mp hgy_A0
      | succ lpred =>
        change g_y ≤ toR (nmin 65536 (fdivHi gy_hi (Nat.succ lpred))) * (P_Ly P)
        rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nmin toR htoR nmin hnmin), show toR 65536 = 1 by norm_num [htoR]]
        rcases le_total 1 (toR (fdivHi gy_hi (Nat.succ lpred))) with hmin | hmin
        · rw [min_eq_left hmin, one_mul]; exact (div_le_div_iff_of_pos_right F_hA0).mp hgy_A0
        · rw [min_eq_right hmin]
          rw [hlo] at hLy_lb
          have hLpos : 0 < toR (Nat.succ lpred) := (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_pos toR htoR) (Nat.succ_pos lpred)
          have hdiv : g_y / (P_A0 P) / ((P_Ly P) / (P_A0 P)) ≤ toR (fdivHi gy_hi (Nat.succ lpred)) :=
            le_trans (div_le_div₀ ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) _) hgy_ub hLpos hLy_lb) ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_le_fdivHi S hS toR htoR fdivHi hfdivHi) _ _ (Nat.succ_pos lpred))
          have hLy_pos : 0 < (P_Ly P) := (div_pos_iff_of_pos_right F_hA0).mp (lt_of_lt_of_le hLpos hLy_lb)
          have hrat : g_y / (P_Ly P) = (g_y / (P_A0 P)) / ((P_Ly P) / (P_A0 P)) := (div_div_div_cancel_right₀ (ne_of_gt F_hA0) g_y (P_Ly P)).symm
          rw [← hrat] at hdiv; exact (div_le_iff₀ hLy_pos).mp hdiv
    have h1b1 : 1 / (P_b1 P) ≤ toR r_w_hi := by
      have : 1 / (P_b1 P) = (P_w P) / (1 - (P_w P)) := by
        rw [F_hb1_w]; simp only [hP_w]
        have aux : ∀ (b : ℝ), b ≠ 0 → 1 - 1 / b ≠ 0 → 1 / (b * (1 - 1 / b)) = (1 / b) / (1 - 1 / b) := by intros; field_simp
        exact aux (P_b P) (ne_of_gt F_hb0) (by rw [← hP_w]; exact ne_of_gt F_h1w)
      rw [this, hr_w_hi_def]; exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fdivHi_sound S hS toR htoR fdivHi hfdivHi) (le_of_lt F_hw0) hwR (by rw [h1wR_eq]; linarith only [hwR]) (nat_sub_pos_65536_b hwR_lt)
    have hgap_pos : 0 < y_gap := by rw [hy_gap_def]; exact Nat.sub_pos_of_lt hy_thr_lt
    have hgap_le : toR y_gap ≤ (P_y P) - toR y_thr := by rw [hy_gap_def, (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) (le_of_lt hy_thr_lt)]; linarith only [hyL]
    have hcKm1 : toR gr * ((1 - (P_y P)) / (P_b1 P)) / ((P_y P) - toR y_thr) ≤ toR cK - 1 := by
      have h1 : toR (Nat.add 65536 (fdivHi (fmulHi gr (fmulHi r_w_hi (Nat.sub 65536 yL))) y_gap)) ≤ toR cK := by
        rw [hcK_def, (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nmax toR htoR nmax hnmax)]; exact le_max_right _ _
      rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR), show toR 65536 = 1 by norm_num [htoR]] at h1
      have h2 : toR gr * ((1 - (P_y P)) / (P_b1 P)) / ((P_y P) - toR y_thr) ≤ toR (fdivHi (fmulHi gr (fmulHi r_w_hi (Nat.sub 65536 yL))) y_gap) := by
        refine (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fdivHi_sound S hS toR htoR fdivHi hfdivHi) (mul_nonneg ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) gr) (div_nonneg (sub_nonneg.mpr F_hy1) (le_of_lt F_hb10))) ?_ hgap_le hgap_pos
        refine (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulHi_sound S hS toR htoR fmulHi hfmulHi) ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) gr) (le_refl _) (div_nonneg (sub_nonneg.mpr F_hy1) (le_of_lt F_hb10)) ?_
        have : (1 - (P_y P)) / (P_b1 P) = (1 / (P_b1 P)) * (1 - (P_y P)) := by ring
        rw [this]; exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulHi_sound S hS toR htoR fmulHi hfmulHi) (div_nonneg (by norm_num) (le_of_lt F_hb10)) h1b1 (sub_nonneg.mpr F_hy1) (by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) hyL_le, show toR 65536 = 1 by norm_num [htoR]]; linarith only [hyL])
      linarith only [h1, h2]
    have hgap_r : 0 < (P_y P) - toR y_thr := lt_of_lt_of_le ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_pos toR htoR) hgap_pos) hgap_le
    have h3 := (div_le_iff₀ hgap_r).mp hcKm1
    have h4 := mul_le_mul_of_nonneg_right hgr_ge (div_nonneg (sub_nonneg.mpr F_hy1) (le_of_lt F_hb10))
    have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg F_hLy0 (le_of_lt F_hA0))
    have hLy_eq : (P_Ly P) / (P_A0 P) * (P_A0 P) = (P_Ly P) := div_mul_cancel₀ _ (ne_of_gt F_hA0)
    rw [hLy_eq] at h5
    linarith only [h4, h5,
      show toR gr * (P_Ly P) * ((1 - (P_y P)) / (P_b1 P)) = (P_Ly P) * (toR gr * ((1 - (P_y P)) / (P_b1 P))) by ring,
      show (P_Ly P) * ((toR cK - 1) * ((P_y P) - toR y_thr)) = (toR cK - 1) * (P_Ly P) * ((P_y P) - toR y_thr) by ring]
  have hval := (OMA.R_mo_264127_R1_H2_R1_H4_R1.validAlpha_of_a3_small_y_H4 srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef thDef hthDef cwY hcwY ValidAlpha hValidAlpha) (P_d P) (P_m P) (P_r1 P) (P_r0 P) (P_e P) (P_hd P) (P_hmd P) (P_hr1 P) (P_hr0 P) (P_he P) (P_hr1e P) (P_hH4 P)
    (toR cK) (toR y_thr) hcK_ge2 ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) y_thr) (by simpa only [← hP_b, ← hP_D, ← hP_y] using hy_thr_le_y) (by simpa only [← hP_b, ← hP_D, ← hP_y, ← hP_b1, ← hP_w, ← hP_ylo, ← hP_A0, ← hP_Ly, ← hP_K] using hcKK_lt2) (by simpa only [← hP_b, ← hP_D, ← hP_y, ← hP_b1, ← hP_w, ← hP_ylo, ← hP_yhi, ← hP_A0, ← hP_Ly, ← hP_K] using hcw_ge) (by simpa only [← hP_b, ← hP_D, ← hP_y, ← hP_b1, ← hP_w, ← hP_ylo, ← hP_yhi, ← hP_A0, ← hP_Ly, ← hP_K] using hgy_cond)
  let g_y : ℝ := (P_A0 P) * (1 - (16 * (P_yhi P) / (16 * (P_yhi P) + 1)) * (1 - dRdA (P_A0 P) ((P_e P) : ℝ))) / (5 + (P_yhi P)) +
    16 * ((P_A0 P) - srR (P_A0 P) ((P_e P) : ℝ)) / ((16 * (P_y P) + 1) * (16 * (P_yhi P) + 1))
  let lead3 := 2 * (P_H0 P) - (P_b P) * g_y * ((1 - (P_y P)) / (P_b1 P))
  have hlead_eq : lead3 = 2 * (P_H0 P) - (P_A0 P) * ((P_b P) * (g_y / (P_A0 P)) * ((1 - (P_y P)) / (P_b1 P))) := by
    dsimp only [lead3]; congr 1
    have aux : ∀ (A b g x : ℝ), A ≠ 0 → b * g * x = A * (b * (g / A) * x) := by intros; field_simp
    exact aux (P_A0 P) (P_b P) g_y ((1 - (P_y P)) / (P_b1 P)) (ne_of_gt F_hA0)
  have hk_le : (toR cK * ((P_Ly P) / (P_A0 P))) ^ 2 * (P_q P) / (4 * (2 - toR cK * (P_K P)) * (1 - (P_w P)) ^ 2 * (1 - (P_p P))) ≤ toR K3s_fac := by
    rw [hK3s_fac_def]; refine (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fdivHi_sound S hS toR htoR fdivHi hfdivHi) (by have := F_hq0; positivity) ?_ ?_ hden_pos
    · have hcKL : toR cK * ((P_Ly P) / (P_A0 P)) ≤ toR cKLy := by rw [hcKLy_def]; exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulHi_sound S hS toR htoR fmulHi hfmulHi) ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) cK) (le_refl _) F_hLy0 hLy
      have hsq : (toR cK * ((P_Ly P) / (P_A0 P))) ^ 2 ≤ toR (fmulHi cKLy cKLy) := by
        rw [sq]; exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulHi_sound S hS toR htoR fmulHi hfmulHi) (mul_nonneg ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) cK) F_hLy0) hcKL (mul_nonneg ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) cK) F_hLy0) hcKL
      exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulHi_sound S hS toR htoR fmulHi hfmulHi) (sq_nonneg _) hsq (le_of_lt F_hq0) hqR
    · rw [hden_K3s_def]
      have hc1 : toR (Nat.mul 4 (Nat.sub 131072 cKK)) ≤ 4 * (2 - toR cK * (P_K P)) := by
        have hle : cKK ≤ 131072 := le_of_lt hcKK_lt
        rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_mul_nat toR htoR), (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) hle, show toR 131072 = 2 by norm_num [htoR]]; push_cast
        have hck : toR cK * (P_K P) ≤ toR cKK := by rw [hcKK_def]; exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulHi_sound S hS toR htoR fmulHi hfmulHi) ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) cK) (le_refl _) F_hK0 hK
        linarith only [hck]
      have hw2 : toR (fmulLo (Nat.sub 65536 wR) (Nat.sub 65536 wR)) ≤ (1 - (P_w P)) ^ 2 := by
        rw [sq]; exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulLo_sound S hS toR htoR fmulLo hfmulLo) (by rw [h1wR_eq]; linarith only [hwR]) (by rw [h1wR_eq]; linarith only [hwR])
      have hwp : toR (fmulLo (fmulLo (Nat.sub 65536 wR) (Nat.sub 65536 wR)) (Nat.sub 65536 pR)) ≤ (1 - (P_w P)) ^ 2 * (1 - (P_p P)) :=
        (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulLo_sound S hS toR htoR fmulLo hfmulLo) hw2 (by rw [h1pR_eq]; linarith only [hpR])
      have hfm := (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulLo_sound S hS toR htoR fmulLo hfmulLo) hc1 hwp
      linarith only [hfm, show 4 * (2 - toR cK * (P_K P)) * ((1 - (P_w P)) ^ 2 * (1 - (P_p P))) = 4 * (2 - toR cK * (P_K P)) * (1 - (P_w P)) ^ 2 * (1 - (P_p P)) by ring]
  have hg_le : toR g_c0 + toR g_om * om4_v (P_v P) - toR g_omdA * omdA4_v (P_v P) ≤ (P_b P) * (g_y / (P_A0 P)) * ((1 - (P_y P)) / (P_b1 P)) := by
    rw [hg_c0_def, hg_om_def, hg_omdA_def, hfac_g_def]
    exact (hgy_lower_H4 srR hsrR dRdA hdRdA srHY om4_v hom4_v omdA4_v homdA4_v S hS toR htoR fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi H4Prm P_r1 P_r0 P_e P_b P_b1 P_b2 P_D P_dm1 P_p P_w P_y P_A0 P_v hP_v P_H0 P_H0A P_β0 P_aD P_q P_ylo P_yhi P_Ly P_K H4Facts hH4Facts) P F hwR_lt hyL_le hyR_le hwL_le hwL hwR hyL hyR hyhiL hyhiR hbhiR
  rw [hCandPairOk]; refine ⟨(lead3 * (((P_r1 P) : ℝ) / (P_b P)) + (P_b P) * (((((P_r1 P) : ℝ) / (P_b P)) * (toR cK * (P_K P))) ^ 2 / (4 * (2 - toR cK * (P_K P))))) / ((P_b1 P) * (P_b2 P)),
    ?_, fun θ hθ0 hθ1 haD_θ => ?_⟩
  · dsimp only [lead3, g_y]; rw [F_hH0_eq]; simpa only [← hP_b, ← hP_D, ← hP_y, ← hP_b1, ← hP_b2, ← hP_w, ← hP_ylo, ← hP_yhi, ← hP_A0, ← hP_Ly, ← hP_K] using hval
  · rw [div_mul_cancel₀ _ (ne_of_gt (mul_pos F_hb10 F_hb20)), hlead_eq]
    exact (hlq_base_H4 srHY om4_v omdA4_v de4_v S hS toR htoR fmulLo hfmulLo fmulHi hfmulHi Cand Cand_mk H4Prm P_r1 P_r0 P_e P_b P_b1 P_b2 P_D P_dm1 P_p P_w P_y P_A0 P_v P_H0 P_H0A hP_H0A P_β0 P_aD P_q hP_q P_ylo P_yhi P_Ly P_K CandEval hCandEval fCand hfCand mkCand hmkCand H4Facts hH4Facts nzMulLo hnzMulLo nzMulHi hnzMulHi mkLqCand hmkLqCand) P F g_c0 g_om g_omdA K3s_fac ((P_b P) * (g_y / (P_A0 P)) * ((1 - (P_y P)) / (P_b1 P))) (toR cK) ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) cK) hcKK_lt2 hg_le hk_le θ hθ0 hθ1 haD_θ
end
section
include nmin nmax band bor nlt ngt fmulLo fmulHi fdivLo fdivHi betaLo betaHi c5Lo VRow VTable VTable_mk SecBox SecBox_s0 CandBox CandBox_none CandBox_lq sbBranch hsbBranch_elim fCB hfCB mkCBlq hmkCBlq mkCBq7 mkCBa1 mkM0t prepSecBox prepCandBox hprepCandBox
lemma prepCandBox_cid58_extract
    {vL vR omL omR omdAL omdAR deL deR dAL dAR : Nat} {rows : List VRow}
    {b_exact cid wL wR pL pR yL yR ylo_lo yhi_lo yhi_hi bhi_hi H0A_lo qR Ly_hi K_hi : Nat}
    {cb : CandBox}
    (hc3 : Nat.ble cid 3 = false) (hc4 : Nat.beq cid 4 = false) (hc8 : Nat.ble cid 8 = true)
    (hcb : prepCandBox (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows)
      b_exact cid wL wR pL pR yL yR ylo_lo yhi_lo yhi_hi bhi_hi H0A_lo qR Ly_hi K_hi = cb)
    (hne : cb ≠ CandBox_none) :
    let den_K := fmulLo (Nat.mul 4 (Nat.sub 131072 K_hi)) (fmulLo (fmulLo (Nat.sub 65536 wR) (Nat.sub 65536 wR)) (Nat.sub 65536 pR))
    let K_fac := fdivHi (fmulHi (fmulHi Ly_hi Ly_hi) qR) den_K
    nlt K_hi 131072 = true ∧ 0 < den_K ∧
    cb = CandBox_lq 0 0 0 K_fac (prepSecBox (Nat.sub cid 5) (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows) ylo_lo 65536 0) := by
  intro den_K K_fac
  rw [hprepCandBox] at hcb
  rw [hc3, hc4, hc8] at hcb
  dsimp (config := { zeta := false, zetaHave := false, zetaDelta := false }) only [] at hcb
  obtain ⟨hlt2, hcb⟩ := (cand_bool_step CandBox CandBox_none) _ _ hne hcb
  obtain ⟨hden_pos, hcb⟩ := (cand_nat_step CandBox CandBox_none) _ _ hne hcb
  have hcb := (cand_sb_step SecBox CandBox CandBox_none sbBranch hsbBranch_elim) _ _ hne hcb
  rw [(mkCBlq_eq_b SecBox CandBox CandBox_lq fCB hfCB mkCBlq hmkCBlq)] at hcb
  exact ⟨hlt2, hden_pos, hcb.symm⟩
end
section
include srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef thDef hthDef cwY hcwY ValidAlpha hValidAlpha om4_v omdA4_v homdA4_v de4_v hde4_v dA4_v hdA4_v S hS toR htoR nmin hnmin band hband bor nlt hnlt ngt fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi betaLo hbetaLo c5Lo hc5Lo c5Hi hc5Hi VRow VRow_r0 VRow_r1 VRow_r2 VRow_r3 VRow_r4 VRow_r5 VRow_r6 VTable VTable_mk Cand Cand_mk SecBox SecBox_none SecBox_s0 SecBox_p1 SecBox_p2 SecBox_lc4 CandBox CandBox_lq OCandPair OCandPair_none OCandPair_some hOCandPair_ne hOCandPair_inj H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_b1 hP_b1 P_b2 hP_b2 P_D hP_D P_dm1 hP_dm1 P_p P_w hP_w P_y hP_y P_A0 hP_A0 P_v hP_v P_H0 P_H0A hP_H0A P_β0 P_aD P_q hP_q P_ylo hP_ylo P_yhi P_Ly hP_Ly P_K hP_K VTableValid hVTableValid CandEval hCandEval CandPairOk hCandPairOk fCand hfCand fSB hfSB mkCand hmkCand mkSBp1 hmkSBp1 mkSBp2 hmkSBp2 mkSBlc4 hmkSBlc4 mkPairWith hmkPairWith applySecBox happlySecBox_none happlySecBox_s0 happlySecBox_p1 happlySecBox_p2 happlySecBox_lc4 applyCandBox happlyCandBox_lq prepSecBox hprepSecBox H4Facts hH4Facts nzMulLo hnzMulLo nzMulHi hnzMulHi mkLqCand hmkLqCand
lemma prepCandBox_cid58_sound (P : H4Prm) (F : H4Facts P)
    {a_v b_v : ℝ} {vL vR omL omR omdAL omdAR deL deR dAL dAR : Nat} {rows : List VRow} (hvt : VTableValid a_v b_v (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows)) (hva : a_v ≤ (P_v P)) (hvb : (P_v P) ≤ b_v)
    {cid wR pR ylo_lo qR Ly_hi K_hi b0_lo_i aD_lo_i aD_hi_i : Nat} {clo chi : Cand}
    (hwR_lt : wR < 65536) (hpR_lt : pR < 65536) (haD_le : aD_lo_i ≤ aD_hi_i) (haD_hi1 : aD_hi_i ≤ 65536)
    (hwR : (P_w P) ≤ toR wR) (hpR : (P_p P) ≤ toR pR) (hyloL : toR ylo_lo ≤ (P_ylo P))
    (hqR : (P_q P) ≤ toR qR) (hLy : (P_Ly P) / (P_A0 P) ≤ toR Ly_hi) (hK : (P_K P) ≤ toR K_hi)
    (hlt2 : nlt K_hi 131072 = true)
    (hden_pos : 0 < fmulLo (Nat.mul 4 (Nat.sub 131072 K_hi)) (fmulLo (fmulLo (Nat.sub 65536 wR) (Nat.sub 65536 wR)) (Nat.sub 65536 pR)))
    (happly58 : applyCandBox (CandBox_lq 0 0 0
      (fdivHi (fmulHi (fmulHi Ly_hi Ly_hi) qR) (fmulLo (Nat.mul 4 (Nat.sub 131072 K_hi)) (fmulLo (fmulLo (Nat.sub 65536 wR) (Nat.sub 65536 wR)) (Nat.sub 65536 pR))))
      (prepSecBox (Nat.sub cid 5) (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows) ylo_lo 65536 0)) qR b0_lo_i aD_lo_i aD_hi_i = OCandPair_some clo chi) :
    CandPairOk P (toR b0_lo_i) (toR aD_lo_i) (toR aD_hi_i) clo chi := by
  obtain ⟨F_hb3, F_hb0, F_hb10, F_hb20, F_hD0, F_hdm1, F_hdm10, F_hr0, F_he0, F_hw0, F_h1w, F_h1p, F_h1p0, F_hy0, F_hy1, F_hA0, F_hA0e, F_hv0, F_hH0_eq, F_hH0A_eq, F_haD_eq, F_habar_eq, F_hylo0, F_hylo_le, F_hyhi_ge, F_hyhi_nn, F_hb1_w, F_hK_eq, F_hLy0, F_hK0, F_hq0, F_haD_nn, F_hom_nn, F_homd_nn⟩ := (hH4Facts P).mp F
  let den_K := fmulLo (Nat.mul 4 (Nat.sub 131072 K_hi)) (fmulLo (fmulLo (Nat.sub 65536 wR) (Nat.sub 65536 wR)) (Nat.sub 65536 pR))
  let K_fac := fdivHi (fmulHi (fmulHi Ly_hi Ly_hi) qR) den_K
  have h1wR_eq : toR (Nat.sub 65536 wR) = 1 - toR wR := by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) (le_of_lt hwR_lt), show toR 65536 = 1 by norm_num [htoR]]
  have h1pR_eq : toR (Nat.sub 65536 pR) = 1 - toR pR := by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) (le_of_lt hpR_lt), show toR 65536 = 1 by norm_num [htoR]]
  rw [(applyCandBox_lq_eq fmulLo fmulHi Cand SecBox CandBox CandBox_lq OCandPair mkCand applySecBox applyCandBox happlyCandBox_lq nzMulLo hnzMulLo nzMulHi hnzMulHi mkLqCand hmkLqCand)] at happly58
  let mkC := fun aD : Nat => mkLqCand b0_lo_i 0 0 0 K_fac aD
  have hsec := (prepSecBox_apply_sound dRdA hdRdA dRde hdRde cwY hcwY om4_v omdA4_v homdA4_v de4_v hde4_v dA4_v hdA4_v S hS toR htoR nmin hnmin band hband bor nlt hnlt ngt fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi betaLo hbetaLo c5Lo hc5Lo c5Hi hc5Hi VRow VRow_r0 VRow_r1 VRow_r2 VRow_r3 VRow_r4 VRow_r5 VRow_r6 VTable VTable_mk Cand Cand_mk SecBox SecBox_none SecBox_s0 SecBox_p1 SecBox_p2 SecBox_lc4 OCandPair OCandPair_none OCandPair_some hOCandPair_ne hOCandPair_inj H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hmd P_hr1 P_hr0 P_he P_b hP_b P_D hP_D P_y hP_y P_A0 hP_A0 P_v hP_v P_aD VTableValid hVTableValid CandEval hCandEval fCand hfCand fSB hfSB mkCand hmkCand mkSBp1 hmkSBp1 mkSBp2 hmkSBp2 mkSBlc4 hmkSBlc4 mkPairWith hmkPairWith applySecBox happlySecBox_none happlySecBox_s0 happlySecBox_p1 happlySecBox_p2 happlySecBox_lc4 prepSecBox hprepSecBox) P hvt hva hvb hyloL (by norm_num) (le_refl 1) (by norm_num [htoR])
    ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) 0) (fun _ => rfl) haD_le haD_hi1
    ⟨_, _, _, _, _, (mkLqCand_eq fmulLo fmulHi Cand Cand_mk fCand hfCand mkCand hmkCand nzMulLo nzMulHi mkLqCand hmkLqCand) _ _ _ _ _ _⟩
    ⟨_, _, _, _, _, (mkLqCand_eq fmulLo fmulHi Cand Cand_mk fCand hfCand mkCand hmkCand nzMulLo nzMulHi mkLqCand hmkLqCand) _ _ _ _ _ _⟩ happly58
  obtain ⟨lam, hlam0, hlam2, hlam_cw, hsec_le⟩ := hsec
  rw [one_mul, sub_zero] at hlam_cw
  have hK_lt_131 : K_hi < 131072 := (nlt_true_b nlt hnlt) hlt2
  have hK_lt2 : (P_K P) < 2 := by
    have h2 : toR K_hi < 2 := by simp only [htoR]; have : (K_hi : ℝ) < 131072 := (by exact_mod_cast hK_lt_131); linarith only [this]
    exact lt_of_le_of_lt hK h2
  have hval := ((OMA.R_mo_264127_R1_H2_R1_H4_R1.validAlpha_of_a1_H4 srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef thDef hthDef cwY hcwY ValidAlpha hValidAlpha) (P_d P) (P_m P) (P_r1 P) (P_r0 P) (P_e P) (P_hd P) (P_hmd P) (P_hr1 P) (P_hr0 P) (P_he P) (P_hr1e P) (P_hH4 P) lam hlam0 hlam2 (by simpa only [← hP_b, ← hP_D, ← hP_y, ← hP_w, ← hP_ylo, ← hP_A0] using hlam_cw)).2 (by simpa only [← hP_b, ← hP_D, ← hP_y, ← hP_b1, ← hP_w, ← hP_ylo, ← hP_A0, ← hP_Ly, ← hP_K] using hK_lt2)
  have hk_le : (1 * ((P_Ly P) / (P_A0 P))) ^ 2 * (P_q P) / (4 * (2 - 1 * (P_K P)) * (1 - (P_w P)) ^ 2 * (1 - (P_p P))) ≤ toR K_fac := by
    rw [one_mul, one_mul]; refine (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fdivHi_sound S hS toR htoR fdivHi hfdivHi) (by have := F_hq0; positivity) ?_ ?_ hden_pos
    · exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulHi_sound S hS toR htoR fmulHi hfmulHi) (sq_nonneg _) (by rw [sq]; exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulHi_sound S hS toR htoR fmulHi hfmulHi) F_hLy0 hLy F_hLy0 hLy) (le_of_lt F_hq0) hqR
    · dsimp only [den_K]
      have hc1 : toR (Nat.mul 4 (Nat.sub 131072 K_hi)) ≤ 4 * (2 - (P_K P)) := by
        have hle : K_hi ≤ 131072 := le_of_lt hK_lt_131
        rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_mul_nat toR htoR), (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) hle, show toR 131072 = 2 by norm_num [htoR]]; push_cast; linarith only [hK]
      have hw2 : toR (fmulLo (Nat.sub 65536 wR) (Nat.sub 65536 wR)) ≤ (1 - (P_w P)) ^ 2 := by
        rw [sq]; exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulLo_sound S hS toR htoR fmulLo hfmulLo) (by rw [h1wR_eq]; linarith only [hwR]) (by rw [h1wR_eq]; linarith only [hwR])
      have hwp : toR (fmulLo (fmulLo (Nat.sub 65536 wR) (Nat.sub 65536 wR)) (Nat.sub 65536 pR)) ≤ (1 - (P_w P)) ^ 2 * (1 - (P_p P)) :=
        (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulLo_sound S hS toR htoR fmulLo hfmulLo) hw2 (by rw [h1pR_eq]; linarith only [hpR])
      have hfm := (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulLo_sound S hS toR htoR fmulLo hfmulLo) hc1 hwp
      linarith only [hfm, show 4 * (2 - (P_K P)) * ((1 - (P_w P)) ^ 2 * (1 - (P_p P))) = 4 * (2 - (P_K P)) * (1 - (P_w P)) ^ 2 * (1 - (P_p P)) by ring]
  let pen := min (lam ^ 2 / (8 - 3 * lam) * ((P_dm1 P) - ((P_r1 P) : ℝ) / (P_b P))) (lam ^ 2 / 8 * (P_dm1 P))
  rw [hCandPairOk]; refine ⟨(2 * (P_H0 P) * (((P_r1 P) : ℝ) / (P_b P)) + (P_b P) * (((((P_r1 P) : ℝ) / (P_b P)) * (P_K P)) ^ 2 / (4 * (2 - (P_K P)))) - (lam * (((P_r1 P) : ℝ) / (P_b P)) - pen) * ((P_e P) : ℝ)) / ((P_b1 P) * (P_b2 P)),
    ?_, fun θ hθ0 hθ1 haD_θ => ?_⟩
  · dsimp only [pen]; rw [F_hH0_eq]; simpa only [← hP_b, ← hP_D, ← hP_dm1, ← hP_y, ← hP_b1, ← hP_b2, ← hP_w, ← hP_ylo, ← hP_A0, ← hP_Ly, ← hP_K] using hval
  · rw [div_mul_cancel₀ _ (ne_of_gt (mul_pos F_hb10 F_hb20))]
    have hpen_eq : -((lam * (((P_r1 P) : ℝ) / (P_b P)) - pen) * ((P_e P) : ℝ)) / ((P_A0 P) * (P_dm1 P)) =
        (-(lam * (P_aD P) - min (lam ^ 2 / (8 - 3 * lam) * (1 - (P_aD P))) (lam ^ 2 / 8))) / (P_v P) := by
      have hpe : pen / (P_dm1 P) = min (lam ^ 2 / (8 - 3 * lam) * (1 - (P_aD P))) (lam ^ 2 / 8) := by
        dsimp only [pen]; rw [min_div_right_nn_b (le_of_lt F_hdm10), mul_div_cancel_right₀ _ (ne_of_gt F_hdm10)]
        congr 1; rw [F_habar_eq]
        have aux : ∀ (c d a : ℝ), d ≠ 0 → c * (d - d * a) / d = c * (1 - a) := by intros; field_simp
        exact aux (lam ^ 2 / (8 - 3 * lam)) (P_dm1 P) (P_aD P) (ne_of_gt F_hdm10)
      rw [F_habar_eq]; simp only [hP_v]; rw [← hpe]
      have aux : ∀ (l d a p e A : ℝ), A ≠ 0 → e ≠ 0 → d ≠ 0 →
          -((l * (d * a) - p) * e) / (A * d) = -(l * a - p / d) / (A / e) := by intros; field_simp
      exact aux lam (P_dm1 P) (P_aD P) pen ((P_e P) : ℝ) (P_A0 P) (ne_of_gt F_hA0) (ne_of_gt F_he0) (ne_of_gt F_hdm10)
    have hbase := (hlq_base_H4 srHY om4_v omdA4_v de4_v S hS toR htoR fmulLo hfmulLo fmulHi hfmulHi Cand Cand_mk H4Prm P_r1 P_r0 P_e P_b P_b1 P_b2 P_D P_dm1 P_p P_w P_y P_A0 P_v P_H0 P_H0A hP_H0A P_β0 P_aD P_q hP_q P_ylo P_yhi P_Ly P_K CandEval hCandEval fCand hfCand mkCand hmkCand H4Facts hH4Facts nzMulLo hnzMulLo nzMulHi hnzMulHi mkLqCand hmkLqCand) P F (b0_lo_i := b0_lo_i) 0 0 0 K_fac 0 1 (by norm_num) (by linarith only [hK_lt2]) (by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_zero toR htoR)]; linarith only []) hk_le θ hθ0 hθ1 haD_θ
    have hsec_θ := hsec_le θ hθ0 hθ1 haD_θ
    simp only [mul_zero, sub_zero, one_mul] at hbase
    have hsplit : (2 * (P_H0 P) * (((P_r1 P) : ℝ) / (P_b P)) + (P_b P) * (((((P_r1 P) : ℝ) / (P_b P)) * (P_K P)) ^ 2 / (4 * (2 - (P_K P)))) - (lam * (((P_r1 P) : ℝ) / (P_b P)) - pen) * ((P_e P) : ℝ)) / ((P_A0 P) * (P_dm1 P)) =
        (2 * (P_H0 P) * (((P_r1 P) : ℝ) / (P_b P)) + (P_b P) * (((((P_r1 P) : ℝ) / (P_b P)) * (P_K P)) ^ 2 / (4 * (2 - (P_K P))))) / ((P_A0 P) * (P_dm1 P)) +
        (-((lam * (((P_r1 P) : ℝ) / (P_b P)) - pen) * ((P_e P) : ℝ))) / ((P_A0 P) * (P_dm1 P)) := by ring
    have hrhs :
        ((1 - θ) * (CandEval (P_v P) (mkC aD_lo_i) + 2 * toR aD_lo_i * (toR b0_lo_i - (P_β0 P)) * om4_v (P_v P)) +
         θ * (CandEval (P_v P) (mkC aD_hi_i) + 2 * toR aD_hi_i * (toR b0_lo_i - (P_β0 P)) * om4_v (P_v P))) +
        ((1 - θ) * (CandEval (P_v P) clo - CandEval (P_v P) (mkC aD_lo_i)) +
         θ * (CandEval (P_v P) chi - CandEval (P_v P) (mkC aD_hi_i))) =
        (1 - θ) * (CandEval (P_v P) clo + 2 * toR aD_lo_i * (toR b0_lo_i - (P_β0 P)) * om4_v (P_v P)) +
        θ * (CandEval (P_v P) chi + 2 * toR aD_hi_i * (toR b0_lo_i - (P_β0 P)) * om4_v (P_v P)) := by ring
    rw [hsplit, hpen_eq]; linarith only [hbase, hsec_θ, hrhs]
end
section
include srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef thDef hthDef xVDef hxVDef cwY hcwY ValidAlpha hValidAlpha om4_v hom4_v omdA4_v de4_v S hS toR htoR nmin hnmin ngt hngt fmulLo hfmulLo fmulHi hfmulHi fdivHi hfdivHi mulDivHi hmulDivHi Cand Cand_mk CandBox CandBox_q7 OCandPair OCandPair_some hOCandPair_inj H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hm P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_b1 hP_b1 P_b2 hP_b2 P_D hP_D P_dm1 P_p P_w hP_w P_y hP_y P_A0 hP_A0 P_v hP_v P_H0 hP_H0 P_H0A hP_H0A P_β0 P_aD P_q hP_q P_ylo hP_ylo P_yhi P_Ly hP_Ly P_K hP_K CandEval hCandEval CandPairOk hCandPairOk fCand hfCand mkCand hmkCand mkM0t hmkM0t applyCandBox happlyCandBox_q7 H4Facts hH4Facts
lemma prepCandBox_cid4_sound (P : H4Prm) (F : H4Facts P)
    {wL wR pL pR yL yR ylo_lo H0A_lo qR Ly_hi K_hi b0_lo_i aD_lo_i aD_hi_i : Nat} {clo chi : Cand}
    (hwR_lt : wR < 65536) (hpR_lt : pR < 65536) (hyL_le : yL ≤ 65536)
    (hwL : toR wL ≤ (P_w P)) (hwR : (P_w P) ≤ toR wR) (hpL : toR pL ≤ (P_p P)) (hpR : (P_p P) ≤ toR pR)
    (hyL : toR yL ≤ (P_y P)) (hyR : (P_y P) ≤ toR yR)
    (hyloL : toR ylo_lo ≤ (P_ylo P)) (hH0AL : toR H0A_lo ≤ (P_H0A P))
    (hqR : (P_q P) ≤ toR qR) (hLy : (P_Ly P) / (P_A0 P) ≤ toR Ly_hi) (hK : (P_K P) ≤ toR K_hi)
    (happly : applyCandBox
      (CandBox_q7 (fdivHi Ly_hi (Nat.sub 65536 wR))
        (match ngt K_hi 131072 with | true => fmulHi (fdivHi (Nat.sub K_hi 131072) K_hi) (fmulHi (mkM0t wL wR yL yR ylo_lo H0A_lo Ly_hi) (Nat.sub 65536 pL)) | false => 0)
        (Nat.mul 8 (Nat.sub 65536 pR)))
      qR b0_lo_i aD_lo_i aD_hi_i = OCandPair_some clo chi) :
    CandPairOk P (toR b0_lo_i) (toR aD_lo_i) (toR aD_hi_i) clo chi := by
  obtain ⟨F_hb3, F_hb0, F_hb10, F_hb20, F_hD0, F_hdm1, F_hdm10, F_hr0, F_he0, F_hw0, F_h1w, F_h1p, F_h1p0, F_hy0, F_hy1, F_hA0, F_hA0e, F_hv0, F_hH0_eq, F_hH0A_eq, F_haD_eq, F_habar_eq, F_hylo0, F_hylo_le, F_hyhi_ge, F_hyhi_nn, F_hb1_w, F_hK_eq, F_hLy0, F_hK0, F_hq0, F_haD_nn, F_hom_nn, F_homd_nn⟩ := (hH4Facts P).mp F
  rw [(applyCandBox_q7_eq fmulLo fmulHi mulDivHi Cand Cand_mk CandBox CandBox_q7 OCandPair OCandPair_some fCand hfCand mkCand hmkCand applyCandBox happlyCandBox_q7)] at happly
  obtain ⟨rfl, rfl⟩ := hOCandPair_inj _ _ _ _ happly
  have h1wR_eq : toR (Nat.sub 65536 wR) = 1 - toR wR := by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) (le_of_lt hwR_lt), show toR 65536 = 1 by norm_num [htoR]]
  have h1pR_eq : toR (Nat.sub 65536 pR) = 1 - toR pR := by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) (le_of_lt hpR_lt), show toR 65536 = 1 by norm_num [htoR]]
  have hval := (validAlpha_of_q7_H4 srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef thDef hthDef cwY hcwY ValidAlpha hValidAlpha H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_b1 hP_b1 P_b2 hP_b2 P_D hP_D P_w hP_w P_y hP_y P_A0 hP_A0 P_H0 hP_H0 P_ylo hP_ylo P_Ly hP_Ly P_K hP_K) P; dsimp only at hval
  let M0t := min ((P_Ly P) * ((P_y P) - (P_ylo P))) (5 * ((P_r0 P) : ℝ) / (5 + (P_ylo P)) - (P_H0 P))
  let t : ℝ := (P_K P) * (((P_r1 P) : ℝ) / (P_b P)) + if 2 < (P_K P) then ((P_K P) - 2) / (P_K P) * M0t else 0
  let M0t_hi := mkM0t wL wR yL yR ylo_lo H0A_lo Ly_hi
  let exM := match ngt K_hi 131072 with | true => fmulHi (fdivHi (Nat.sub K_hi 131072) K_hi) (fmulHi M0t_hi (Nat.sub 65536 pL)) | false => 0
  let Ly_w := fdivHi Ly_hi (Nat.sub 65536 wR)
  let den8 := Nat.mul 8 (Nat.sub 65536 pR)
  have hLyw : ((P_Ly P) / (P_A0 P)) / (1 - (P_w P)) ≤ toR Ly_w :=
    (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fdivHi_sound S hS toR htoR fdivHi hfdivHi) F_hLy0 hLy (by rw [h1wR_eq]; linarith only [hwR]) (nat_sub_pos_65536_b hwR_lt)
  have hM0t_nn : 0 ≤ M0t := by
    dsimp only [M0t]
    have hLy_nn : 0 ≤ (P_Ly P) := (div_nonneg_iff.mp F_hLy0).resolve_right (fun h => not_lt.mpr h.2 F_hA0) |>.1
    refine le_min (mul_nonneg hLy_nn (by linarith only [F_hylo_le])) ?_
    have hbf := (OMA.R_mo_264127_R1_H2_R1_H4_R1.H4_base_facts srR hsrR srHY hsrHY srHDef hsrHDef thDef hthDef xVDef hxVDef) (P_d P) (P_m P) (P_r1 P) (P_r0 P) (P_e P) (P_hd P) (P_hm P) (P_hmd P) (P_hr1 P) (P_hr0 P) (P_he P) (P_hr1e P) (P_hH4 P)
    dsimp only at hbf; simp only [← hP_b, ← hP_D, ← hP_y, ← hP_A0, ← hP_H0] at hbf
    have hA_le : (P_A0 P) ≤ 5 * ((P_r0 P) : ℝ) / (5 + (P_ylo P)) := by rw [hP_A0]; exact div_le_div_of_nonneg_left (by linarith only [F_hr0]) (by linarith only [F_hylo0]) (by linarith only [F_hylo_le])
    linarith only [hbf.2.2.2.2.2.2.1, hA_le]
  have hexM : (if 2 < (P_K P) then ((P_K P) - 2) / (P_K P) * ((P_b P) * M0t / (P_A0 P)) * (1 - (P_p P)) else 0) ≤ toR exM := by
    split_ifs with hK2
    · have hK_gt2 : 131072 < K_hi := by
        have hlt : (2 : ℝ) < toR K_hi := lt_of_lt_of_le hK2 hK
        simp only [htoR] at hlt; exact_mod_cast (show (131072 : ℝ) < (K_hi : ℝ) by linarith only [hlt])
      have hgt_t : ngt K_hi 131072 = true := (ngt_of_lt_b ngt hngt) hK_gt2
      dsimp only [exM]; rw [hgt_t]; dsimp only
      have hrat : ((P_K P) - 2) / (P_K P) ≤ toR (fdivHi (Nat.sub K_hi 131072) K_hi) := by
        have h1 : ((P_K P) - 2) / (P_K P) ≤ (toR K_hi - 2) / toR K_hi := by
          rw [div_le_div_iff₀ (by linarith only [hK2]) (by linarith only [hK2, hK])]; nlinarith only [hK2, hK]
        refine le_trans h1 ?_
        rw [← show toR (Nat.sub K_hi 131072) = toR K_hi - 2 by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) (le_of_lt hK_gt2), show toR 131072 = 2 by norm_num [htoR]]]
        exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_le_fdivHi S hS toR htoR fdivHi hfdivHi) _ _ (Nat.lt_trans (by decide : 0 < 131072) hK_gt2)
      have hM0t := (mkM0t_sound srR hsrR dRdA hdRdA srHY hsrHY srHDef hsrHDef thDef hthDef xVDef hxVDef om4_v hom4_v S hS toR htoR nmin hnmin ngt hngt fmulHi hfmulHi fdivHi hfdivHi H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hm P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_D hP_D P_w hP_w P_y hP_y P_A0 hP_A0 P_v hP_v P_H0 hP_H0 P_H0A hP_H0A P_ylo hP_ylo P_Ly hP_Ly mkM0t hmkM0t) P hwR_lt hyL_le hwL hwR hyL hyR hyloL hH0AL hLy
      have hM0t0 : 0 ≤ (P_b P) * M0t / (P_A0 P) := div_nonneg (mul_nonneg (le_of_lt F_hb0) hM0t_nn) (le_of_lt F_hA0)
      have h1pL : 1 - (P_p P) ≤ toR (Nat.sub 65536 pL) := by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq_max toR htoR), show toR 65536 = 1 by norm_num [htoR]]; exact le_trans (by linarith only [hpL]) (le_max_right _ _)
      rw [mul_assoc]
      exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulHi_sound S hS toR htoR fmulHi hfmulHi) (div_nonneg (by linarith only [hK2]) (by linarith only [hK2])) hrat (mul_nonneg hM0t0 (le_of_lt F_h1p0))
        ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulHi_sound S hS toR htoR fmulHi hfmulHi) hM0t0 hM0t (le_of_lt F_h1p0) h1pL)
    · exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) exM
  have ht_sc : t / ((P_A0 P) / ((P_b P) * (1 - (P_p P)))) ≤ toR Ly_w * (P_aD P) + toR exM := by
    have h1 : (P_K P) * (((P_r1 P) : ℝ) / (P_b P)) / ((P_A0 P) / ((P_b P) * (1 - (P_p P)))) = (((P_Ly P) / (P_A0 P)) / (1 - (P_w P))) * (P_aD P) := by
      rw [F_hK_eq, F_habar_eq, F_h1p, hP_q]
      have aux : ∀ (Ly A0 D dm1 b w1 aD : ℝ), A0 ≠ 0 → D ≠ 0 → b ≠ 0 → dm1 ≠ 0 → w1 ≠ 0 →
          ((Ly / A0) * (A0 / (D * b)) / w1) * (dm1 * aD) / (A0 / (b * (D / dm1))) = (Ly / A0 / w1) * aD := by
        intros; field_simp
      exact aux (P_Ly P) (P_A0 P) (P_D P) (P_dm1 P) (P_b P) (1 - (P_w P)) (P_aD P) (ne_of_gt F_hA0) (ne_of_gt F_hD0) (ne_of_gt F_hb0) (ne_of_gt F_hdm10) (ne_of_gt F_h1w)
    have h2 : (if 2 < (P_K P) then ((P_K P) - 2) / (P_K P) * M0t else 0) / ((P_A0 P) / ((P_b P) * (1 - (P_p P)))) =
        if 2 < (P_K P) then ((P_K P) - 2) / (P_K P) * ((P_b P) * M0t / (P_A0 P)) * (1 - (P_p P)) else 0 := by
      split_ifs
      · have aux : ∀ (c m A0 b p1 : ℝ), A0 ≠ 0 → b ≠ 0 → p1 ≠ 0 → c * m / (A0 / (b * p1)) = c * (b * m / A0) * p1 := by
          intros; field_simp
        exact aux (((P_K P) - 2) / (P_K P)) M0t (P_A0 P) (P_b P) (1 - (P_p P)) (ne_of_gt F_hA0) (ne_of_gt F_hb0) (ne_of_gt F_h1p0)
      · simp
    dsimp only [t]; rw [add_div, h1, h2]
    linarith only [mul_le_mul_of_nonneg_right hLyw F_haD_nn, hexM]
  have hquad_eq : (P_b P) * (t ^ 2 / 8) / ((P_A0 P) * (P_dm1 P)) = (P_q P) * (t / ((P_A0 P) / ((P_b P) * (1 - (P_p P))))) ^ 2 / (8 * (1 - (P_p P))) := by
    rw [F_h1p, hP_q]
    have aux : ∀ (b t A0 D dm1 : ℝ), A0 ≠ 0 → D ≠ 0 → b ≠ 0 → dm1 ≠ 0 →
        b * (t ^ 2 / 8) / (A0 * dm1) = (A0 / (D * b)) * (t / (A0 / (b * (D / dm1)))) ^ 2 / (8 * (D / dm1)) := by
      intros; field_simp
    exact aux (P_b P) t (P_A0 P) (P_D P) (P_dm1 P) (ne_of_gt F_hA0) (ne_of_gt F_hD0) (ne_of_gt F_hb0) (ne_of_gt F_hdm10)
  have hden8_pos : 0 < den8 := nat_mul8_sub_pos_b hpR_lt
  have hden8_le : toR den8 ≤ 8 * (1 - (P_p P)) := by dsimp only [den8]; rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_mul_nat toR htoR), h1pR_eq]; push_cast; linarith only [hpR]
  rw [hCandPairOk]; refine ⟨(2 * (P_H0 P) * (((P_r1 P) : ℝ) / (P_b P)) + (P_b P) * (t ^ 2 / 8)) / ((P_b1 P) * (P_b2 P)), hval, fun θ hθ0 hθ1 haD_θ => ?_⟩
  rw [div_mul_cancel₀ _ (ne_of_gt (mul_pos F_hb10 F_hb20)), add_div, hquad_eq]
  have hlead_eq : 2 * (P_H0 P) * (((P_r1 P) : ℝ) / (P_b P)) / ((P_A0 P) * (P_dm1 P)) = 2 * (1 - (P_β0 P) * om4_v (P_v P)) * (P_aD P) := by
    rw [F_habar_eq, show (P_H0 P) = (P_A0 P) * (P_H0A P) by simp only [hP_H0A]; rw [mul_div_cancel₀ _ (ne_of_gt F_hA0)], F_hH0A_eq]
    have aux : ∀ (A0 dm1 aD x : ℝ), A0 ≠ 0 → dm1 ≠ 0 → 2 * (A0 * x) * (dm1 * aD) / (A0 * dm1) = 2 * x * aD := by
      intros; field_simp
    exact aux (P_A0 P) (P_dm1 P) (P_aD P) (1 - (P_β0 P) * om4_v (P_v P)) (ne_of_gt F_hA0) (ne_of_gt F_hdm10)
  rw [hlead_eq]
  have ht_nn : 0 ≤ t / ((P_A0 P) / ((P_b P) * (1 - (P_p P)))) := by
    refine div_nonneg ?_ (div_nonneg (le_of_lt F_hA0) (mul_nonneg (le_of_lt F_hb0) (le_of_lt F_h1p0)))
    dsimp only [t]; split_ifs with hK2
    · have h1 : 0 ≤ ((P_K P) - 2) / (P_K P) * M0t := mul_nonneg (div_nonneg (by linarith only [hK2]) (by linarith only [hK2])) hM0t_nn
      have h2 : 0 ≤ (P_K P) * (((P_r1 P) : ℝ) / (P_b P)) := mul_nonneg F_hK0 (div_nonneg (Nat.cast_nonneg (P_r1 P)) (le_of_lt F_hb0))
      linarith only [h1, h2]
    · rw [add_zero]; exact mul_nonneg F_hK0 (div_nonneg (Nat.cast_nonneg (P_r1 P)) (le_of_lt F_hb0))
  have hsq_le : (t / ((P_A0 P) / ((P_b P) * (1 - (P_p P))))) ^ 2 ≤ (toR Ly_w * (P_aD P) + toR exM) ^ 2 := pow_le_pow_left₀ ht_nn ht_sc 2
  have hconv : (toR Ly_w * (P_aD P) + toR exM) ^ 2 ≤ (1 - θ) * (toR Ly_w * toR aD_lo_i + toR exM) ^ 2 + θ * (toR Ly_w * toR aD_hi_i + toR exM) ^ 2 := by
    rw [haD_θ]; nlinarith only [mul_nonneg (mul_nonneg hθ0 (sub_nonneg.mpr hθ1)) (sq_nonneg (toR Ly_w * (toR aD_hi_i - toR aD_lo_i)))]
  have hpt : ∀ aDN : Nat,
      2 * (1 - (P_β0 P) * om4_v (P_v P)) * toR aDN + toR qR * (toR Ly_w * toR aDN + toR exM) ^ 2 / toR den8 ≤
        CandEval (P_v P) (Cand_mk (Nat.add (Nat.mul 2 aDN) (mulDivHi qR (fmulHi (Nat.add (fmulHi Ly_w aDN) exM) (Nat.add (fmulHi Ly_w aDN) exM)) den8))
          0 0 (Nat.mul 2 (fmulLo aDN b0_lo_i)) 0 0 0 0 0) + 2 * toR aDN * (toR b0_lo_i - (P_β0 P)) * om4_v (P_v P) := fun aDN => by
    simp only [hCandEval]
    rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR), (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_mul_nat toR htoR) 2 aDN, (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_mul_nat toR htoR) 2 (fmulLo aDN b0_lo_i), (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_zero toR htoR)]; push_cast
    simp only [sub_zero, zero_sub, zero_mul, zero_div, add_zero]
    have htq : toR Ly_w * toR aDN + toR exM ≤ toR (Nat.add (fmulHi Ly_w aDN) exM) := by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR)]; linarith only [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) Ly_w aDN]
    have htq2 : (toR Ly_w * toR aDN + toR exM) ^ 2 ≤ toR (fmulHi (Nat.add (fmulHi Ly_w aDN) exM) (Nat.add (fmulHi Ly_w aDN) exM)) := by
      have hnn : 0 ≤ toR Ly_w * toR aDN + toR exM := add_nonneg (mul_nonneg ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) _) ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) _)) ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) _)
      rw [sq]; exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulHi_sound S hS toR htoR fmulHi hfmulHi) hnn htq hnn htq
    have hmd : toR qR * (toR Ly_w * toR aDN + toR exM) ^ 2 / toR den8 ≤
        toR (mulDivHi qR (fmulHi (Nat.add (fmulHi Ly_w aDN) exM) (Nat.add (fmulHi Ly_w aDN) exM)) den8) :=
      le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htq2 ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) qR)) ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) den8)) ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_le_mulDivHi toR htoR mulDivHi hmulDivHi) _ _ den8 hden8_pos)
    have hb0 := mul_le_mul_of_nonneg_right ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) aDN b0_lo_i) F_hom_nn
    have hidL : 2 * (1 - (P_β0 P) * om4_v (P_v P)) * toR aDN = 2 * toR aDN - 2 * toR aDN * (P_β0 P) * om4_v (P_v P) := by ring
    have hidR : -(2 * toR (fmulLo aDN b0_lo_i)) * om4_v (P_v P) + 2 * toR aDN * (toR b0_lo_i - (P_β0 P)) * om4_v (P_v P) =
        -2 * (toR (fmulLo aDN b0_lo_i) * om4_v (P_v P)) + 2 * (toR aDN * toR b0_lo_i * om4_v (P_v P)) - 2 * toR aDN * (P_β0 P) * om4_v (P_v P) := by ring
    linarith only [hidL, hidR, hmd, hb0]
  have hq_rat : (P_q P) * (t / ((P_A0 P) / ((P_b P) * (1 - (P_p P))))) ^ 2 / (8 * (1 - (P_p P))) ≤ toR qR * (toR Ly_w * (P_aD P) + toR exM) ^ 2 / toR den8 := by
    have hden_pos_r : 0 < toR den8 := (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_pos toR htoR) hden8_pos
    exact div_le_div₀ (mul_nonneg ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) qR) (sq_nonneg _)) (mul_le_mul hqR hsq_le (sq_nonneg _) ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) qR)) hden_pos_r hden8_le
  have hden_nn : 0 ≤ toR qR / toR den8 := div_nonneg ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) _) ((OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_nonneg toR htoR) _)
  have hconv_sc : toR qR * (toR Ly_w * (P_aD P) + toR exM) ^ 2 / toR den8 ≤
      (1 - θ) * (toR qR * (toR Ly_w * toR aD_lo_i + toR exM) ^ 2 / toR den8) +
      θ * (toR qR * (toR Ly_w * toR aD_hi_i + toR exM) ^ 2 / toR den8) := by
    have hm := mul_le_mul_of_nonneg_left hconv hden_nn
    linarith only [hm,
      show toR qR / toR den8 * (toR Ly_w * (P_aD P) + toR exM) ^ 2 = toR qR * (toR Ly_w * (P_aD P) + toR exM) ^ 2 / toR den8 by ring,
      show toR qR / toR den8 * ((1 - θ) * (toR Ly_w * toR aD_lo_i + toR exM) ^ 2 + θ * (toR Ly_w * toR aD_hi_i + toR exM) ^ 2) =
        (1 - θ) * (toR qR * (toR Ly_w * toR aD_lo_i + toR exM) ^ 2 / toR den8) + θ * (toR qR * (toR Ly_w * toR aD_hi_i + toR exM) ^ 2 / toR den8) by ring]
  have hlin : 2 * (1 - (P_β0 P) * om4_v (P_v P)) * (P_aD P) =
      (1 - θ) * (2 * (1 - (P_β0 P) * om4_v (P_v P)) * toR aD_lo_i) + θ * (2 * (1 - (P_β0 P) * om4_v (P_v P)) * toR aD_hi_i) := by rw [haD_θ]; ring
  have hL := mul_le_mul_of_nonneg_left (hpt aD_lo_i) (sub_nonneg.mpr hθ1)
  have hH := mul_le_mul_of_nonneg_left (hpt aD_hi_i) hθ0
  linarith only [hq_rat, hconv_sc, hlin, hL, hH]
end
section
include nmin nmax band bor nlt ngt fmulLo fmulHi fdivLo fdivHi betaLo betaHi c5Lo VRow VTable VTable_mk SecBox SecBox_s0 CandBox CandBox_none CandBox_lq sbBranch hsbBranch_elim fCB hfCB mkCBlq hmkCBlq mkCBq7 mkCBa1 mkM0t prepSecBox prepCandBox hprepCandBox
lemma prepCandBox_cid03_extract
    {vL vR omL omR omdAL omdAR deL deR dAL dAR : Nat} {rows : List VRow}
    {b_exact cid wL wR pL pR yL yR ylo_lo yhi_lo yhi_hi bhi_hi H0A_lo qR Ly_hi K_hi : Nat}
    {cb : CandBox}
    (hc3 : Nat.ble cid 3 = true)
    (hcb : prepCandBox (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows)
      b_exact cid wL wR pL pR yL yR ylo_lo yhi_lo yhi_hi bhi_hi H0A_lo qR Ly_hi K_hi = cb)
    (hne : cb ≠ CandBox_none) :
    let is_b5 := bor (Nat.beq b_exact 0) (Nat.ble 5 b_exact)
    let den_K3 := fmulLo (Nat.mul 4 (Nat.sub 131072 (Nat.mul 2 K_hi))) (fmulLo (fmulLo (Nat.sub 65536 wR) (Nat.sub 65536 wR)) (Nat.sub 65536 pR))
    let rh_lo := fdivLo (Nat.add 327680 yL) (Nat.add 327680 yhi_hi)
    let fac_g := fdivLo (Nat.sub 65536 yR) (Nat.sub 65536 wL)
    let g_c0 := fmulLo fac_g (fdivLo 65536 (Nat.add 327680 yhi_hi))
    let g_omdA := fmulHi (fdivHi (Nat.sub 65536 yL) (Nat.sub 65536 wR)) (fdivHi bhi_hi (Nat.add 327680 yhi_lo))
    let g_om := fmulLo fac_g (fdivLo 1048576 (fmulHi (Nat.add (Nat.mul 16 yR) 65536) (Nat.add (Nat.mul 16 yhi_hi) 65536)))
    let K3_fac := fdivHi (fmulHi (Nat.mul 4 (fmulHi Ly_hi Ly_hi)) qR) den_K3
    band is_b5 (nlt K_hi 65536) = true ∧ 0 < den_K3 ∧
    cb = CandBox_lq g_c0 g_om g_omdA K3_fac (prepSecBox cid (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows) ylo_lo rh_lo K_hi) := by
  intro is_b5 den_K3 rh_lo fac_g g_c0 g_omdA g_om K3_fac
  let GoalP : CandBox → Prop := fun cb' => cb' = cb →
    band is_b5 (nlt K_hi 65536) = true ∧ 0 < den_K3 ∧
    cb = CandBox_lq g_c0 g_om g_omdA K3_fac (prepSecBox cid (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows) ylo_lo rh_lo K_hi)
  suffices h : GoalP (prepCandBox (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows)
      b_exact cid wL wR pL pR yL yR ylo_lo yhi_lo yhi_hi bhi_hi H0A_lo qR Ly_hi K_hi) from h hcb
  clear hcb
  conv => arg 1; rw [hprepCandBox]
  rw [hc3]; dsimp only []
  cases hband' : band (bor (Nat.beq b_exact 0) (Nat.ble 5 b_exact)) (nlt K_hi 65536)
  · intro hcb; exact absurd hcb.symm hne
  · refine (fCB_elim CandBox fCB hfCB) _ _ fun d3 hd3_e => ?_
    cases hd3 : d3 with
    | zero => intro hcb; exact absurd hcb.symm hne
    | succ dn =>
      refine (fCB_elim CandBox fCB hfCB) _ _ fun rl hrl_e => ?_
      refine hsbBranch_elim _ _ _ ?_ ?_
      · intro hcb; exact absurd hcb.symm hne
      refine (fCB_elim CandBox fCB hfCB) _ _ fun fg hfg_e => ?_
      refine (fCB_elim CandBox fCB hfCB) _ _ fun gc hgc_e => ?_
      refine (fCB_elim CandBox fCB hfCB) _ _ fun goa hgoa_e => ?_
      refine (fCB_elim CandBox fCB hfCB) _ _ fun gom hgom_e => ?_
      refine (fCB_elim CandBox fCB hfCB) _ _ fun k3 hk3_e => ?_
      intro hcb
      rw [(mkCBlq_eq_b SecBox CandBox CandBox_lq fCB hfCB mkCBlq hmkCBlq)] at hcb
      have hd3_eq : d3 = den_K3 := hd3_e
      have hrl_eq : rl = rh_lo := hrl_e
      have hfg_eq : fg = fac_g := hfg_e
      have hgc_eq : gc = g_c0 := by rw [hgc_e, hfg_eq]
      have hgoa_eq : goa = g_omdA := hgoa_e
      have hgom_eq : gom = g_om := by rw [hgom_e, hfg_eq]
      have hk3_eq : k3 = K3_fac := by rw [hk3_e, show dn + 1 = den_K3 from hd3.symm.trans hd3_eq]
      refine ⟨hband', hd3_eq ▸ hd3 ▸ Nat.succ_pos dn, ?_⟩
      rw [← hcb, hgc_eq, hgom_eq, hgoa_eq, hk3_eq, hrl_eq]
end
section
include srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef thDef hthDef cwY hcwY ValidAlpha hValidAlpha om4_v hom4_v omdA4_v homdA4_v de4_v hde4_v dA4_v hdA4_v S hS toR htoR nmin hnmin band hband bor nlt hnlt ngt fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi betaLo hbetaLo c5Lo hc5Lo c5Hi hc5Hi VRow VRow_r0 VRow_r1 VRow_r2 VRow_r3 VRow_r4 VRow_r5 VRow_r6 VTable VTable_mk Cand Cand_mk SecBox SecBox_none SecBox_s0 SecBox_p1 SecBox_p2 SecBox_lc4 CandBox CandBox_lq OCandPair OCandPair_none OCandPair_some hOCandPair_ne hOCandPair_inj H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_b1 hP_b1 P_b2 hP_b2 P_D hP_D P_dm1 hP_dm1 P_p P_w hP_w P_y hP_y P_A0 hP_A0 P_v hP_v P_H0 P_H0A hP_H0A P_β0 P_aD P_q hP_q P_ylo hP_ylo P_yhi hP_yhi P_Ly hP_Ly P_K hP_K VTableValid hVTableValid CandEval hCandEval CandPairOk hCandPairOk fCand hfCand fSB hfSB mkCand hmkCand mkSBp1 hmkSBp1 mkSBp2 hmkSBp2 mkSBlc4 hmkSBlc4 mkPairWith hmkPairWith applySecBox happlySecBox_none happlySecBox_s0 happlySecBox_p1 happlySecBox_p2 happlySecBox_lc4 applyCandBox happlyCandBox_lq prepSecBox hprepSecBox H4Facts hH4Facts nzMulLo hnzMulLo nzMulHi hnzMulHi mkLqCand hmkLqCand
lemma prepCandBox_cid03_sound (P : H4Prm) (F : H4Facts P)
    {a_v b_v : ℝ} {vL vR omL omR omdAL omdAR deL deR dAL dAR : Nat} {rows : List VRow} (hvt : VTableValid a_v b_v (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows)) (hva : a_v ≤ (P_v P)) (hvb : (P_v P) ≤ b_v)
    {b_exact cid wL wR pR yL yR ylo_lo yhi_lo yhi_hi bhi_hi qR Ly_hi K_hi b0_lo_i aD_lo_i aD_hi_i : Nat}
    {clo chi : Cand}
    (hwR_lt : wR < 65536) (hpR_lt : pR < 65536) (hyL_le : yL ≤ 65536) (hyR_le : yR ≤ 65536) (hwL_le : wL ≤ wR)
    (haD_le : aD_lo_i ≤ aD_hi_i) (haD_hi1 : aD_hi_i ≤ 65536)
    (hwL : toR wL ≤ (P_w P)) (hwR : (P_w P) ≤ toR wR) (hpR : (P_p P) ≤ toR pR)
    (hyL : toR yL ≤ (P_y P)) (hyR : (P_y P) ≤ toR yR)
    (hyloL : toR ylo_lo ≤ (P_ylo P)) (hyhiL : toR yhi_lo ≤ (P_yhi P)) (hyhiR : (P_yhi P) ≤ toR yhi_hi)
    (hbhiR : 16 * (P_yhi P) / (16 * (P_yhi P) + 1) ≤ toR bhi_hi)
    (hqR : (P_q P) ≤ toR qR) (hLy : (P_Ly P) / (P_A0 P) ≤ toR Ly_hi) (hK : (P_K P) ≤ toR K_hi)
    (hband' : band (bor (Nat.beq b_exact 0) (Nat.ble 5 b_exact)) (nlt K_hi 65536) = true)
    (hden_pos : 0 < fmulLo (Nat.mul 4 (Nat.sub 131072 (Nat.mul 2 K_hi))) (fmulLo (fmulLo (Nat.sub 65536 wR) (Nat.sub 65536 wR)) (Nat.sub 65536 pR)))
    (happly03 :
      let den_K3 := fmulLo (Nat.mul 4 (Nat.sub 131072 (Nat.mul 2 K_hi))) (fmulLo (fmulLo (Nat.sub 65536 wR) (Nat.sub 65536 wR)) (Nat.sub 65536 pR))
      let rh_lo := fdivLo (Nat.add 327680 yL) (Nat.add 327680 yhi_hi)
      let fac_g := fdivLo (Nat.sub 65536 yR) (Nat.sub 65536 wL)
      let g_c0 := fmulLo fac_g (fdivLo 65536 (Nat.add 327680 yhi_hi))
      let g_omdA := fmulHi (fdivHi (Nat.sub 65536 yL) (Nat.sub 65536 wR)) (fdivHi bhi_hi (Nat.add 327680 yhi_lo))
      let g_om := fmulLo fac_g (fdivLo 1048576 (fmulHi (Nat.add (Nat.mul 16 yR) 65536) (Nat.add (Nat.mul 16 yhi_hi) 65536)))
      let K3_fac := fdivHi (fmulHi (Nat.mul 4 (fmulHi Ly_hi Ly_hi)) qR) den_K3
      applyCandBox (CandBox_lq g_c0 g_om g_omdA K3_fac (prepSecBox cid (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows) ylo_lo rh_lo K_hi)) qR b0_lo_i aD_lo_i aD_hi_i = OCandPair_some clo chi) :
    CandPairOk P (toR b0_lo_i) (toR aD_lo_i) (toR aD_hi_i) clo chi := by
  obtain ⟨F_hb3, F_hb0, F_hb10, F_hb20, F_hD0, F_hdm1, F_hdm10, F_hr0, F_he0, F_hw0, F_h1w, F_h1p, F_h1p0, F_hy0, F_hy1, F_hA0, F_hA0e, F_hv0, F_hH0_eq, F_hH0A_eq, F_haD_eq, F_habar_eq, F_hylo0, F_hylo_le, F_hyhi_ge, F_hyhi_nn, F_hb1_w, F_hK_eq, F_hLy0, F_hK0, F_hq0, F_haD_nn, F_hom_nn, F_homd_nn⟩ := (hH4Facts P).mp F
  let den_K3 := fmulLo (Nat.mul 4 (Nat.sub 131072 (Nat.mul 2 K_hi))) (fmulLo (fmulLo (Nat.sub 65536 wR) (Nat.sub 65536 wR)) (Nat.sub 65536 pR))
  let rh_lo := fdivLo (Nat.add 327680 yL) (Nat.add 327680 yhi_hi)
  let fac_g := fdivLo (Nat.sub 65536 yR) (Nat.sub 65536 wL)
  let g_c0 := fmulLo fac_g (fdivLo 65536 (Nat.add 327680 yhi_hi))
  let g_omdA := fmulHi (fdivHi (Nat.sub 65536 yL) (Nat.sub 65536 wR)) (fdivHi bhi_hi (Nat.add 327680 yhi_lo))
  let g_om := fmulLo fac_g (fdivLo 1048576 (fmulHi (Nat.add (Nat.mul 16 yR) 65536) (Nat.add (Nat.mul 16 yhi_hi) 65536)))
  let K3_fac := fdivHi (fmulHi (Nat.mul 4 (fmulHi Ly_hi Ly_hi)) qR) den_K3
  have h1wR_eq : toR (Nat.sub 65536 wR) = 1 - toR wR := by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) (le_of_lt hwR_lt), show toR 65536 = 1 by norm_num [htoR]]
  have h1pR_eq : toR (Nat.sub 65536 pR) = 1 - toR pR := by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) (le_of_lt hpR_lt), show toR 65536 = 1 by norm_num [htoR]]
  dsimp only at happly03
  rw [(applyCandBox_lq_eq fmulLo fmulHi Cand SecBox CandBox CandBox_lq OCandPair mkCand applySecBox applyCandBox happlyCandBox_lq nzMulLo hnzMulLo nzMulHi hnzMulHi mkLqCand hmkLqCand)] at happly03
  let mkC := fun aD : Nat => mkLqCand b0_lo_i g_c0 g_om g_omdA K3_fac aD
  let r_hi := (5 + (P_y P)) / (5 + (P_yhi P))
  have hr_lo_le : toR rh_lo ≤ r_hi := (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fdivLo_sound S hS toR htoR fdivLo hfdivLo) (by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR), show toR 327680 = 5 by norm_num [htoR]]; linarith only [hyL]) (by linarith only [F_hyhi_nn]) (by rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_add toR htoR), show toR 327680 = 5 by norm_num [htoR]]; linarith only [hyhiR])
  have hr_le1 : r_hi ≤ 1 := (div_le_one (by linarith only [F_hyhi_nn])).mpr (by linarith only [F_hyhi_ge])
  have hr_nn : 0 ≤ r_hi := div_nonneg (by linarith only [F_hy0]) (by linarith only [F_hyhi_nn])
  have hK_lt_655 : K_hi < 65536 := (nlt_true_b nlt hnlt) ((band_true_b band hband) hband').2
  have hK_lt1 : (P_K P) < 1 := by
    have h2 : toR K_hi < 1 := by simp only [htoR]; have : (K_hi : ℝ) < 65536 := (by exact_mod_cast hK_lt_655); linarith only [this]
    exact lt_of_le_of_lt hK h2
  have hsec := (prepSecBox_apply_sound dRdA hdRdA dRde hdRde cwY hcwY om4_v omdA4_v homdA4_v de4_v hde4_v dA4_v hdA4_v S hS toR htoR nmin hnmin band hband bor nlt hnlt ngt fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi betaLo hbetaLo c5Lo hc5Lo c5Hi hc5Hi VRow VRow_r0 VRow_r1 VRow_r2 VRow_r3 VRow_r4 VRow_r5 VRow_r6 VTable VTable_mk Cand Cand_mk SecBox SecBox_none SecBox_s0 SecBox_p1 SecBox_p2 SecBox_lc4 OCandPair OCandPair_none OCandPair_some hOCandPair_ne hOCandPair_inj H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hmd P_hr1 P_hr0 P_he P_b hP_b P_D hP_D P_y hP_y P_A0 hP_A0 P_v hP_v P_aD VTableValid hVTableValid CandEval hCandEval fCand hfCand fSB hfSB mkCand hmkCand mkSBp1 hmkSBp1 mkSBp2 hmkSBp2 mkSBlc4 hmkSBlc4 mkPairWith hmkPairWith applySecBox happlySecBox_none happlySecBox_s0 happlySecBox_p1 happlySecBox_p2 happlySecBox_lc4 prepSecBox hprepSecBox) P hvt hva hvb hyloL hr_nn hr_le1 hr_lo_le hK
    (fun hK0' => le_antisymm (by rw [hK0', (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_zero toR htoR)] at hK; exact hK) F_hK0)
    haD_le haD_hi1
    ⟨_, _, _, _, _, (mkLqCand_eq fmulLo fmulHi Cand Cand_mk fCand hfCand mkCand hmkCand nzMulLo nzMulHi mkLqCand hmkLqCand) _ _ _ _ _ _⟩
    ⟨_, _, _, _, _, (mkLqCand_eq fmulLo fmulHi Cand Cand_mk fCand hfCand mkCand hmkCand nzMulLo nzMulHi mkLqCand hmkLqCand) _ _ _ _ _ _⟩ happly03
  obtain ⟨lam, hlam0, hlam2, hlam_cw, hsec_le⟩ := hsec
  have hA_hi_eq : 5 * ((P_r0 P) : ℝ) / (5 + (P_yhi P)) = r_hi * (P_A0 P) := by
    simp only [r_hi, hP_A0]
    have aux : ∀ (r d1 d2 : ℝ), d1 ≠ 0 → r / d2 = d1 / d2 * (r / d1) := by intros; field_simp
    exact aux (5 * ((P_r0 P) : ℝ)) (5 + (P_y P)) (5 + (P_yhi P)) (by linarith only [F_hy0])
  rw [← hA_hi_eq] at hlam_cw
  have hval := (OMA.R_mo_264127_R1_H2_R1_H4_R1.validAlpha_of_a3_H4 srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef thDef hthDef cwY hcwY ValidAlpha hValidAlpha) (P_d P) (P_m P) (P_r1 P) (P_r0 P) (P_e P) (P_hd P) (P_hmd P) (P_hr1 P) (P_hr0 P) (P_he P) (P_hr1e P) (P_hH4 P) lam hlam0 hlam2 (by simpa only [← hP_b, ← hP_D, ← hP_y, ← hP_b1, ← hP_w, ← hP_ylo, ← hP_A0, ← hP_Ly, ← hP_K] using hK_lt1) (by simpa only [← hP_b, ← hP_D, ← hP_y, ← hP_b1, ← hP_w, ← hP_ylo, ← hP_yhi, ← hP_A0, ← hP_Ly, ← hP_K] using hlam_cw)
  dsimp only at hval
  let g_y : ℝ := (P_A0 P) * (1 - (16 * (P_yhi P) / (16 * (P_yhi P) + 1)) * (1 - dRdA (P_A0 P) ((P_e P) : ℝ))) / (5 + (P_yhi P)) +
    16 * ((P_A0 P) - srR (P_A0 P) ((P_e P) : ℝ)) / ((16 * (P_y P) + 1) * (16 * (P_yhi P) + 1))
  let lead3 := 2 * (P_H0 P) - (P_b P) * g_y * ((1 - (P_y P)) / (P_b1 P))
  let pen := min (lam ^ 2 / (8 - 3 * lam) * ((P_dm1 P) - ((P_r1 P) : ℝ) / (P_b P))) (lam ^ 2 / 8 * (P_dm1 P))
  have hk_le : (2 * ((P_Ly P) / (P_A0 P))) ^ 2 * (P_q P) / (4 * (2 - 2 * (P_K P)) * (1 - (P_w P)) ^ 2 * (1 - (P_p P))) ≤ toR K3_fac := by
    refine (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fdivHi_sound S hS toR htoR fdivHi hfdivHi) (by have := F_hq0; positivity) ?_ ?_ hden_pos
    · have h4 : (2 * ((P_Ly P) / (P_A0 P))) ^ 2 ≤ toR (Nat.mul 4 (fmulHi Ly_hi Ly_hi)) := by
        rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_mul_nat toR htoR)]; push_cast
        have hsq := (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulHi_sound S hS toR htoR fmulHi hfmulHi) F_hLy0 hLy F_hLy0 hLy
        linarith only [hsq, show (2 * ((P_Ly P) / (P_A0 P))) ^ 2 = 4 * ((P_Ly P) / (P_A0 P) * ((P_Ly P) / (P_A0 P))) by ring]
      exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulHi_sound S hS toR htoR fmulHi hfmulHi) (sq_nonneg _) h4 (le_of_lt F_hq0) hqR
    · dsimp only [den_K3]
      have hK_le1 : Nat.mul 2 K_hi ≤ 131072 := nat_2mul_le_131072_b hK_lt_655
      have hc1 : toR (Nat.mul 4 (Nat.sub 131072 (Nat.mul 2 K_hi))) ≤ 4 * (2 - 2 * (P_K P)) := by
        rw [(OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_mul_nat toR htoR), (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_sub_eq toR htoR) hK_le1, (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.toR_mul_nat toR htoR), show toR 131072 = 2 by norm_num [htoR]]; push_cast; linarith only [hK]
      have hw2 : toR (fmulLo (Nat.sub 65536 wR) (Nat.sub 65536 wR)) ≤ (1 - (P_w P)) ^ 2 := by
        rw [sq]; exact (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulLo_sound S hS toR htoR fmulLo hfmulLo) (by rw [h1wR_eq]; linarith only [hwR]) (by rw [h1wR_eq]; linarith only [hwR])
      have hwp : toR (fmulLo (fmulLo (Nat.sub 65536 wR) (Nat.sub 65536 wR)) (Nat.sub 65536 pR)) ≤ (1 - (P_w P)) ^ 2 * (1 - (P_p P)) :=
        (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulLo_sound S hS toR htoR fmulLo hfmulLo) hw2 (by rw [h1pR_eq]; linarith only [hpR])
      have hfm := (OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1.fmulLo_sound S hS toR htoR fmulLo hfmulLo) hc1 hwp
      linarith only [hfm, show 4 * (2 - 2 * (P_K P)) * ((1 - (P_w P)) ^ 2 * (1 - (P_p P))) = 4 * (2 - 2 * (P_K P)) * (1 - (P_w P)) ^ 2 * (1 - (P_p P)) by ring]
  rw [hCandPairOk]; refine ⟨(lead3 * (((P_r1 P) : ℝ) / (P_b P)) + (P_b P) * (((((P_r1 P) : ℝ) / (P_b P)) * (2 * (P_K P))) ^ 2 / (4 * (2 - 2 * (P_K P)))) - (lam * (((P_r1 P) : ℝ) / (P_b P)) - pen) * ((P_e P) : ℝ)) / ((P_b1 P) * (P_b2 P)),
    ?_, fun θ hθ0 hθ1 haD_θ => ?_⟩
  · dsimp only [lead3, g_y, pen]; rw [F_hH0_eq]; simpa only [← hP_b, ← hP_D, ← hP_dm1, ← hP_y, ← hP_b1, ← hP_b2, ← hP_w, ← hP_ylo, ← hP_yhi, ← hP_A0, ← hP_Ly, ← hP_K] using hval
  · rw [div_mul_cancel₀ _ (ne_of_gt (mul_pos F_hb10 F_hb20))]
    have hpen_eq : -((lam * (((P_r1 P) : ℝ) / (P_b P)) - pen) * ((P_e P) : ℝ)) / ((P_A0 P) * (P_dm1 P)) =
        (-(lam * (P_aD P) - min (lam ^ 2 / (8 - 3 * lam) * (1 - (P_aD P))) (lam ^ 2 / 8))) / (P_v P) := by
      have hpe : pen / (P_dm1 P) = min (lam ^ 2 / (8 - 3 * lam) * (1 - (P_aD P))) (lam ^ 2 / 8) := by
        dsimp only [pen]; rw [min_div_right_nn_b (le_of_lt F_hdm10), mul_div_cancel_right₀ _ (ne_of_gt F_hdm10)]
        congr 1; rw [F_habar_eq]
        have aux : ∀ (c d a : ℝ), d ≠ 0 → c * (d - d * a) / d = c * (1 - a) := by intros; field_simp
        exact aux (lam ^ 2 / (8 - 3 * lam)) (P_dm1 P) (P_aD P) (ne_of_gt F_hdm10)
      rw [F_habar_eq]; simp only [hP_v]; rw [← hpe]
      have aux : ∀ (l d a p e A : ℝ), A ≠ 0 → e ≠ 0 → d ≠ 0 →
          -((l * (d * a) - p) * e) / (A * d) = -(l * a - p / d) / (A / e) := by intros; field_simp
      exact aux lam (P_dm1 P) (P_aD P) pen ((P_e P) : ℝ) (P_A0 P) (ne_of_gt F_hA0) (ne_of_gt F_he0) (ne_of_gt F_hdm10)
    have hlead_eq : lead3 = 2 * (P_H0 P) - (P_A0 P) * ((P_b P) * (g_y / (P_A0 P)) * ((1 - (P_y P)) / (P_b1 P))) := by
      dsimp only [lead3]; congr 1
      have aux : ∀ (A b g x : ℝ), A ≠ 0 → b * g * x = A * (b * (g / A) * x) := by intros; field_simp
      exact aux (P_A0 P) (P_b P) g_y ((1 - (P_y P)) / (P_b1 P)) (ne_of_gt F_hA0)
    have hg_le := (hgy_lower_H4 srR hsrR dRdA hdRdA srHY om4_v hom4_v omdA4_v homdA4_v S hS toR htoR fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi H4Prm P_r1 P_r0 P_e P_b P_b1 P_b2 P_D P_dm1 P_p P_w P_y P_A0 P_v hP_v P_H0 P_H0A P_β0 P_aD P_q P_ylo P_yhi P_Ly P_K H4Facts hH4Facts) P F hwR_lt hyL_le hyR_le hwL_le hwL hwR hyL hyR hyhiL hyhiR hbhiR
    have hbase := (hlq_base_H4 srHY om4_v omdA4_v de4_v S hS toR htoR fmulLo hfmulLo fmulHi hfmulHi Cand Cand_mk H4Prm P_r1 P_r0 P_e P_b P_b1 P_b2 P_D P_dm1 P_p P_w P_y P_A0 P_v P_H0 P_H0A hP_H0A P_β0 P_aD P_q hP_q P_ylo P_yhi P_Ly P_K CandEval hCandEval fCand hfCand mkCand hmkCand H4Facts hH4Facts nzMulLo hnzMulLo nzMulHi hnzMulHi mkLqCand hmkLqCand) P F (b0_lo_i := b0_lo_i) g_c0 g_om g_omdA K3_fac ((P_b P) * (g_y / (P_A0 P)) * ((1 - (P_y P)) / (P_b1 P))) 2 (by norm_num) (by linarith only [hK_lt1]) hg_le hk_le θ hθ0 hθ1 haD_θ
    have hsec_θ := hsec_le θ hθ0 hθ1 haD_θ
    have hsplit : (lead3 * (((P_r1 P) : ℝ) / (P_b P)) + (P_b P) * (((((P_r1 P) : ℝ) / (P_b P)) * (2 * (P_K P))) ^ 2 / (4 * (2 - 2 * (P_K P)))) - (lam * (((P_r1 P) : ℝ) / (P_b P)) - pen) * ((P_e P) : ℝ)) / ((P_A0 P) * (P_dm1 P)) =
        (lead3 * (((P_r1 P) : ℝ) / (P_b P)) + (P_b P) * (((((P_r1 P) : ℝ) / (P_b P)) * (2 * (P_K P))) ^ 2 / (4 * (2 - 2 * (P_K P))))) / ((P_A0 P) * (P_dm1 P)) +
        (-((lam * (((P_r1 P) : ℝ) / (P_b P)) - pen) * ((P_e P) : ℝ))) / ((P_A0 P) * (P_dm1 P)) := by ring
    have hrhs :
        ((1 - θ) * (CandEval (P_v P) (mkC aD_lo_i) + 2 * toR aD_lo_i * (toR b0_lo_i - (P_β0 P)) * om4_v (P_v P)) +
         θ * (CandEval (P_v P) (mkC aD_hi_i) + 2 * toR aD_hi_i * (toR b0_lo_i - (P_β0 P)) * om4_v (P_v P))) +
        ((1 - θ) * (CandEval (P_v P) clo - CandEval (P_v P) (mkC aD_lo_i)) +
         θ * (CandEval (P_v P) chi - CandEval (P_v P) (mkC aD_hi_i))) =
        (1 - θ) * (CandEval (P_v P) clo + 2 * toR aD_lo_i * (toR b0_lo_i - (P_β0 P)) * om4_v (P_v P)) +
        θ * (CandEval (P_v P) chi + 2 * toR aD_hi_i * (toR b0_lo_i - (P_β0 P)) * om4_v (P_v P)) := by ring
    rw [hsplit, hlead_eq, hpen_eq]; linarith only [hbase, hsec_θ, hrhs]
end
end S2bInternal
section
include srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef thDef hthDef xVDef hxVDef cwY hcwY ValidAlpha hValidAlpha om4_v hom4_v omdA4_v homdA4_v de4_v hde4_v dA4_v hdA4_v S hS toR htoR nmin hnmin nmax hnmax band hband bor nlt hnlt ngt hngt fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi mulDivHi hmulDivHi betaLo hbetaLo betaHi hbetaHi c5Lo hc5Lo c5Hi hc5Hi VRow VRow_r0 VRow_r1 VRow_r2 VRow_r3 VRow_r4 VRow_r5 VRow_r6 VTable VTable_mk Cand Cand_mk SecBox SecBox_none SecBox_s0 SecBox_p1 SecBox_p2 SecBox_lc4 CandBox CandBox_none CandBox_lq CandBox_q7 CandBox_a1 OCandPair OCandPair_none OCandPair_some hOCandPair_ne hOCandPair_inj sbBranch hsbBranch_elim H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hm P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_b1 hP_b1 P_b2 hP_b2 P_D hP_D P_dm1 hP_dm1 P_p hP_p P_w hP_w P_y hP_y P_A0 hP_A0 P_v hP_v P_H0 hP_H0 P_H0A hP_H0A P_β0 hP_β0 P_aD hP_aD P_q hP_q P_ylo hP_ylo P_yhi hP_yhi P_Ly hP_Ly P_K hP_K VTableValid hVTableValid CandEval hCandEval CandPairOk hCandPairOk fCand hfCand fSB hfSB fCB hfCB mkCand hmkCand mkSBp1 hmkSBp1 mkSBp2 hmkSBp2 mkSBlc4 hmkSBlc4 mkCBlq hmkCBlq mkCBq7 hmkCBq7 mkCBa1 hmkCBa1 mkPairWith hmkPairWith mkM0t hmkM0t applySecBox happlySecBox_none happlySecBox_s0 happlySecBox_p1 happlySecBox_p2 happlySecBox_lc4 applyCandBox happlyCandBox_none happlyCandBox_lq happlyCandBox_q7 happlyCandBox_a1 prepSecBox hprepSecBox prepCandBox hprepCandBox
lemma prepCandBox_apply_sound (P : H4Prm) {a_v b_v : ℝ} {vL vR omL omR omdAL omdAR deL deR dAL dAR : Nat} {rows : List VRow}
    (hvt : VTableValid a_v b_v (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows)) (hva : a_v ≤ (P_v P)) (hvb : (P_v P) ≤ b_v)
    {b_exact cid wL wR pL pR yL yR ylo_lo yhi_lo yhi_hi bhi_hi H0A_lo qR Ly_hi K_hi b0_lo_i aD_lo_i aD_hi_i : Nat}
    {clo chi : Cand}
    (hwR_lt : wR < 65536) (hpR_lt : pR < 65536) (hyL_le : yL ≤ 65536) (hyR_le : yR ≤ 65536) (hwL_le : wL ≤ wR)
    (haD_le : aD_lo_i ≤ aD_hi_i) (haD_hi1 : aD_hi_i ≤ 65536)
    (hwL : toR wL ≤ (P_w P)) (hwR : (P_w P) ≤ toR wR) (hpL : toR pL ≤ (P_p P)) (hpR : (P_p P) ≤ toR pR)
    (hyL : toR yL ≤ (P_y P)) (hyR : (P_y P) ≤ toR yR)
    (hyloL : toR ylo_lo ≤ (P_ylo P)) (hyhiL : toR yhi_lo ≤ (P_yhi P)) (hyhiR : (P_yhi P) ≤ toR yhi_hi)
    (hbhiR : 16 * (P_yhi P) / (16 * (P_yhi P) + 1) ≤ toR bhi_hi)
    (hH0AL : toR H0A_lo ≤ (P_H0A P)) (hqR : (P_q P) ≤ toR qR)
    (hLy : (P_Ly P) / (P_A0 P) ≤ toR Ly_hi) (hK : (P_K P) ≤ toR K_hi)
    (happly : applyCandBox (prepCandBox (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows) b_exact cid wL wR pL pR yL yR ylo_lo yhi_lo yhi_hi bhi_hi H0A_lo qR Ly_hi K_hi)
      qR b0_lo_i aD_lo_i aD_hi_i = OCandPair_some clo chi) :
    CandPairOk P (toR b0_lo_i) (toR aD_lo_i) (toR aD_hi_i) clo chi := by
  let _HF : H4Prm → Prop := fun P => ((3 : ℝ) ≤ (P_b P) ∧ 0 < (P_b P) ∧ 0 < (P_b1 P) ∧ 0 < (P_b2 P) ∧ 0 < (P_D P) ∧ (P_dm1 P) = (P_D P) + 1 ∧ 0 < (P_dm1 P) ∧ (0 : ℝ) < ((P_r0 P) : ℝ) ∧ (0 : ℝ) < ((P_e P) : ℝ) ∧ 0 < (P_w P) ∧ 0 < 1 - (P_w P) ∧ 1 - (P_p P) = (P_D P) / (P_dm1 P) ∧ 0 < 1 - (P_p P) ∧ 0 < (P_y P) ∧ (P_y P) ≤ 1 ∧ 0 < (P_A0 P) ∧ (P_A0 P) ≤ ((P_e P) : ℝ) ∧ 0 < (P_v P) ∧ (P_H0 P) = srHY (P_y P) ((P_r0 P) : ℝ) ((P_e P) : ℝ) ∧ (P_H0A P) = 1 - (P_β0 P) * om4_v (P_v P) ∧ (P_aD P) = (((P_r1 P) : ℝ) / (P_b P)) / (P_dm1 P) ∧ ((P_r1 P) : ℝ) / (P_b P) = (P_dm1 P) * (P_aD P) ∧ 0 ≤ (P_ylo P) ∧ (P_ylo P) ≤ (P_y P) ∧ (P_y P) ≤ (P_yhi P) ∧ 0 ≤ (P_yhi P) ∧ (P_b1 P) = (P_b P) * (1 - (P_w P)) ∧ (P_K P) = ((P_Ly P) / (P_A0 P)) * (P_q P) / (1 - (P_w P)) ∧ 0 ≤ (P_Ly P) / (P_A0 P) ∧ 0 ≤ (P_K P) ∧ 0 < (P_q P) ∧ 0 ≤ (P_aD P) ∧ 0 ≤ om4_v (P_v P) ∧ 0 ≤ omdA4_v (P_v P))
  let _nL : Nat → Nat → Nat := fun aD g => match g with | 0 => 0 | _ => fmulLo aD g
  let _nH : Nat → Nat → Nat := fun aD g => match g with | 0 => 0 | _ => fmulHi aD g
  let _mLC : Nat → Nat → Nat → Nat → Nat → Nat → Cand := fun b0_lo_i g_c0 g_om g_omdA k_quad aD => mkCand (Nat.add (Nat.mul 2 aD) (fmulHi (fmulHi aD aD) k_quad)) (_nL aD g_c0) 0 (Nat.add (Nat.mul 2 (fmulLo aD b0_lo_i)) (_nL aD g_om)) (_nH aD g_omdA) 0 0 0 0
  let _yt : Nat → Nat → Nat → Nat := fun W K_hi yt1 => match ngt W K_hi with | true => nmin yt1 (fdivHi K_hi (Nat.mul 16 (Nat.sub W K_hi))) | false => yt1
  let _yh : Nat → Nat → Nat → Nat := fun wL wR yR => match Nat.ble yR wL with | true => 0 | false => fdivHi (Nat.sub yR wL) (Nat.sub 65536 wR)
  let _gr : Nat → Nat → Nat := fun gy_hi Ly_lo => match Ly_lo with | 0 => 65536 | _ => nmin 65536 (fdivHi gy_hi Ly_lo)
  have F : _HF P := (H4Facts_of srR hsrR dRdA hdRdA srHY hsrHY srHDef hsrHDef om4_v hom4_v omdA4_v homdA4_v H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_b1 hP_b1 P_b2 hP_b2 P_D hP_D P_dm1 hP_dm1 P_p hP_p P_w hP_w P_y hP_y P_A0 hP_A0 P_v hP_v P_H0 hP_H0 P_H0A hP_H0A P_β0 hP_β0 P_aD hP_aD P_q hP_q P_ylo hP_ylo P_yhi hP_yhi P_Ly hP_Ly P_K hP_K) P
  generalize hcb : prepCandBox (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows) b_exact cid wL wR pL pR yL yR ylo_lo yhi_lo yhi_hi bhi_hi H0A_lo qR Ly_hi K_hi = cb at happly
  have hne := (applyCandBox_ne_none Cand CandBox CandBox_none OCandPair OCandPair_none OCandPair_some hOCandPair_ne applyCandBox happlyCandBox_none) happly
  cases hc3 : Nat.ble cid 3
  · cases hc4 : Nat.beq cid 4
    · cases hc8 : Nat.ble cid 8
      · cases hc9 : Nat.beq cid 9
        · rw [hprepCandBox] at hcb
          rw [hc3, hc4, hc8, hc9] at hcb; dsimp (config := { zeta := false, zetaHave := false, zetaDelta := false }) only [] at hcb
          rw [(mkCBa1_eq_b CandBox CandBox_a1 fCB hfCB mkCBa1 hmkCBa1)] at hcb; rw [← hcb] at happly
          exact (prepCandBox_cid10_sound srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef thDef hthDef xVDef hxVDef cwY hcwY ValidAlpha hValidAlpha om4_v hom4_v omdA4_v de4_v S hS toR htoR nmin hnmin ngt hngt fmulLo hfmulLo fmulHi hfmulHi fdivHi hfdivHi Cand Cand_mk CandBox CandBox_a1 OCandPair OCandPair_some hOCandPair_inj H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hm P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_b1 hP_b1 P_b2 hP_b2 P_D hP_D P_dm1 P_p P_w hP_w P_y hP_y P_A0 hP_A0 P_v hP_v P_H0 hP_H0 P_H0A hP_H0A P_β0 P_aD P_q P_ylo hP_ylo P_yhi P_Ly hP_Ly P_K CandEval hCandEval CandPairOk hCandPairOk fCand hfCand mkCand hmkCand mkM0t hmkM0t applyCandBox happlyCandBox_a1 _HF (fun _ => Iff.rfl)) P F hwR_lt hyL_le hwL hwR hyL hyR hyloL hH0AL hLy happly
        · exact (prepCandBox_cid9_extract nmin nmax band bor nlt ngt fmulLo fmulHi fdivLo fdivHi betaLo betaHi c5Lo VRow VTable VTable_mk SecBox SecBox_s0 CandBox CandBox_none CandBox_lq sbBranch fCB hfCB mkCBlq hmkCBlq mkCBq7 mkCBa1 mkM0t prepSecBox prepCandBox hprepCandBox _yt (fun _ _ _ => rfl) _yh (fun _ _ _ => rfl) _gr (fun _ _ => rfl)) hc3 hc4 hc8 hc9 hcb hne fun
            _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22
            hband' hygt hlt2 hden_pos hcb_eq =>
            (prepCandBox_cid9_sound srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef thDef hthDef cwY hcwY ValidAlpha hValidAlpha om4_v hom4_v omdA4_v homdA4_v de4_v hde4_v dA4_v hdA4_v S hS toR htoR nmin hnmin nmax hnmax band hband nlt hnlt ngt hngt fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi betaLo hbetaLo betaHi hbetaHi c5Lo hc5Lo VRow VRow_r0 VRow_r1 VRow_r2 VRow_r3 VRow_r4 VRow_r5 VRow_r6 VTable VTable_mk Cand Cand_mk SecBox SecBox_s0 CandBox CandBox_lq OCandPair OCandPair_some hOCandPair_inj H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_b1 hP_b1 P_b2 hP_b2 P_D hP_D P_dm1 P_p P_w hP_w P_y hP_y P_A0 hP_A0 P_v hP_v P_H0 P_H0A hP_H0A P_β0 P_aD P_q hP_q P_ylo hP_ylo P_yhi hP_yhi P_Ly hP_Ly P_K hP_K VTableValid hVTableValid CandEval hCandEval CandPairOk hCandPairOk fCand hfCand mkCand hmkCand applySecBox happlySecBox_s0 applyCandBox happlyCandBox_lq _HF (fun _ => Iff.rfl) _nL (fun _ _ => rfl) _nH (fun _ _ => rfl) _mLC (fun _ _ _ _ _ _ => rfl) _yt (fun _ _ _ => rfl) _yh (fun _ _ _ => rfl) _gr (fun _ _ => rfl)) P F hvt hva hvb hwR_lt hpR_lt hyL_le hyR_le hwL_le
              hwL hwR hpR hyL hyR hyhiL hyhiR hbhiR hqR hLy hK
              h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22
              hband' hygt hlt2 hden_pos (hcb_eq ▸ happly)
      · obtain ⟨hlt2, hden_pos, hcb_eq⟩ := (prepCandBox_cid58_extract nmin nmax band bor nlt ngt fmulLo fmulHi fdivLo fdivHi betaLo betaHi c5Lo VRow VTable VTable_mk SecBox SecBox_s0 CandBox CandBox_none CandBox_lq sbBranch hsbBranch_elim fCB hfCB mkCBlq hmkCBlq mkCBq7 mkCBa1 mkM0t prepSecBox prepCandBox hprepCandBox) hc3 hc4 hc8 hcb hne
        rw [hcb_eq] at happly
        exact (prepCandBox_cid58_sound srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef thDef hthDef cwY hcwY ValidAlpha hValidAlpha om4_v omdA4_v homdA4_v de4_v hde4_v dA4_v hdA4_v S hS toR htoR nmin hnmin band hband bor nlt hnlt ngt fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi betaLo hbetaLo c5Lo hc5Lo c5Hi hc5Hi VRow VRow_r0 VRow_r1 VRow_r2 VRow_r3 VRow_r4 VRow_r5 VRow_r6 VTable VTable_mk Cand Cand_mk SecBox SecBox_none SecBox_s0 SecBox_p1 SecBox_p2 SecBox_lc4 CandBox CandBox_lq OCandPair OCandPair_none OCandPair_some hOCandPair_ne hOCandPair_inj H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_b1 hP_b1 P_b2 hP_b2 P_D hP_D P_dm1 hP_dm1 P_p P_w hP_w P_y hP_y P_A0 hP_A0 P_v hP_v P_H0 P_H0A hP_H0A P_β0 P_aD P_q hP_q P_ylo hP_ylo P_yhi P_Ly hP_Ly P_K hP_K VTableValid hVTableValid CandEval hCandEval CandPairOk hCandPairOk fCand hfCand fSB hfSB mkCand hmkCand mkSBp1 hmkSBp1 mkSBp2 hmkSBp2 mkSBlc4 hmkSBlc4 mkPairWith hmkPairWith applySecBox happlySecBox_none happlySecBox_s0 happlySecBox_p1 happlySecBox_p2 happlySecBox_lc4 applyCandBox happlyCandBox_lq prepSecBox hprepSecBox _HF (fun _ => Iff.rfl) _nL (fun _ _ => rfl) _nH (fun _ _ => rfl) _mLC (fun _ _ _ _ _ _ => rfl)) P F hvt hva hvb hwR_lt hpR_lt haD_le haD_hi1
          hwR hpR hyloL hqR hLy hK hlt2 hden_pos happly
    · rw [hprepCandBox] at hcb
      rw [hc3, hc4] at hcb; dsimp (config := { zeta := false, zetaHave := false, zetaDelta := false }) only [] at hcb
      rw [(mkCBq7_eq_b CandBox CandBox_q7 fCB hfCB mkCBq7 hmkCBq7)] at hcb; rw [← hcb] at happly
      exact (prepCandBox_cid4_sound srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef thDef hthDef xVDef hxVDef cwY hcwY ValidAlpha hValidAlpha om4_v hom4_v omdA4_v de4_v S hS toR htoR nmin hnmin ngt hngt fmulLo hfmulLo fmulHi hfmulHi fdivHi hfdivHi mulDivHi hmulDivHi Cand Cand_mk CandBox CandBox_q7 OCandPair OCandPair_some hOCandPair_inj H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hm P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_b1 hP_b1 P_b2 hP_b2 P_D hP_D P_dm1 P_p P_w hP_w P_y hP_y P_A0 hP_A0 P_v hP_v P_H0 hP_H0 P_H0A hP_H0A P_β0 P_aD P_q hP_q P_ylo hP_ylo P_yhi P_Ly hP_Ly P_K hP_K CandEval hCandEval CandPairOk hCandPairOk fCand hfCand mkCand hmkCand mkM0t hmkM0t applyCandBox happlyCandBox_q7 _HF (fun _ => Iff.rfl)) P F hwR_lt hpR_lt hyL_le hwL hwR hpL hpR hyL hyR hyloL hH0AL hqR hLy hK happly
  · obtain ⟨hband', hden_pos, hcb_eq⟩ := (prepCandBox_cid03_extract nmin nmax band bor nlt ngt fmulLo fmulHi fdivLo fdivHi betaLo betaHi c5Lo VRow VTable VTable_mk SecBox SecBox_s0 CandBox CandBox_none CandBox_lq sbBranch hsbBranch_elim fCB hfCB mkCBlq hmkCBlq mkCBq7 mkCBa1 mkM0t prepSecBox prepCandBox hprepCandBox) hc3 hcb hne
    rw [hcb_eq] at happly
    exact (prepCandBox_cid03_sound srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef thDef hthDef cwY hcwY ValidAlpha hValidAlpha om4_v hom4_v omdA4_v homdA4_v de4_v hde4_v dA4_v hdA4_v S hS toR htoR nmin hnmin band hband bor nlt hnlt ngt fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi betaLo hbetaLo c5Lo hc5Lo c5Hi hc5Hi VRow VRow_r0 VRow_r1 VRow_r2 VRow_r3 VRow_r4 VRow_r5 VRow_r6 VTable VTable_mk Cand Cand_mk SecBox SecBox_none SecBox_s0 SecBox_p1 SecBox_p2 SecBox_lc4 CandBox CandBox_lq OCandPair OCandPair_none OCandPair_some hOCandPair_ne hOCandPair_inj H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_b1 hP_b1 P_b2 hP_b2 P_D hP_D P_dm1 hP_dm1 P_p P_w hP_w P_y hP_y P_A0 hP_A0 P_v hP_v P_H0 P_H0A hP_H0A P_β0 P_aD P_q hP_q P_ylo hP_ylo P_yhi hP_yhi P_Ly hP_Ly P_K hP_K VTableValid hVTableValid CandEval hCandEval CandPairOk hCandPairOk fCand hfCand fSB hfSB mkCand hmkCand mkSBp1 hmkSBp1 mkSBp2 hmkSBp2 mkSBlc4 hmkSBlc4 mkPairWith hmkPairWith applySecBox happlySecBox_none happlySecBox_s0 happlySecBox_p1 happlySecBox_p2 happlySecBox_lc4 applyCandBox happlyCandBox_lq prepSecBox hprepSecBox _HF (fun _ => Iff.rfl) _nL (fun _ _ => rfl) _nH (fun _ _ => rfl) _mLC (fun _ _ _ _ _ _ => rfl)) P F hvt hva hvb hwR_lt hpR_lt hyL_le hyR_le hwL_le haD_le haD_hi1
      hwL hwR hpR hyL hyR hyloL hyhiL hyhiR hbhiR hqR hLy hK hband' hden_pos happly
end
section
include band bor ngt fmulLo fmulHi Cand Cand_mk hCand_inj SecBox SecBox_none SecBox_s0 SecBox_p1 SecBox_p2 SecBox_lc4 hSecBox_cases OCandPair OCandPair_none OCandPair_some hOCandPair_ne hOCandPair_inj fCand hfCand mkCand hmkCand mkPairWith hmkPairWith applySecBox happlySecBox_none happlySecBox_s0 happlySecBox_p1 happlySecBox_p2 happlySecBox_lc4
lemma applySecBox_c0_eq (sb : SecBox) (aD_lo aD_hi : Nat)
    {bl0 bl1 bl2 bl3 bl4 bl5 bl6 bl7 bl8 bh0 bh1 bh2 bh3 bh4 bh5 bh6 bh7 bh8
     l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 : Nat}
    (h : applySecBox sb aD_lo aD_hi
      (Cand_mk bl0 bl1 bl2 bl3 bl4 bl5 bl6 bl7 bl8)
      (Cand_mk bh0 bh1 bh2 bh3 bh4 bh5 bh6 bh7 bh8) =
      OCandPair_some (Cand_mk l0 l1 l2 l3 l4 l5 l6 l7 l8) (Cand_mk h0 h1 h2 h3 h4 h5 h6 h7 h8)) :
    l0 = bl0 ∧ h0 = bh0 := by
  refine hSecBox_cases (fun sb => applySecBox sb aD_lo aD_hi
      (Cand_mk bl0 bl1 bl2 bl3 bl4 bl5 bl6 bl7 bl8)
      (Cand_mk bh0 bh1 bh2 bh3 bh4 bh5 bh6 bh7 bh8) =
      OCandPair_some (Cand_mk l0 l1 l2 l3 l4 l5 l6 l7 l8) (Cand_mk h0 h1 h2 h3 h4 h5 h6 h7 h8) →
      l0 = bl0 ∧ h0 = bh0) ?_ ?_ ?_ ?_ ?_ sb h
  · intro h; rw [happlySecBox_none] at h; exact absurd h (hOCandPair_ne _ _)
  · intro h; rw [happlySecBox_s0] at h
    obtain ⟨h1, h2⟩ := hOCandPair_inj _ _ _ _ h
    exact ⟨(hCand_inj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1).1.symm, (hCand_inj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h2).1.symm⟩
  · intro s1 c1 lp0 ln0 lom lde h; rw [happlySecBox_p1] at h; dsimp only [] at h
    split at h
    · exact absurd h (hOCandPair_ne _ _)
    · rw [hmkPairWith, (mkCand_eq_b Cand Cand_mk fCand hfCand mkCand hmkCand), (mkCand_eq_b Cand Cand_mk fCand hfCand mkCand hmkCand)] at h
      obtain ⟨h1, h2⟩ := hOCandPair_inj _ _ _ _ h
      exact ⟨(hCand_inj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1).1.symm, (hCand_inj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h2).1.symm⟩
  · intro s2 c2 lp0 ln0 lom lde h; rw [happlySecBox_p2] at h; dsimp only [] at h
    split at h
    · exact absurd h (hOCandPair_ne _ _)
    · rw [hmkPairWith, (mkCand_eq_b Cand Cand_mk fCand hfCand mkCand hmkCand), (mkCand_eq_b Cand Cand_mk fCand hfCand mkCand hmkCand)] at h
      obtain ⟨h1, h2⟩ := hOCandPair_inj _ _ _ _ h
      exact ⟨(hCand_inj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1).1.symm, (hCand_inj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h2).1.symm⟩
  · intro lc pen1 pen2 h; rw [happlySecBox_lc4] at h; dsimp only [] at h
    split at h
    · exact absurd h (hOCandPair_ne _ _)
    · split at h
      · exact absurd h (hOCandPair_ne _ _)
      · rw [hmkPairWith, (mkCand_eq_b Cand Cand_mk fCand hfCand mkCand hmkCand), (mkCand_eq_b Cand Cand_mk fCand hfCand mkCand hmkCand)] at h
        obtain ⟨h1, h2⟩ := hOCandPair_inj _ _ _ _ h
        exact ⟨(hCand_inj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1).1.symm, (hCand_inj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h2).1.symm⟩
end
section
include band bor ngt fmulLo fmulHi mulDivHi Cand Cand_mk hCand_inj SecBox SecBox_none SecBox_s0 SecBox_p1 SecBox_p2 SecBox_lc4 hSecBox_cases CandBox CandBox_none CandBox_lq CandBox_q7 CandBox_a1 hCandBox_cases OCandPair OCandPair_none OCandPair_some hOCandPair_ne hOCandPair_inj fCand hfCand mkCand hmkCand mkPairWith hmkPairWith applySecBox happlySecBox_none happlySecBox_s0 happlySecBox_p1 happlySecBox_p2 happlySecBox_lc4 applyCandBox happlyCandBox_none happlyCandBox_lq happlyCandBox_q7 happlyCandBox_a1
lemma applyCandBox_c0_ge (cb : CandBox) (qR b0_lo aD_lo aD_hi : Nat)
    {l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 : Nat}
    (h : applyCandBox cb qR b0_lo aD_lo aD_hi = OCandPair_some (Cand_mk l0 l1 l2 l3 l4 l5 l6 l7 l8) (Cand_mk h0 h1 h2 h3 h4 h5 h6 h7 h8)) :
    2 * aD_lo ≤ l0 ∧ 2 * aD_hi ≤ h0 := by
  refine hCandBox_cases (fun cb => applyCandBox cb qR b0_lo aD_lo aD_hi =
      OCandPair_some (Cand_mk l0 l1 l2 l3 l4 l5 l6 l7 l8) (Cand_mk h0 h1 h2 h3 h4 h5 h6 h7 h8) →
      2 * aD_lo ≤ l0 ∧ 2 * aD_hi ≤ h0) ?_ ?_ ?_ ?_ cb h
  · intro h; rw [happlyCandBox_none] at h; exact absurd h (hOCandPair_ne _ _)
  · intro g_c0 g_om g_omdA k_quad sb h
    rw [happlyCandBox_lq] at h; dsimp only [] at h; rw [(mkCand_eq_b Cand Cand_mk fCand hfCand mkCand hmkCand), (mkCand_eq_b Cand Cand_mk fCand hfCand mkCand hmkCand)] at h
    have ⟨hl, hh⟩ := (applySecBox_c0_eq band bor ngt fmulLo fmulHi Cand Cand_mk hCand_inj SecBox SecBox_none SecBox_s0 SecBox_p1 SecBox_p2 SecBox_lc4 hSecBox_cases OCandPair OCandPair_none OCandPair_some hOCandPair_ne hOCandPair_inj fCand hfCand mkCand hmkCand mkPairWith hmkPairWith applySecBox happlySecBox_none happlySecBox_s0 happlySecBox_p1 happlySecBox_p2 happlySecBox_lc4) sb aD_lo aD_hi h
    rw [hl, hh]; exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  · intro Ly_w exM den8 h
    rw [happlyCandBox_q7] at h; dsimp only [] at h; rw [(mkCand_eq_b Cand Cand_mk fCand hfCand mkCand hmkCand), (mkCand_eq_b Cand Cand_mk fCand hfCand mkCand hmkCand)] at h
    obtain ⟨h1, h2⟩ := hOCandPair_inj _ _ _ _ h
    rw [← (hCand_inj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1).1, ← (hCand_inj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h2).1]
    exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  · intro M0t_hi h
    rw [happlyCandBox_a1] at h; rw [(mkCand_eq_b Cand Cand_mk fCand hfCand mkCand hmkCand), (mkCand_eq_b Cand Cand_mk fCand hfCand mkCand hmkCand)] at h
    obtain ⟨h1, h2⟩ := hOCandPair_inj _ _ _ _ h
    rw [← (hCand_inj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1).1, ← (hCand_inj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h2).1]
    exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
end
end SoundS2b

end OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
