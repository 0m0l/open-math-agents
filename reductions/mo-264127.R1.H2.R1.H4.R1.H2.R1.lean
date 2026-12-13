import OMAReductions.R_mo_264127_R1_H2_R1_H4_R1
import Mathlib
namespace OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1
def H1 : Prop :=
  ∀ d m r1 r0 e : ℕ, 8 ≤ d → 1 ≤ m → m + 3 ≤ d → d - m < r1 → 1 ≤ r0 → 1 ≤ e →
  r1 + e ≤ (d - 1) * (d - m) →
  let srH : ℕ → ℕ → ℕ → ℕ → ℝ := fun k a1 a0 ae =>
  if a1 ≤ d - k then min (a0 : ℝ) ae else
  let ys := ((a1 : ℝ) - ↑(d - k)) / (↑(d - 2) * ↑(d - k))
  let A := 5 * (a0 : ℝ) / (5 + ys); let β := 16 * ys / (16 * ys + 1)
  let R := if A + ae = 0 then 0 else A * ae * (A ^ 2 + 3 * A * ae + (ae : ℝ) ^ 2) / (A + ae) ^ 3
  (1 - β) * min A ae + β * R
  let th : ℕ → ℕ → ℕ → ℕ → ℝ := fun k a1 a0 ae =>
  if k ≤ d - 2 then (((a1 : ℝ) + srH k a1 a0 ae) / ↑(d - k) - k) / ↑(d - 1 - k) else 0
  let xV : ℕ → ℝ → ℝ := fun k θ => (k : ℝ) + θ * ((d : ℝ) - 1 - k)
  let y : ℝ := ((r1 : ℝ) - ↑(d - m)) / (↑(d - 2) * ↑(d - m))
  5 * r0 ≤ (5 + y) * e → 1 / 1024 < xV m (th m r1 r0 e) / ↑(d - 1) → d - m ≤ 17 → m = 1 →
  ∃ α : ℝ, 0 ≤ α ∧
  (∀ (a du w : Fin (d - m) → ℕ), (∑ r, a r = r1) → (∑ r, w r = e) →
  (∀ r, a r + du r + w r ≤ d - 1 ∧ du r ≤ d - m - 1 ∧ r1 - a r + du r + (e - w r) ≤ (d - 1) * (d - m - 1)) →
  -α ≤ ∑ r, (a r : ℝ) * (th m r1 r0 e - th (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r))) ∧
  (∀ c, c ≤ d - m ∧ c ≤ d - 1 ∧ c ≤ e →
  let θ0 := th m r1 r0 e; let θW := th m (r1 + c) (r0 + d - 2 - c) (e - c)
  let H0 := srH m r1 r0 e; let μ0 := ↑(d - m) * xV m θ0; let μW := ↑(d - m) * xV m θW
  let x1 := xV (m + 1) θ0; let C1 := (↑(d - (m + 1)) : ℝ) * ↑(d - 1 - (m + 1))
  let B1 := ∑ j ∈ Finset.Ico (m + 1) (d - 1), ↑(d - 1 - j) / (xV j θ0 * (xV j θ0 - 1))
  let P1 := ∏ j ∈ Finset.Ico (m + 1) (d - 1), xV j (max θ0 θW) * (xV j θ0 - 1) / (xV j θ0 * (xV j (max θ0 θW) - 1))
  let Q0 := H0 * ↑(d - m) - (r0 - H0) * max 0 (μW - μ0) / (xV m θ0 - 1) - r0 * max μ0 μW * (1 - P1)
  let Mlin := max 0 (max μ0 μW - ↑(d - (m + 1)) * x1 - 1) * B1 + C1 / x1
  let Mc := ↑(d - (m + 1)) * xV (m + 2) θ0 *
  ∑ j ∈ Finset.Ico (m + 2) (d - 1), ↑(d - 1 - j) / (xV j θ0 * (xV j θ0 - 1))
  α * (Mlin + (1 - 1 / x1) * Mc) ≤ Q0 ∧ α * (Mlin + Mc) ≤ H0 + Q0)
def H2 : Prop :=
  ∀ d m r1 r0 e : ℕ, 8 ≤ d → 1 ≤ m → m + 3 ≤ d → d - m < r1 → 1 ≤ r0 → 1 ≤ e →
  r1 + e ≤ (d - 1) * (d - m) →
  let srH : ℕ → ℕ → ℕ → ℕ → ℝ := fun k a1 a0 ae =>
  if a1 ≤ d - k then min (a0 : ℝ) ae else
  let ys := ((a1 : ℝ) - ↑(d - k)) / (↑(d - 2) * ↑(d - k))
  let A := 5 * (a0 : ℝ) / (5 + ys); let β := 16 * ys / (16 * ys + 1)
  let R := if A + ae = 0 then 0 else A * ae * (A ^ 2 + 3 * A * ae + (ae : ℝ) ^ 2) / (A + ae) ^ 3
  (1 - β) * min A ae + β * R
  let th : ℕ → ℕ → ℕ → ℕ → ℝ := fun k a1 a0 ae =>
  if k ≤ d - 2 then (((a1 : ℝ) + srH k a1 a0 ae) / ↑(d - k) - k) / ↑(d - 1 - k) else 0
  let xV : ℕ → ℝ → ℝ := fun k θ => (k : ℝ) + θ * ((d : ℝ) - 1 - k)
  let y : ℝ := ((r1 : ℝ) - ↑(d - m)) / (↑(d - 2) * ↑(d - m))
  5 * r0 ≤ (5 + y) * e → 1 / 1024 < xV m (th m r1 r0 e) / ↑(d - 1) → d - m ≤ 17 → 2 ≤ m →
  ∃ α : ℝ, 0 ≤ α ∧
  (∀ (a du w : Fin (d - m) → ℕ), (∑ r, a r = r1) → (∑ r, w r = e) →
  (∀ r, a r + du r + w r ≤ d - 1 ∧ du r ≤ d - m - 1 ∧ r1 - a r + du r + (e - w r) ≤ (d - 1) * (d - m - 1)) →
  -α ≤ ∑ r, (a r : ℝ) * (th m r1 r0 e - th (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r))) ∧
  (∀ c, c ≤ d - m ∧ c ≤ d - 1 ∧ c ≤ e →
  let θ0 := th m r1 r0 e; let θW := th m (r1 + c) (r0 + d - 2 - c) (e - c)
  let H0 := srH m r1 r0 e; let μ0 := ↑(d - m) * xV m θ0; let μW := ↑(d - m) * xV m θW
  let x1 := xV (m + 1) θ0; let C1 := (↑(d - (m + 1)) : ℝ) * ↑(d - 1 - (m + 1))
  let B1 := ∑ j ∈ Finset.Ico (m + 1) (d - 1), ↑(d - 1 - j) / (xV j θ0 * (xV j θ0 - 1))
  let P1 := ∏ j ∈ Finset.Ico (m + 1) (d - 1), xV j (max θ0 θW) * (xV j θ0 - 1) / (xV j θ0 * (xV j (max θ0 θW) - 1))
  let Q0 := H0 * ↑(d - m) - (r0 - H0) * max 0 (μW - μ0) / (xV m θ0 - 1) - r0 * max μ0 μW * (1 - P1)
  let Mlin := max 0 (max μ0 μW - ↑(d - (m + 1)) * x1 - 1) * B1 + C1 / x1
  let Mc := ↑(d - (m + 1)) * xV (m + 2) θ0 *
  ∑ j ∈ Finset.Ico (m + 2) (d - 1), ↑(d - 1 - j) / (xV j θ0 * (xV j θ0 - 1))
  α * (Mlin + (1 - 1 / x1) * Mc) ≤ Q0 ∧ α * (Mlin + Mc) ≤ H0 + Q0)
def H3 : Prop :=
  ∀ d m r1 r0 e : ℕ, 8 ≤ d → 1 ≤ m → m + 3 ≤ d → d - m < r1 → 1 ≤ r0 → 1 ≤ e →
  r1 + e ≤ (d - 1) * (d - m) →
  let srH : ℕ → ℕ → ℕ → ℕ → ℝ := fun k a1 a0 ae =>
  if a1 ≤ d - k then min (a0 : ℝ) ae else
  let ys := ((a1 : ℝ) - ↑(d - k)) / (↑(d - 2) * ↑(d - k))
  let A := 5 * (a0 : ℝ) / (5 + ys); let β := 16 * ys / (16 * ys + 1)
  let R := if A + ae = 0 then 0 else A * ae * (A ^ 2 + 3 * A * ae + (ae : ℝ) ^ 2) / (A + ae) ^ 3
  (1 - β) * min A ae + β * R
  let th : ℕ → ℕ → ℕ → ℕ → ℝ := fun k a1 a0 ae =>
  if k ≤ d - 2 then (((a1 : ℝ) + srH k a1 a0 ae) / ↑(d - k) - k) / ↑(d - 1 - k) else 0
  let xV : ℕ → ℝ → ℝ := fun k θ => (k : ℝ) + θ * ((d : ℝ) - 1 - k)
  let y : ℝ := ((r1 : ℝ) - ↑(d - m)) / (↑(d - 2) * ↑(d - m))
  5 * r0 ≤ (5 + y) * e → 1 / 1024 < xV m (th m r1 r0 e) / ↑(d - 1) → 18 ≤ d - m →
  ∃ α : ℝ, 0 ≤ α ∧
  (∀ (a du w : Fin (d - m) → ℕ), (∑ r, a r = r1) → (∑ r, w r = e) →
  (∀ r, a r + du r + w r ≤ d - 1 ∧ du r ≤ d - m - 1 ∧ r1 - a r + du r + (e - w r) ≤ (d - 1) * (d - m - 1)) →
  -α ≤ ∑ r, (a r : ℝ) * (th m r1 r0 e - th (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r))) ∧
  (∀ c, c ≤ d - m ∧ c ≤ d - 1 ∧ c ≤ e →
  let θ0 := th m r1 r0 e; let θW := th m (r1 + c) (r0 + d - 2 - c) (e - c)
  let H0 := srH m r1 r0 e; let μ0 := ↑(d - m) * xV m θ0; let μW := ↑(d - m) * xV m θW
  let x1 := xV (m + 1) θ0; let C1 := (↑(d - (m + 1)) : ℝ) * ↑(d - 1 - (m + 1))
  let B1 := ∑ j ∈ Finset.Ico (m + 1) (d - 1), ↑(d - 1 - j) / (xV j θ0 * (xV j θ0 - 1))
  let P1 := ∏ j ∈ Finset.Ico (m + 1) (d - 1), xV j (max θ0 θW) * (xV j θ0 - 1) / (xV j θ0 * (xV j (max θ0 θW) - 1))
  let Q0 := H0 * ↑(d - m) - (r0 - H0) * max 0 (μW - μ0) / (xV m θ0 - 1) - r0 * max μ0 μW * (1 - P1)
  let Mlin := max 0 (max μ0 μW - ↑(d - (m + 1)) * x1 - 1) * B1 + C1 / x1
  let Mc := ↑(d - (m + 1)) * xV (m + 2) θ0 *
  ∑ j ∈ Finset.Ico (m + 2) (d - 1), ↑(d - 1 - j) / (xV j θ0 * (xV j θ0 - 1))
  α * (Mlin + (1 - 1 / x1) * Mc) ≤ Q0 ∧ α * (Mlin + Mc) ≤ H0 + Q0)
open scoped BigOperators
theorem main : H1 → H2 → H3 → OMA.R_mo_264127_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 h3 d m r1 r0 e hd hm hmd hr1 hr0 he hr1e srH th xV y h5 hX
  by_cases hb17 : d - m ≤ 17
  · by_cases hm1 : m = 1
    · exact h1 d m r1 r0 e hd hm hmd hr1 hr0 he hr1e h5 hX hb17 hm1
    · exact h2 d m r1 r0 e hd hm hmd hr1 hr0 he hr1e h5 hX hb17 (by omega)
  · exact h3 d m r1 r0 e hd hm hmd hr1 hr0 he hr1e h5 hX (by omega)
section SoundS2
open OMA.R_mo_264127_R1_H2_R1_H4_R1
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
variable (letN : Nat → (Nat → Bool) → Bool)
variable (hletN : ∀ v k, letN v k = match v with | 0 => k 0 | n + 1 => k (Nat.add n 1))
variable (letNN : Nat → (Nat → Nat) → Nat)
variable (hletNN : ∀ v k, letNN v k = match v with | 0 => k 0 | n + 1 => k (Nat.add n 1))
variable (fN : Nat → (Nat → Bool) → Bool)
variable (hfN : ∀ v k, fN v k = match v with | 0 => k 0 | n + 1 => k (Nat.add n 1))
variable (toR : Nat → ℝ)
variable (htoR : ∀ n, toR n = (n : ℝ) / (65536 : ℝ))
variable (nmin : Nat → Nat → Nat)
variable (hnmin : ∀ a b, nmin a b = match Nat.ble a b with | true => a | false => b)
variable (nmax : Nat → Nat → Nat)
variable (hnmax : ∀ a b, nmax a b = match Nat.ble a b with | true => b | false => a)
variable (band : Bool → Bool → Bool)
variable (hband : ∀ a b, band a b = match a with | true => b | false => false)
variable (bor : Bool → Bool → Bool)
variable (hbor : ∀ a b, bor a b = match a with | true => true | false => b)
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
variable (VRow_mk : Nat → Nat → Nat → Nat → Nat → Nat → Nat → VRow)
variable (VRow_r0 : VRow → Nat)
variable (VRow_r1 : VRow → Nat)
variable (VRow_r2 : VRow → Nat)
variable (VRow_r3 : VRow → Nat)
variable (VRow_r4 : VRow → Nat)
variable (VRow_r5 : VRow → Nat)
variable (VRow_r6 : VRow → Nat)
variable (hVRow_r : ∀ r0 r1 r2 r3 r4 r5 r6, VRow_r0 (VRow_mk r0 r1 r2 r3 r4 r5 r6) = r0 ∧ VRow_r1 (VRow_mk r0 r1 r2 r3 r4 r5 r6) = r1 ∧ VRow_r2 (VRow_mk r0 r1 r2 r3 r4 r5 r6) = r2 ∧ VRow_r3 (VRow_mk r0 r1 r2 r3 r4 r5 r6) = r3 ∧ VRow_r4 (VRow_mk r0 r1 r2 r3 r4 r5 r6) = r4 ∧ VRow_r5 (VRow_mk r0 r1 r2 r3 r4 r5 r6) = r5 ∧ VRow_r6 (VRow_mk r0 r1 r2 r3 r4 r5 r6) = r6)
variable (hVRow_surj : ∀ r : VRow, ∃ r0 r1 r2 r3 r4 r5 r6, r = VRow_mk r0 r1 r2 r3 r4 r5 r6)
variable (VTable : Type)
variable (VTable_mk : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → List VRow → VTable)
variable (Cand : Type)
variable (Cand_mk : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Cand)
variable (DmuEp : Type)
variable (DmuEp_mk : Nat → Nat → Nat → Nat → Nat → Nat → Nat → DmuEp)
variable (hDmuEp_surj : ∀ ep : DmuEp, ∃ a0 a1 a2 a3 a4 a5 a6, ep = DmuEp_mk a0 a1 a2 a3 a4 a5 a6)
variable (ScaledEp : Type)
variable (ScaledEp_mk : Nat → Nat → Nat → Nat → Nat → Nat → Nat → ScaledEp)
variable (hScaledEp_surj : ∀ sep : ScaledEp, ∃ a0 a1 a2 a3 a4 a5 a6, sep = ScaledEp_mk a0 a1 a2 a3 a4 a5 a6)
variable (hScaledEp_inj : ∀ a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6, ScaledEp_mk a0 a1 a2 a3 a4 a5 a6 = ScaledEp_mk b0 b1 b2 b3 b4 b5 b6 → a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6)
variable (DmuBox : Type)
variable (DmuBox_mk : Nat → Nat → Nat → Nat → Nat → Bool → List DmuEp → List DmuEp → DmuBox)
variable (hDmuBox_inj : ∀ a0 a1 a2 a3 a4 cu u2 tan b0 b1 b2 b3 b4 cu' u2' tan', DmuBox_mk a0 a1 a2 a3 a4 cu u2 tan = DmuBox_mk b0 b1 b2 b3 b4 cu' u2' tan' → a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ cu = cu' ∧ u2 = u2' ∧ tan = tan')
variable (T3Opt : Type)
variable (T3Opt_mk : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → T3Opt)
variable (hT3Opt_inj : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9, T3Opt_mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = T3Opt_mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 → a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 ∧ a7 = b7 ∧ a8 = b8 ∧ a9 = b9)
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
variable (P_s : H4Prm → ℝ)
variable (hP_s : ∀ P, P_s P = P_b P / P_dm1 P)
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
variable (P_u : H4Prm → ℝ)
variable (hP_u : ∀ P, P_u P = P_q P / (1 - P_y P))
variable (P_X0 : H4Prm → ℝ)
variable (hP_X0 : ∀ P, P_X0 P = xVDef (P_d P) (P_m P) (thDef (P_d P) (P_m P) (P_r1 P) (P_r0 P) (P_e P)) / P_dm1 P)
variable (checkPolyLe0Loop : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → List VRow → Bool)
variable (hcheckPolyLe0Loop_nil : ∀ p0 n0 p1 n1 p2 n2 n3 p4 n4 n5 n6, checkPolyLe0Loop p0 n0 p1 n1 p2 n2 n3 p4 n4 n5 n6 [] = true)
variable (hcheckPolyLe0Loop_cons : ∀ p0 n0 p1 n1 p2 n2 n3 p4 n4 n5 n6 r0 r1 r2 r3 r4 r5 r6 rest, checkPolyLe0Loop p0 n0 p1 n1 p2 n2 n3 p4 n4 n5 n6 (VRow_mk r0 r1 r2 r3 r4 r5 r6 :: rest) = letN (Nat.add (Nat.add (Nat.add (Nat.mul p0 r0) (Nat.mul p1 r1)) (Nat.mul p2 r2)) (Nat.mul p4 r4)) fun lhs => letN (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul n0 r0) (Nat.mul n1 r1)) (Nat.mul n2 r2)) (Nat.mul n3 r3)) (Nat.mul n4 r4)) (Nat.mul n5 r5)) (Nat.mul n6 r6)) fun rhs => match Nat.ble lhs rhs with | true => checkPolyLe0Loop p0 n0 p1 n1 p2 n2 n3 p4 n4 n5 n6 rest | false => false)
variable (VTableValid : ℝ → ℝ → VTable → Prop)
variable (hVTableValid : ∀ a b vL vR omL omR omdAL omdAR deL deR dAL dAR rows, VTableValid a b (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows) ↔ 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ toR vL ≤ a ∧ b ≤ toR vR ∧ toR omL ≤ om4_v a ∧ om4_v b ≤ toR omR ∧ toR omdAL ≤ omdA4_v a ∧ omdA4_v b ≤ toR omdAR ∧ toR deL ≤ de4_v a ∧ de4_v b ≤ toR deR ∧ toR dAL ≤ dA4_v b ∧ dA4_v a ≤ toR dAR ∧ ∃ D_sc : ℝ, 0 < D_sc ∧ ∀ v : ℝ, a ≤ v → v ≤ b → ∃ ws : List ℝ, ws.length = rows.length ∧ (∀ w ∈ ws, 0 ≤ w) ∧ (List.zipWith (fun w r => w * (VRow_r0 r : ℝ)) ws rows).sum = D_sc * (v * (v + 1) ^ 4) ∧ (List.zipWith (fun w r => w * (VRow_r1 r : ℝ)) ws rows).sum = D_sc * (v ^ 3 * (v + 2) * (v + 1)) ∧ (List.zipWith (fun w r => w * (VRow_r2 r : ℝ)) ws rows).sum = D_sc * (v ^ 3 * (v ^ 2 + 4 * v + 6)) ∧ (List.zipWith (fun w r => w * (VRow_r3 r : ℝ)) ws rows).sum = D_sc * (v ^ 4 * (v + 4)) ∧ (List.zipWith (fun w r => w * (VRow_r4 r : ℝ)) ws rows).sum = D_sc * ((v + 1) ^ 4) ∧ (List.zipWith (fun w r => w * (VRow_r5 r : ℝ)) ws rows).sum = D_sc * (v ^ 2 * (v ^ 2 + 4 * v + 6)) ∧ (List.zipWith (fun w r => w * (VRow_r6 r : ℝ)) ws rows).sum = D_sc * (v ^ 3 * (v + 4)))
variable (VTableTight : ℝ → ℝ → VTable → Prop)
variable (hVTableTight : ∀ a b vL vR omL omR omdAL omdAR deL deR dAL dAR rows, VTableTight a b (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows) ↔ omdA4_v a ≤ toR (Nat.add omdAL 1) ∧ toR (Nat.sub deR 1) ≤ de4_v b)
variable (CandEval : ℝ → Cand → ℝ)
variable (hCandEval : ∀ v ap0 an0 ap1 an1 ap2 ap4 an4 an5 an6, CandEval v (Cand_mk ap0 an0 ap1 an1 ap2 ap4 an4 an5 an6) = (toR ap0 - toR an0) + (toR ap1 - toR an1) * om4_v v + toR ap2 * omdA4_v v + ((toR ap4 - toR an4) - toR an5 * omdA4_v v - toR an6 * de4_v v) / v)
variable (DmuEpEval : ℝ → DmuEp → ℝ)
variable (hDmuEpEval : ∀ v dc0 dn0 dpom dpomdA dnomdA dnde dpinvv, DmuEpEval v (DmuEp_mk dc0 dn0 dpom dpomdA dnomdA dnde dpinvv) = (toR dc0 - toR dn0) + toR dpom * om4_v v + (toR dpomdA - toR dnomdA) * omdA4_v v - toR dnde * de4_v v + toR dpinvv / v)
variable (ScaledEpEval : ℝ → ScaledEp → ℝ)
variable (hScaledEpEval : ∀ v ec0 en0 ep1 ep2 en2 en3 ep4, ScaledEpEval v (ScaledEp_mk ec0 en0 ep1 ep2 en2 en3 ep4) = (toR ec0 - toR en0) + toR ep1 * om4_v v + (toR ep2 - toR en2) * omdA4_v v - toR en3 * de4_v v + toR ep4 / v)
variable (dmuRaw : H4Prm → ℕ → ℝ)
variable (hdmuRaw : ∀ P c, dmuRaw P c = (c : ℝ) + srHDef (P_d P) (P_m P) (P_r1 P + c) (P_r0 P + P_d P - 2 - c) (P_e P - c) - P_H0 P)
variable (dmuD : H4Prm → ℕ → ℝ)
variable (hdmuD : ∀ P c, dmuD P c = max 0 (dmuRaw P c) / P_D P)
variable (scaleEp1 : Nat → DmuEp → ScaledEp)
variable (hscaleEp1 : ∀ sl dc0 dn0 dpom dpomdA dnomdA dnde dpinvv, scaleEp1 sl (DmuEp_mk dc0 dn0 dpom dpomdA dnomdA dnde dpinvv) = ScaledEp_mk (fmulHi sl dc0) (fmulLo sl dn0) (fmulHi sl dpom) (fmulHi sl dpomdA) (fmulLo sl dnomdA) (fmulLo sl dnde) (fmulHi sl dpinvv))
variable (checkFusedNoEp : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → List VRow → Bool)
variable (hcheckFusedNoEp_cons : ∀ hp0 hn0 hp1 hn1 hp2 hp4 hn4 hn5 hn6 lp0 ln0 lp1 ln1 lp2 lp4 ln4 ln5 ln6 c0 c1 c2 c3 c4 c5 c6 rs, checkFusedNoEp hp0 hn0 hp1 hn1 hp2 hp4 hn4 hn5 hn6 lp0 ln0 lp1 ln1 lp2 lp4 ln4 ln5 ln6 (VRow_mk c0 c1 c2 c3 c4 c5 c6 :: rs) = match Nat.ble (Nat.add (Nat.add (Nat.mul hp0 c0) (Nat.mul hp1 c1)) (Nat.add (Nat.mul hp2 c2) (Nat.mul hp4 c4))) (Nat.add (Nat.add (Nat.mul hn0 c0) (Nat.mul hn1 c1)) (Nat.add (Nat.mul hn4 c4) (Nat.add (Nat.mul hn5 c5) (Nat.mul hn6 c6)))) with | false => false | true => match Nat.ble (Nat.add (Nat.add (Nat.mul lp0 c0) (Nat.mul lp1 c1)) (Nat.add (Nat.mul lp2 c2) (Nat.mul lp4 c4))) (Nat.add (Nat.add (Nat.mul ln0 c0) (Nat.mul ln1 c1)) (Nat.add (Nat.mul ln4 c4) (Nat.add (Nat.mul ln5 c5) (Nat.mul ln6 c6)))) with | false => false | true => checkFusedNoEp hp0 hn0 hp1 hn1 hp2 hp4 hn4 hn5 hn6 lp0 ln0 lp1 ln1 lp2 lp4 ln4 ln5 ln6 rs)
variable (checkEpsRow : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → List ScaledEp → Bool)
variable (hcheckEpsRow_cons : ∀ hp hn lp ln c0 c1 c2 c3 c4 ec0 en0 ep1 ep2 en2 en3 ep4 rest, checkEpsRow hp hn lp ln c0 c1 c2 c3 c4 (ScaledEp_mk ec0 en0 ep1 ep2 en2 en3 ep4 :: rest) = let ep := Nat.add (Nat.add (Nat.mul ec0 c0) (Nat.mul ep1 c1)) (Nat.add (Nat.mul ep2 c2) (Nat.mul ep4 c4)); let en := Nat.add (Nat.mul en0 c0) (Nat.add (Nat.mul en2 c2) (Nat.mul en3 c3)); match Nat.ble (Nat.add hp ep) (Nat.add hn en) with | false => false | true => match Nat.ble (Nat.add lp ep) (Nat.add ln en) with | false => false | true => checkEpsRow hp hn lp ln c0 c1 c2 c3 c4 rest)
variable (checkFusedWithEp : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → List ScaledEp → List VRow → Bool)
variable (hcheckFusedWithEp_cons : ∀ hp0 hn0 hp1 hn1 hp2 hp4 hn4 hn5 hn6 lp0 ln0 lp1 ln1 lp2 lp4 ln4 ln5 ln6 seps c0 c1 c2 c3 c4 c5 c6 rs, checkFusedWithEp hp0 hn0 hp1 hn1 hp2 hp4 hn4 hn5 hn6 lp0 ln0 lp1 ln1 lp2 lp4 ln4 ln5 ln6 seps (VRow_mk c0 c1 c2 c3 c4 c5 c6 :: rs) = fN (Nat.add (Nat.add (Nat.mul hp0 c0) (Nat.mul hp1 c1)) (Nat.add (Nat.mul hp2 c2) (Nat.mul hp4 c4))) fun hp => fN (Nat.add (Nat.add (Nat.mul hn0 c0) (Nat.mul hn1 c1)) (Nat.add (Nat.mul hn4 c4) (Nat.add (Nat.mul hn5 c5) (Nat.mul hn6 c6)))) fun hn => fN (Nat.add (Nat.add (Nat.mul lp0 c0) (Nat.mul lp1 c1)) (Nat.add (Nat.mul lp2 c2) (Nat.mul lp4 c4))) fun lp => fN (Nat.add (Nat.add (Nat.mul ln0 c0) (Nat.mul ln1 c1)) (Nat.add (Nat.mul ln4 c4) (Nat.add (Nat.mul ln5 c5) (Nat.mul ln6 c6)))) fun ln => match checkEpsRow hp hn lp ln c0 c1 c2 c3 c4 seps with | false => false | true => checkFusedWithEp hp0 hn0 hp1 hn1 hp2 hp4 hn4 hn5 hn6 lp0 ln0 lp1 ln1 lp2 lp4 ln4 ln5 ln6 seps rs)
variable (scaleEpsK : Nat → List ScaledEp → (List ScaledEp → Bool) → List DmuEp → Bool)
variable (hscaleEpsK_nil : ∀ sl acc k, scaleEpsK sl acc k [] = k acc)
variable (hscaleEpsK_cons : ∀ sl acc k ep rest, scaleEpsK sl acc k (ep :: rest) = scaleEpsK sl (scaleEp1 sl ep :: acc) k rest)
variable (checkOneEq : List VRow → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → List DmuEp → Bool)
variable (hcheckOneEq_elim : ∀ rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 b0_lo b0_hi Mh sl qc qom chn cln clp aD_lo aD_hi eps, checkOneEq rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 b0_lo b0_hi Mh sl qc qom chn cln clp aD_lo aD_hi eps = true → let db0 := Nat.sub b0_hi b0_lo; let le_h := Nat.ble (Nat.mul 2 (fmulHi aD_hi Mh)) 65536; let b0_ph := match le_h with | true => b0_hi | false => match Nat.ble 65536 (Nat.mul 2 (fmulLo aD_hi Mh)) with | true => b0_lo | false => b0_hi; let n1_addh := match le_h with | true => fmulLo Mh (Nat.mul 2 (fmulLo aD_hi db0)) | false => 0; let le_l := Nat.ble (Nat.mul 2 (fmulHi aD_lo Mh)) 65536; let b0_pl := match le_l with | true => b0_hi | false => match Nat.ble 65536 (Nat.mul 2 (fmulLo aD_lo Mh)) with | true => b0_lo | false => b0_hi; let n1_addl := match le_l with | true => fmulLo Mh (Nat.mul 2 (fmulLo aD_lo db0)) | false => 0; let hp0 := Nat.add (fmulHi Mh h0) qc; let hn0 := Nat.add (Nat.add (fmulLo Mh h1) 65536) chn; let hp1 := Nat.add (Nat.add (fmulHi Mh h2) qom) b0_ph; let hn1 := Nat.add (fmulLo Mh h3) n1_addh; let hp2 := fmulHi Mh h4; let hp4 := fmulHi Mh h5; let hn4 := fmulLo Mh h6; let hn5 := fmulLo Mh h7; let hn6 := fmulLo Mh h8; let lp0 := Nat.add (Nat.add (fmulHi Mh l0) qc) clp; let ln0 := Nat.add (Nat.add (fmulLo Mh l1) 65536) cln; let lp1 := Nat.add (Nat.add (fmulHi Mh l2) qom) b0_pl; let ln1 := Nat.add (fmulLo Mh l3) n1_addl; let lp2 := fmulHi Mh l4; let lp4 := fmulHi Mh l5; let ln4 := fmulLo Mh l6; let ln5 := fmulLo Mh l7; let ln6 := fmulLo Mh l8; (∃ dc0, eps = [DmuEp_mk dc0 0 0 0 0 0 0] ∧ checkFusedNoEp (Nat.add hp0 (fmulHi sl dc0)) hn0 hp1 hn1 hp2 hp4 hn4 hn5 hn6 (Nat.add lp0 (fmulHi sl dc0)) ln0 lp1 ln1 lp2 lp4 ln4 ln5 ln6 rows = true) ∨ (∃ dn0 dpom dpinvv, eps = [DmuEp_mk 0 dn0 dpom 0 0 0 dpinvv] ∧ checkFusedNoEp hp0 (Nat.add hn0 (fmulLo sl dn0)) (Nat.add hp1 (fmulHi sl dpom)) hn1 hp2 (Nat.add hp4 (fmulHi sl dpinvv)) hn4 hn5 hn6 lp0 (Nat.add ln0 (fmulLo sl dn0)) (Nat.add lp1 (fmulHi sl dpom)) ln1 lp2 (Nat.add lp4 (fmulHi sl dpinvv)) ln4 ln5 ln6 rows = true) ∨ scaleEpsK sl [] (fun seps => checkFusedWithEp hp0 hn0 hp1 hn1 hp2 hp4 hn4 hn5 hn6 lp0 ln0 lp1 ln1 lp2 lp4 ln4 ln5 ln6 seps rows) eps = true)
variable (checkPrimalFused : List VRow → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → List DmuEp → Bool)
variable (hcheckPrimalFused : ∀ rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 b0_lo b0_hi M1_hi M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_extra_om Q_extra_om2 aD_lo aD_hi t23_ok eps, checkPrimalFused rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 b0_lo b0_hi M1_hi M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_extra_om Q_extra_om2 aD_lo aD_hi t23_ok eps = match (match t23_ok with | true => true | false => checkOneEq rows 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 b0_lo b0_hi 0 sl1 qc1 Q_extra_om hn1 ln1 lp1 aD_lo aD_hi eps) with | false => false | true => fN M1_hi fun M1_hi => fN M2_adj fun M2_adj => match Nat.ble M2_adj (Nat.add M1_hi (Nat.div M1_hi 8)) with | true => let Mmax := nmax M1_hi M2_adj; (match checkOneEq rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 b0_lo b0_hi Mmax sl1 qc1 Q_extra_om hn1 ln1 lp1 aD_lo aD_hi eps with | true => true | false => (match Nat.ble M2_adj M1_hi with | true => false | false => (match checkOneEq rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 b0_lo b0_hi M2_adj sl2 qc2 Q_extra_om2 hn2 ln2 lp2 aD_lo aD_hi eps with | false => false | true => checkOneEq rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 b0_lo b0_hi M1_hi sl1 qc1 Q_extra_om hn1 ln1 lp1 aD_lo aD_hi eps))) | false => (match checkOneEq rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 b0_lo b0_hi M2_adj sl2 qc2 Q_extra_om2 hn2 ln2 lp2 aD_lo aD_hi eps with | false => false | true => checkOneEq rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 b0_lo b0_hi M1_hi sl1 qc1 Q_extra_om hn1 ln1 lp1 aD_lo aD_hi eps))
variable (fDE : Nat → (Nat → DmuEp) → DmuEp)
variable (hfDE : ∀ v k, fDE v k = match v with | 0 => k 0 | n + 1 => k (Nat.add n 1))
variable (fDmu : Nat → (Nat → DmuBox) → DmuBox)
variable (hfDmu : ∀ v k, fDmu v k = match v with | 0 => k 0 | n + 1 => k (Nat.add n 1))
variable (fDmuB : Bool → (Bool → DmuBox) → DmuBox)
variable (hfDmuB : ∀ b k, fDmuB b k = match b with | false => k false | true => k true)
variable (fDmuP : (List DmuEp × Nat) → ((List DmuEp × Nat) → DmuBox) → DmuBox)
variable (hfDmuP : ∀ p k, fDmuP p k = match p with | (a, b) => k (a, b))
variable (fT3 : Nat → (Nat → T3Opt) → T3Opt)
variable (hfT3 : ∀ v k, fT3 v k = match v with | 0 => k 0 | n + 1 => k (Nat.add n 1))
variable (fT3B : Bool → (Bool → T3Opt) → T3Opt)
variable (hfT3B : ∀ b k, fT3B b k = match b with | false => k false | true => k true)
variable (fU2 : Nat → (Nat → List DmuEp × Nat) → List DmuEp × Nat)
variable (hfU2 : ∀ v k, fU2 v k = match v with | 0 => k 0 | n + 1 => k (Nat.add n 1))
variable (fU2P : (DmuEp × Nat) → ((DmuEp × Nat) → List DmuEp × Nat) → List DmuEp × Nat)
variable (hfU2P : ∀ p k, fU2P p k = match p with | (a, b) => k (a, b))
variable (mkDE : Nat → Nat → Nat → Nat → Nat → Nat → Nat → DmuEp)
variable (hmkDE : ∀ a0 a1 a2 a3 a4 a5 a6, mkDE a0 a1 a2 a3 a4 a5 a6 = fDE a0 fun v0 => fDE a1 fun v1 => fDE a2 fun v2 => fDE a3 fun v3 => fDE a4 fun v4 => fDE a5 fun v5 => fDE a6 fun v6 => DmuEp_mk v0 v1 v2 v3 v4 v5 v6)
variable (mkDmuBox : Nat → Nat → Nat → Nat → Nat → Bool → List DmuEp → List DmuEp → DmuBox)
variable (hmkDmuBox : ∀ a0 a1 a2 a3 a4 cu u2 tan, mkDmuBox a0 a1 a2 a3 a4 cu u2 tan = fDmu a0 fun v0 => fDmu a1 fun v1 => fDmu a2 fun v2 => fDmu a3 fun v3 => fDmu a4 fun v4 => DmuBox_mk v0 v1 v2 v3 v4 cu u2 tan)
variable (mkT3 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → T3Opt)
variable (hmkT3 : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, mkT3 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = fT3 a0 fun v0 => fT3 a1 fun v1 => fT3 a2 fun v2 => fT3 a3 fun v3 => fT3 a4 fun v4 => fT3 a5 fun v5 => fT3 a6 fun v6 => fT3 a7 fun v7 => fT3 a8 fun v8 => fT3 a9 fun v9 => T3Opt_mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9)
variable (mkU2Ep : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → DmuEp × Nat)
variable (hmkU2Ep : ∀ vL vR omdAL omdAR deL deR bw ip_hi ip_lo ipp_lo ipp_hi mvtE2_hi cW2_lo cW2_hi gW2_lo, mkU2Ep vL vR omdAL omdAR deL deR bw ip_hi ip_lo ipp_lo ipp_hi mvtE2_hi cW2_lo cW2_hi gW2_lo = (
  let c0 := Nat.sub (fmulHi ip_hi (Nat.add 65536 (fmulHi bw mvtE2_hi))) (Nat.add (fmulLo ipp_lo cW2_lo) (fmulLo ip_lo gW2_lo))
  let omdAp := fmulHi ipp_hi (fmulHi cW2_hi bw)
  let dep := fmulLo ip_lo bw
  let sc := match Nat.ble omdAp (fmulLo dep vL) with
    | true => Nat.sub (Nat.add c0 (fmulHi omdAp (Nat.add omdAL 1))) (fmulLo dep deL)
    | false => match Nat.ble (fmulHi dep vR) omdAp with
      | true => Nat.sub (Nat.add c0 (fmulHi omdAp omdAR)) (fmulLo dep (Nat.sub deR 1))
      | false => Nat.sub (Nat.add c0 (fmulHi omdAp omdAR)) (fmulLo dep deL)
  (mkDE c0 0 0 omdAp 0 dep 0, sc)
))
variable (computeU2 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → List DmuEp × Nat)
variable (hcomputeU2 : ∀ vL vR omL omdAL omdAR deL deR wL wR_u2 pL pR_u2 yL yR qL qR, computeU2 vL vR omL omdAL omdAR deL deR wL wR_u2 pL pR_u2 yL yR qL qR = (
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
))
variable (computeDmuBox : VTable → Bool → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → DmuBox)
variable (hcomputeDmuBox : ∀ vL vR omL omR omdAL omdAR deL deR dAL dAR rows can_Dp1 wL wR pL pR sR_eff yL yR uL qL qR H0A_lo, computeDmuBox (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows) can_Dp1 wL wR pL pR sR_eff yL yR uL qL qR H0A_lo = (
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
))
variable (mkT3Opt : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → T3Opt)
variable (hmkT3Opt : ∀ oid t3 st t_top wL wR pL T2_c0 t2_c0_extra T2_c0_2 t2_c0_2 cad xL extra_lo aD_lo aD_hi, mkT3Opt oid t3 st t_top wL wR pL T2_c0 t2_c0_extra T2_c0_2 t2_c0_2 cad xL extra_lo aD_lo aD_hi = (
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
))
section
include letN hletN
lemma letN_eq (v : Nat) (k : Nat→ Bool) : letN v k=k v := by rw [hletN]; cases v <;> rfl
end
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
 simp only [htoR, hfmulLo, hS];have h := nat_div_le_real (a*b) 65536 (by norm_num);have h1 : ((Nat.div (Nat.mul a b) 65536 : ℕ) : ℝ) / 65536≤ ((a*b : ℕ) : ℝ) / 65536 / 65536 := div_le_div_of_nonneg_right h (by norm_num);push_cast at h1;linarith [show (a : ℝ)*(b : ℝ) / 65536 / 65536=(a : ℝ) / 65536*((b : ℝ) / 65536) by ring]
end
section
include S hS toR htoR fmulHi hfmulHi
lemma toR_le_fmulHi (a b : Nat) : toR a*toR b≤ toR (fmulHi a b) := by
 simp only [htoR, hfmulHi, hS];have h := real_le_nat_div_ceil (a*b) 65536 (by norm_num);have heq : Nat.sub (Nat.add (a*b) 65536) 1=Nat.add (Nat.mul a b) 65535 := by
  change a*b+65536 - 1=a*b+65535;omega
 rw [heq] at h;have h1 : ((a*b : ℕ) : ℝ) / 65536 / 65536≤ ((Nat.div (Nat.add (Nat.mul a b) 65535) 65536 : ℕ) : ℝ) / 65536 := div_le_div_of_nonneg_right h (by norm_num);push_cast at h1;linarith [show (a : ℝ)*(b : ℝ) / 65536 / 65536=(a : ℝ) / 65536*((b : ℝ) / 65536) by ring]
end
section
include S hS toR htoR fdivLo hfdivLo
lemma toR_fdivLo_le (a b : Nat) : toR (fdivLo a b)≤ toR a / toR b := by
 rcases Nat.eq_zero_or_pos b with rfl | hb
 · simp only [htoR, hfdivLo];change ((a*S / 0 : ℕ) : ℝ) / 65536≤ _;simp
 · simp only [htoR, hfdivLo, hS]
   have h := nat_div_le_real (a*65536) b hb;have h1 : ((Nat.div (Nat.mul a 65536) b : ℕ) : ℝ) / 65536≤ ((a*65536 : ℕ) : ℝ) / (b : ℝ) / 65536 := div_le_div_of_nonneg_right h (by norm_num);have h2 : ((a*65536 : ℕ) : ℝ) / (b : ℝ) / 65536=(a : ℝ) / 65536 / ((b : ℝ) / 65536) := by
    push_cast;field_simp [show (b : ℝ) ≠ 0 by exact_mod_cast Nat.ne_of_gt hb]
   linarith
end
section
include S hS toR htoR fdivHi hfdivHi
lemma toR_le_fdivHi (a b : Nat) (hb : 0< b) : toR a / toR b≤ toR (fdivHi a b) := by
 simp only [htoR, hfdivHi, hS];have h := real_le_nat_div_ceil (a*65536) b hb;have h1 : ((a*65536 : ℕ) : ℝ) / (b : ℝ) / 65536≤ ((Nat.div (Nat.sub (Nat.add (Nat.mul a 65536) b) 1) b : ℕ) : ℝ) / 65536 := div_le_div_of_nonneg_right h (by norm_num);have h2 : ((a*65536 : ℕ) : ℝ) / (b : ℝ) / 65536=(a : ℝ) / 65536 / ((b : ℝ) / 65536) := by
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
 have h1 := nat_div_le_real a c hc;simp only [htoR] at hx ⊢;have h2 : ((Nat.div a c : ℕ) : ℝ) / 65536≤ (a : ℝ) / (c : ℝ) / 65536 := div_le_div_of_nonneg_right h1 (by norm_num);have h3 : (a : ℝ) / (c : ℝ) / 65536=(a : ℝ) / 65536 / (c : ℝ) := by ring
 have h4 : (a : ℝ) / 65536 / (c : ℝ)≤ x / (c : ℝ) := div_le_div_of_nonneg_right hx (Nat.cast_nonneg c);linarith
end
section
include toR htoR
lemma toR_div_ceil_const {x : ℝ} {a c : Nat} (hc : 0< c) (hx : x≤ toR a) :
 x / (c : ℝ)≤ toR (Nat.div (Nat.add a (Nat.sub c 1)) c) := by
 have h1 := real_le_nat_div_ceil a c hc;have heq : Nat.sub (Nat.add a c) 1=Nat.add a (Nat.sub c 1) := by
  change a+c - 1=a+(c - 1);omega
 rw [heq] at h1;simp only [htoR] at hx ⊢;have h2 : x / (c : ℝ)≤ (a : ℝ) / 65536 / (c : ℝ) := div_le_div_of_nonneg_right hx (Nat.cast_nonneg c);have h3 : (a : ℝ) / 65536 / (c : ℝ)=(a : ℝ) / (c : ℝ) / 65536 := by ring
 have h4 : (a : ℝ) / (c : ℝ) / 65536≤ ((Nat.div (Nat.add a (Nat.sub c 1)) c : ℕ) : ℝ) / 65536 := div_le_div_of_nonneg_right h1 (by norm_num);linarith
end
section
include fN hfN
lemma fN_eq (v : Nat) (k : Nat → Bool) : fN v k = k v := by rw [hfN]; cases v <;> rfl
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
    have h1 := real_le_nat_div_ceil (a * b) (n + 1) (Nat.succ_pos n)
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
include letN hletN VRow VRow_mk VRow_r0 VRow_r1 VRow_r2 VRow_r3 VRow_r4 VRow_r5 VRow_r6 hVRow_r hVRow_surj checkPolyLe0Loop hcheckPolyLe0Loop_cons
lemma checkPolyLe0Loop_sum (p0 n0 p1 n1 p2 n2 n3 p4 n4 n5 n6 : Nat)
 (rows : List VRow) (ws : List ℝ) (hlen : ws.length = rows.length) (hws : ∀ w ∈ ws, 0 ≤ w)
 (hok : checkPolyLe0Loop p0 n0 p1 n1 p2 n2 n3 p4 n4 n5 n6 rows = true) :
 (p0 : ℝ) * (List.zipWith (fun w r => w * (VRow_r0 r : ℝ)) ws rows).sum +
 (p1 : ℝ) * (List.zipWith (fun w r => w * (VRow_r1 r : ℝ)) ws rows).sum +
 (p2 : ℝ) * (List.zipWith (fun w r => w * (VRow_r2 r : ℝ)) ws rows).sum +
 (p4 : ℝ) * (List.zipWith (fun w r => w * (VRow_r4 r : ℝ)) ws rows).sum ≤
 (n0 : ℝ) * (List.zipWith (fun w r => w * (VRow_r0 r : ℝ)) ws rows).sum +
 (n1 : ℝ) * (List.zipWith (fun w r => w * (VRow_r1 r : ℝ)) ws rows).sum +
 (n2 : ℝ) * (List.zipWith (fun w r => w * (VRow_r2 r : ℝ)) ws rows).sum +
 (n3 : ℝ) * (List.zipWith (fun w r => w * (VRow_r3 r : ℝ)) ws rows).sum +
 (n4 : ℝ) * (List.zipWith (fun w r => w * (VRow_r4 r : ℝ)) ws rows).sum +
 (n5 : ℝ) * (List.zipWith (fun w r => w * (VRow_r5 r : ℝ)) ws rows).sum +
 (n6 : ℝ) * (List.zipWith (fun w r => w * (VRow_r6 r : ℝ)) ws rows).sum := by
 induction rows generalizing ws with
 | nil => cases ws with | nil => simp | cons _ _ => simp at hlen
 | cons hd tl ih =>
  cases ws with
  | nil => simp at hlen
  | cons w wtl =>
   obtain ⟨r0, r1, r2, r3, r4, r5, r6, rfl⟩ := hVRow_surj hd
   rw [hcheckPolyLe0Loop_cons] at hok; simp only [(letN_eq letN hletN)] at hok
   cases hle : Nat.ble
    (Nat.add (Nat.add (Nat.add (Nat.mul p0 r0) (Nat.mul p1 r1)) (Nat.mul p2 r2)) (Nat.mul p4 r4))
    (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul n0 r0) (Nat.mul n1 r1))
     (Nat.mul n2 r2)) (Nat.mul n3 r3)) (Nat.mul n4 r4)) (Nat.mul n5 r5)) (Nat.mul n6 r6))
   · rw [hle] at hok; simp at hok
   · rw [hle] at hok
     have hnat : p0*r0+p1*r1+p2*r2+p4*r4 ≤ n0*r0+n1*r1+n2*r2+n3*r3+n4*r4+n5*r5+n6*r6 := Nat.ble_eq.mp hle
     have z0 : (p0 : ℝ)*r0+p1*r1+p2*r2+p4*r4 ≤ n0*r0+n1*r1+n2*r2+n3*r3+n4*r4+n5*r5+n6*r6 := by exact_mod_cast hnat
     have hw0 : 0 ≤ w := hws w (by simp)
     have hmul := mul_le_mul_of_nonneg_left z0 hw0
     have hih := ih wtl (by simp at hlen; exact hlen) (fun u hu => hws u (by simp [hu])) hok
     have hr := hVRow_r r0 r1 r2 r3 r4 r5 r6
     simp only [List.zipWith_cons_cons, List.sum_cons, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2]
     linarith
end
section
include om4_v hom4_v omdA4_v homdA4_v de4_v hde4_v dA4_v letN hletN toR htoR VRow VRow_mk VRow_r0 VRow_r1 VRow_r2 VRow_r3 VRow_r4 VRow_r5 VRow_r6 hVRow_r hVRow_surj VTable VTable_mk checkPolyLe0Loop hcheckPolyLe0Loop_cons VTableValid hVTableValid
lemma checkPolyLe0_sound {a b v : ℝ} {vL vR omL omR omdAL omdAR deL deR dAL dAR : Nat} {rows : List VRow}
 (hvt : VTableValid a b (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows)) (hv0 : 0 < v) (hva : a ≤ v) (hvb : v ≤ b)
 (p0 n0 p1 n1 p2 n2 n3 p4 n4 n5 n6 : Nat)
 (hok : checkPolyLe0Loop p0 n0 p1 n1 p2 n2 n3 p4 n4 n5 n6 rows = true) :
 (toR p0 - toR n0) + (toR p1 - toR n1) * om4_v v + (toR p2 - toR n2) * omdA4_v v - toR n3 * de4_v v +
 ((toR p4 - toR n4) - toR n5 * omdA4_v v - toR n6 * de4_v v) / v ≤ 0 := by
 rw [hVTableValid] at hvt
 rcases hvt with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,D_sc,hD_pos,hrows⟩
 obtain ⟨ws,hlen,hws,hs0,hs1,hs2,hs3,hs4,hs5,hs6⟩ := hrows v hva hvb
 have hsum := (checkPolyLe0Loop_sum letN hletN VRow VRow_mk VRow_r0 VRow_r1 VRow_r2 VRow_r3 VRow_r4 VRow_r5 VRow_r6 hVRow_r hVRow_surj checkPolyLe0Loop hcheckPolyLe0Loop_cons) p0 n0 p1 n1 p2 n2 n3 p4 n4 n5 n6 rows ws hlen hws hok
 rw [hs0,hs1,hs2,hs3,hs4,hs5,hs6] at hsum
 have hpos : 0 < D_sc * (v * (v + 1) ^ 4) * (65536 : ℝ) := by positivity
 have hdiv := div_le_div_of_nonneg_right hsum (le_of_lt hpos)
 have hDne : D_sc ≠ 0 := ne_of_gt hD_pos; have hvne : v ≠ 0 := ne_of_gt hv0; have z0 : (v + 1) ≠ 0 := by linarith
 have hid :
  ((p0 : ℝ)*(D_sc*(v*(v+1) ^ 4))+p1*(D_sc*(v ^ 3*(v+2)*(v+1)))+p2*(D_sc*(v ^ 3*(v ^ 2+4*v+6)))+p4*(D_sc*(v+1) ^ 4) -
   (n0*(D_sc*(v*(v+1) ^ 4))+n1*(D_sc*(v ^ 3*(v+2)*(v+1)))+n2*(D_sc*(v ^ 3*(v ^ 2+4*v+6)))+n3*(D_sc*(v ^ 4*(v+4)))+
    n4*(D_sc*(v+1) ^ 4)+n5*(D_sc*(v ^ 2*(v ^ 2+4*v+6)))+n6*(D_sc*(v ^ 3*(v+4))))) / (D_sc*(v*(v+1) ^ 4)*65536) =
  (toR p0 - toR n0) + (toR p1 - toR n1)*om4_v v + (toR p2 - toR n2)*omdA4_v v - toR n3*de4_v v +
  ((toR p4 - toR n4) - toR n5*omdA4_v v - toR n6*de4_v v) / v := by
  simp only [htoR, hom4_v, homdA4_v, hde4_v]; field_simp [hDne, hvne, z0]; ring
 linarith [show ((p0 : ℝ)*(D_sc*(v*(v+1) ^ 4))+p1*(D_sc*(v ^ 3*(v+2)*(v+1)))+p2*(D_sc*(v ^ 3*(v ^ 2+4*v+6)))+p4*(D_sc*(v+1) ^ 4) -
   (n0*(D_sc*(v*(v+1) ^ 4))+n1*(D_sc*(v ^ 3*(v+2)*(v+1)))+n2*(D_sc*(v ^ 3*(v ^ 2+4*v+6)))+n3*(D_sc*(v ^ 4*(v+4)))+
    n4*(D_sc*(v+1) ^ 4)+n5*(D_sc*(v ^ 2*(v ^ 2+4*v+6)))+n6*(D_sc*(v ^ 3*(v+4))))) / (D_sc*(v*(v+1) ^ 4)*65536) ≤ 0 by
  rw [div_nonpos_iff]; right; exact ⟨by linarith, le_of_lt hpos⟩]
end
section
include srR hsrR srHY hsrHY srHDef hsrHDef thDef hthDef xVDef hxVDef om4_v hom4_v H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hm P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_b1 hP_b1 P_b2 hP_b2 P_D hP_D P_dm1 hP_dm1 P_p hP_p P_w hP_w P_s hP_s P_y hP_y P_A0 hP_A0 P_v hP_v P_H0 hP_H0 P_H0A hP_H0A P_β0 hP_β0 P_aD hP_aD P_q hP_q P_X0 hP_X0
lemma H4Prm_facts (P : H4Prm) :
    (3 : ℝ) ≤ (P_b P) ∧ 0 < (P_b1 P) ∧ 0 < (P_b2 P) ∧ 0 < (P_D P) ∧ (P_dm1 P) = (P_D P) + 1 ∧ 0 < (P_dm1 P) ∧
    0 < (P_A0 P) ∧ (P_A0 P) ≤ ((P_e P) : ℝ) ∧ 0 < (P_v P) ∧ (P_v P) ≤ 1 ∧ 0 < (P_y P) ∧ (P_y P) ≤ 1 ∧
    (P_H0A P) = 1 - (P_β0 P) * om4_v (P_v P) ∧
    (P_aD P) = (((P_r1 P) : ℝ) / (P_b P)) / (P_dm1 P) ∧
    (P_X0 P) = (P_aD P) + (1 - (P_p P)) * (P_q P) * (P_H0A P) ∧
    (P_q P) ≤ 1 - (P_y P) ∧
    (P_p P) = (P_s P) * (P_w P) ∧ 1 - (P_p P) = (P_D P) / (P_dm1 P) ∧
    (P_A0 P) / ((P_D P) * (P_b P)) = (P_v P) * (((P_e P) : ℝ) / ((P_D P) * (P_b P))) := by
  have hbf := (H4_base_facts srR hsrR srHY hsrHY srHDef hsrHDef thDef hthDef xVDef hxVDef) (P_d P) (P_m P) (P_r1 P) (P_r0 P) (P_e P) (P_hd P) (P_hm P) (P_hmd P) (P_hr1 P) (P_hr0 P) (P_he P) (P_hr1e P) (P_hH4 P)
  dsimp only at hbf
  rcases hbf with ⟨hH0_eq, _, hx0_eq, _, _, _, _, hA0_le, _, _, _, _, _⟩
  have hb3 : (3 : ℝ) ≤ (P_b P) := by rw [hP_b]; exact_mod_cast (show 3 ≤ (P_d P) - (P_m P) by have := (P_hmd P); omega)
  have hb_pos : 0 < (P_b P) := by linarith
  have hb1_pos : 0 < (P_b1 P) := by simp only [hP_b1]; linarith
  have hb2_pos : 0 < (P_b2 P) := by simp only [hP_b2]; linarith
  have hD_pos : 0 < (P_D P) := by rw [hP_D]; exact Nat.cast_pos.mpr (by have := (P_hd P); omega)
  have hdm1_eq : (P_dm1 P) = (P_D P) + 1 := by
    simp only [hP_dm1, hP_D]; rw [show (P_d P) - 1 = (P_d P) - 2 + 1 by have := (P_hd P); omega, Nat.cast_add, Nat.cast_one]
  have hdm1_pos : 0 < (P_dm1 P) := by linarith
  have hr0_pos : (0 : ℝ) < ((P_r0 P) : ℝ) := Nat.cast_pos.mpr (P_hr0 P)
  have he_pos : (0 : ℝ) < ((P_e P) : ℝ) := Nat.cast_pos.mpr (P_he P)
  have hy_pos : 0 < (P_y P) := by
    simp only [hP_y]; have : (P_b P) < ((P_r1 P) : ℝ) := by rw [hP_b]; exact_mod_cast (P_hr1 P)
    exact div_pos (by linarith) (mul_pos hD_pos hb_pos)
  have hr1e_r : ((P_r1 P) : ℝ) + ((P_e P) : ℝ) ≤ (P_dm1 P) * (P_b P) := by
    have : (((P_r1 P) + (P_e P) : ℕ) : ℝ) ≤ ((((P_d P) - 1) * ((P_d P) - (P_m P)) : ℕ) : ℝ) := Nat.cast_le.mpr (P_hr1e P)
    rw [hP_dm1, hP_b]; push_cast at this; exact this
  have hy_le1 : (P_y P) ≤ 1 := by
    simp only [hP_y]; rw [div_le_one (mul_pos hD_pos hb_pos)]; rw [hdm1_eq] at hr1e_r; nlinarith
  have hA0_pos : 0 < (P_A0 P) := by rw [hP_A0]; exact div_pos (by linarith) (by linarith)
  have hv_pos : 0 < (P_v P) := by rw [hP_v]; exact div_pos hA0_pos he_pos
  have hv_le1 : (P_v P) ≤ 1 := by rw [hP_v]; exact (div_le_one he_pos).mpr (by rw [hP_A0, hP_y, hP_D, hP_b]; exact hA0_le)
  have hH0A_eq : (P_H0A P) = 1 - (P_β0 P) * om4_v (P_v P) := by
    simp only [hP_H0A, hP_H0]; rw [hH0_eq]; simp only [hsrHY]; rw [← hP_b, ← hP_D, ← hP_y, ← hP_A0, min_eq_left (by rw [hP_A0, hP_y, hP_D, hP_b]; exact hA0_le)]
    have hom := (om4_eq srR hsrR om4_v hom4_v) hA0_pos he_pos; rw [← hP_v] at hom
    have hR : srR (P_A0 P) ((P_e P) : ℝ) = (1 - om4_v (P_v P)) * (P_A0 P) := by
      have : ((P_A0 P) - srR (P_A0 P) ((P_e P) : ℝ)) / (P_A0 P) = 1 - srR (P_A0 P) ((P_e P) : ℝ) / (P_A0 P) := by rw [sub_div, div_self (ne_of_gt hA0_pos)]
      exact (div_eq_iff (ne_of_gt hA0_pos)).mp (by linarith)
    rw [← hP_β0]
    rw [hR, add_div, mul_div_cancel_right₀ _ (ne_of_gt hA0_pos), ← mul_assoc, mul_div_cancel_right₀ _ (ne_of_gt hA0_pos)]; ring
  have hr1_eq : ((P_r1 P) : ℝ) = (P_b P) * (1 + (P_D P) * (P_y P)) := by
    simp only [hP_y]; field_simp [ne_of_gt hD_pos, ne_of_gt hb_pos]; ring
  have haD_eq : (P_aD P) = (((P_r1 P) : ℝ) / (P_b P)) / (P_dm1 P) := by
    simp only [hP_aD, hP_p]; rw [hr1_eq, hdm1_eq]; field_simp [ne_of_gt hb_pos, ne_of_gt hdm1_pos, show (P_D P) + 1 ≠ 0 by linarith]; ring
  have h1p_eq : 1 - (P_p P) = (P_D P) / (P_dm1 P) := by
    simp only [hP_p]; rw [hdm1_eq]; field_simp [show (P_D P) + 1 ≠ 0 by linarith]; ring
  have hX0_eq : (P_X0 P) = (P_aD P) + (1 - (P_p P)) * (P_q P) * (P_H0A P) := by
    simp only [hP_X0, hP_q, hP_H0A, hP_H0]; rw [hx0_eq, haD_eq, h1p_eq, ← hP_b, ← hP_H0]
    set A := (P_A0 P); have hAne : A ≠ 0 := ne_of_gt hA0_pos
    field_simp [ne_of_gt hb_pos, ne_of_gt hD_pos, ne_of_gt hdm1_pos, hAne]
  have hA0_le' : (P_A0 P) ≤ ((P_e P) : ℝ) := by rw [hP_A0, hP_y, hP_D, hP_b]; exact hA0_le
  have hq_le : (P_q P) ≤ 1 - (P_y P) := by
    have he_le : ((P_e P) : ℝ) ≤ (P_D P) * (P_b P) * (1 - (P_y P)) := by rw [hdm1_eq] at hr1e_r; nlinarith [hr1e_r, hr1_eq]
    rw [hP_q, div_le_iff₀ (mul_pos hD_pos hb_pos)]; linarith [hA0_le', he_le]
  have hps_eq : (P_p P) = (P_s P) * (P_w P) := by simp only [hP_p, hP_s, hP_w]; field_simp [ne_of_gt hb_pos, ne_of_gt hdm1_pos]
  have hqv_eq : (P_A0 P) / ((P_D P) * (P_b P)) = (P_v P) * (((P_e P) : ℝ) / ((P_D P) * (P_b P))) := by
    simp only [hP_v]; field_simp [ne_of_gt he_pos, ne_of_gt hD_pos, ne_of_gt hb_pos]
  exact ⟨hb3, hb1_pos, hb2_pos, hD_pos, hdm1_eq, hdm1_pos, hA0_pos, hA0_le', hv_pos, hv_le1, hy_pos, hy_le1,
    hH0A_eq, haD_eq, hX0_eq, hq_le, hps_eq, h1p_eq, hqv_eq⟩
end
section
include letN hletN VRow VRow_mk hVRow_surj checkPolyLe0Loop hcheckPolyLe0Loop_nil hcheckPolyLe0Loop_cons checkFusedNoEp hcheckFusedNoEp_cons
lemma checkFusedNoEp_to_poly
    (hp0 hn0 hp1 hn1 hp2 hp4 hn4 hn5 hn6 lp0 ln0 lp1 ln1 lp2 lp4 ln4 ln5 ln6 : Nat)
    (rows : List VRow)
    (hok : checkFusedNoEp hp0 hn0 hp1 hn1 hp2 hp4 hn4 hn5 hn6 lp0 ln0 lp1 ln1 lp2 lp4 ln4 ln5 ln6 rows = true) :
    checkPolyLe0Loop hp0 hn0 hp1 hn1 hp2 0 0 hp4 hn4 hn5 hn6 rows = true ∧
    checkPolyLe0Loop lp0 ln0 lp1 ln1 lp2 0 0 lp4 ln4 ln5 ln6 rows = true := by
  induction rows with
  | nil => exact ⟨hcheckPolyLe0Loop_nil _ _ _ _ _ _ _ _ _ _ _, hcheckPolyLe0Loop_nil _ _ _ _ _ _ _ _ _ _ _⟩
  | cons r rs ih =>
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, rfl⟩ := hVRow_surj r
    rw [hcheckFusedNoEp_cons] at hok
    cases h1 : Nat.ble (Nat.add (Nat.add (Nat.mul hp0 c0) (Nat.mul hp1 c1)) (Nat.add (Nat.mul hp2 c2) (Nat.mul hp4 c4)))
        (Nat.add (Nat.add (Nat.mul hn0 c0) (Nat.mul hn1 c1)) (Nat.add (Nat.mul hn4 c4) (Nat.add (Nat.mul hn5 c5) (Nat.mul hn6 c6))))
    · rw [h1] at hok; cases hok
    · rw [h1] at hok
      cases h2 : Nat.ble (Nat.add (Nat.add (Nat.mul lp0 c0) (Nat.mul lp1 c1)) (Nat.add (Nat.mul lp2 c2) (Nat.mul lp4 c4)))
          (Nat.add (Nat.add (Nat.mul ln0 c0) (Nat.mul ln1 c1)) (Nat.add (Nat.mul ln4 c4) (Nat.add (Nat.mul ln5 c5) (Nat.mul ln6 c6))))
      · rw [h2] at hok; cases hok
      · rw [h2] at hok
        have ⟨ih1, ih2⟩ := ih hok
        have hb1 : Nat.ble (Nat.add (Nat.add (Nat.add (Nat.mul hp0 c0) (Nat.mul hp1 c1)) (Nat.mul hp2 c2)) (Nat.mul hp4 c4))
            (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul hn0 c0) (Nat.mul hn1 c1)) (Nat.mul 0 c2)) (Nat.mul 0 c3)) (Nat.mul hn4 c4)) (Nat.mul hn5 c5)) (Nat.mul hn6 c6)) = true := by
          have hh1 := Nat.ble_eq.mp h1
          change hp0 * c0 + hp1 * c1 + (hp2 * c2 + hp4 * c4) ≤ hn0 * c0 + hn1 * c1 + (hn4 * c4 + (hn5 * c5 + hn6 * c6)) at hh1
          exact Nat.ble_eq.mpr (by change hp0 * c0 + hp1 * c1 + hp2 * c2 + hp4 * c4 ≤ hn0 * c0 + hn1 * c1 + 0 * c2 + 0 * c3 + hn4 * c4 + hn5 * c5 + hn6 * c6; omega)
        have hb2 : Nat.ble (Nat.add (Nat.add (Nat.add (Nat.mul lp0 c0) (Nat.mul lp1 c1)) (Nat.mul lp2 c2)) (Nat.mul lp4 c4))
            (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul ln0 c0) (Nat.mul ln1 c1)) (Nat.mul 0 c2)) (Nat.mul 0 c3)) (Nat.mul ln4 c4)) (Nat.mul ln5 c5)) (Nat.mul ln6 c6)) = true := by
          have hh2 := Nat.ble_eq.mp h2
          change lp0 * c0 + lp1 * c1 + (lp2 * c2 + lp4 * c4) ≤ ln0 * c0 + ln1 * c1 + (ln4 * c4 + (ln5 * c5 + ln6 * c6)) at hh2
          exact Nat.ble_eq.mpr (by change lp0 * c0 + lp1 * c1 + lp2 * c2 + lp4 * c4 ≤ ln0 * c0 + ln1 * c1 + 0 * c2 + 0 * c3 + ln4 * c4 + ln5 * c5 + ln6 * c6; omega)
        exact ⟨by rw [hcheckPolyLe0Loop_cons]; simp only [(letN_eq letN hletN), hb1]; exact ih1,
               by rw [hcheckPolyLe0Loop_cons]; simp only [(letN_eq letN hletN), hb2]; exact ih2⟩
end
section
include ScaledEp ScaledEp_mk hScaledEp_surj hScaledEp_inj checkEpsRow hcheckEpsRow_cons
lemma checkEpsRow_mem (hp hn lp ln c0 c1 c2 c3 c4 : Nat) (seps : List ScaledEp)
    (hok : checkEpsRow hp hn lp ln c0 c1 c2 c3 c4 seps = true) :
    ∀ ec0 en0 ep1 ep2 en2 en3 ep4, ScaledEp_mk ec0 en0 ep1 ep2 en2 en3 ep4 ∈ seps →
      hp + (ec0 * c0 + ep1 * c1 + (ep2 * c2 + ep4 * c4)) ≤ hn + (en0 * c0 + (en2 * c2 + en3 * c3)) ∧
      lp + (ec0 * c0 + ep1 * c1 + (ep2 * c2 + ep4 * c4)) ≤ ln + (en0 * c0 + (en2 * c2 + en3 * c3)) := by
  induction seps with
  | nil => intro _ _ _ _ _ _ _ h; cases h
  | cons hd tl ih =>
    obtain ⟨ec0', en0', ep1', ep2', en2', en3', ep4', rfl⟩ := hScaledEp_surj hd
    rw [hcheckEpsRow_cons] at hok; dsimp only at hok
    cases h1 : Nat.ble (Nat.add hp (Nat.add (Nat.add (Nat.mul ec0' c0) (Nat.mul ep1' c1)) (Nat.add (Nat.mul ep2' c2) (Nat.mul ep4' c4))))
        (Nat.add hn (Nat.add (Nat.mul en0' c0) (Nat.add (Nat.mul en2' c2) (Nat.mul en3' c3))))
    · rw [h1] at hok; cases hok
    · rw [h1] at hok
      cases h2 : Nat.ble (Nat.add lp (Nat.add (Nat.add (Nat.mul ec0' c0) (Nat.mul ep1' c1)) (Nat.add (Nat.mul ep2' c2) (Nat.mul ep4' c4))))
          (Nat.add ln (Nat.add (Nat.mul en0' c0) (Nat.add (Nat.mul en2' c2) (Nat.mul en3' c3))))
      · rw [h2] at hok; cases hok
      · rw [h2] at hok
        intro ec0 en0 ep1 ep2 en2 en3 ep4 hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with heq | htl
        · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hScaledEp_inj _ _ _ _ _ _ _ _ _ _ _ _ _ _ heq
          exact ⟨Nat.ble_eq.mp h1, Nat.ble_eq.mp h2⟩
        · exact ih hok ec0 en0 ep1 ep2 en2 en3 ep4 htl
end
section
include letN hletN fN hfN VRow VRow_mk hVRow_surj ScaledEp ScaledEp_mk hScaledEp_surj hScaledEp_inj checkPolyLe0Loop hcheckPolyLe0Loop_nil hcheckPolyLe0Loop_cons checkEpsRow hcheckEpsRow_cons checkFusedWithEp hcheckFusedWithEp_cons
lemma checkFusedWithEp_to_poly
    (hp0 hn0 hp1 hn1 hp2 hp4 hn4 hn5 hn6 lp0 ln0 lp1 ln1 lp2 lp4 ln4 ln5 ln6 : Nat)
    (seps : List ScaledEp) (rows : List VRow)
    (hok : checkFusedWithEp hp0 hn0 hp1 hn1 hp2 hp4 hn4 hn5 hn6 lp0 ln0 lp1 ln1 lp2 lp4 ln4 ln5 ln6 seps rows = true) :
    ∀ ec0 en0 ep1 ep2 en2 en3 ep4, ScaledEp_mk ec0 en0 ep1 ep2 en2 en3 ep4 ∈ seps →
      checkPolyLe0Loop (hp0 + ec0) (hn0 + en0) (hp1 + ep1) hn1 (hp2 + ep2) en2 en3 (hp4 + ep4) hn4 hn5 hn6 rows = true ∧
      checkPolyLe0Loop (lp0 + ec0) (ln0 + en0) (lp1 + ep1) ln1 (lp2 + ep2) en2 en3 (lp4 + ep4) ln4 ln5 ln6 rows = true := by
  intro ec0 en0 ep1 ep2 en2 en3 ep4 hmem
  induction rows with
  | nil => exact ⟨hcheckPolyLe0Loop_nil _ _ _ _ _ _ _ _ _ _ _, hcheckPolyLe0Loop_nil _ _ _ _ _ _ _ _ _ _ _⟩
  | cons r rs ih =>
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, rfl⟩ := hVRow_surj r
    rw [hcheckFusedWithEp_cons] at hok; simp only [(fN_eq fN hfN)] at hok
    cases hc : checkEpsRow
        (Nat.add (Nat.add (Nat.mul hp0 c0) (Nat.mul hp1 c1)) (Nat.add (Nat.mul hp2 c2) (Nat.mul hp4 c4)))
        (Nat.add (Nat.add (Nat.mul hn0 c0) (Nat.mul hn1 c1)) (Nat.add (Nat.mul hn4 c4) (Nat.add (Nat.mul hn5 c5) (Nat.mul hn6 c6))))
        (Nat.add (Nat.add (Nat.mul lp0 c0) (Nat.mul lp1 c1)) (Nat.add (Nat.mul lp2 c2) (Nat.mul lp4 c4)))
        (Nat.add (Nat.add (Nat.mul ln0 c0) (Nat.mul ln1 c1)) (Nat.add (Nat.mul ln4 c4) (Nat.add (Nat.mul ln5 c5) (Nat.mul ln6 c6))))
        c0 c1 c2 c3 c4 seps
    · rw [hc] at hok; cases hok
    · rw [hc] at hok
      have ⟨hle1, hle2⟩ := (checkEpsRow_mem ScaledEp ScaledEp_mk hScaledEp_surj hScaledEp_inj checkEpsRow hcheckEpsRow_cons) _ _ _ _ c0 c1 c2 c3 c4 seps hc ec0 en0 ep1 ep2 en2 en3 ep4 hmem
      change (hp0 * c0 + hp1 * c1 + (hp2 * c2 + hp4 * c4)) + (ec0 * c0 + ep1 * c1 + (ep2 * c2 + ep4 * c4)) ≤
        (hn0 * c0 + hn1 * c1 + (hn4 * c4 + (hn5 * c5 + hn6 * c6))) + (en0 * c0 + (en2 * c2 + en3 * c3)) at hle1
      change (lp0 * c0 + lp1 * c1 + (lp2 * c2 + lp4 * c4)) + (ec0 * c0 + ep1 * c1 + (ep2 * c2 + ep4 * c4)) ≤
        (ln0 * c0 + ln1 * c1 + (ln4 * c4 + (ln5 * c5 + ln6 * c6))) + (en0 * c0 + (en2 * c2 + en3 * c3)) at hle2
      have ⟨ih1, ih2⟩ := ih hok
      have hb1 : Nat.ble (Nat.add (Nat.add (Nat.add (Nat.mul (hp0 + ec0) c0) (Nat.mul (hp1 + ep1) c1)) (Nat.mul (hp2 + ep2) c2)) (Nat.mul (hp4 + ep4) c4))
          (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (hn0 + en0) c0) (Nat.mul hn1 c1)) (Nat.mul en2 c2)) (Nat.mul en3 c3)) (Nat.mul hn4 c4)) (Nat.mul hn5 c5)) (Nat.mul hn6 c6)) = true :=
        Nat.ble_eq.mpr (by
          change (hp0 + ec0) * c0 + (hp1 + ep1) * c1 + (hp2 + ep2) * c2 + (hp4 + ep4) * c4 ≤
            (hn0 + en0) * c0 + hn1 * c1 + en2 * c2 + en3 * c3 + hn4 * c4 + hn5 * c5 + hn6 * c6
          simp only [Nat.add_mul]; omega)
      have hb2 : Nat.ble (Nat.add (Nat.add (Nat.add (Nat.mul (lp0 + ec0) c0) (Nat.mul (lp1 + ep1) c1)) (Nat.mul (lp2 + ep2) c2)) (Nat.mul (lp4 + ep4) c4))
          (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (ln0 + en0) c0) (Nat.mul ln1 c1)) (Nat.mul en2 c2)) (Nat.mul en3 c3)) (Nat.mul ln4 c4)) (Nat.mul ln5 c5)) (Nat.mul ln6 c6)) = true :=
        Nat.ble_eq.mpr (by
          change (lp0 + ec0) * c0 + (lp1 + ep1) * c1 + (lp2 + ep2) * c2 + (lp4 + ep4) * c4 ≤
            (ln0 + en0) * c0 + ln1 * c1 + en2 * c2 + en3 * c3 + ln4 * c4 + ln5 * c5 + ln6 * c6
          simp only [Nat.add_mul]; omega)
      exact ⟨by rw [hcheckPolyLe0Loop_cons]; simp only [(letN_eq letN hletN), hb1]; exact ih1,
             by rw [hcheckPolyLe0Loop_cons]; simp only [(letN_eq letN hletN), hb2]; exact ih2⟩
end
section
include DmuEp ScaledEp scaleEp1 scaleEpsK hscaleEpsK_nil hscaleEpsK_cons
lemma scaleEpsK_spec (sl : Nat) (eps : List DmuEp) (acc : List ScaledEp) (k : List ScaledEp → Bool) :
    scaleEpsK sl acc k eps = k (eps.foldl (fun a ep => scaleEp1 sl ep :: a) acc) := by
  induction eps generalizing acc with
  | nil => exact hscaleEpsK_nil sl acc k
  | cons ep rest ih => rw [hscaleEpsK_cons, List.foldl_cons]; exact ih _
end
lemma foldl_cons_mem {α β : Type*} (f : α → β) (xs : List α) (acc : List β) :
    ∀ x ∈ xs, f x ∈ xs.foldl (fun a e => f e :: a) acc := by
  have hsub : ∀ (ys : List α) (a : List β) (z : β), z ∈ a → z ∈ ys.foldl (fun s e => f e :: s) a := by
    intro ys; induction ys with
    | nil => intro _ _ hz; exact hz
    | cons y yt ih => intro a z hz; exact ih (f y :: a) z (List.mem_cons_of_mem _ hz)
  induction xs generalizing acc with
  | nil => intro _ h; cases h
  | cons x xt ih =>
    intro y hy; simp only [List.mem_cons] at hy; simp only [List.foldl_cons]
    rcases hy with rfl | htl
    · exact hsub xt (f y :: acc) (f y) (List.mem_cons_self ..)
    · exact ih (f x :: acc) y htl
section
include om4_v hom4_v omdA4_v homdA4_v de4_v hde4_v S hS toR htoR fmulLo hfmulLo fmulHi hfmulHi DmuEp DmuEp_mk hDmuEp_surj ScaledEp ScaledEp_mk DmuEpEval hDmuEpEval ScaledEpEval hScaledEpEval scaleEp1 hscaleEp1
lemma scaledEp_ge_mul {v : ℝ} (hv0 : 0 < v) (sl : Nat) (ep : DmuEp) :
    toR sl * DmuEpEval v ep ≤ ScaledEpEval v (scaleEp1 sl ep) := by
  obtain ⟨dc0, dn0, dpom, dpomdA, dnomdA, dnde, dpinvv, rfl⟩ := hDmuEp_surj ep
  rw [hscaleEp1, hDmuEpEval, hScaledEpEval]
  have h1 := (toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) sl dc0; have h2 := (toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) sl dn0
  have h3 := (toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) sl dpom; have h4 := (toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) sl dpomdA
  have h5 := (toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) sl dnomdA; have h6 := (toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) sl dnde
  have h7 := (toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) sl dpinvv
  have hom : 0 ≤ om4_v v := by simp only [hom4_v]; positivity
  have homd : 0 ≤ omdA4_v v := by simp only [homdA4_v]; positivity
  have hde : 0 ≤ de4_v v := by simp only [hde4_v]; positivity
  have hdiv : toR sl * (toR dpinvv / v) ≤ toR (fmulHi sl dpinvv) / v := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h7 (le_of_lt hv0)
  nlinarith only [h1, h2, h3, h4, h5, h6, hom, homd, hde, hdiv]
end
section
include srR hsrR srHY hsrHY srHDef hsrHDef thDef hthDef xVDef hxVDef om4_v hom4_v omdA4_v homdA4_v de4_v hde4_v dA4_v S hS letN hletN fN hfN toR htoR fmulLo hfmulLo fmulHi hfmulHi VRow VRow_mk VRow_r0 VRow_r1 VRow_r2 VRow_r3 VRow_r4 VRow_r5 VRow_r6 hVRow_r hVRow_surj VTable VTable_mk Cand Cand_mk DmuEp DmuEp_mk hDmuEp_surj ScaledEp ScaledEp_mk hScaledEp_surj hScaledEp_inj H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hm P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_b1 hP_b1 P_b2 hP_b2 P_D hP_D P_dm1 hP_dm1 P_p hP_p P_w hP_w P_s hP_s P_y hP_y P_A0 hP_A0 P_v hP_v P_H0 hP_H0 P_H0A hP_H0A P_β0 hP_β0 P_aD hP_aD P_q hP_q P_X0 hP_X0 checkPolyLe0Loop hcheckPolyLe0Loop_nil hcheckPolyLe0Loop_cons VTableValid hVTableValid CandEval hCandEval DmuEpEval hDmuEpEval ScaledEpEval hScaledEpEval scaleEp1 hscaleEp1 checkFusedNoEp hcheckFusedNoEp_cons checkEpsRow hcheckEpsRow_cons checkFusedWithEp hcheckFusedWithEp_cons scaleEpsK hscaleEpsK_nil hscaleEpsK_cons checkOneEq hcheckOneEq_elim
lemma checkOneEq_sound (P : H4Prm) {a_v b_v : ℝ} {vL vR omL omR omdAL omdAR deL deR dAL dAR : Nat} {rows : List VRow}
    (hvt : VTableValid a_v b_v (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows)) (hva : a_v ≤ (P_v P)) (hvb : (P_v P) ≤ b_v)
    {l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 b0_lo b0_hi Mh sl qc qom chn cln clp aD_lo aD_hi : Nat}
    {eps : List DmuEp}
    (hb0L : toR b0_lo ≤ (P_β0 P)) (hb0R : (P_β0 P) ≤ toR b0_hi)
    (h_ok : checkOneEq rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8
          b0_lo b0_hi Mh sl qc qom chn cln clp aD_lo aD_hi eps = true) :
    ∀ ep ∈ eps,
      toR Mh * (CandEval (P_v P) (Cand_mk h0 h1 h2 h3 h4 h5 h6 h7 h8) + 2 * toR aD_hi * (toR b0_lo - (P_β0 P)) * om4_v (P_v P)) +
        toR qc + toR qom * om4_v (P_v P) - toR chn + toR sl * DmuEpEval (P_v P) ep ≤ (P_H0A P) ∧
      toR Mh * (CandEval (P_v P) (Cand_mk l0 l1 l2 l3 l4 l5 l6 l7 l8) + 2 * toR aD_lo * (toR b0_lo - (P_β0 P)) * om4_v (P_v P)) +
        toR qc + toR qom * om4_v (P_v P) + toR clp - toR cln + toR sl * DmuEpEval (P_v P) ep ≤ (P_H0A P) := by
  have hF := (H4Prm_facts srR hsrR srHY hsrHY srHDef hsrHDef thDef hthDef xVDef hxVDef om4_v hom4_v H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hm P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_b1 hP_b1 P_b2 hP_b2 P_D hP_D P_dm1 hP_dm1 P_p hP_p P_w hP_w P_s hP_s P_y hP_y P_A0 hP_A0 P_v hP_v P_H0 hP_H0 P_H0A hP_H0A P_β0 hP_β0 P_aD hP_aD P_q hP_q P_X0 hP_X0) P; have hv0 := hF.2.2.2.2.2.2.2.2.1; have hH0A := hF.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hom_nn : 0 ≤ om4_v (P_v P) := by simp only [hom4_v]; positivity
  have homd_nn : 0 ≤ omdA4_v (P_v P) := by simp only [homdA4_v]; positivity
  have hde_nn : 0 ≤ de4_v (P_v P) := by simp only [hde4_v]; positivity
  have helim := hcheckOneEq_elim rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8
    b0_lo b0_hi Mh sl qc qom chn cln clp aD_lo aD_hi eps h_ok
  let db0 := Nat.sub b0_hi b0_lo
  let le_h := Nat.ble (Nat.mul 2 (fmulHi aD_hi Mh)) 65536
  let b0_ph := match le_h with | true => b0_hi | false => match Nat.ble 65536 (Nat.mul 2 (fmulLo aD_hi Mh)) with | true => b0_lo | false => b0_hi
  let n1_addh := match le_h with | true => fmulLo Mh (Nat.mul 2 (fmulLo aD_hi db0)) | false => 0
  let le_l := Nat.ble (Nat.mul 2 (fmulHi aD_lo Mh)) 65536
  let b0_pl := match le_l with | true => b0_hi | false => match Nat.ble 65536 (Nat.mul 2 (fmulLo aD_lo Mh)) with | true => b0_lo | false => b0_hi
  let n1_addl := match le_l with | true => fmulLo Mh (Nat.mul 2 (fmulLo aD_lo db0)) | false => 0
  have hb0_coup : ∀ (aDN : Nat),
      let le_b := Nat.ble (Nat.mul 2 (fmulHi aDN Mh)) 65536
      let b0_p := match le_b with | true => b0_hi | false => match Nat.ble 65536 (Nat.mul 2 (fmulLo aDN Mh)) with | true => b0_lo | false => b0_hi
      let n1_add := match le_b with | true => fmulLo Mh (Nat.mul 2 (fmulLo aDN db0)) | false => 0
      (P_β0 P) - 2 * (toR aDN * (P_β0 P)) * toR Mh ≤ toR b0_p - (2 * (toR aDN * toR b0_lo) * toR Mh + toR n1_add) := fun aDN => by
    have hb0LR : b0_lo ≤ b0_hi := by
      have : toR b0_lo ≤ toR b0_hi := le_trans hb0L hb0R
      simp only [htoR] at this; exact_mod_cast (show (b0_lo : ℝ) ≤ (b0_hi : ℝ) by linarith only [this])
    refine beta0_couple_le hb0L hb0R ((toR_nonneg toR htoR) aDN) ((toR_nonneg toR htoR) Mh) ((toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) aDN Mh) ((toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) aDN Mh) ?_
    cases hle : Nat.ble (Nat.mul 2 (fmulHi aDN Mh)) 65536
    · cases hge : Nat.ble 65536 (Nat.mul 2 (fmulLo aDN Mh))
      · exact Or.inr (Or.inr ⟨rfl, by norm_num [htoR]⟩)
      · refine Or.inr (Or.inl ⟨?_, rfl, by norm_num [htoR]⟩)
        have h1 : (65536 : ℝ) ≤ ((2 * fmulLo aDN Mh : ℕ) : ℝ) := by exact_mod_cast Nat.ble_eq.mp hge
        simp only [htoR]; push_cast at h1; linarith only [h1]
    · refine Or.inl ⟨?_, rfl, ?_⟩
      · have h1 : ((2 * fmulHi aDN Mh : ℕ) : ℝ) ≤ 65536 := by exact_mod_cast Nat.ble_eq.mp hle
        simp only [htoR]; push_cast at h1; linarith only [h1]
      · have hdb : toR db0 = toR b0_hi - toR b0_lo := (toR_sub_eq toR htoR) hb0LR
        have h1 : toR (fmulLo aDN db0) ≤ toR aDN * (toR b0_hi - toR b0_lo) := by rw [← hdb]; exact (toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) aDN db0
        have h2 : toR (Nat.mul 2 (fmulLo aDN db0)) ≤ 2 * (toR aDN * (toR b0_hi - toR b0_lo)) := by rw [(toR_mul_nat toR htoR)]; push_cast; linarith only [h1]
        exact (fmulLo_sound S hS toR htoR fmulLo hfmulLo) (le_refl _) h2
  have hc_hi := hb0_coup aD_hi; have hc_lo := hb0_coup aD_lo
  have hbridge : ∀ (ep : DmuEp) (ec0 en0 ep1 ep2 en2 en3 ep4 : Nat),
      toR sl * DmuEpEval (P_v P) ep ≤ ScaledEpEval (P_v P) (ScaledEp_mk ec0 en0 ep1 ep2 en2 en3 ep4) →
      checkPolyLe0Loop
        (Nat.add (Nat.add (fmulHi Mh h0) qc) ec0) (Nat.add (Nat.add (Nat.add (fmulLo Mh h1) 65536) chn) en0)
        (Nat.add (Nat.add (Nat.add (fmulHi Mh h2) qom) b0_ph) ep1) (Nat.add (fmulLo Mh h3) n1_addh)
        (Nat.add (fmulHi Mh h4) ep2) en2 en3 (Nat.add (fmulHi Mh h5) ep4)
        (fmulLo Mh h6) (fmulLo Mh h7) (fmulLo Mh h8) rows = true →
      checkPolyLe0Loop
        (Nat.add (Nat.add (Nat.add (fmulHi Mh l0) qc) clp) ec0) (Nat.add (Nat.add (Nat.add (fmulLo Mh l1) 65536) cln) en0)
        (Nat.add (Nat.add (Nat.add (fmulHi Mh l2) qom) b0_pl) ep1) (Nat.add (fmulLo Mh l3) n1_addl)
        (Nat.add (fmulHi Mh l4) ep2) en2 en3 (Nat.add (fmulHi Mh l5) ep4)
        (fmulLo Mh l6) (fmulLo Mh l7) (fmulLo Mh l8) rows = true →
      toR Mh * (CandEval (P_v P) (Cand_mk h0 h1 h2 h3 h4 h5 h6 h7 h8) + 2 * toR aD_hi * (toR b0_lo - (P_β0 P)) * om4_v (P_v P)) +
        toR qc + toR qom * om4_v (P_v P) - toR chn + toR sl * DmuEpEval (P_v P) ep ≤ (P_H0A P) ∧
      toR Mh * (CandEval (P_v P) (Cand_mk l0 l1 l2 l3 l4 l5 l6 l7 l8) + 2 * toR aD_lo * (toR b0_lo - (P_β0 P)) * om4_v (P_v P)) +
        toR qc + toR qom * om4_v (P_v P) + toR clp - toR cln + toR sl * DmuEpEval (P_v P) ep ≤ (P_H0A P) := by
    intro ep ec0 en0 ep1 ep2 en2 en3 ep4 hsep hpH hpL
    have hsH := (checkPolyLe0_sound om4_v hom4_v omdA4_v homdA4_v de4_v hde4_v dA4_v letN hletN toR htoR VRow VRow_mk VRow_r0 VRow_r1 VRow_r2 VRow_r3 VRow_r4 VRow_r5 VRow_r6 hVRow_r hVRow_surj VTable VTable_mk checkPolyLe0Loop hcheckPolyLe0Loop_cons VTableValid hVTableValid) hvt hv0 hva hvb _ _ _ _ _ _ _ _ _ _ _ hpH
    have hsL := (checkPolyLe0_sound om4_v hom4_v omdA4_v homdA4_v de4_v hde4_v dA4_v letN hletN toR htoR VRow VRow_mk VRow_r0 VRow_r1 VRow_r2 VRow_r3 VRow_r4 VRow_r5 VRow_r6 hVRow_r hVRow_surj VTable VTable_mk checkPolyLe0Loop hcheckPolyLe0Loop_cons VTableValid hVTableValid) hvt hv0 hva hvb _ _ _ _ _ _ _ _ _ _ _ hpL
    have hstep : ∀ (c0 c1 c2 c3 c4 c5 c6 c7 c8 b0p n1a cp cn aDN : Nat),
        ((P_β0 P) - 2 * (toR aDN * (P_β0 P)) * toR Mh ≤ toR b0p - (2 * (toR aDN * toR b0_lo) * toR Mh + toR n1a)) →
        ((toR (Nat.add (Nat.add (Nat.add (fmulHi Mh c0) qc) cp) ec0) - toR (Nat.add (Nat.add (Nat.add (fmulLo Mh c1) 65536) cn) en0)) +
         (toR (Nat.add (Nat.add (Nat.add (fmulHi Mh c2) qom) b0p) ep1) - toR (Nat.add (fmulLo Mh c3) n1a)) * om4_v (P_v P) +
         (toR (Nat.add (fmulHi Mh c4) ep2) - toR en2) * omdA4_v (P_v P) - toR en3 * de4_v (P_v P) +
         ((toR (Nat.add (fmulHi Mh c5) ep4) - toR (fmulLo Mh c6)) - toR (fmulLo Mh c7) * omdA4_v (P_v P) - toR (fmulLo Mh c8) * de4_v (P_v P)) / (P_v P) ≤ 0) →
        toR Mh * (CandEval (P_v P) (Cand_mk c0 c1 c2 c3 c4 c5 c6 c7 c8) + 2 * toR aDN * (toR b0_lo - (P_β0 P)) * om4_v (P_v P)) +
          toR qc + toR qom * om4_v (P_v P) + toR cp - toR cn + toR sl * DmuEpEval (P_v P) ep ≤ (P_H0A P) := fun c0 c1 c2 c3 c4 c5 c6 c7 c8 b0p n1a cp cn aDN hbc hp => by
      simp only [(toR_add toR htoR), show toR 65536 = 1 by norm_num [htoR]] at hp
      rw [hCandEval]; rw [hScaledEpEval] at hsep
      have hm0 := (toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) Mh c0; have hm1 := (toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) Mh c1
      have hm2 := (toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) Mh c2; have hm3 := (toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) Mh c3
      have hm4 := (toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) Mh c4; have hm5 := (toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) Mh c5
      have hm6 := (toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) Mh c6; have hm7 := (toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) Mh c7; have hm8 := (toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) Mh c8
      have hdiv : toR Mh * (((toR c5 - toR c6) - toR c7 * omdA4_v (P_v P) - toR c8 * de4_v (P_v P)) / (P_v P)) + toR ep4 / (P_v P) ≤
          ((toR (fmulHi Mh c5) + toR ep4 - toR (fmulLo Mh c6)) - toR (fmulLo Mh c7) * omdA4_v (P_v P) - toR (fmulLo Mh c8) * de4_v (P_v P)) / (P_v P) := by
        rw [← mul_div_assoc, ← add_div]
        exact div_le_div_of_nonneg_right (by nlinarith only [hm5, hm6, hm7, hm8, homd_nn, hde_nn]) (le_of_lt hv0)
      rw [hH0A]
      nlinarith only [hp, hsep, hbc, hm0, hm1, hm2, hm3, hm4, hom_nn, homd_nn, hde_nn, hdiv]
    refine ⟨?_, hstep l0 l1 l2 l3 l4 l5 l6 l7 l8 b0_pl n1_addl clp cln aD_lo hc_lo hsL⟩
    have h0' := hstep h0 h1 h2 h3 h4 h5 h6 h7 h8 b0_ph n1_addh 0 chn aD_hi hc_hi (by simpa [Nat.add_zero] using hsH)
    rw [show toR 0 = 0 by norm_num [htoR], add_zero] at h0'; exact h0'
  intro ep hmem
  rcases helim with ⟨dc0, heps, hok1⟩ | ⟨dn0, dpom, dpinvv, heps, hok2⟩ | hok3
  · subst heps; simp only [List.mem_singleton] at hmem; subst hmem
    have ⟨hpH, hpL⟩ := (checkFusedNoEp_to_poly letN hletN VRow VRow_mk hVRow_surj checkPolyLe0Loop hcheckPolyLe0Loop_nil hcheckPolyLe0Loop_cons checkFusedNoEp hcheckFusedNoEp_cons) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rows hok1
    refine hbridge (DmuEp_mk dc0 0 0 0 0 0 0) (fmulHi sl dc0) 0 0 0 0 0 0 ?_ ?_ ?_
    · have h0' := (toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) sl dc0
      rw [hDmuEpEval, hScaledEpEval, show toR 0 = 0 by norm_num [htoR]]
      simp only [sub_zero, zero_mul, zero_div, add_zero]; exact h0'
    · dsimp only [b0_ph, n1_addh, le_h, db0]; convert hpH using 2 <;> rfl
    · dsimp only [b0_pl, n1_addl, le_l, db0]; convert hpL using 2 <;> rfl
  · subst heps; simp only [List.mem_singleton] at hmem; subst hmem
    have ⟨hpH, hpL⟩ := (checkFusedNoEp_to_poly letN hletN VRow VRow_mk hVRow_surj checkPolyLe0Loop hcheckPolyLe0Loop_nil hcheckPolyLe0Loop_cons checkFusedNoEp hcheckFusedNoEp_cons) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rows hok2
    refine hbridge (DmuEp_mk 0 dn0 dpom 0 0 0 dpinvv) 0 (fmulLo sl dn0) (fmulHi sl dpom) 0 0 0 (fmulHi sl dpinvv) ?_ ?_ ?_
    · have hsc := (scaledEp_ge_mul om4_v hom4_v omdA4_v homdA4_v de4_v hde4_v S hS toR htoR fmulLo hfmulLo fmulHi hfmulHi DmuEp DmuEp_mk hDmuEp_surj ScaledEp ScaledEp_mk DmuEpEval hDmuEpEval ScaledEpEval hScaledEpEval scaleEp1 hscaleEp1) hv0 sl (DmuEp_mk 0 dn0 dpom 0 0 0 dpinvv)
      rw [hscaleEp1] at hsc
      have hz1 : fmulHi sl 0 = 0 := by rw [hfmulHi, hS]; change (sl * 0 + 65535) / 65536 = 0; simp
      have hz2 : fmulLo sl 0 = 0 := by rw [hfmulLo, hS]; change (sl * 0) / 65536 = 0; simp
      simpa only [hz1, hz2] using hsc
    · dsimp only [b0_ph, n1_addh, le_h, db0]; convert hpH using 2 <;> rfl
    · dsimp only [b0_pl, n1_addl, le_l, db0]; convert hpL using 2 <;> rfl
  · rw [(scaleEpsK_spec DmuEp ScaledEp scaleEp1 scaleEpsK hscaleEpsK_nil hscaleEpsK_cons)] at hok3
    have hfm := foldl_cons_mem (scaleEp1 sl) eps [] ep hmem
    obtain ⟨dc0, dn0, dpom, dpomdA, dnomdA, dnde, dpinvv, rfl⟩ := hDmuEp_surj ep
    rw [hscaleEp1] at hfm
    have hpoly := (checkFusedWithEp_to_poly letN hletN fN hfN VRow VRow_mk hVRow_surj ScaledEp ScaledEp_mk hScaledEp_surj hScaledEp_inj checkPolyLe0Loop hcheckPolyLe0Loop_nil hcheckPolyLe0Loop_cons checkEpsRow hcheckEpsRow_cons checkFusedWithEp hcheckFusedWithEp_cons) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rows hok3 _ _ _ _ _ _ _ hfm
    have hsc := (scaledEp_ge_mul om4_v hom4_v omdA4_v homdA4_v de4_v hde4_v S hS toR htoR fmulLo hfmulLo fmulHi hfmulHi DmuEp DmuEp_mk hDmuEp_surj ScaledEp ScaledEp_mk DmuEpEval hDmuEpEval ScaledEpEval hScaledEpEval scaleEp1 hscaleEp1) hv0 sl (DmuEp_mk dc0 dn0 dpom dpomdA dnomdA dnde dpinvv)
    rw [hscaleEp1] at hsc
    exact hbridge _ _ _ _ _ _ _ _ hsc hpoly.1 hpoly.2
end
lemma cpf_elim (t23 c0 br1 cm br2 c2 c1 : Bool)
    (h : (match match t23 with | true => true | false => c0 with
      | false => false
      | true => match br1 with
        | true => match cm with
          | true => true
          | false => match br2 with
            | true => false
            | false => match c2 with | false => false | true => c1
        | false => match c2 with | false => false | true => c1) = true) :
    (t23 = true ∨ c0 = true) ∧ (cm = true ∨ (c2 = true ∧ c1 = true)) := by
  cases t23 <;> cases c0 <;> cases br1 <;> cases cm <;> cases br2 <;> cases c2 <;> cases c1 <;> simp at h ⊢
section
include fN hfN nmax VRow DmuEp checkOneEq checkPrimalFused hcheckPrimalFused
lemma checkPrimalFused_elim (rows : List VRow) (l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8
    b0_lo b0_hi M1_hi M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 aD_lo aD_hi : Nat)
    (t23_ok : Bool) (eps : List DmuEp)
    (h : checkPrimalFused rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8
      b0_lo b0_hi M1_hi M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 aD_lo aD_hi t23_ok eps = true) :
    (t23_ok = true ∨ checkOneEq rows 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 b0_lo b0_hi 0 sl1 qc1 Q_om hn1 ln1 lp1 aD_lo aD_hi eps = true) ∧
    (checkOneEq rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 b0_lo b0_hi (nmax M1_hi M2_adj) sl1 qc1 Q_om hn1 ln1 lp1 aD_lo aD_hi eps = true ∨
      (checkOneEq rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 b0_lo b0_hi M2_adj sl2 qc2 Q_om2 hn2 ln2 lp2 aD_lo aD_hi eps = true ∧
       checkOneEq rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 b0_lo b0_hi M1_hi sl1 qc1 Q_om hn1 ln1 lp1 aD_lo aD_hi eps = true)) := by
  simp only [hcheckPrimalFused] at h
  simp only [(fN_eq fN hfN)] at h
  exact cpf_elim t23_ok _ (Nat.ble M2_adj (Nat.add M1_hi (Nat.div M1_hi 8))) _ (Nat.ble M2_adj M1_hi) _ _ h
end
section
include srR hsrR srHY hsrHY srHDef hsrHDef thDef hthDef xVDef hxVDef om4_v hom4_v omdA4_v homdA4_v de4_v hde4_v dA4_v S hS letN hletN fN hfN toR htoR nmax hnmax fmulLo hfmulLo fmulHi hfmulHi VRow VRow_mk VRow_r0 VRow_r1 VRow_r2 VRow_r3 VRow_r4 VRow_r5 VRow_r6 hVRow_r hVRow_surj VTable VTable_mk Cand Cand_mk DmuEp DmuEp_mk hDmuEp_surj ScaledEp ScaledEp_mk hScaledEp_surj hScaledEp_inj H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hm P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_b1 hP_b1 P_b2 hP_b2 P_D hP_D P_dm1 hP_dm1 P_p hP_p P_w hP_w P_s hP_s P_y hP_y P_A0 hP_A0 P_v hP_v P_H0 hP_H0 P_H0A hP_H0A P_β0 hP_β0 P_aD hP_aD P_q hP_q P_X0 hP_X0 checkPolyLe0Loop hcheckPolyLe0Loop_nil hcheckPolyLe0Loop_cons VTableValid hVTableValid CandEval hCandEval DmuEpEval hDmuEpEval ScaledEpEval hScaledEpEval scaleEp1 hscaleEp1 checkFusedNoEp hcheckFusedNoEp_cons checkEpsRow hcheckEpsRow_cons checkFusedWithEp hcheckFusedWithEp_cons scaleEpsK hscaleEpsK_nil hscaleEpsK_cons checkOneEq hcheckOneEq_elim checkPrimalFused hcheckPrimalFused
lemma checkPrimalFused_sound (P : H4Prm) {a_v b_v : ℝ} {vL vR omL omR omdAL omdAR deL deR dAL dAR : Nat} {rows : List VRow} (hvt : VTableValid a_v b_v (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows)) (hva : a_v ≤ (P_v P)) (hvb : (P_v P) ≤ b_v)
    {l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 : Nat} {b0_lo b0_hi M1_hi M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 aD_lo aD_hi : Nat}
    {t23_ok : Bool} {eps : List DmuEp} {α_raw M1 M2 dmuD_v T23 : ℝ}
    (hM1_nn : 0 ≤ M1) (hM2_nn : 0 ≤ M2) (hT23_nn : 0 ≤ T23)
    (hM1 : M1 ≤ toR M1_hi) (hM2 : M2 / (1 + (P_w P)) ≤ toR M2_adj)
    (hb0L : toR b0_lo ≤ (P_β0 P)) (hb0R : (P_β0 P) ≤ toR b0_hi)
    (haDL : toR aD_lo ≤ (P_aD P)) (haDR : (P_aD P) ≤ toR aD_hi)
    (hθ_cand : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → (P_aD P) = (1 - θ) * toR aD_lo + θ * toR aD_hi →
      α_raw * ((P_b1 P) * (P_b2 P)) / ((P_A0 P) * (P_dm1 P)) ≤
        (1 - θ) * (CandEval (P_v P) (Cand_mk l0 l1 l2 l3 l4 l5 l6 l7 l8) + 2 * toR aD_lo * (toR b0_lo - (P_β0 P)) * om4_v (P_v P)) +
        θ * (CandEval (P_v P) (Cand_mk h0 h1 h2 h3 h4 h5 h6 h7 h8) + 2 * toR aD_hi * (toR b0_lo - (P_β0 P)) * om4_v (P_v P)))
    (hT1 : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → (P_aD P) = (1 - θ) * toR aD_lo + θ * toR aD_hi →
      T23 ≤ toR qc1 + toR Q_om * om4_v (P_v P) + ((1 - θ) * (toR lp1 - toR ln1) + θ * (-toR hn1)) + toR sl1 * dmuD_v)
    (hT2 : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → (P_aD P) = (1 - θ) * toR aD_lo + θ * toR aD_hi →
      T23 / (1 + (P_w P)) ≤ toR qc2 + toR Q_om2 * om4_v (P_v P) + ((1 - θ) * (toR lp2 - toR ln2) + θ * (-toR hn2)) + toR sl2 * dmuD_v)
    (heps : ∃ ep ∈ eps, dmuD_v ≤ DmuEpEval (P_v P) ep)
    (ht23 : t23_ok = true →
      (∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → (P_aD P) = (1 - θ) * toR aD_lo + θ * toR aD_hi →
        0 ≤ (1 - θ) * (CandEval (P_v P) (Cand_mk l0 l1 l2 l3 l4 l5 l6 l7 l8) + 2 * toR aD_lo * (toR b0_lo - (P_β0 P)) * om4_v (P_v P)) +
          θ * (CandEval (P_v P) (Cand_mk h0 h1 h2 h3 h4 h5 h6 h7 h8) + 2 * toR aD_hi * (toR b0_lo - (P_β0 P)) * om4_v (P_v P))) ∨
      T23 ≤ (P_H0A P))
    (h_ok : checkPrimalFused rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8
          b0_lo b0_hi M1_hi M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 aD_lo aD_hi t23_ok eps = true) :
    max 0 α_raw * ((P_b1 P) * (P_b2 P)) / ((P_A0 P) * (P_dm1 P)) * M1 + T23 ≤ (P_H0A P) ∧
    max 0 α_raw * ((P_b1 P) * (P_b2 P)) / ((P_A0 P) * (P_dm1 P)) * M2 + T23 ≤ (1 + (P_w P)) * (P_H0A P) := by
  have _ := hM1_nn; have _ := hM2_nn
  have hbody := (checkPrimalFused_elim fN hfN nmax VRow DmuEp checkOneEq checkPrimalFused hcheckPrimalFused) rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8
    b0_lo b0_hi M1_hi M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 aD_lo aD_hi t23_ok eps h_ok
  have hF := (H4Prm_facts srR hsrR srHY hsrHY srHDef hsrHDef thDef hthDef xVDef hxVDef om4_v hom4_v H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hm P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_b1 hP_b1 P_b2 hP_b2 P_D hP_D P_dm1 hP_dm1 P_p hP_p P_w hP_w P_s hP_s P_y hP_y P_A0 hP_A0 P_v hP_v P_H0 hP_H0 P_H0A hP_H0A P_β0 hP_β0 P_aD hP_aD P_q hP_q P_X0 hP_X0) P
  have hw_nn : 0 ≤ (P_w P) := by simp only [hP_w]; have := hF.1; positivity
  have hH0A_nn : 0 ≤ (P_H0A P) := by
    have hH0_nn : 0 ≤ (P_H0 P) := by rw [hP_H0]; exact ((H4_base_facts srR hsrR srHY hsrHY srHDef hsrHDef thDef hthDef xVDef hxVDef) (P_d P) (P_m P) (P_r1 P) (P_r0 P) (P_e P) (P_hd P) (P_hm P) (P_hmd P) (P_hr1 P) (P_hr0 P) (P_he P) (P_hr1e P) (P_hH4 P)).2.2.2.2.2.1
    rw [hP_H0A]; exact div_nonneg hH0_nn (le_of_lt hF.2.2.2.2.2.2.1)
  have hαn_nn : 0 ≤ max 0 α_raw * ((P_b1 P) * (P_b2 P)) / ((P_A0 P) * (P_dm1 P)) := by
    have := hF.2.1; have := hF.2.2.1; have := hF.2.2.2.2.2.1; have := hF.2.2.2.2.2.2.1; positivity
  set θ : ℝ := if toR aD_lo = toR aD_hi then 0 else ((P_aD P) - toR aD_lo) / (toR aD_hi - toR aD_lo)
  have hθ0 : 0 ≤ θ := by
    dsimp only [θ]; split_ifs with h
    · exact le_refl 0
    · exact div_nonneg (by linarith only [haDL]) (sub_nonneg.mpr (le_trans haDL haDR))
  have hθ1 : θ ≤ 1 := by
    dsimp only [θ]; split_ifs with h
    · norm_num
    · exact (div_le_one (sub_pos.mpr (lt_of_le_of_ne (le_trans haDL haDR) h))).mpr (by linarith only [haDR])
  have haD_θ : (P_aD P) = (1 - θ) * toR aD_lo + θ * toR aD_hi := by
    dsimp only [θ]; split_ifs with h
    · linarith only [haDL, haDR, h]
    · field_simp [sub_ne_zero.mpr (Ne.symm h)]; ring
  obtain ⟨ep, hep_mem, hdmu_ep⟩ := heps
  have hC_or_done : (max 0 α_raw * ((P_b1 P) * (P_b2 P)) / ((P_A0 P) * (P_dm1 P)) ≤
      (1 - θ) * (CandEval (P_v P) (Cand_mk l0 l1 l2 l3 l4 l5 l6 l7 l8) + 2 * toR aD_lo * (toR b0_lo - (P_β0 P)) * om4_v (P_v P)) +
      θ * (CandEval (P_v P) (Cand_mk h0 h1 h2 h3 h4 h5 h6 h7 h8) + 2 * toR aD_hi * (toR b0_lo - (P_β0 P)) * om4_v (P_v P))) ∨
      (max 0 α_raw * ((P_b1 P) * (P_b2 P)) / ((P_A0 P) * (P_dm1 P)) * M1 + T23 ≤ (P_H0A P) ∧
       max 0 α_raw * ((P_b1 P) * (P_b2 P)) / ((P_A0 P) * (P_dm1 P)) * M2 + T23 ≤ (1 + (P_w P)) * (P_H0A P)) := by
    by_cases hα : 0 ≤ α_raw
    · left; rw [max_eq_right hα]; exact hθ_cand θ hθ0 hθ1 haD_θ
    · have hmax0 : max 0 α_raw = 0 := max_eq_left (le_of_not_ge hα)
      rcases hbody.1 with ht | hz
      · rcases ht23 ht with hnn | hT23_le
        · left; rw [hmax0, zero_mul, zero_div]; exact hnn θ hθ0 hθ1 haD_θ
        · right; rw [hmax0, zero_mul, zero_div, zero_mul, zero_add]
          exact ⟨hT23_le, by nlinarith only [hT23_le, hw_nn, hH0A_nn]⟩
      · right
        have ⟨hH, hL⟩ := (checkOneEq_sound srR hsrR srHY hsrHY srHDef hsrHDef thDef hthDef xVDef hxVDef om4_v hom4_v omdA4_v homdA4_v de4_v hde4_v dA4_v S hS letN hletN fN hfN toR htoR fmulLo hfmulLo fmulHi hfmulHi VRow VRow_mk VRow_r0 VRow_r1 VRow_r2 VRow_r3 VRow_r4 VRow_r5 VRow_r6 hVRow_r hVRow_surj VTable VTable_mk Cand Cand_mk DmuEp DmuEp_mk hDmuEp_surj ScaledEp ScaledEp_mk hScaledEp_surj hScaledEp_inj H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hm P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_b1 hP_b1 P_b2 hP_b2 P_D hP_D P_dm1 hP_dm1 P_p hP_p P_w hP_w P_s hP_s P_y hP_y P_A0 hP_A0 P_v hP_v P_H0 hP_H0 P_H0A hP_H0A P_β0 hP_β0 P_aD hP_aD P_q hP_q P_X0 hP_X0 checkPolyLe0Loop hcheckPolyLe0Loop_nil hcheckPolyLe0Loop_cons VTableValid hVTableValid CandEval hCandEval DmuEpEval hDmuEpEval ScaledEpEval hScaledEpEval scaleEp1 hscaleEp1 checkFusedNoEp hcheckFusedNoEp_cons checkEpsRow hcheckEpsRow_cons checkFusedWithEp hcheckFusedWithEp_cons scaleEpsK hscaleEpsK_nil hscaleEpsK_cons checkOneEq hcheckOneEq_elim) P hvt hva hvb hb0L hb0R
          hz ep hep_mem
        have hz0 : toR 0 = 0 := by norm_num [htoR]
        rw [hz0, zero_mul, zero_add] at hH hL
        have hcomb : toR qc1 + toR Q_om * om4_v (P_v P) + ((1 - θ) * (toR lp1 - toR ln1) + θ * (-toR hn1)) + toR sl1 * DmuEpEval (P_v P) ep ≤ (P_H0A P) := by
          nlinarith only [hH, hL, hθ0, hθ1]
        have hT23_le : T23 ≤ (P_H0A P) := by
          have hdm := mul_le_mul_of_nonneg_left hdmu_ep ((toR_nonneg toR htoR) sl1)
          linarith only [hcomb, hdm, hT1 θ hθ0 hθ1 haD_θ]
        rw [hmax0, zero_mul, zero_div, zero_mul, zero_add]
        exact ⟨hT23_le, by nlinarith only [hT23_le, hw_nn, hH0A_nn]⟩
  rcases hC_or_done with hC | hdone
  swap; · exact hdone
  have hone : ∀ (Mh sl qc qom chn cln clp : Nat),
      checkOneEq rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 b0_lo b0_hi Mh sl qc qom chn cln clp aD_lo aD_hi eps = true →
      max 0 α_raw * ((P_b1 P) * (P_b2 P)) / ((P_A0 P) * (P_dm1 P)) * toR Mh +
        (toR qc + toR qom * om4_v (P_v P) + ((1 - θ) * (toR clp - toR cln) + θ * (-toR chn)) + toR sl * dmuD_v) ≤ (P_H0A P) := fun Mh sl qc qom chn cln clp heq => by
    have ⟨hH, hL⟩ := (checkOneEq_sound srR hsrR srHY hsrHY srHDef hsrHDef thDef hthDef xVDef hxVDef om4_v hom4_v omdA4_v homdA4_v de4_v hde4_v dA4_v S hS letN hletN fN hfN toR htoR fmulLo hfmulLo fmulHi hfmulHi VRow VRow_mk VRow_r0 VRow_r1 VRow_r2 VRow_r3 VRow_r4 VRow_r5 VRow_r6 hVRow_r hVRow_surj VTable VTable_mk Cand Cand_mk DmuEp DmuEp_mk hDmuEp_surj ScaledEp ScaledEp_mk hScaledEp_surj hScaledEp_inj H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hm P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_b1 hP_b1 P_b2 hP_b2 P_D hP_D P_dm1 hP_dm1 P_p hP_p P_w hP_w P_s hP_s P_y hP_y P_A0 hP_A0 P_v hP_v P_H0 hP_H0 P_H0A hP_H0A P_β0 hP_β0 P_aD hP_aD P_q hP_q P_X0 hP_X0 checkPolyLe0Loop hcheckPolyLe0Loop_nil hcheckPolyLe0Loop_cons VTableValid hVTableValid CandEval hCandEval DmuEpEval hDmuEpEval ScaledEpEval hScaledEpEval scaleEp1 hscaleEp1 checkFusedNoEp hcheckFusedNoEp_cons checkEpsRow hcheckEpsRow_cons checkFusedWithEp hcheckFusedWithEp_cons scaleEpsK hscaleEpsK_nil hscaleEpsK_cons checkOneEq hcheckOneEq_elim) P hvt hva hvb hb0L hb0R
      heq ep hep_mem
    have hcomb : toR Mh * ((1 - θ) * (CandEval (P_v P) (Cand_mk l0 l1 l2 l3 l4 l5 l6 l7 l8) + 2 * toR aD_lo * (toR b0_lo - (P_β0 P)) * om4_v (P_v P)) +
        θ * (CandEval (P_v P) (Cand_mk h0 h1 h2 h3 h4 h5 h6 h7 h8) + 2 * toR aD_hi * (toR b0_lo - (P_β0 P)) * om4_v (P_v P))) +
        toR qc + toR qom * om4_v (P_v P) + ((1 - θ) * (toR clp - toR cln) + θ * (-toR chn)) + toR sl * DmuEpEval (P_v P) ep ≤ (P_H0A P) := by
      nlinarith only [hH, hL, hθ0, hθ1]
    have hmul := mul_le_mul_of_nonneg_left hC ((toR_nonneg toR htoR) Mh)
    have hdm := mul_le_mul_of_nonneg_left hdmu_ep ((toR_nonneg toR htoR) sl)
    rw [mul_comm (toR Mh) (max 0 α_raw * ((P_b1 P) * (P_b2 P)) / ((P_A0 P) * (P_dm1 P)))] at hmul
    have h1 : max 0 α_raw * ((P_b1 P) * (P_b2 P)) / ((P_A0 P) * (P_dm1 P)) * toR Mh +
        (toR qc + toR qom * om4_v (P_v P) + ((1 - θ) * (toR clp - toR cln) + θ * (-toR chn)) + toR sl * dmuD_v) ≤
        toR Mh * ((1 - θ) * (CandEval (P_v P) (Cand_mk l0 l1 l2 l3 l4 l5 l6 l7 l8) + 2 * toR aD_lo * (toR b0_lo - (P_β0 P)) * om4_v (P_v P)) +
          θ * (CandEval (P_v P) (Cand_mk h0 h1 h2 h3 h4 h5 h6 h7 h8) + 2 * toR aD_hi * (toR b0_lo - (P_β0 P)) * om4_v (P_v P))) +
        toR qc + toR qom * om4_v (P_v P) + ((1 - θ) * (toR clp - toR cln) + θ * (-toR chn)) + toR sl * DmuEpEval (P_v P) ep := by
      simp only [add_assoc]; exact add_le_add hmul (add_le_add (le_refl _) (add_le_add (le_refl _) (add_le_add (le_refl _) (add_le_add (le_refl _) hdm))))
    exact le_trans h1 hcomb
  rcases hbody.2 with heqm | ⟨heq2, heq1⟩
  · have hmax := hone (nmax M1_hi M2_adj) sl1 qc1 Q_om hn1 ln1 lp1 heqm
    have hmax_le : max 0 α_raw * ((P_b1 P) * (P_b2 P)) / ((P_A0 P) * (P_dm1 P)) * toR (nmax M1_hi M2_adj) + T23 ≤ (P_H0A P) := by
      linarith only [hmax, hT1 θ hθ0 hθ1 haD_θ]
    have hM1' : M1 ≤ toR (nmax M1_hi M2_adj) := le_trans hM1 (by rw [(toR_nmax toR htoR nmax hnmax)]; exact le_max_left _ _)
    have hM2' : M2 / (1 + (P_w P)) ≤ toR (nmax M1_hi M2_adj) := le_trans hM2 (by rw [(toR_nmax toR htoR nmax hnmax)]; exact le_max_right _ _)
    exact Mmax_universal_le hαn_nn hT23_nn hw_nn hM1' hM2' hmax_le
  · have h1 := hone M1_hi sl1 qc1 Q_om hn1 ln1 lp1 heq1
    have h2 := hone M2_adj sl2 qc2 Q_om2 hn2 ln2 lp2 heq2
    have hm1 : max 0 α_raw * ((P_b1 P) * (P_b2 P)) / ((P_A0 P) * (P_dm1 P)) * M1 + T23 ≤ (P_H0A P) := by
      have := mul_le_mul_of_nonneg_left hM1 hαn_nn
      linarith only [h1, this, hT1 θ hθ0 hθ1 haD_θ]
    have hm2 : max 0 α_raw * ((P_b1 P) * (P_b2 P)) / ((P_A0 P) * (P_dm1 P)) * M2 + T23 ≤ (1 + (P_w P)) * (P_H0A P) := by
      have ha : max 0 α_raw * ((P_b1 P) * (P_b2 P)) / ((P_A0 P) * (P_dm1 P)) * (M2 / (1 + (P_w P))) + T23 / (1 + (P_w P)) ≤ (P_H0A P) := by
        have := mul_le_mul_of_nonneg_left hM2 hαn_nn
        linarith only [h2, this, hT2 θ hθ0 hθ1 haD_θ]
      have hmul := mul_le_mul_of_nonneg_left ha (by linarith only [hw_nn] : 0 ≤ 1 + (P_w P))
      have hrew : (1 + (P_w P)) * (max 0 α_raw * ((P_b1 P) * (P_b2 P)) / ((P_A0 P) * (P_dm1 P)) * (M2 / (1 + (P_w P))) + T23 / (1 + (P_w P))) =
          max 0 α_raw * ((P_b1 P) * (P_b2 P)) / ((P_A0 P) * (P_dm1 P)) * M2 + T23 := by field_simp [show 1 + (P_w P) ≠ 0 by linarith only [hw_nn]]
      linarith only [hmul, hrew]
    exact ⟨hm1, hm2⟩
end
section
include srR hsrR srHY hsrHY srHDef hsrHDef thDef hthDef xVDef hxVDef om4_v hom4_v omdA4_v homdA4_v de4_v hde4_v dA4_v S hS letN hletN fN hfN toR htoR nmax hnmax fmulLo hfmulLo fmulHi hfmulHi VRow VRow_mk VRow_r0 VRow_r1 VRow_r2 VRow_r3 VRow_r4 VRow_r5 VRow_r6 hVRow_r hVRow_surj VTable VTable_mk Cand Cand_mk DmuEp DmuEp_mk hDmuEp_surj ScaledEp ScaledEp_mk hScaledEp_surj hScaledEp_inj H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hm P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_b1 hP_b1 P_b2 hP_b2 P_D hP_D P_dm1 hP_dm1 P_p hP_p P_w hP_w P_s hP_s P_y hP_y P_A0 hP_A0 P_v hP_v P_H0 hP_H0 P_H0A hP_H0A P_β0 hP_β0 P_aD hP_aD P_q hP_q P_X0 hP_X0 checkPolyLe0Loop hcheckPolyLe0Loop_nil hcheckPolyLe0Loop_cons VTableValid hVTableValid CandEval hCandEval DmuEpEval hDmuEpEval ScaledEpEval hScaledEpEval scaleEp1 hscaleEp1 checkFusedNoEp hcheckFusedNoEp_cons checkEpsRow hcheckEpsRow_cons checkFusedWithEp hcheckFusedWithEp_cons scaleEpsK hscaleEpsK_nil hscaleEpsK_cons checkOneEq hcheckOneEq_elim checkPrimalFused hcheckPrimalFused
lemma checkPrimalFused_m1_at_ep (P : H4Prm) {a_v b_v : ℝ} {vL vR omL omR omdAL omdAR deL deR dAL dAR : Nat} {rows : List VRow} (hvt : VTableValid a_v b_v (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows)) (hva : a_v ≤ (P_v P)) (hvb : (P_v P) ≤ b_v)
    {l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 : Nat} {b0_lo b0_hi M1_hi M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 aD_lo aD_hi : Nat}
    {t23_ok : Bool} {eps : List DmuEp} {α_raw θ : ℝ}
    (hα : 0 ≤ α_raw) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hb0L : toR b0_lo ≤ (P_β0 P)) (hb0R : (P_β0 P) ≤ toR b0_hi)
    (hC : α_raw * ((P_b1 P) * (P_b2 P)) / ((P_A0 P) * (P_dm1 P)) ≤
      (1 - θ) * (CandEval (P_v P) (Cand_mk l0 l1 l2 l3 l4 l5 l6 l7 l8) + 2 * toR aD_lo * (toR b0_lo - (P_β0 P)) * om4_v (P_v P)) +
      θ * (CandEval (P_v P) (Cand_mk h0 h1 h2 h3 h4 h5 h6 h7 h8) + 2 * toR aD_hi * (toR b0_lo - (P_β0 P)) * om4_v (P_v P)))
    (h_ok : checkPrimalFused rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8
          b0_lo b0_hi M1_hi M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 aD_lo aD_hi t23_ok eps = true)
    (ep : DmuEp) (hep : ep ∈ eps) :
    α_raw * ((P_b1 P) * (P_b2 P)) / ((P_A0 P) * (P_dm1 P)) * toR M1_hi +
      (toR qc1 + toR Q_om * om4_v (P_v P) + ((1 - θ) * (toR lp1 - toR ln1) + θ * (-toR hn1)) + toR sl1 * DmuEpEval (P_v P) ep) ≤ (P_H0A P) := by
  have hbody := ((checkPrimalFused_elim fN hfN nmax VRow DmuEp checkOneEq checkPrimalFused hcheckPrimalFused) rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8
    b0_lo b0_hi M1_hi M2_adj sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 Q_om Q_om2 aD_lo aD_hi t23_ok eps h_ok).2
  have hF := (H4Prm_facts srR hsrR srHY hsrHY srHDef hsrHDef thDef hthDef xVDef hxVDef om4_v hom4_v H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hm P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_b1 hP_b1 P_b2 hP_b2 P_D hP_D P_dm1 hP_dm1 P_p hP_p P_w hP_w P_s hP_s P_y hP_y P_A0 hP_A0 P_v hP_v P_H0 hP_H0 P_H0A hP_H0A P_β0 hP_β0 P_aD hP_aD P_q hP_q P_X0 hP_X0) P
  have hαn_nn : 0 ≤ α_raw * ((P_b1 P) * (P_b2 P)) / ((P_A0 P) * (P_dm1 P)) := by
    have := hF.2.1; have := hF.2.2.1; have := hF.2.2.2.2.2.1; have := hF.2.2.2.2.2.2.1; positivity
  have hone : ∀ (Mh : Nat), toR M1_hi ≤ toR Mh →
      checkOneEq rows l0 l1 l2 l3 l4 l5 l6 l7 l8 h0 h1 h2 h3 h4 h5 h6 h7 h8 b0_lo b0_hi Mh sl1 qc1 Q_om hn1 ln1 lp1 aD_lo aD_hi eps = true →
      α_raw * ((P_b1 P) * (P_b2 P)) / ((P_A0 P) * (P_dm1 P)) * toR M1_hi +
        (toR qc1 + toR Q_om * om4_v (P_v P) + ((1 - θ) * (toR lp1 - toR ln1) + θ * (-toR hn1)) + toR sl1 * DmuEpEval (P_v P) ep) ≤ (P_H0A P) := fun Mh hle heq => by
    have ⟨hH, hL⟩ := (checkOneEq_sound srR hsrR srHY hsrHY srHDef hsrHDef thDef hthDef xVDef hxVDef om4_v hom4_v omdA4_v homdA4_v de4_v hde4_v dA4_v S hS letN hletN fN hfN toR htoR fmulLo hfmulLo fmulHi hfmulHi VRow VRow_mk VRow_r0 VRow_r1 VRow_r2 VRow_r3 VRow_r4 VRow_r5 VRow_r6 hVRow_r hVRow_surj VTable VTable_mk Cand Cand_mk DmuEp DmuEp_mk hDmuEp_surj ScaledEp ScaledEp_mk hScaledEp_surj hScaledEp_inj H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hm P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_b1 hP_b1 P_b2 hP_b2 P_D hP_D P_dm1 hP_dm1 P_p hP_p P_w hP_w P_s hP_s P_y hP_y P_A0 hP_A0 P_v hP_v P_H0 hP_H0 P_H0A hP_H0A P_β0 hP_β0 P_aD hP_aD P_q hP_q P_X0 hP_X0 checkPolyLe0Loop hcheckPolyLe0Loop_nil hcheckPolyLe0Loop_cons VTableValid hVTableValid CandEval hCandEval DmuEpEval hDmuEpEval ScaledEpEval hScaledEpEval scaleEp1 hscaleEp1 checkFusedNoEp hcheckFusedNoEp_cons checkEpsRow hcheckEpsRow_cons checkFusedWithEp hcheckFusedWithEp_cons scaleEpsK hscaleEpsK_nil hscaleEpsK_cons checkOneEq hcheckOneEq_elim) P hvt hva hvb hb0L hb0R
      heq ep hep
    have hcomb : toR Mh * ((1 - θ) * (CandEval (P_v P) (Cand_mk l0 l1 l2 l3 l4 l5 l6 l7 l8) + 2 * toR aD_lo * (toR b0_lo - (P_β0 P)) * om4_v (P_v P)) +
        θ * (CandEval (P_v P) (Cand_mk h0 h1 h2 h3 h4 h5 h6 h7 h8) + 2 * toR aD_hi * (toR b0_lo - (P_β0 P)) * om4_v (P_v P))) +
        toR qc1 + toR Q_om * om4_v (P_v P) + ((1 - θ) * (toR lp1 - toR ln1) + θ * (-toR hn1)) + toR sl1 * DmuEpEval (P_v P) ep ≤ (P_H0A P) := by
      nlinarith only [hH, hL, hθ0, hθ1]
    have hmul := mul_le_mul_of_nonneg_left hC ((toR_nonneg toR htoR) Mh)
    have hmul2 := mul_le_mul_of_nonneg_left hle hαn_nn
    rw [mul_comm (toR Mh) (α_raw * ((P_b1 P) * (P_b2 P)) / ((P_A0 P) * (P_dm1 P)))] at hmul
    have h1 : α_raw * ((P_b1 P) * (P_b2 P)) / ((P_A0 P) * (P_dm1 P)) * toR M1_hi +
        (toR qc1 + toR Q_om * om4_v (P_v P) + ((1 - θ) * (toR lp1 - toR ln1) + θ * (-toR hn1)) + toR sl1 * DmuEpEval (P_v P) ep) ≤
        toR Mh * ((1 - θ) * (CandEval (P_v P) (Cand_mk l0 l1 l2 l3 l4 l5 l6 l7 l8) + 2 * toR aD_lo * (toR b0_lo - (P_β0 P)) * om4_v (P_v P)) +
          θ * (CandEval (P_v P) (Cand_mk h0 h1 h2 h3 h4 h5 h6 h7 h8) + 2 * toR aD_hi * (toR b0_lo - (P_β0 P)) * om4_v (P_v P))) +
        toR qc1 + toR Q_om * om4_v (P_v P) + ((1 - θ) * (toR lp1 - toR ln1) + θ * (-toR hn1)) + toR sl1 * DmuEpEval (P_v P) ep := by
      simp only [add_assoc]; exact add_le_add (le_trans hmul2 hmul) (le_refl _)
    exact le_trans h1 hcomb
  rcases hbody with heqm | ⟨_, heq1⟩
  · exact hone (nmax M1_hi M2_adj) (by rw [(toR_nmax toR htoR nmax hnmax)]; exact le_max_left _ _) heqm
  · exact hone M1_hi (le_refl _) heq1
end
section
include DmuEp fDE hfDE
lemma fDE_eq_c (v : Nat) (k : Nat → DmuEp) : fDE v k = k v := by rw [hfDE]; cases v <;> rfl
end
section
include DmuBox fDmu hfDmu
lemma fDmu_eq_c (v : Nat) (k : Nat → DmuBox) : fDmu v k = k v := by rw [hfDmu]; cases v <;> rfl
end
section
include T3Opt fT3 hfT3
lemma fT3_eq_c (v : Nat) (k : Nat → T3Opt) : fT3 v k = k v := by rw [hfT3]; cases v <;> rfl
end
section
include T3Opt fT3B hfT3B
lemma fT3B_eq_c (b : Bool) (k : Bool → T3Opt) : fT3B b k = k b := by rw [hfT3B]; cases b <;> rfl
end
section
include T3Opt fT3 hfT3
lemma fT3_elim {P : T3Opt → Prop} (v : Nat) (k : Nat → T3Opt)
    (h : ∀ x : Nat, x = v → P (k x)) : P (fT3 v k) := by rw [(fT3_eq_c T3Opt fT3 hfT3)]; exact h v rfl
end
section
include T3Opt fT3B hfT3B
lemma fT3B_elim {P : T3Opt → Prop} (b : Bool) (k : Bool → T3Opt)
    (h : ∀ x : Bool, x = b → P (k x)) : P (fT3B b k) := by rw [(fT3B_eq_c T3Opt fT3B hfT3B)]; exact h b rfl
end
section
include DmuEp fU2 hfU2
lemma fU2_eq_c (v : Nat) (k : Nat → List DmuEp × Nat) : fU2 v k = k v := by rw [hfU2]; cases v <;> rfl
end
section
include DmuEp fU2P hfU2P
lemma fU2P_eq_c (p : DmuEp × Nat) (k : DmuEp × Nat → List DmuEp × Nat) : fU2P p k = k p := by rw [hfU2P]
end
section
include DmuEp fU2 hfU2
lemma fU2_elim {P : List DmuEp × Nat → Prop} (v : Nat) (k : Nat → List DmuEp × Nat)
    (h : ∀ x : Nat, x = v → P (k x)) : P (fU2 v k) := by rw [(fU2_eq_c DmuEp fU2 hfU2)]; exact h v rfl
end
section
include DmuEp fU2P hfU2P
lemma fU2P_elim {P : List DmuEp × Nat → Prop} (p : DmuEp × Nat) (k : DmuEp × Nat → List DmuEp × Nat)
    (h : ∀ x : DmuEp × Nat, x = p → P (k x)) : P (fU2P p k) := by rw [(fU2P_eq_c DmuEp fU2P hfU2P)]; exact h p rfl
end
section
include DmuEp DmuEp_mk fDE hfDE mkDE hmkDE
lemma mkDE_eq_c (a0 a1 a2 a3 a4 a5 a6 : Nat) :
    mkDE a0 a1 a2 a3 a4 a5 a6 = DmuEp_mk a0 a1 a2 a3 a4 a5 a6 := by simp only [hmkDE, (fDE_eq_c DmuEp fDE hfDE)]
end
section
include DmuEp DmuBox DmuBox_mk fDmu hfDmu mkDmuBox hmkDmuBox
lemma mkDmuBox_eq_c (a0 a1 a2 a3 a4 : Nat) (cu : Bool) (u2 tan : List DmuEp) :
    mkDmuBox a0 a1 a2 a3 a4 cu u2 tan = DmuBox_mk a0 a1 a2 a3 a4 cu u2 tan := by simp only [hmkDmuBox, (fDmu_eq_c DmuBox fDmu hfDmu)]
end
section
include T3Opt T3Opt_mk fT3 hfT3 mkT3 hmkT3
lemma mkT3_eq_c (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Nat) :
    mkT3 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = T3Opt_mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 := by simp only [hmkT3, (fT3_eq_c T3Opt fT3 hfT3)]
end
section
include S hS toR htoR fmulHi hfmulHi
lemma fmulHi_s {x y : ℝ} {a b : Nat}
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : x ≤ toR a) (hy : y ≤ toR b) :
    x * y ≤ toR (fmulHi a b) := (fmulHi_sound S hS toR htoR fmulHi hfmulHi) hx0 hx hy0 hy
end
section
include ngt hngt
lemma ngt_gt {a b : Nat} (h : ngt a b = true) : b < a := by
  simp only [hngt] at h; have hle := Nat.ble_eq.mp h; change b + 1 ≤ a at hle; omega
end
section
include band hband
lemma band_eq_true_c {a b : Bool} (h : band a b = true) : a = true ∧ b = true := by
  simp only [hband] at h; cases a <;> simp_all
end
section
include S hS toR htoR fdivHi hfdivHi betaHi hbetaHi
lemma betaHi_le_one (yR : Nat) : toR (betaHi yR) ≤ 1 := by
  simp only [hbetaHi, hfdivHi, hS, htoR]
  have hnat : ((16 * yR) * 65536 + (16 * yR + 65536) - 1) / (16 * yR + 65536) ≤ 65536 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; omega
  have hcast : ((((16 * yR) * 65536 + (16 * yR + 65536) - 1) / (16 * yR + 65536) : ℕ) : ℝ) ≤ 65536 := by exact_mod_cast hnat
  change ((((16 * yR) * 65536 + (16 * yR + 65536) - 1) / (16 * yR + 65536) : ℕ) : ℝ) / 65536 ≤ 1
  linarith
end
section
include omdA4_v homdA4_v
lemma omdA4_v_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ omdA4_v v := by simp only [homdA4_v]; positivity
end
section
include omdA4_v homdA4_v
lemma omdA4_v_le_one {v : ℝ} (hv : 0 ≤ v) : omdA4_v v ≤ 1 := by
  simp only [homdA4_v]; rw [div_le_one (pow_pos (by linarith) 4)]; nlinarith [sq_nonneg v]
end
section
include de4_v hde4_v
lemma de4_v_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ de4_v v := by simp only [hde4_v]; positivity
end
section
include de4_v hde4_v
lemma de4_v_le_one {v : ℝ} (hv : 0 ≤ v) : de4_v v ≤ 1 := by
  simp only [hde4_v]; rw [div_le_one (pow_pos (by linarith) 4)]; nlinarith [sq_nonneg v]
end
section
include om4_v hom4_v
lemma om4_v_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ om4_v v := by simp only [hom4_v]; positivity
end
lemma beta_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ 16 * y / (16 * y + 1) := by positivity
lemma beta_le_one {y : ℝ} (hy : 0 ≤ y) : 16 * y / (16 * y + 1) ≤ 1 := by
  rw [div_le_one (by linarith)]; linarith
lemma one_sub_mul_nonneg {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (_hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ 1 - a * b := by nlinarith only [ha0, ha1, hb1]
lemma one_sub_ratio_five {y d : ℝ} (h : 5 + (y + d) ≠ 0) :
    1 - (5 + y) / (5 + (y + d)) = d / (5 + (y + d)) := by
  field_simp [h]; ring
section
include om4_v omdA4_v de4_v toR htoR DmuEp DmuEp_mk DmuEpEval hDmuEpEval fDE hfDE mkDE hmkDE
lemma DmuEpEval_u0 (v : ℝ) (u0c u0o : Nat) :
    DmuEpEval v (mkDE u0c 0 0 0 u0o 0 0) = toR u0c - toR u0o * omdA4_v v := by
  rw [(mkDE_eq_c DmuEp DmuEp_mk fDE hfDE mkDE hmkDE)]; simp only [hDmuEpEval]; simp only [(toR_zero toR htoR), zero_div, zero_mul, sub_zero, add_zero, zero_sub]; ring
end
section
include om4_v omdA4_v de4_v toR htoR DmuEp DmuEp_mk DmuEpEval hDmuEpEval fDE hfDE mkDE hmkDE
lemma DmuEpEval_u1 (v : ℝ) (u1c u1o u1d : Nat) :
    DmuEpEval v (mkDE u1c 0 0 0 u1o u1d 0) = toR u1c - toR u1o * omdA4_v v - toR u1d * de4_v v := by
  rw [(mkDE_eq_c DmuEp DmuEp_mk fDE hfDE mkDE hmkDE)]; simp only [hDmuEpEval]; simp only [(toR_zero toR htoR), zero_div, zero_mul, sub_zero, add_zero, zero_sub]; ring
end
section
include toR htoR
lemma le_of_toR_le {a b : Nat} (h : toR a ≤ toR b) : a ≤ b := by
  simp only [htoR] at h; exact_mod_cast (show (a : ℝ) ≤ (b : ℝ) by linarith)
end
section
include toR htoR
lemma toR_div2_add1 (n : Nat) : toR n / 2 ≤ toR (Nat.add (Nat.div n 2) 1) := by
  simp only [htoR]
  have hnat : n ≤ 2 * (Nat.add (Nat.div n 2) 1) := by change n ≤ 2 * (n / 2 + 1); omega
  have hcast : (n : ℝ) ≤ 2 * ((Nat.add (Nat.div n 2) 1 : ℕ) : ℝ) := by exact_mod_cast hnat
  linarith only [hcast]
end
lemma div_one_div_c (a b : ℝ) : a / (1 / b) = a * b := by rw [one_div, div_inv_eq_mul]
lemma div_div_eq_one_div_div {a b c : ℝ} : a / b / c = (1 / c) / (b / a) := by
  rw [div_div, div_div_eq_mul_div, mul_comm (1 / c) a, mul_one_div, div_div, mul_comm c b]
lemma split_div_D {c D X Y : ℝ} (hD : D ≠ 0) :
    (c * X + (D - c) * Y) / D = (c / D) * X + (1 - c / D) * Y := by
  have h1 : (D - c) / D = 1 - c / D := by rw [sub_div, div_self hD]
  rw [add_div, mul_div_right_comm, mul_div_right_comm, h1]
section
include dRdA hdRdA
lemma dRdA_nonneg {A e : ℝ} (hA : 0 ≤ A) (he : 0 ≤ e) : 0 ≤ dRdA A e := by
  simp only [hdRdA]; positivity
end
lemma nat_eq_sub1_c {c d : ℕ} (h1 : c ≤ d - 1) (h2 : d - 2 < c) (hd : 8 ≤ d) : c = d - 1 := by omega
lemma nat_sub_pos_65536_c {p : ℕ} (h : p < 65536) : 0 < Nat.sub 65536 p := by change 0 < 65536 - p; omega
lemma nat_add_pos_327680_c (y : ℕ) : 0 < Nat.add 327680 y := by change 0 < 327680 + y; omega
lemma nat_r1c_le_c {r1 c e d m : ℕ} (hr : r1 + e ≤ (d - 1) * (d - m)) (hc : c ≤ e) : r1 + c ≤ (d - 1) * (d - m) := by omega
lemma nat_dm1_le_dm_c {d m : ℕ} (h : d - m ≤ d - 2) (hd : 8 ≤ d) : ¬ (d - 1 ≤ d - m) := by omega
section
include H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_D hP_D P_dm1 hP_dm1 P_p hP_p P_w hP_w P_s hP_s P_y hP_y P_A0 hP_A0 P_v hP_v P_q hP_q P_u hP_u
lemma P_basics (P : H4Prm) :
    (3 : ℝ) ≤ (P_b P) ∧ 0 < (P_D P) ∧ (P_dm1 P) = (P_D P) + 1 ∧ 0 < (P_dm1 P) ∧
    0 < (P_A0 P) ∧ (P_A0 P) ≤ ((P_e P) : ℝ) ∧ 0 < (P_v P) ∧ (P_v P) ≤ 1 ∧ 0 < (P_y P) ∧ (P_y P) < 1 ∧
    1 - (P_p P) = (P_D P) / (P_dm1 P) ∧ (P_q P) = (P_u P) * (1 - (P_y P)) ∧
    ((P_e P) : ℝ) / ((P_D P) * (P_b P)) = (P_q P) / (P_v P) ∧ (P_p P) = (P_s P) * (P_w P) := by
  have hb3 : (3 : ℝ) ≤ (P_b P) := by rw [hP_b]; exact_mod_cast (show 3 ≤ (P_d P) - (P_m P) by have := (P_hmd P); omega)
  have hb0 : 0 < (P_b P) := by linarith
  have hD0 : 0 < (P_D P) := by rw [hP_D]; exact Nat.cast_pos.mpr (by have := (P_hd P); omega)
  have hdm1 : (P_dm1 P) = (P_D P) + 1 := by
    simp only [hP_dm1, hP_D]
    rw [show (P_d P) - 1 = (P_d P) - 2 + 1 by have := (P_hd P); omega, Nat.cast_add, Nat.cast_one]
  have hdm10 : 0 < (P_dm1 P) := by linarith
  have hr0 : (0 : ℝ) < ((P_r0 P) : ℝ) := Nat.cast_pos.mpr (P_hr0 P)
  have he0 : (0 : ℝ) < ((P_e P) : ℝ) := Nat.cast_pos.mpr (P_he P)
  have hy0 : 0 < (P_y P) := by
    simp only [hP_y]; have : (P_b P) < ((P_r1 P) : ℝ) := by rw [hP_b]; exact_mod_cast (P_hr1 P)
    exact div_pos (by linarith) (mul_pos hD0 hb0)
  have hr1e : ((P_r1 P) : ℝ) + ((P_e P) : ℝ) ≤ (P_dm1 P) * (P_b P) := by
    have : (((P_r1 P) + (P_e P) : ℕ) : ℝ) ≤ ((((P_d P) - 1) * ((P_d P) - (P_m P)) : ℕ) : ℝ) := Nat.cast_le.mpr (P_hr1e P)
    rw [hP_dm1, hP_b]; push_cast at this; exact this
  have hy1 : (P_y P) < 1 := by
    simp only [hP_y]; rw [div_lt_one (mul_pos hD0 hb0)]
    rw [hdm1] at hr1e; nlinarith
  have hA0 : 0 < (P_A0 P) := by rw [hP_A0]; exact div_pos (by linarith) (by linarith)
  have hA0e : (P_A0 P) ≤ ((P_e P) : ℝ) := by simp only [hP_A0]; rw [div_le_iff₀ (by linarith), hP_y, hP_D, hP_b]; linarith [(P_hH4 P)]
  have hv0 : 0 < (P_v P) := by rw [hP_v]; exact div_pos hA0 he0
  have hv1 : (P_v P) ≤ 1 := by rw [hP_v]; exact (div_le_one he0).mpr hA0e
  have h1p : 1 - (P_p P) = (P_D P) / (P_dm1 P) := by
    simp only [hP_p]; rw [hdm1]; field_simp [show (P_D P) + 1 ≠ 0 by linarith]; ring
  have hqu : (P_q P) = (P_u P) * (1 - (P_y P)) := by
    simp only [hP_u]; rw [div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hy1))]
  have heq : ((P_e P) : ℝ) / ((P_D P) * (P_b P)) = (P_q P) / (P_v P) := by
    simp only [hP_q, hP_v]
    have h : ∀ a b c : ℝ, a ≠ 0 → b ≠ 0 → c ≠ 0 → c / b = (a / b) / (a / c) := fun a b c ha hb hc => by field_simp
    exact h (P_A0 P) ((P_D P) * (P_b P)) ((P_e P) : ℝ) (ne_of_gt hA0) (ne_of_gt (mul_pos hD0 hb0)) (ne_of_gt he0)
  have hps : (P_p P) = (P_s P) * (P_w P) := by simp only [hP_p, hP_s, hP_w]; field_simp [ne_of_gt hb0, ne_of_gt hdm10]
  exact ⟨hb3, hD0, hdm1, hdm10, hA0, hA0e, hv0, hv1, hy0, hy1, h1p, hqu, heq, hps⟩
end
section
include om4_v hom4_v omdA4_v homdA4_v de4_v hde4_v dA4_v hdA4_v toR VRow VRow_r0 VRow_r1 VRow_r2 VRow_r3 VRow_r4 VRow_r5 VRow_r6 VTable VTable_mk VTableValid hVTableValid
lemma vtable_eval_bounds {a_v b_v v : ℝ}
    {vL vR omL omR omdAL omdAR deL deR dAL dAR : Nat} {rows : List VRow}
    (hvt : VTableValid a_v b_v (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows)) (hva : a_v ≤ v) (hvb : v ≤ b_v) :
    0 ≤ a_v ∧ b_v ≤ 1 ∧ toR vL ≤ v ∧ v ≤ toR vR ∧
    toR omL ≤ om4_v v ∧ om4_v v ≤ toR omR ∧
    toR omdAL ≤ omdA4_v v ∧ omdA4_v v ≤ toR omdAR ∧
    toR deL ≤ de4_v v ∧ de4_v v ≤ toR deR ∧
    toR dAL ≤ dA4_v v ∧ dA4_v v ≤ toR dAR := by
  rw [hVTableValid] at hvt
  rcases hvt with ⟨ha0, hab, hb1, hvL, hvR, homL, homR, homdL, homdR, hdeL, hdeR, hdAL, hdAR, _⟩
  have hv0 : 0 ≤ v := le_trans ha0 hva
  exact ⟨ha0, hb1, le_trans hvL hva, le_trans hvb hvR,
    le_trans homL ((om4_v_mono om4_v hom4_v) ha0 hva), le_trans ((om4_v_mono om4_v hom4_v) hv0 hvb) homR,
    le_trans homdL ((omdA4_v_mono omdA4_v homdA4_v dA4_v hdA4_v) ha0 hva), le_trans ((omdA4_v_mono omdA4_v homdA4_v dA4_v hdA4_v) hv0 hvb) homdR,
    le_trans hdeL ((de4_v_mono de4_v hde4_v) ha0 hva), le_trans ((de4_v_mono de4_v hde4_v) hv0 hvb) hdeR,
    le_trans hdAL ((dA4_v_anti dA4_v hdA4_v) hv0 hvb), le_trans ((dA4_v_anti dA4_v hdA4_v) ha0 hva) hdAR⟩
end
section
include om4_v omdA4_v homdA4_v de4_v hde4_v dA4_v hdA4_v S hS toR htoR fmulLo hfmulLo fmulHi hfmulHi VRow VRow_r0 VRow_r1 VRow_r2 VRow_r3 VRow_r4 VRow_r5 VRow_r6 VTable VTable_mk DmuEp DmuEp_mk VTableValid hVTableValid VTableTight hVTableTight DmuEpEval hDmuEpEval fDE hfDE mkDE hmkDE mkU2Ep hmkU2Ep
lemma mkU2Ep_sound {a_v b_v v : ℝ} {vL vR omL omR omdAL omdAR deL deR dAL dAR : Nat} {rows : List VRow}
    (hvt : VTableValid a_v b_v (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows)) (hvtT : VTableTight a_v b_v (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows)) (hva : a_v ≤ v) (hvb : v ≤ b_v)
    (bw ip_hi ip_lo ipp_lo ipp_hi mvtE2_hi cW2_lo cW2_hi gW2_lo : Nat) :
      let res := mkU2Ep vL vR omdAL omdAR deL deR bw ip_hi ip_lo ipp_lo ipp_hi mvtE2_hi cW2_lo cW2_hi gW2_lo
      (toR ip_hi * (1 + toR bw * toR mvtE2_hi) - (toR ipp_lo * toR cW2_lo + toR ip_lo * toR gW2_lo)) +
        (toR ipp_hi * toR cW2_hi * toR bw) * omdA4_v v - (toR ip_lo * toR bw) * de4_v v ≤ DmuEpEval v res.1 ∧
      DmuEpEval v res.1 ≤ toR res.2 := by
  rw [hVTableValid] at hvt; rw [hVTableTight] at hvtT
  rcases hvt with ⟨ha0, _, _, hvL, hvR, _, _, _, homdR, hdeL, _, _, _, _⟩
  rcases hvtT with ⟨homdA_a, hde_b⟩
  have hv0 : 0 ≤ v := le_trans ha0 hva
  have homd_nn : 0 ≤ omdA4_v v := by simp only [homdA4_v]; positivity
  have hde_nn : 0 ≤ de4_v v := by simp only [hde4_v]; positivity
  dsimp only
  generalize hres : mkU2Ep vL vR omdAL omdAR deL deR bw ip_hi ip_lo ipp_lo ipp_hi mvtE2_hi cW2_lo cW2_hi gW2_lo = res
  conv at hres => lhs; rw [hmkU2Ep]
  extract_lets c0 omdAp dep sc at hres
  rw [(mkDE_eq_c DmuEp DmuEp_mk fDE hfDE mkDE hmkDE)] at hres
  rw [← hres]; simp only [hDmuEpEval]
  simp only [(toR_zero toR htoR), zero_div, zero_mul, sub_zero, add_zero]
  constructor
  · have h1 : toR ip_hi * (1 + toR bw * toR mvtE2_hi) ≤ toR (fmulHi ip_hi (Nat.add 65536 (fmulHi bw mvtE2_hi))) := by
      refine (fmulHi_s S hS toR htoR fmulHi hfmulHi) ((toR_nonneg toR htoR) _) (by linarith [mul_nonneg ((toR_nonneg toR htoR) bw) ((toR_nonneg toR htoR) mvtE2_hi)]) (le_refl _) ?_
      rw [(toR_add toR htoR), show toR 65536 = 1 by norm_num [htoR]]; linarith [(toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) bw mvtE2_hi]
    have h2 : toR (Nat.add (fmulLo ipp_lo cW2_lo) (fmulLo ip_lo gW2_lo)) ≤ toR ipp_lo * toR cW2_lo + toR ip_lo * toR gW2_lo := by
      rw [(toR_add toR htoR)]; linarith [(toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) ipp_lo cW2_lo, (toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) ip_lo gW2_lo]
    have hc0 : toR ip_hi * (1 + toR bw * toR mvtE2_hi) - (toR ipp_lo * toR cW2_lo + toR ip_lo * toR gW2_lo) ≤ toR c0 := by
      exact le_trans (by linarith) ((toR_sub_ge toR htoR) _ _)
    have homp : toR ipp_hi * toR cW2_hi * toR bw ≤ toR omdAp := by
      dsimp only [omdAp]; rw [mul_assoc]
      exact (fmulHi_s S hS toR htoR fmulHi hfmulHi) ((toR_nonneg toR htoR) _) (mul_nonneg ((toR_nonneg toR htoR) _) ((toR_nonneg toR htoR) _)) (le_refl _) ((toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) cW2_hi bw)
    have hdep : toR dep ≤ toR ip_lo * toR bw := (toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) ip_lo bw
    have h3 : (toR ipp_hi * toR cW2_hi * toR bw) * omdA4_v v ≤ toR omdAp * omdA4_v v :=
      mul_le_mul_of_nonneg_right homp homd_nn
    have h4 : toR dep * de4_v v ≤ (toR ip_lo * toR bw) * de4_v v :=
      mul_le_mul_of_nonneg_right hdep hde_nn
    linarith
  · have hmono := omdA4_de4_mono (c_om := toR omdAp) (c_de := toR dep) ((toR_nonneg toR htoR) dep) ha0 hva hvb
    dsimp only [sc]
    cases h1 : Nat.ble omdAp (fmulLo dep vL)
    · cases h2 : Nat.ble (fmulHi dep vR) omdAp
      ·
        have hA : toR omdAp * omdA4_v v ≤ toR (fmulHi omdAp omdAR) :=
          (fmulHi_s S hS toR htoR fmulHi hfmulHi) ((toR_nonneg toR htoR) _) homd_nn (le_refl _) (le_trans ((omdA4_v_mono omdA4_v homdA4_v dA4_v hdA4_v) hv0 hvb) homdR)
        have hE : toR (fmulLo dep deL) ≤ toR dep * de4_v v :=
          (fmulLo_sound S hS toR htoR fmulLo hfmulLo) (le_refl _) (le_trans hdeL ((de4_v_mono de4_v hde4_v) ha0 hva))
        refine le_trans ?_ ((toR_sub_ge toR htoR) _ _); rw [(toR_add toR htoR)]; linarith
      ·
        have hge : toR dep * b_v ≤ toR omdAp := by
          have hble : toR (fmulHi dep vR) ≤ toR omdAp := (toR_mono toR htoR) (Nat.ble_eq.mp h2)
          have hmul : toR dep * b_v ≤ toR dep * toR vR := mul_le_mul_of_nonneg_left hvR ((toR_nonneg toR htoR) dep)
          exact le_trans (le_trans hmul ((toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) dep vR)) hble
        have hmv : toR omdAp * omdA4_v v - toR dep * de4_v v ≤ toR omdAp * omdA4_v b_v - toR dep * de4_v b_v := by simp only [homdA4_v, hde4_v]; exact hmono.2 hge
        have hb0 : 0 ≤ b_v := le_trans hv0 hvb
        have hA : toR omdAp * omdA4_v b_v ≤ toR (fmulHi omdAp omdAR) :=
          (fmulHi_s S hS toR htoR fmulHi hfmulHi) ((toR_nonneg toR htoR) _) (by simp only [homdA4_v]; positivity) (le_refl _) homdR
        have hE : toR (fmulLo dep (Nat.sub deR 1)) ≤ toR dep * de4_v b_v := (fmulLo_sound S hS toR htoR fmulLo hfmulLo) (le_refl _) hde_b
        refine le_trans ?_ ((toR_sub_ge toR htoR) _ _); rw [(toR_add toR htoR)]; linarith
    ·
      have hle : toR omdAp ≤ toR dep * a_v := by
        have hble : toR omdAp ≤ toR (fmulLo dep vL) := (toR_mono toR htoR) (Nat.ble_eq.mp h1)
        have hmul : toR dep * toR vL ≤ toR dep * a_v := mul_le_mul_of_nonneg_left hvL ((toR_nonneg toR htoR) dep)
        exact le_trans (le_trans hble ((toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) dep vL)) hmul
      have hmv : toR omdAp * omdA4_v v - toR dep * de4_v v ≤ toR omdAp * omdA4_v a_v - toR dep * de4_v a_v := by simp only [homdA4_v, hde4_v]; exact hmono.1 hle
      have hA : toR omdAp * omdA4_v a_v ≤ toR (fmulHi omdAp (Nat.add omdAL 1)) :=
        (fmulHi_s S hS toR htoR fmulHi hfmulHi) ((toR_nonneg toR htoR) _) (by simp only [homdA4_v]; positivity) (le_refl _) homdA_a
      have hE : toR (fmulLo dep deL) ≤ toR dep * de4_v a_v := (fmulLo_sound S hS toR htoR fmulLo hfmulLo) (le_refl _) hdeL
      refine le_trans ?_ ((toR_sub_ge toR htoR) _ _); rw [(toR_add toR htoR)]; linarith
end
section
include nmin nmax ngt fmulLo fmulHi fdivLo fdivHi betaLo betaHi c5Lo c5Hi DmuEp fU2 hfU2 fU2P hfU2P mkU2Ep computeU2 hcomputeU2
lemma computeU2_extract (vL vR omL omdAL omdAR deL deR wL wR_u2 pL pR_u2 yL yR qL qR : Nat)
    {PropG : Prop}
    (k : ∀ (ip_hi ip_lo ipp_lo ipp_hi t2 tw2 omr2_hi mvtE2_hi yW2_lo yW2_hi bW2_0 bW2_1 cW2_lo cW2_hi gW2_lo : Nat)
           (p0 p1 : DmuEp × Nat),
      ip_hi = fdivHi 65536 (Nat.sub 65536 pR_u2) →
      ip_lo = fdivLo 65536 (Nat.sub 65536 pL) →
      ipp_lo = fdivLo pL (Nat.sub 65536 pL) →
      ipp_hi = fdivHi pR_u2 (Nat.sub 65536 pR_u2) →
      t2 = fdivHi wR_u2 (Nat.sub 65536 pR_u2) →
      tw2 = (match ngt vL 0 with | true => nmin t2 (fdivHi qR vL) | false => t2) →
      omr2_hi = fdivHi tw2 (Nat.add 327680 yL) →
      mvtE2_hi = nmin (fdivHi (Nat.mul 5 (fmulHi vR omr2_hi)) 786432) (fmulHi (Nat.mul 12 (fmulHi vR (fmulHi vR vR))) omr2_hi) →
      yW2_lo = nmin 65536 (Nat.add yL (fdivLo wL (Nat.sub 65536 pL))) →
      yW2_hi = nmin 65536 (Nat.add yR tw2) →
      bW2_0 = betaLo yW2_lo →
      bW2_1 = betaHi yW2_hi →
      cW2_lo = c5Lo yW2_hi →
      cW2_hi = c5Hi yW2_lo →
      gW2_lo = fmulLo qL (Nat.add (fdivLo (Nat.sub 65536 (fmulHi bW2_1 omdAR)) (Nat.add 327680 yW2_hi))
                           (fdivLo (Nat.mul 16 omL) (fmulHi (Nat.add (Nat.mul 16 yR) 65536) (Nat.add (Nat.mul 16 yW2_hi) 65536)))) →
      p0 = mkU2Ep vL vR omdAL omdAR deL deR bW2_0 ip_hi ip_lo ipp_lo ipp_hi mvtE2_hi cW2_lo cW2_hi gW2_lo →
      p1 = mkU2Ep vL vR omdAL omdAR deL deR bW2_1 ip_hi ip_lo ipp_lo ipp_hi mvtE2_hi cW2_lo cW2_hi gW2_lo →
      computeU2 vL vR omL omdAL omdAR deL deR wL wR_u2 pL pR_u2 yL yR qL qR = ([p0.1, p1.1], nmax p0.2 p1.2) →
      PropG) : PropG := by
  let GoalP : List DmuEp × Nat → Prop := fun res =>
      computeU2 vL vR omL omdAL omdAR deL deR wL wR_u2 pL pR_u2 yL yR qL qR = res → PropG
  suffices h : GoalP (computeU2 vL vR omL omdAL omdAR deL deR wL wR_u2 pL pR_u2 yL yR qL qR) from h rfl
  conv => arg 1; rw [hcomputeU2]
  refine (fU2_elim DmuEp fU2 hfU2) _ _ fun ip_hi hip_hi => ?_
  refine (fU2_elim DmuEp fU2 hfU2) _ _ fun ip_lo hip_lo => ?_
  refine (fU2_elim DmuEp fU2 hfU2) _ _ fun ipp_lo hipp_lo => ?_
  refine (fU2_elim DmuEp fU2 hfU2) _ _ fun ipp_hi hipp_hi => ?_
  refine (fU2_elim DmuEp fU2 hfU2) _ _ fun t2 ht2 => ?_
  refine (fU2_elim DmuEp fU2 hfU2) _ _ fun tw2 htw2 => ?_
  refine (fU2_elim DmuEp fU2 hfU2) _ _ fun omr2_hi homr2_hi => ?_
  refine (fU2_elim DmuEp fU2 hfU2) _ _ fun mvtE2_hi hmvtE2_hi => ?_
  refine (fU2_elim DmuEp fU2 hfU2) _ _ fun yW2_lo hyW2_lo => ?_
  refine (fU2_elim DmuEp fU2 hfU2) _ _ fun yW2_hi hyW2_hi => ?_
  refine (fU2_elim DmuEp fU2 hfU2) _ _ fun bW2_0 hbW2_0 => ?_
  refine (fU2_elim DmuEp fU2 hfU2) _ _ fun bW2_1 hbW2_1 => ?_
  refine (fU2_elim DmuEp fU2 hfU2) _ _ fun cW2_lo hcW2_lo => ?_
  refine (fU2_elim DmuEp fU2 hfU2) _ _ fun cW2_hi hcW2_hi => ?_
  refine (fU2_elim DmuEp fU2 hfU2) _ _ fun gW2_lo hgW2_lo => ?_
  refine (fU2P_elim DmuEp fU2P hfU2P) _ _ fun p0 hp0 => ?_
  refine (fU2P_elim DmuEp fU2P hfU2P) _ _ fun p1 hp1 => ?_
  intro hres
  exact k ip_hi ip_lo ipp_lo ipp_hi t2 tw2 omr2_hi mvtE2_hi yW2_lo yW2_hi bW2_0 bW2_1 cW2_lo cW2_hi gW2_lo p0 p1
    hip_hi hip_lo hipp_lo hipp_hi ht2 htw2 homr2_hi hmvtE2_hi hyW2_lo hyW2_hi hbW2_0 hbW2_1 hcW2_lo hcW2_hi hgW2_lo hp0 hp1 hres
end
section
include srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef om4_v hom4_v omdA4_v homdA4_v de4_v hde4_v dA4_v hdA4_v S hS toR htoR nmin hnmin nmax hnmax ngt hngt fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi betaLo hbetaLo betaHi hbetaHi c5Lo hc5Lo c5Hi hc5Hi VRow VRow_r0 VRow_r1 VRow_r2 VRow_r3 VRow_r4 VRow_r5 VRow_r6 VTable VTable_mk DmuEp DmuEp_mk H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hm P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_D hP_D P_dm1 hP_dm1 P_p hP_p P_w hP_w P_s hP_s P_y hP_y P_A0 hP_A0 P_v hP_v P_H0 hP_H0 P_q hP_q P_u hP_u VTableValid hVTableValid VTableTight hVTableTight DmuEpEval hDmuEpEval dmuRaw hdmuRaw dmuD hdmuD fDE hfDE fU2 hfU2 fU2P hfU2P mkDE hmkDE mkU2Ep hmkU2Ep computeU2 hcomputeU2
lemma computeU2_sound (P : H4Prm) {a_v b_v : ℝ} {vL vR omL omR omdAL omdAR deL deR dAL dAR : Nat} {rows : List VRow}
    (hvt : VTableValid a_v b_v (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows)) (hvtT : VTableTight a_v b_v (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows)) (hva : a_v ≤ (P_v P)) (hvb : (P_v P) ≤ b_v)
    {wL wR_u2 pL pR_u2 yL yR qL qR : Nat}
    (hc_b : (P_d P) - 1 ≤ (P_d P) - (P_m P)) (hc_e : (P_d P) - 1 ≤ (P_e P))
    (hpR_lt : pR_u2 < 65536) (hpL_le : pL ≤ pR_u2)
    (hwL : toR wL ≤ (P_w P)) (hwR : (P_w P) ≤ toR wR_u2)
    (hpL : toR pL ≤ (P_p P)) (hpR : (P_p P) ≤ toR pR_u2)
    (hyL : toR yL ≤ (P_y P)) (hyR : (P_y P) ≤ toR yR)
    (hqL : toR qL ≤ (P_q P)) (hqR : (P_q P) ≤ toR qR) :
      let res := computeU2 vL vR omL omdAL omdAR deL deR wL wR_u2 pL pR_u2 yL yR qL qR
      dmuD P ((P_d P) - 1) ≤ toR res.2 ∧
      (0 < dmuRaw P ((P_d P) - 1) → ∃ ep ∈ res.1, dmuD P ((P_d P) - 1) ≤ DmuEpEval (P_v P) ep) := by
  have hB := (P_basics H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_D hP_D P_dm1 hP_dm1 P_p hP_p P_w hP_w P_s hP_s P_y hP_y P_A0 hP_A0 P_v hP_v P_q hP_q P_u hP_u) P
  rcases hB with ⟨hb3, hD0, hdm1, hdm10, hA0, hA0e, hv0, hv1, hy0, hy1, h1p, _, heq, _⟩
  have hb0 : 0 < (P_b P) := by linarith
  have he0 : (0 : ℝ) < ((P_e P) : ℝ) := Nat.cast_pos.mpr (P_he P)
  have hvb_all := (vtable_eval_bounds om4_v hom4_v omdA4_v homdA4_v de4_v hde4_v dA4_v hdA4_v toR VRow VRow_r0 VRow_r1 VRow_r2 VRow_r3 VRow_r4 VRow_r5 VRow_r6 VTable VTable_mk VTableValid hVTableValid) hvt hva hvb
  rcases hvb_all with ⟨_, _, hvL, hvR, homL, _, _, homdR, _, _, _, _⟩
  have hdm_b := (dmu_bound_H4_eq_Dp1 srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef) (P_d P) (P_m P) (P_r1 P) (P_r0 P) (P_e P) (P_hd P) (P_hm P) (P_hmd P) (P_hr1 P) (P_hr0 P) (P_he P) (P_hr1e P) hc_b hc_e (P_hH4 P)
  dsimp only at hdm_b; simp only [← hP_b, ← hP_D, ← hP_y, ← hP_A0, ← hP_v, ← hP_H0] at hdm_b
  rcases hdm_b with ⟨hbm1, _, _, _, hmain, _⟩
  have hb_eq_dm1 : (P_b P) = (P_dm1 P) := by simp only [hP_b, hP_dm1]; rw [hbm1]
  have hpw : (P_p P) = (P_w P) := by simp only [hP_p, hP_w]; rw [hb_eq_dm1]
  have h1mp_pos : 0 < 1 - (P_p P) := by rw [h1p]; exact div_pos hD0 hdm10
  have hw0 : 0 ≤ (P_w P) := by rw [hP_w]; exact div_nonneg zero_le_one (le_of_lt hb0)
  have hp0 : 0 ≤ (P_p P) := by rw [hP_p]; exact div_nonneg zero_le_one (le_of_lt hdm10)
  have hq0 : 0 ≤ (P_q P) := by rw [hP_q]; exact div_nonneg (le_of_lt hA0) (mul_nonneg (le_of_lt hD0) (le_of_lt hb0))
  have homd_nn : 0 ≤ omdA4_v (P_v P) := (omdA4_v_nonneg omdA4_v homdA4_v) (le_of_lt hv0)
  have hde_nn : 0 ≤ de4_v (P_v P) := (de4_v_nonneg de4_v hde4_v) (le_of_lt hv0)
  let τ : ℝ := ((P_D P) + 1) / (P_D P)
  let yW : ℝ := (P_y P) + τ / (P_b P)
  let cW : ℝ := 5 / (5 + yW)
  let βW : ℝ := 16 * yW / (16 * yW + 1)
  let r : ℝ := (5 + (P_y P)) / (5 + yW)
  let mvtE : ℝ := min (5 * (P_v P) * (1 - r) / 12) (12 * (P_v P) ^ 3 * (1 - r))
  have hτ_eq : τ = 1 / (1 - (P_p P)) := by dsimp only [τ]; rw [h1p, hdm1, one_div_div]
  have hτb_eq : τ / (P_b P) = (P_w P) / (1 - (P_p P)) := by rw [hτ_eq]; simp only [hP_w]; ring
  have hτb_nn : 0 ≤ τ / (P_b P) := by rw [hτb_eq]; exact div_nonneg hw0 (le_of_lt h1mp_pos)
  have hτb_le_qv : τ / (P_b P) ≤ (P_q P) / (P_v P) := by
    rw [← heq]; dsimp only [τ]
    have hce : (P_D P) + 1 ≤ ((P_e P) : ℝ) := by rw [← hdm1, hP_dm1]; exact Nat.cast_le.mpr hc_e
    rw [div_div]; exact div_le_div_of_nonneg_right hce (mul_nonneg (le_of_lt hD0) (le_of_lt hb0))
  have hyW_ge_y : (P_y P) ≤ yW := by dsimp only [yW]; linarith only [hτb_nn]
  have hyW_nn : 0 ≤ yW := le_trans (le_of_lt hy0) hyW_ge_y
  have hyW_le1 : yW ≤ 1 := by
    have hr1d : ((P_r1 P) : ℝ) + ((P_D P) + 1) ≤ ((P_D P) + 1) * (P_b P) := by
      have : (P_r1 P) + ((P_d P) - 1) ≤ ((P_d P) - 1) * ((P_d P) - (P_m P)) := by have := (P_hr1e P); omega
      have h' : (((P_r1 P) + ((P_d P) - 1) : ℕ) : ℝ) ≤ ((((P_d P) - 1) * ((P_d P) - (P_m P)) : ℕ) : ℝ) := Nat.cast_le.mpr this
      push_cast at h'; rw [← hP_dm1, ← hP_b] at h'; rw [hdm1] at h'; exact h'
    have hyW_eq : yW = (((P_r1 P) : ℝ) + ((P_D P) + 1) - (P_b P)) / ((P_D P) * (P_b P)) := by
      simp only [yW, hP_y, τ]; rw [div_div, ← add_div]; congr 1; ring
    rw [hyW_eq, div_le_one (mul_pos hD0 hb0)]; linarith only [hr1d]
  have hβW_nn : 0 ≤ βW := beta_nonneg hyW_nn
  have hcW_nn : 0 ≤ cW := div_nonneg (by norm_num) (by linarith only [hyW_nn])
  refine (computeU2_extract nmin nmax ngt fmulLo fmulHi fdivLo fdivHi betaLo betaHi c5Lo c5Hi DmuEp fU2 hfU2 fU2P hfU2P mkU2Ep computeU2 hcomputeU2) vL vR omL omdAL omdAR deL deR wL wR_u2 pL pR_u2 yL yR qL qR fun
    ip_hi ip_lo ipp_lo ipp_hi t2 tw2 omr2_hi mvtE2_hi yW2_lo yW2_hi bW2_0 bW2_1 cW2_lo cW2_hi gW2_lo p0 p1
    hip_hi_e hip_lo_e hipp_lo_e hipp_hi_e ht2_e htw2_e homr2_hi_e hmvtE2_hi_e hyW2_lo_e hyW2_hi_e hbW2_0_e hbW2_1_e hcW2_lo_e hcW2_hi_e hgW2_lo_e hp0_e hp1_e hcomp_e => ?_
  rw [hcomp_e]
  have h1mpR_pos : 0 < Nat.sub 65536 pR_u2 := by change 0 < 65536 - pR_u2; omega
  have h1mpR_eq : toR (Nat.sub 65536 pR_u2) = 1 - toR pR_u2 := by rw [(toR_sub_eq toR htoR) (le_of_lt hpR_lt), show toR 65536 = 1 by norm_num [htoR]]
  have h1mpL_eq : toR (Nat.sub 65536 pL) = 1 - toR pL := by rw [(toR_sub_eq toR htoR) (le_trans hpL_le (le_of_lt hpR_lt)), show toR 65536 = 1 by norm_num [htoR]]
  have hip_hi : 1 / (1 - (P_p P)) ≤ toR ip_hi := by rw [hip_hi_e]; exact (fdivHi_sound S hS toR htoR fdivHi hfdivHi) (by norm_num) (by norm_num [htoR]) (by rw [h1mpR_eq]; linarith only [hpR]) h1mpR_pos
  have hip_lo : toR ip_lo ≤ 1 / (1 - (P_p P)) := by rw [hip_lo_e]; exact (fdivLo_sound S hS toR htoR fdivLo hfdivLo) (by norm_num [htoR]) h1mp_pos (by rw [h1mpL_eq]; linarith only [hpL])
  have hipp_lo : (P_p P) / (1 - (P_p P)) ≥ toR ipp_lo := by rw [hipp_lo_e]; exact (fdivLo_sound S hS toR htoR fdivLo hfdivLo) hpL h1mp_pos (by rw [h1mpL_eq]; linarith only [hpL])
  have hipp_hi : (P_p P) / (1 - (P_p P)) ≤ toR ipp_hi := by rw [hipp_hi_e]; exact (fdivHi_sound S hS toR htoR fdivHi hfdivHi) hp0 hpR (by rw [h1mpR_eq]; linarith only [hpR]) h1mpR_pos
  have htw2 : τ / (P_b P) ≤ toR tw2 := by
    have ht2 : τ / (P_b P) ≤ toR t2 := by
      rw [ht2_e, hτb_eq]; exact (fdivHi_sound S hS toR htoR fdivHi hfdivHi) hw0 hwR (by rw [h1mpR_eq]; linarith only [hpR]) h1mpR_pos
    rw [htw2_e]; cases hvg : ngt vL 0
    · exact ht2
    · rw [(toR_nmin toR htoR nmin hnmin)]; refine le_min ht2 ?_
      have hvLp : 0 < vL := (ngt_gt ngt hngt) hvg
      exact le_trans hτb_le_qv ((fdivHi_sound S hS toR htoR fdivHi hfdivHi) hq0 hqR hvL hvLp)
  have hyW_lo : toR yW2_lo ≤ yW := by
    rw [hyW2_lo_e, (toR_nmin toR htoR nmin hnmin), (toR_add toR htoR), show toR 65536 = 1 by norm_num [htoR]]
    refine le_trans (min_le_right _ _) ?_
    have hwdiv : toR (fdivLo wL (Nat.sub 65536 pL)) ≤ (P_w P) / (1 - (P_p P)) := (fdivLo_sound S hS toR htoR fdivLo hfdivLo) hwL h1mp_pos (by rw [h1mpL_eq]; linarith only [hpL])
    dsimp only [yW]; rw [hτb_eq]; linarith only [hyL, hwdiv]
  have hyW_hi : yW ≤ toR yW2_hi := by
    rw [hyW2_hi_e, (toR_nmin toR htoR nmin hnmin), (toR_add toR htoR), show toR 65536 = 1 by norm_num [htoR]]
    exact le_min hyW_le1 (by dsimp only [yW]; linarith only [hyR, htw2])
  have hbW_lo : toR bW2_0 ≤ βW := by rw [hbW2_0_e]; exact (betaLo_le S hS toR htoR fdivLo hfdivLo betaLo hbetaLo) hyW_lo
  have hbW_hi : βW ≤ toR bW2_1 := by rw [hbW2_1_e]; exact (le_betaHi S hS toR htoR fdivHi hfdivHi betaHi hbetaHi) hyW_nn hyW_hi
  have hcW_lo : toR cW2_lo ≤ cW := by rw [hcW2_lo_e]; exact (c5Lo_le S hS toR htoR fdivLo hfdivLo c5Lo hc5Lo) hyW_nn hyW_hi
  have hcW_hi : cW ≤ toR cW2_hi := by rw [hcW2_hi_e]; exact (le_c5Hi S hS toR htoR fdivHi hfdivHi c5Hi hc5Hi) hyW_lo
  have homr : 1 - r ≤ toR omr2_hi := by
    have h1r : 1 - r = (τ / (P_b P)) / (5 + yW) := one_sub_ratio_five (by linarith only [hy0, hτb_nn])
    rw [homr2_hi_e, h1r]; exact (fdivHi_sound S hS toR htoR fdivHi hfdivHi) hτb_nn htw2
      (by rw [(toR_add toR htoR), show toR 327680 = 5 by norm_num [htoR]]; linarith only [hyL, hyW_ge_y]) (by change 0 < 327680 + yL; omega)
  have h1r_nn : 0 ≤ 1 - r := by dsimp only [r]; rw [sub_nonneg, div_le_one (by linarith only [hyW_nn])]; linarith only [hyW_ge_y]
  have hmvtE : mvtE ≤ toR mvtE2_hi := by
    dsimp only [mvtE]; rw [hmvtE2_hi_e, (toR_nmin toR htoR nmin hnmin)]
    refine le_min ?_ ?_
    · refine le_trans (min_le_left _ _) ?_
      have hnum : 5 * (P_v P) * (1 - r) ≤ toR (Nat.mul 5 (fmulHi vR omr2_hi)) := by
        rw [(toR_mul_nat toR htoR)]; push_cast
        have h1 := (fmulHi_s S hS toR htoR fmulHi hfmulHi) (le_of_lt hv0) h1r_nn hvR homr
        linarith only [h1]
      exact (fdivHi_sound S hS toR htoR fdivHi hfdivHi) (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hv0)) h1r_nn) hnum (by norm_num [htoR]) (by norm_num)
    · refine le_trans (min_le_right _ _) ?_
      have hv2 : (P_v P) * (P_v P) ≤ toR (fmulHi vR vR) := (fmulHi_s S hS toR htoR fmulHi hfmulHi) (le_of_lt hv0) (le_of_lt hv0) hvR hvR
      have hv3 : (P_v P) ^ 3 ≤ toR (fmulHi vR (fmulHi vR vR)) := by
        rw [show (P_v P) ^ 3 = (P_v P) * ((P_v P) * (P_v P)) by ring]
        exact (fmulHi_s S hS toR htoR fmulHi hfmulHi) (le_of_lt hv0) (mul_nonneg (le_of_lt hv0) (le_of_lt hv0)) hvR hv2
      have h12 : 12 * (P_v P) ^ 3 ≤ toR (Nat.mul 12 (fmulHi vR (fmulHi vR vR))) := by
        rw [(toR_mul_nat toR htoR)]; push_cast; linarith only [hv3]
      exact (fmulHi_s S hS toR htoR fmulHi hfmulHi) (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hv0) 3)) h1r_nn h12 homr
  let gW_sc := (P_q P) * ((1 - βW * omdA4_v (P_v P)) / (5 + yW) + 16 * om4_v (P_v P) / ((16 * (P_y P) + 1) * (16 * yW + 1)))
  have hgW_lo : toR gW2_lo ≤ gW_sc := by
    have hterm1 : toR (fdivLo (Nat.sub 65536 (fmulHi bW2_1 omdAR)) (Nat.add 327680 yW2_hi)) ≤ (1 - βW * omdA4_v (P_v P)) / (5 + yW) := by
      refine (fdivLo_sound S hS toR htoR fdivLo hfdivLo) ?_ (by linarith only [hyW_nn]) (by rw [(toR_add toR htoR), show toR 327680 = 5 by norm_num [htoR]]; linarith only [hyW_hi])
      rw [(toR_sub_eq_max toR htoR), show toR 65536 = 1 by norm_num [htoR]]
      have hbm : βW * omdA4_v (P_v P) ≤ toR (fmulHi bW2_1 omdAR) := (fmulHi_s S hS toR htoR fmulHi hfmulHi) hβW_nn homd_nn hbW_hi homdR
      have hnn : 0 ≤ 1 - βW * omdA4_v (P_v P) := one_sub_mul_nonneg hβW_nn (beta_le_one hyW_nn) homd_nn ((omdA4_v_le_one omdA4_v homdA4_v) (le_of_lt hv0))
      exact max_le hnn (by linarith only [hbm])
    have hterm2 : toR (fdivLo (Nat.mul 16 omL) (fmulHi (Nat.add (Nat.mul 16 yR) 65536) (Nat.add (Nat.mul 16 yW2_hi) 65536))) ≤
        16 * om4_v (P_v P) / ((16 * (P_y P) + 1) * (16 * yW + 1)) := by
      refine (fdivLo_sound S hS toR htoR fdivLo hfdivLo) (by rw [(toR_mul_nat toR htoR)]; push_cast; linarith only [homL])
        (mul_pos (by linarith only [hy0]) (by linarith only [hyW_nn])) ?_
      exact (fmulHi_s S hS toR htoR fmulHi hfmulHi) (by linarith only [hy0]) (by linarith only [hyW_nn])
        (by rw [(toR_add toR htoR), (toR_mul_nat toR htoR), show toR 65536 = 1 by norm_num [htoR]]; push_cast; linarith only [hyR])
        (by rw [(toR_add toR htoR), (toR_mul_nat toR htoR), show toR 65536 = 1 by norm_num [htoR]]; push_cast; linarith only [hyW_hi])
    rw [hgW2_lo_e]; exact (fmulLo_sound S hS toR htoR fmulLo hfmulLo) hqL (by rw [(toR_add toR htoR)]; linarith only [hterm1, hterm2])
  have hdmu_aff : dmuRaw P ((P_d P) - 1) / (P_D P) ≤
      (toR ip_hi * (1 + βW * toR mvtE2_hi) - (toR ipp_lo * toR cW2_lo + toR ip_lo * toR gW2_lo)) +
      (toR ipp_hi * toR cW2_hi * βW) * omdA4_v (P_v P) - (toR ip_lo * βW) * de4_v (P_v P) := by
    have hdiv := div_le_div_of_nonneg_right hmain (le_of_lt hD0)
    have h1d : ((P_D P) + 1) / (P_D P) = 1 / (1 - (P_p P)) := hτ_eq
    have hpd : 1 / (P_D P) = (P_p P) / (1 - (P_p P)) := by rw [h1p, hP_p]; rw [div_div_div_cancel_right₀ (ne_of_gt hdm10)]
    have homd_eq : 1 - dRdA (P_A0 P) ((P_e P) : ℝ) = omdA4_v (P_v P) := by rw [hP_v]; exact (omdA4_eq dRdA hdRdA omdA4_v homdA4_v) hA0 he0
    have hde_eq : dRde (P_A0 P) ((P_e P) : ℝ) = de4_v (P_v P) := by rw [hP_v]; exact (de4_eq dRde hdRde de4_v hde4_v) hA0 he0
    have hom_eq : ((P_A0 P) - srR (P_A0 P) ((P_e P) : ℝ)) / (P_A0 P) = om4_v (P_v P) := by rw [hP_v]; exact (om4_eq srR hsrR om4_v hom4_v) hA0 he0
    have hgW_eq : ((P_A0 P) * (1 - βW * (1 - dRdA (P_A0 P) ((P_e P) : ℝ))) / (5 + yW) +
        16 * ((P_A0 P) - srR (P_A0 P) ((P_e P) : ℝ)) / ((16 * (P_y P) + 1) * (16 * yW + 1))) * (τ / (P_b P)) / (P_D P) =
        (1 / (1 - (P_p P))) * gW_sc := by
      rw [homd_eq, hτ_eq]
      have hR : (P_A0 P) - srR (P_A0 P) ((P_e P) : ℝ) = om4_v (P_v P) * (P_A0 P) := (div_eq_iff (ne_of_gt hA0)).mp hom_eq
      rw [hR]; simp only [gW_sc, hP_q]; ring
    have hrew : (((P_D P) + 1) * (1 - βW * (dRde (P_A0 P) ((P_e P) : ℝ) - mvtE)) - cW * (1 - βW * (1 - dRdA (P_A0 P) ((P_e P) : ℝ))) -
        ((P_A0 P) * (1 - βW * (1 - dRdA (P_A0 P) ((P_e P) : ℝ))) / (5 + yW) + 16 * ((P_A0 P) - srR (P_A0 P) ((P_e P) : ℝ)) / ((16 * (P_y P) + 1) * (16 * yW + 1))) * (τ / (P_b P))) / (P_D P) =
        (1 / (1 - (P_p P))) * (1 + βW * mvtE) - ((P_p P) / (1 - (P_p P))) * cW - (1 / (1 - (P_p P))) * gW_sc +
        (((P_p P) / (1 - (P_p P))) * cW * βW) * omdA4_v (P_v P) - ((1 / (1 - (P_p P))) * βW) * de4_v (P_v P) := by
      rw [hde_eq, homd_eq]
      have hsub : (((P_D P) + 1) * (1 - βW * (de4_v (P_v P) - mvtE)) - cW * (1 - βW * omdA4_v (P_v P)) -
          ((P_A0 P) * (1 - βW * omdA4_v (P_v P)) / (5 + yW) + 16 * ((P_A0 P) - srR (P_A0 P) ((P_e P) : ℝ)) / ((16 * (P_y P) + 1) * (16 * yW + 1))) * (τ / (P_b P))) / (P_D P) =
          (((P_D P) + 1) / (P_D P)) * (1 - βW * (de4_v (P_v P) - mvtE)) - (1 / (P_D P)) * cW * (1 - βW * omdA4_v (P_v P)) -
          ((P_A0 P) * (1 - βW * omdA4_v (P_v P)) / (5 + yW) + 16 * ((P_A0 P) - srR (P_A0 P) ((P_e P) : ℝ)) / ((16 * (P_y P) + 1) * (16 * yW + 1))) * (τ / (P_b P)) / (P_D P) := by ring
      rw [hsub, h1d, hpd, ← homd_eq, hgW_eq, homd_eq]; ring
    rw [← hdmuRaw] at hdiv
    rw [hrew] at hdiv
    have hmvtE_nn : 0 ≤ mvtE := le_min
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hv0)) h1r_nn) (by norm_num))
      (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hv0) 3)) h1r_nn)
    have hA : (1 / (1 - (P_p P))) * (1 + βW * mvtE) ≤ toR ip_hi * (1 + βW * toR mvtE2_hi) :=
      mul_le_mul hip_hi (by nlinarith only [hmvtE, hβW_nn]) (by nlinarith only [hmvtE_nn, hβW_nn]) ((toR_nonneg toR htoR) _)
    have hB' : toR ipp_lo * toR cW2_lo ≤ ((P_p P) / (1 - (P_p P))) * cW :=
      mul_le_mul hipp_lo hcW_lo ((toR_nonneg toR htoR) _) (div_nonneg hp0 (le_of_lt h1mp_pos))
    have hC : toR ip_lo * toR gW2_lo ≤ (1 / (1 - (P_p P))) * gW_sc :=
      mul_le_mul hip_lo hgW_lo ((toR_nonneg toR htoR) _) (div_nonneg zero_le_one (le_of_lt h1mp_pos))
    have hD' : (((P_p P) / (1 - (P_p P))) * cW * βW) * omdA4_v (P_v P) ≤ (toR ipp_hi * toR cW2_hi * βW) * omdA4_v (P_v P) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hβW_nn) homd_nn
      exact mul_le_mul hipp_hi hcW_hi hcW_nn ((toR_nonneg toR htoR) _)
    have hE : (toR ip_lo * βW) * de4_v (P_v P) ≤ ((1 / (1 - (P_p P))) * βW) * de4_v (P_v P) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hip_lo hβW_nn) hde_nn
    linarith only [hdiv, hA, hB', hC, hD', hE]
  have hm0 := (mkU2Ep_sound om4_v omdA4_v homdA4_v de4_v hde4_v dA4_v hdA4_v S hS toR htoR fmulLo hfmulLo fmulHi hfmulHi VRow VRow_r0 VRow_r1 VRow_r2 VRow_r3 VRow_r4 VRow_r5 VRow_r6 VTable VTable_mk DmuEp DmuEp_mk VTableValid hVTableValid VTableTight hVTableTight DmuEpEval hDmuEpEval fDE hfDE mkDE hmkDE mkU2Ep hmkU2Ep) hvt hvtT hva hvb bW2_0 ip_hi ip_lo ipp_lo ipp_hi mvtE2_hi cW2_lo cW2_hi gW2_lo
  have hm1 := (mkU2Ep_sound om4_v omdA4_v homdA4_v de4_v hde4_v dA4_v hdA4_v S hS toR htoR fmulLo hfmulLo fmulHi hfmulHi VRow VRow_r0 VRow_r1 VRow_r2 VRow_r3 VRow_r4 VRow_r5 VRow_r6 VTable VTable_mk DmuEp DmuEp_mk VTableValid hVTableValid VTableTight hVTableTight DmuEpEval hDmuEpEval fDE hfDE mkDE hmkDE mkU2Ep hmkU2Ep) hvt hvtT hva hvb bW2_1 ip_hi ip_lo ipp_lo ipp_hi mvtE2_hi cW2_lo cW2_hi gW2_lo
  dsimp only at hm0 hm1
  rw [← hp0_e] at hm0; rw [← hp1_e] at hm1
  have hmax_ep : dmuRaw P ((P_d P) - 1) / (P_D P) ≤ max (DmuEpEval (P_v P) p0.1) (DmuEpEval (P_v P) p1.1) := by
    let A := toR ip_hi - (toR ipp_lo * toR cW2_lo + toR ip_lo * toR gW2_lo)
    let B := toR ip_hi * toR mvtE2_hi + toR ipp_hi * toR cW2_hi * omdA4_v (P_v P) - toR ip_lo * de4_v (P_v P)
    have hrew_β : (toR ip_hi * (1 + βW * toR mvtE2_hi) - (toR ipp_lo * toR cW2_lo + toR ip_lo * toR gW2_lo)) +
        (toR ipp_hi * toR cW2_hi * βW) * omdA4_v (P_v P) - (toR ip_lo * βW) * de4_v (P_v P) = A + B * βW := by dsimp only [A, B]; ring
    have hrew_0 : (toR ip_hi * (1 + toR bW2_0 * toR mvtE2_hi) - (toR ipp_lo * toR cW2_lo + toR ip_lo * toR gW2_lo)) +
        (toR ipp_hi * toR cW2_hi * toR bW2_0) * omdA4_v (P_v P) - (toR ip_lo * toR bW2_0) * de4_v (P_v P) = A + B * toR bW2_0 := by dsimp only [A, B]; ring
    have hrew_1 : (toR ip_hi * (1 + toR bW2_1 * toR mvtE2_hi) - (toR ipp_lo * toR cW2_lo + toR ip_lo * toR gW2_lo)) +
        (toR ipp_hi * toR cW2_hi * toR bW2_1) * omdA4_v (P_v P) - (toR ip_lo * toR bW2_1) * de4_v (P_v P) = A + B * toR bW2_1 := by dsimp only [A, B]; ring
    rcases le_total B 0 with hB0 | hB0
    · exact le_trans hdmu_aff (le_trans (by rw [hrew_β]; nlinarith only [hrew_0, hm0.1, hB0, hbW_lo]) (le_max_left _ _))
    · exact le_trans hdmu_aff (le_trans (by rw [hrew_β]; nlinarith only [hrew_1, hm1.1, hB0, hbW_hi]) (le_max_right _ _))
  constructor
  · simp only [hdmuD]
    rw [(toR_nmax toR htoR nmax hnmax), div_le_iff₀ hD0]
    refine max_le (mul_nonneg (le_trans ((toR_nonneg toR htoR) p0.2) (le_max_left _ _)) (le_of_lt hD0)) ?_
    rw [← div_le_iff₀ hD0]
    exact le_trans hmax_ep (max_le (le_trans hm0.2 (le_max_left _ _)) (le_trans hm1.2 (le_max_right _ _)))
  · intro hpos
    have hd_eq : dmuD P ((P_d P) - 1) = dmuRaw P ((P_d P) - 1) / (P_D P) := by
      simp only [hdmuD]; rw [max_eq_right (le_of_lt hpos)]
    rw [hd_eq]
    rcases le_total (DmuEpEval (P_v P) p0.1) (DmuEpEval (P_v P) p1.1) with hle | hle
    · refine ⟨p1.1, by simp, by rw [max_eq_right hle] at hmax_ep; exact hmax_ep⟩
    · refine ⟨p0.1, by simp, by rw [max_eq_left hle] at hmax_ep; exact hmax_ep⟩
end
section
include om4_v omdA4_v homdA4_v de4_v S hS toR htoR fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi betaLo hbetaLo c5Lo hc5Lo c5Hi hc5Hi DmuEp DmuEp_mk H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_D hP_D P_dm1 hP_dm1 P_p hP_p P_w hP_w P_s hP_s P_y hP_y P_A0 hP_A0 P_v hP_v P_q hP_q P_u hP_u DmuEpEval hDmuEpEval fDE hfDE mkDE hmkDE
lemma u0_nonneg (P : H4Prm) {yL yW1_hi bWmA mvtA1_hi : Nat} (hy : yL ≤ yW1_hi) :
    let u0c := fmulHi (c5Hi yL) (Nat.add 65536 (fmulHi bWmA mvtA1_hi))
    let u0o := fmulLo (c5Lo yW1_hi) (betaLo yL)
    0 ≤ DmuEpEval (P_v P) (mkDE u0c 0 0 0 u0o 0 0) := by
  intro u0c u0o
  have hB := (P_basics H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_D hP_D P_dm1 hP_dm1 P_p hP_p P_w hP_w P_s hP_s P_y hP_y P_A0 hP_A0 P_v hP_v P_q hP_q P_u hP_u) P; have hv0 := hB.2.2.2.2.2.2.1
  rw [(DmuEpEval_u0 om4_v omdA4_v de4_v toR htoR DmuEp DmuEp_mk DmuEpEval hDmuEpEval fDE hfDE mkDE hmkDE)]
  have hc1 : toR (c5Lo yW1_hi) ≤ 5 / (5 + toR yW1_hi) := (c5Lo_le S hS toR htoR fdivLo hfdivLo c5Lo hc5Lo) ((toR_nonneg toR htoR) yW1_hi) (le_refl _)
  have hc2 : 5 / (5 + toR yW1_hi) ≤ 5 / (5 + toR yL) := by
    have : toR yL ≤ toR yW1_hi := (toR_mono toR htoR) hy
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith only [(toR_nonneg toR htoR) yL]) (by linarith only [this])
  have hc3 : 5 / (5 + toR yL) ≤ toR (c5Hi yL) := (le_c5Hi S hS toR htoR fdivHi hfdivHi c5Hi hc5Hi) (le_refl _)
  have hb1 : toR (betaLo yL) ≤ 1 := le_trans (betaLo_le S hS toR htoR fdivLo hfdivLo betaLo hbetaLo (y := toR yL) (le_refl _)) (beta_le_one ((toR_nonneg toR htoR) yL))
  have ho1 : omdA4_v (P_v P) ≤ 1 := (omdA4_v_le_one omdA4_v homdA4_v) (le_of_lt hv0)
  have hu0o : toR u0o ≤ toR (c5Hi yL) := by
    have h1 := (toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) (c5Lo yW1_hi) (betaLo yL)
    have h2 : toR (c5Lo yW1_hi) * toR (betaLo yL) ≤ toR (c5Lo yW1_hi) := mul_le_of_le_one_right ((toR_nonneg toR htoR) _) hb1
    linarith only [h1, h2, hc1, hc2, hc3]
  have hu0c : toR (c5Hi yL) ≤ toR u0c := by
    have h1 := (toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) (c5Hi yL) (Nat.add 65536 (fmulHi bWmA mvtA1_hi))
    rw [(toR_add toR htoR), show toR 65536 = 1 by norm_num [htoR]] at h1
    nlinarith only [h1, (toR_nonneg toR htoR) (c5Hi yL), (toR_nonneg toR htoR) (fmulHi bWmA mvtA1_hi)]
  have hmul : toR u0o * omdA4_v (P_v P) ≤ toR u0o :=
    mul_le_of_le_one_right ((toR_nonneg toR htoR) _) ho1
  linarith only [hu0o, hu0c, hmul]
end
section
include srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef om4_v hom4_v omdA4_v homdA4_v de4_v hde4_v S hS toR htoR fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi betaLo hbetaLo betaHi hbetaHi c5Lo hc5Lo c5Hi hc5Hi DmuEp DmuEp_mk H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_D hP_D P_dm1 hP_dm1 P_p hP_p P_w hP_w P_s hP_s P_y hP_y P_A0 hP_A0 P_v hP_v P_H0 hP_H0 P_q hP_q P_u hP_u DmuEpEval hDmuEpEval dmuRaw hdmuRaw fDE hfDE mkDE hmkDE
lemma u0_u1_le_D_sound (P : H4Prm) {c : ℕ}
    (hc_b : c ≤ (P_d P) - (P_m P)) (hc_D : c ≤ (P_d P) - 2) (hc_e : c ≤ (P_e P))
    {omdAL deL yL yW1_hi mvtA1_hi mvtE1_hi gW1_lo : Nat}
    (homdL : toR omdAL ≤ omdA4_v (P_v P)) (hdeL : toR deL ≤ de4_v (P_v P))
    (hyL : toR yL ≤ (P_y P))
    (hyW_le : (P_y P) + ((c : ℝ) / (P_D P)) / (P_b P) ≤ toR yW1_hi)
    (hmA : min ((1 - (5 + (P_y P)) / (5 + ((P_y P) + ((c : ℝ) / (P_D P)) / (P_b P)))) / 2)
               (12 * (P_v P) ^ 2 * (1 - (5 + (P_y P)) / (5 + ((P_y P) + ((c : ℝ) / (P_D P)) / (P_b P))))) ≤ toR mvtA1_hi)
    (hmE : min (5 * (P_v P) * (1 - (5 + (P_y P)) / (5 + ((P_y P) + ((c : ℝ) / (P_D P)) / (P_b P)))) / 12)
               (12 * (P_v P) ^ 3 * (1 - (5 + (P_y P)) / (5 + ((P_y P) + ((c : ℝ) / (P_D P)) / (P_b P))))) ≤ toR mvtE1_hi)
    (hgW : toR gW1_lo ≤
      (P_q P) * ((1 - (16 * ((P_y P) + ((c : ℝ) / (P_D P)) / (P_b P)) / (16 * ((P_y P) + ((c : ℝ) / (P_D P)) / (P_b P)) + 1)) * omdA4_v (P_v P)) / (5 + ((P_y P) + ((c : ℝ) / (P_D P)) / (P_b P))) +
             16 * om4_v (P_v P) / ((16 * (P_y P) + 1) * (16 * ((P_y P) + ((c : ℝ) / (P_D P)) / (P_b P)) + 1)))) :
    let bWl := betaLo yL
    let bWh := betaHi yW1_hi
    let bWmA := match Nat.ble mvtA1_hi omdAL with | true => bWl | false => bWh
    let bWmE := match Nat.ble mvtE1_hi deL with | true => bWl | false => bWh
    let u0c := fmulHi (c5Hi yL) (Nat.add 65536 (fmulHi bWmA mvtA1_hi))
    let u0o := fmulLo (c5Lo yW1_hi) bWl
    let U0v := DmuEpEval (P_v P) (mkDE u0c 0 0 0 u0o 0 0)
    let U1p := 1 + toR bWmE * toR mvtE1_hi - toR gW1_lo - toR bWl * de4_v (P_v P)
    let τ : ℝ := (c : ℝ) / (P_D P)
    dmuRaw P c / (P_D P) ≤ (1 - τ) * U0v + τ * U1p ∧
    (∀ tm : Nat, tm ≤ 65536 →
      let u1c := Nat.add (Nat.sub (fmulHi tm (Nat.add 65536 (fmulHi bWmE mvtE1_hi))) (fmulLo tm gW1_lo)) (fmulHi (Nat.sub 65536 tm) u0c)
      let u1o := fmulLo (Nat.sub 65536 tm) u0o
      let u1d := fmulLo tm bWl
      (1 - toR tm) * U0v + toR tm * U1p ≤ DmuEpEval (P_v P) (mkDE u1c 0 0 0 u1o u1d 0)) := by
  intro bWl bWh bWmA bWmE u0c u0o U0v U1p τ
  have hB := (P_basics H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_D hP_D P_dm1 hP_dm1 P_p hP_p P_w hP_w P_s hP_s P_y hP_y P_A0 hP_A0 P_v hP_v P_q hP_q P_u hP_u) P
  rcases hB with ⟨hb3, hD0, _, _, hA0, _, hv0, _, hy0, _, _, _, _, _⟩
  have hb0 : 0 < (P_b P) := by linarith
  have he0 : (0 : ℝ) < ((P_e P) : ℝ) := Nat.cast_pos.mpr (P_he P)
  have hdm := (dmu_bound_H4_le_D srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef) (P_d P) (P_m P) (P_r1 P) (P_r0 P) (P_e P) c (P_hd P) (P_hmd P) (P_hr1 P) (P_hr0 P) (P_he P) (P_hr1e P) hc_b hc_D hc_e (P_hH4 P)
  dsimp only at hdm; simp only [← hP_b, ← hP_D, ← hP_y, ← hP_A0, ← hP_v, ← hP_H0] at hdm
  have hmain := hdm.2.2.2.1
  let yW : ℝ := (P_y P) + τ / (P_b P)
  let cW : ℝ := 5 / (5 + yW)
  let βW : ℝ := 16 * yW / (16 * yW + 1)
  let r : ℝ := (5 + (P_y P)) / (5 + yW)
  let mvtA : ℝ := min ((1 - r) / 2) (12 * (P_v P) ^ 2 * (1 - r))
  let mvtE : ℝ := min (5 * (P_v P) * (1 - r) / 12) (12 * (P_v P) ^ 3 * (1 - r))
  have hτ0 : 0 ≤ τ := div_nonneg (Nat.cast_nonneg c) (le_of_lt hD0)
  have hτ1 : τ ≤ 1 := by dsimp only [τ]; rw [div_le_one hD0, hP_D]; exact_mod_cast hc_D
  have hyW_ge : (P_y P) ≤ yW := by dsimp only [yW]; linarith [div_nonneg hτ0 (le_of_lt hb0)]
  have hyW_nn : 0 ≤ yW := le_trans (le_of_lt hy0) hyW_ge
  have hbW_lo : toR bWl ≤ βW := (betaLo_le S hS toR htoR fdivLo hfdivLo betaLo hbetaLo) (le_trans hyL hyW_ge)
  have hbW_hi : βW ≤ toR bWh := (le_betaHi S hS toR htoR fdivHi hfdivHi betaHi hbetaHi) hyW_nn hyW_le
  have hcW_lo : toR (c5Lo yW1_hi) ≤ cW := (c5Lo_le S hS toR htoR fdivLo hfdivLo c5Lo hc5Lo) hyW_nn hyW_le
  have hcW_hi : cW ≤ toR (c5Hi yL) := (le_c5Hi S hS toR htoR fdivHi hfdivHi c5Hi hc5Hi) (le_trans hyL hyW_ge)
  have hβW_nn : 0 ≤ βW := beta_nonneg hyW_nn
  have hcW_nn : 0 ≤ cW := div_nonneg (by norm_num) (by linarith only [hyW_nn])
  have homd_nn : 0 ≤ omdA4_v (P_v P) := (omdA4_v_nonneg omdA4_v homdA4_v) (le_of_lt hv0)
  have hde_nn : 0 ≤ de4_v (P_v P) := (de4_v_nonneg de4_v hde4_v) (le_of_lt hv0)
  have homd_eq : 1 - dRdA (P_A0 P) ((P_e P) : ℝ) = omdA4_v (P_v P) := by rw [hP_v]; exact (omdA4_eq dRdA hdRdA omdA4_v homdA4_v) hA0 he0
  have hde_eq : dRde (P_A0 P) ((P_e P) : ℝ) = de4_v (P_v P) := by rw [hP_v]; exact (de4_eq dRde hdRde de4_v hde4_v) hA0 he0
  have hom_eq : ((P_A0 P) - srR (P_A0 P) ((P_e P) : ℝ)) / (P_A0 P) = om4_v (P_v P) := by rw [hP_v]; exact (om4_eq srR hsrR om4_v hom4_v) hA0 he0
  have hterm0 : cW * (1 - βW * (omdA4_v (P_v P) - mvtA)) ≤ U0v := by
    dsimp only [U0v]; rw [(DmuEpEval_u0 om4_v omdA4_v de4_v toR htoR DmuEp DmuEp_mk DmuEpEval hDmuEpEval fDE hfDE mkDE hmkDE)]
    have hmA_le : βW * (toR mvtA1_hi - omdA4_v (P_v P)) ≤ toR bWmA * toR mvtA1_hi - toR bWl * omdA4_v (P_v P) := by
      dsimp only [bWmA]; cases h : Nat.ble mvtA1_hi omdAL
      · have h1 : βW * toR mvtA1_hi ≤ toR bWh * toR mvtA1_hi := mul_le_mul_of_nonneg_right hbW_hi ((toR_nonneg toR htoR) _)
        have h2 : toR bWl * omdA4_v (P_v P) ≤ βW * omdA4_v (P_v P) := mul_le_mul_of_nonneg_right hbW_lo homd_nn
        linarith only [h1, h2]
      · have hle : toR mvtA1_hi ≤ omdA4_v (P_v P) := le_trans ((toR_mono toR htoR) (Nat.ble_eq.mp h)) homdL
        nlinarith only [hbW_lo, hle]
    have h1 : cW * (1 - βW * (omdA4_v (P_v P) - mvtA)) ≤ cW * (1 + toR bWmA * toR mvtA1_hi - toR bWl * omdA4_v (P_v P)) := by
      refine mul_le_mul_of_nonneg_left ?_ hcW_nn
      nlinarith only [hmA, hβW_nn, hmA_le]
    have h2 : cW * (1 + toR bWmA * toR mvtA1_hi) ≤ toR u0c := by
      dsimp only [u0c]; refine (fmulHi_s S hS toR htoR fmulHi hfmulHi) hcW_nn (by linarith only [mul_nonneg ((toR_nonneg toR htoR) bWmA) ((toR_nonneg toR htoR) mvtA1_hi)]) hcW_hi ?_
      rw [(toR_add toR htoR), show toR 65536 = 1 by norm_num [htoR]]; linarith only [(toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) bWmA mvtA1_hi]
    have h3 : toR u0o * omdA4_v (P_v P) ≤ cW * (toR bWl * omdA4_v (P_v P)) := by
      have h3a : toR u0o ≤ cW * toR bWl := (fmulLo_sound S hS toR htoR fmulLo hfmulLo) hcW_lo (le_refl _)
      have h3b : toR u0o * omdA4_v (P_v P) ≤ (cW * toR bWl) * omdA4_v (P_v P) := mul_le_mul_of_nonneg_right h3a homd_nn
      linarith only [h3b]
    linarith only [h1, h2, h3]
  have hterm1 : 1 - βW * (de4_v (P_v P) - mvtE) ≤ 1 + toR bWmE * toR mvtE1_hi - toR bWl * de4_v (P_v P) := by
    have hmE_le : βW * (toR mvtE1_hi - de4_v (P_v P)) ≤ toR bWmE * toR mvtE1_hi - toR bWl * de4_v (P_v P) := by
      dsimp only [bWmE]; cases h : Nat.ble mvtE1_hi deL
      · have h1 : βW * toR mvtE1_hi ≤ toR bWh * toR mvtE1_hi := mul_le_mul_of_nonneg_right hbW_hi ((toR_nonneg toR htoR) _)
        have h2 : toR bWl * de4_v (P_v P) ≤ βW * de4_v (P_v P) := mul_le_mul_of_nonneg_right hbW_lo hde_nn
        linarith only [h1, h2]
      · have hle : toR mvtE1_hi ≤ de4_v (P_v P) := le_trans ((toR_mono toR htoR) (Nat.ble_eq.mp h)) hdeL
        nlinarith only [hbW_lo, hle]
    nlinarith only [hmE, hβW_nn, hmE_le]
  constructor
  · have hdiv := div_le_div_of_nonneg_right hmain (le_of_lt hD0)
    have hgW_eq : ((P_A0 P) * (1 - βW * (1 - dRdA (P_A0 P) ((P_e P) : ℝ))) / (5 + yW) +
        16 * ((P_A0 P) - srR (P_A0 P) ((P_e P) : ℝ)) / ((16 * (P_y P) + 1) * (16 * yW + 1))) * (τ / (P_b P)) / (P_D P) =
        τ * ((P_q P) * ((1 - βW * omdA4_v (P_v P)) / (5 + yW) + 16 * om4_v (P_v P) / ((16 * (P_y P) + 1) * (16 * yW + 1)))) := by
      rw [homd_eq]
      have hR : (P_A0 P) - srR (P_A0 P) ((P_e P) : ℝ) = om4_v (P_v P) * (P_A0 P) := (div_eq_iff (ne_of_gt hA0)).mp hom_eq
      rw [hR]; simp only [hP_q]; ring
    have hrew : ((P_D P) * (τ * (1 - βW * (dRde (P_A0 P) ((P_e P) : ℝ) - mvtE)) + (1 - τ) * cW * (1 - βW * (1 - dRdA (P_A0 P) ((P_e P) : ℝ) - mvtA))) -
        ((P_A0 P) * (1 - βW * (1 - dRdA (P_A0 P) ((P_e P) : ℝ))) / (5 + yW) + 16 * ((P_A0 P) - srR (P_A0 P) ((P_e P) : ℝ)) / ((16 * (P_y P) + 1) * (16 * yW + 1))) * (τ / (P_b P))) / (P_D P) =
        τ * (1 - βW * (de4_v (P_v P) - mvtE)) + (1 - τ) * (cW * (1 - βW * (omdA4_v (P_v P) - mvtA))) -
        τ * ((P_q P) * ((1 - βW * omdA4_v (P_v P)) / (5 + yW) + 16 * om4_v (P_v P) / ((16 * (P_y P) + 1) * (16 * yW + 1)))) := by
      rw [sub_div, mul_div_cancel_left₀ _ (ne_of_gt hD0), hgW_eq, hde_eq, homd_eq]; ring
    rw [← hdmuRaw] at hdiv
    rw [hrew] at hdiv
    have h1 := mul_le_mul_of_nonneg_left hterm0 (sub_nonneg.mpr hτ1)
    have h2 := mul_le_mul_of_nonneg_left hterm1 hτ0
    have h3 := mul_le_mul_of_nonneg_left hgW hτ0
    dsimp only [U1p]; linarith only [hdiv, h1, h2, h3]
  · intro tm htm u1c u1o u1d
    dsimp only [U0v, U1p]; rw [(DmuEpEval_u0 om4_v omdA4_v de4_v toR htoR DmuEp DmuEp_mk DmuEpEval hDmuEpEval fDE hfDE mkDE hmkDE), (DmuEpEval_u1 om4_v omdA4_v de4_v toR htoR DmuEp DmuEp_mk DmuEpEval hDmuEpEval fDE hfDE mkDE hmkDE)]
    have h1tm : toR (Nat.sub 65536 tm) = 1 - toR tm := by rw [(toR_sub_eq toR htoR) htm, show toR 65536 = 1 by norm_num [htoR]]
    have ha : toR tm * (1 + toR bWmE * toR mvtE1_hi) - toR tm * toR gW1_lo ≤
        toR (Nat.sub (fmulHi tm (Nat.add 65536 (fmulHi bWmE mvtE1_hi))) (fmulLo tm gW1_lo)) := by
      have h1 : toR tm * (1 + toR bWmE * toR mvtE1_hi) ≤ toR (fmulHi tm (Nat.add 65536 (fmulHi bWmE mvtE1_hi))) := by
        refine (fmulHi_s S hS toR htoR fmulHi hfmulHi) ((toR_nonneg toR htoR) _) (by linarith only [mul_nonneg ((toR_nonneg toR htoR) bWmE) ((toR_nonneg toR htoR) mvtE1_hi)]) (le_refl _) ?_
        rw [(toR_add toR htoR), show toR 65536 = 1 by norm_num [htoR]]; linarith only [(toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) bWmE mvtE1_hi]
      have h2 := (toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) tm gW1_lo
      exact le_trans (by linarith only [h1, h2]) ((toR_sub_ge toR htoR) _ _)
    have hb : (1 - toR tm) * toR u0c ≤ toR (fmulHi (Nat.sub 65536 tm) u0c) := by
      rw [← h1tm]; exact (toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) (Nat.sub 65536 tm) u0c
    have hc : toR u1o ≤ (1 - toR tm) * toR u0o := by
      dsimp only [u1o]; rw [← h1tm]; exact (toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) (Nat.sub 65536 tm) u0o
    have hd : toR u1d ≤ toR tm * toR bWl := (toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) tm bWl
    have hmul_o := mul_le_mul_of_nonneg_right hc homd_nn
    have hmul_d := mul_le_mul_of_nonneg_right hd hde_nn
    dsimp only [u1c]; rw [(toR_add toR htoR)]; linarith only [ha, hb, hmul_o, hmul_d]
end
section
include DmuBox fDmu hfDmu
lemma fDmu_elim {P : DmuBox → Prop} (v : Nat) (k : Nat → DmuBox)
    (h : ∀ x : Nat, x = v → P (k x)) : P (fDmu v k) := by rw [(fDmu_eq_c DmuBox fDmu hfDmu)]; exact h v rfl
end
section
include DmuBox fDmuB hfDmuB
lemma fDmuB_elim {P : DmuBox → Prop} (b : Bool) (k : Bool → DmuBox)
    (h : ∀ x : Bool, x = b → P (k x)) : P (fDmuB b k) := by rw [hfDmuB]; cases b <;> exact h _ rfl
end
section
include DmuEp DmuBox fDmuP hfDmuP
lemma fDmuP_elim {P : DmuBox → Prop} (p : List DmuEp × Nat) (k : List DmuEp × Nat → DmuBox)
    (h : ∀ x : List DmuEp × Nat, x = p → P (k x)) : P (fDmuP p k) := by rw [hfDmuP]; cases p; exact h _ rfl
end
section
include nmin nmax band ngt fmulLo fmulHi fdivLo fdivHi betaLo betaHi c5Lo c5Hi VRow VTable VTable_mk DmuEp DmuBox DmuBox_mk fDmu hfDmu fDmuB hfDmuB fDmuP hfDmuP mkDE mkDmuBox hmkDmuBox computeU2 computeDmuBox hcomputeDmuBox
lemma computeDmuBox_extract
    (vL vR omL omR omdAL omdAR deL deR dAL dAR : Nat) (rows : List VRow) (can_Dp1 : Bool)
    (wL wR pL pR sR_eff yL yR uL qL qR H0A_lo : Nat) {PropG : Prop}
    (k : ∀ (tm0 vwL tau_max tw0 tau_w1_hi : Nat) (can_U2 : Bool)
      (wR_u2 pR_u2 t2 tw2 tau_w_top yW_hi bW_lo bW_hi cW_hi cW_lo omr1_hi mvtA1_hi mvtE1_hi
       yW1_hi bW1_hi cW1_lo gW1_lo bW_mA bW_mE U0_c0 U0_omdA U0_sc U1_c0 U1_omdA U1_de U1_sc
       cap1 cap_top cap_e omr_all mvtA_all mvtE_all r_lo R_t0 R_t1 ip_hi ip_lo R_L2
       qw_hi e_gap_top e_gap_hi l2_cap dmuD_hi_box : Nat) (ep_tan_box : List DmuEp)
      (u2_pair : List DmuEp × Nat),
      tm0 = nmin 65536 (fdivHi sR_eff (Nat.sub 65536 pR)) →
      vwL = fmulLo vL wL →
      tau_max = (match ngt vwL 0 with | true => nmin tm0 (fdivHi qR vwL) | false => tm0) →
      tw0 = fmulHi tau_max wR →
      tau_w1_hi = (match ngt vL 0 with | true => nmin tw0 (fdivHi qR vL) | false => tw0) →
      can_U2 = (match can_Dp1 with | false => false | true => match ngt vL 0 with | false => true | true => Nat.ble wL (fdivHi (fmulHi (Nat.sub 65536 pL) qR) vL)) →
      wR_u2 = (match band can_U2 (ngt vL 0) with | true => nmin wR (fdivHi (fmulHi (Nat.sub 65536 pL) qR) vL) | false => wR) →
      pR_u2 = (match can_U2 with | true => wR_u2 | false => pR) →
      t2 = fdivHi wR_u2 (Nat.sub 65536 pR_u2) →
      tw2 = (match ngt vL 0 with | true => nmin t2 (fdivHi qR vL) | false => t2) →
      tau_w_top = (match can_U2 with | false => tau_w1_hi | true => nmax tau_w1_hi tw2) →
      yW_hi = nmin 65536 (Nat.add yR tau_w_top) →
      bW_lo = betaLo yL →
      bW_hi = betaHi yW_hi →
      cW_hi = c5Hi yL →
      cW_lo = c5Lo yW_hi →
      omr1_hi = fdivHi tau_w1_hi (Nat.add 327680 yL) →
      mvtA1_hi = nmin (Nat.add (Nat.div omr1_hi 2) 1) (fmulHi (Nat.mul 12 (fmulHi vR vR)) omr1_hi) →
      mvtE1_hi = nmin (fdivHi (Nat.mul 5 (fmulHi vR omr1_hi)) 786432) (fmulHi (Nat.mul 12 (fmulHi vR (fmulHi vR vR))) omr1_hi) →
      yW1_hi = nmin 65536 (Nat.add yR tau_w1_hi) →
      bW1_hi = betaHi yW1_hi →
      cW1_lo = c5Lo yW1_hi →
      gW1_lo = fmulLo qL (Nat.add (fdivLo (Nat.sub 65536 (fmulHi bW1_hi omdAR)) (Nat.add 327680 yW1_hi))
                 (fdivLo (Nat.mul 16 omL) (fmulHi (Nat.add (Nat.mul 16 yR) 65536) (Nat.add (Nat.mul 16 yW1_hi) 65536)))) →
      bW_mA = (match Nat.ble mvtA1_hi omdAL with | true => bW_lo | false => bW1_hi) →
      bW_mE = (match Nat.ble mvtE1_hi deL with | true => bW_lo | false => bW1_hi) →
      U0_c0 = fmulHi cW_hi (Nat.add 65536 (fmulHi bW_mA mvtA1_hi)) →
      U0_omdA = fmulLo cW1_lo bW_lo →
      U0_sc = Nat.sub U0_c0 (fmulLo U0_omdA omdAL) →
      U1_c0 = Nat.add (Nat.sub (fmulHi tau_max (Nat.add 65536 (fmulHi bW_mE mvtE1_hi))) (fmulLo tau_max gW1_lo)) (fmulHi (Nat.sub 65536 tau_max) U0_c0) →
      U1_omdA = fmulLo (Nat.sub 65536 tau_max) U0_omdA →
      U1_de = fmulLo tau_max bW_lo →
      U1_sc = Nat.sub (Nat.sub U1_c0 (fmulLo U1_omdA omdAL)) (fmulLo U1_de deL) →
      u2_pair = (match can_U2 with | false => ([], 0) | true => computeU2 vL vR omL omdAL omdAR deL deR wL wR_u2 pL pR_u2 yL yR qL qR) →
      cap1 = (match can_U2 with | true => fdivHi 65536 (Nat.sub 65536 pR_u2) | false => 65536) →
      cap_top = (match ngt wL 0 with | true => fdivHi (fmulHi (Nat.sub 65536 yL) (Nat.sub 65536 (fmulLo H0A_lo uL))) wL | false => 6553600) →
      cap_e = (match band (ngt wL 0) (ngt vL 0) with | true => fmulHi (fdivHi qR wL) (Nat.sub (fdivHi 65536 vL) H0A_lo) | false => 6553600) →
      omr_all = fdivHi tau_w_top (Nat.add 327680 yL) →
      mvtA_all = nmin (Nat.add (Nat.div omr_all 2) 1) (fmulHi (Nat.mul 12 (fmulHi vR vR)) omr_all) →
      mvtE_all = nmin (fdivHi (Nat.mul 5 (fmulHi vR omr_all)) 786432) (fmulHi (Nat.mul 12 (fmulHi vR (fmulHi vR vR))) omr_all) →
      r_lo = fdivLo (Nat.add 327680 yL) (Nat.add 327680 yW_hi) →
      R_t0 = fmulHi cW_hi (Nat.add dAR mvtA_all) →
      R_t1 = Nat.add (fmulHi tau_max (Nat.add (Nat.sub 65536 deL) mvtE_all)) (fmulHi (Nat.sub 65536 tau_max) R_t0) →
      ip_hi = fdivHi 65536 (Nat.sub 65536 pR_u2) →
      ip_lo = fdivLo pL (Nat.sub 65536 pL) →
      R_L2 = (match can_U2 with | false => nmax R_t0 R_t1 | true => nmax (nmax R_t0 R_t1) (Nat.sub (fmulHi ip_hi (Nat.add (Nat.sub 65536 deL) mvtE_all)) (fmulLo ip_lo (fmulLo cW_lo dAL)))) →
      qw_hi = fdivHi qR wL →
      e_gap_top = fdivHi (fmulHi (Nat.sub 65536 yL) (Nat.sub 65536 (fmulLo r_lo uL))) wL →
      e_gap_hi = (match ngt vL 0 with | true => nmin (fmulHi qw_hi (Nat.sub (fdivHi 65536 vL) r_lo)) e_gap_top | false => e_gap_top) →
      l2_cap = (match band (ngt wL 0) (ngt vR 16384) with | false => 6553600 | true => nmax (Nat.add (fmulHi (Nat.sub 65536 bW_lo) e_gap_hi) (fmulHi bW_lo R_L2)) (Nat.add (fmulHi (Nat.sub 65536 bW_hi) e_gap_hi) (fmulHi bW_hi R_L2))) →
      dmuD_hi_box = nmin cap1 (nmin cap_top (nmin cap_e (nmin l2_cap (nmax U0_sc (nmax U1_sc u2_pair.2))))) →
      ep_tan_box = mkDE U0_c0 0 0 0 U0_omdA 0 0 :: mkDE U1_c0 0 0 0 U1_omdA U1_de 0 :: u2_pair.1 →
      computeDmuBox (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows) can_Dp1 wL wR pL pR sR_eff yL yR uL qL qR H0A_lo =
        DmuBox_mk tau_max mvtA1_hi mvtE1_hi gW1_lo dmuD_hi_box can_U2 u2_pair.1 ep_tan_box →
      PropG) : PropG := by
  let GoalP : DmuBox → Prop := fun box =>
      computeDmuBox (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows) can_Dp1 wL wR pL pR sR_eff yL yR uL qL qR H0A_lo = box → PropG
  suffices h : GoalP (computeDmuBox (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows) can_Dp1 wL wR pL pR sR_eff yL yR uL qL qR H0A_lo) from h rfl
  conv => arg 1; rw [hcomputeDmuBox]
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun tm0 h_tm0 => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun vwL h_vwL => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun tau_max h_tau_max => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun tw0 h_tw0 => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun tau_w1_hi h_tau_w1_hi => ?_
  refine (fDmuB_elim DmuBox fDmuB hfDmuB) _ _ fun can_U2 h_can_U2 => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun wR_u2 h_wR_u2 => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun pR_u2 h_pR_u2 => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun t2 h_t2 => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun tw2 h_tw2 => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun tau_w_top h_tau_w_top => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun yW_hi h_yW_hi => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun bW_lo h_bW_lo => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun bW_hi h_bW_hi => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun cW_hi h_cW_hi => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun cW_lo h_cW_lo => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun omr1_hi h_omr1_hi => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun mvtA1_hi h_mvtA1_hi => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun mvtE1_hi h_mvtE1_hi => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun yW1_hi h_yW1_hi => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun bW1_hi h_bW1_hi => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun cW1_lo h_cW1_lo => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun gW1_lo h_gW1_lo => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun bW_mA h_bW_mA => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun bW_mE h_bW_mE => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun U0_c0 h_U0_c0 => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun U0_omdA h_U0_omdA => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun U0_sc h_U0_sc => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun U1_c0 h_U1_c0 => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun U1_omdA h_U1_omdA => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun U1_de h_U1_de => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun U1_sc h_U1_sc => ?_
  refine (fDmuP_elim DmuEp DmuBox fDmuP hfDmuP) _ _ fun u2_pair h_u2_pair => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun cap1 h_cap1 => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun cap_top h_cap_top => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun cap_e h_cap_e => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun omr_all h_omr_all => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun mvtA_all h_mvtA_all => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun mvtE_all h_mvtE_all => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun r_lo h_r_lo => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun R_t0 h_R_t0 => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun R_t1 h_R_t1 => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun ip_hi h_ip_hi => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun ip_lo h_ip_lo => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun R_L2 h_R_L2 => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun qw_hi h_qw_hi => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun e_gap_top h_e_gap_top => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun e_gap_hi h_e_gap_hi => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun l2_cap h_l2_cap => ?_
  refine (fDmu_elim DmuBox fDmu hfDmu) _ _ fun dmuD_hi_box h_dmuD_hi_box => ?_
  rw [(mkDmuBox_eq_c DmuEp DmuBox DmuBox_mk fDmu hfDmu mkDmuBox hmkDmuBox)]
  exact k tm0 vwL tau_max tw0 tau_w1_hi can_U2 wR_u2 pR_u2 t2 tw2 tau_w_top yW_hi bW_lo bW_hi cW_hi cW_lo omr1_hi mvtA1_hi mvtE1_hi yW1_hi bW1_hi cW1_lo gW1_lo bW_mA bW_mE U0_c0 U0_omdA U0_sc U1_c0 U1_omdA U1_de U1_sc cap1 cap_top cap_e omr_all mvtA_all mvtE_all r_lo R_t0 R_t1 ip_hi ip_lo R_L2 qw_hi e_gap_top e_gap_hi l2_cap dmuD_hi_box _ u2_pair
    h_tm0 h_vwL h_tau_max h_tw0 h_tau_w1_hi h_can_U2 h_wR_u2 h_pR_u2 h_t2 h_tw2 h_tau_w_top h_yW_hi h_bW_lo h_bW_hi h_cW_hi h_cW_lo h_omr1_hi h_mvtA1_hi h_mvtE1_hi h_yW1_hi h_bW1_hi h_cW1_lo h_gW1_lo h_bW_mA h_bW_mE h_U0_c0 h_U0_omdA h_U0_sc h_U1_c0 h_U1_omdA h_U1_de h_U1_sc h_u2_pair h_cap1 h_cap_top h_cap_e h_omr_all h_mvtA_all h_mvtE_all h_r_lo h_R_t0 h_R_t1 h_ip_hi h_ip_lo h_R_L2 h_qw_hi h_e_gap_top h_e_gap_hi h_l2_cap h_dmuD_hi_box rfl
end
section
include srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef om4_v hom4_v omdA4_v homdA4_v de4_v hde4_v dA4_v hdA4_v S hS toR htoR nmin hnmin nmax hnmax band hband ngt hngt fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi betaLo hbetaLo betaHi hbetaHi c5Lo hc5Lo c5Hi hc5Hi VRow VRow_r0 VRow_r1 VRow_r2 VRow_r3 VRow_r4 VRow_r5 VRow_r6 VTable VTable_mk DmuEp DmuEp_mk DmuBox DmuBox_mk hDmuBox_inj H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hm P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_D hP_D P_dm1 hP_dm1 P_p hP_p P_w hP_w P_s hP_s P_y hP_y P_A0 hP_A0 P_v hP_v P_H0 hP_H0 P_H0A hP_H0A P_q hP_q P_u hP_u VTableValid hVTableValid VTableTight hVTableTight DmuEpEval hDmuEpEval dmuRaw hdmuRaw dmuD hdmuD fDE hfDE fDmu hfDmu fDmuB hfDmuB fDmuP hfDmuP fU2 hfU2 fU2P hfU2P mkDE hmkDE mkDmuBox hmkDmuBox mkU2Ep hmkU2Ep computeU2 hcomputeU2 computeDmuBox hcomputeDmuBox
set_option maxHeartbeats 800000 in
lemma computeDmuBox_sound (P : H4Prm) {a_v b_v : ℝ} {vL vR omL omR omdAL omdAR deL deR dAL dAR : Nat} {rows : List VRow}
    (hvt : VTableValid a_v b_v (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows)) (hvtT : VTableTight a_v b_v (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows)) (hva : a_v ≤ (P_v P)) (hvb : (P_v P) ≤ b_v)
    {can_Dp1 : Bool} {wL wR pL pR sR_eff yL yR uL uR qL qR H0A_lo : Nat}
    (hdp1 : can_Dp1 = false → (P_d P) - (P_m P) ≤ (P_d P) - 2)
    (hdp1_t : can_Dp1 = true → (P_m P) = 1)
    (hwR_lt : wR < 65536) (hpR_lt : pR < 65536) (hpL_le : pL ≤ pR) (hyL_le : yL ≤ yR) (hyR_le : yR ≤ 65536)
    (hwL : toR wL ≤ (P_w P)) (hwR : (P_w P) ≤ toR wR)
    (hpL : toR pL ≤ (P_p P)) (hpR : (P_p P) ≤ toR pR)
    (hsR : (P_s P) ≤ toR sR_eff)
    (hyL : toR yL ≤ (P_y P)) (hyR : (P_y P) ≤ toR yR)
    (huL : toR uL ≤ (P_u P))
    (hqL : toR qL ≤ (P_q P)) (hqR : (P_q P) ≤ toR qR)
    (hH0AL : toR H0A_lo ≤ (P_H0A P))
    {tau_max mvtA1_hi mvtE1_hi gW1_lo dmuD_hi_box : Nat} {can_U2 : Bool} {u2_eps ep_tan_box : List DmuEp}
    (hres : computeDmuBox (VTable_mk vL vR omL omR omdAL omdAR deL deR dAL dAR rows) can_Dp1 wL wR pL pR sR_eff yL yR uL qL qR H0A_lo = DmuBox_mk tau_max mvtA1_hi mvtE1_hi gW1_lo dmuD_hi_box can_U2 u2_eps ep_tan_box) :
      tau_max ≤ 65536 ∧
      (∀ c : ℕ, c ≤ (P_d P) - (P_m P) → c ≤ (P_d P) - 1 → c ≤ (P_e P) →
        (can_U2 = false → c ≤ (P_d P) - 2) ∧
        (c ≤ (P_d P) - 2 → (c : ℝ) / (P_D P) ≤ toR tau_max ∧
          min ((1 - (5 + (P_y P)) / (5 + ((P_y P) + ((c : ℝ) / (P_D P)) / (P_b P)))) / 2)
              (12 * (P_v P) ^ 2 * (1 - (5 + (P_y P)) / (5 + ((P_y P) + ((c : ℝ) / (P_D P)) / (P_b P))))) ≤ toR mvtA1_hi ∧
          min (5 * (P_v P) * (1 - (5 + (P_y P)) / (5 + ((P_y P) + ((c : ℝ) / (P_D P)) / (P_b P)))) / 12)
              (12 * (P_v P) ^ 3 * (1 - (5 + (P_y P)) / (5 + ((P_y P) + ((c : ℝ) / (P_D P)) / (P_b P))))) ≤ toR mvtE1_hi ∧
          toR gW1_lo ≤
            (P_q P) * ((1 - (16 * ((P_y P) + ((c : ℝ) / (P_D P)) / (P_b P)) / (16 * ((P_y P) + ((c : ℝ) / (P_D P)) / (P_b P)) + 1)) * omdA4_v (P_v P)) / (5 + ((P_y P) + ((c : ℝ) / (P_D P)) / (P_b P))) +
                   16 * om4_v (P_v P) / ((16 * (P_y P) + 1) * (16 * ((P_y P) + ((c : ℝ) / (P_D P)) / (P_b P)) + 1)))) ∧
        dmuD P c ≤ toR dmuD_hi_box ∧
        (∃ ep ∈ ep_tan_box, dmuD P c ≤ DmuEpEval (P_v P) ep) ∧
        (c = (P_d P) - 1 → 0 < dmuRaw P c → ∃ ep ∈ u2_eps, dmuD P c ≤ DmuEpEval (P_v P) ep)) := by
  let _ := uR
  have hB := (P_basics H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_D hP_D P_dm1 hP_dm1 P_p hP_p P_w hP_w P_s hP_s P_y hP_y P_A0 hP_A0 P_v hP_v P_q hP_q P_u hP_u) P
  rcases hB with ⟨hb3, hD0, hdm1, hdm10, hA0, hA0e, hv0, hv1, hy0, hy1, h1p, hqu, heq, hps⟩
  have hb0 : 0 < (P_b P) := by linarith only [hb3]
  have hw0 : 0 < (P_w P) := by rw [hP_w]; exact div_pos one_pos hb0
  have hq0 : 0 ≤ (P_q P) := by rw [hP_q]; exact div_nonneg (le_of_lt hA0) (mul_nonneg (le_of_lt hD0) (le_of_lt hb0))
  have hs0 : 0 ≤ (P_s P) := by rw [hP_s]; exact div_nonneg (le_of_lt hb0) (le_of_lt hdm10)
  have homd_nn : 0 ≤ omdA4_v (P_v P) := (omdA4_v_nonneg omdA4_v homdA4_v) (le_of_lt hv0)
  have homd_le1 : omdA4_v (P_v P) ≤ 1 := (omdA4_v_le_one omdA4_v homdA4_v) (le_of_lt hv0)
  have hde_nn : 0 ≤ de4_v (P_v P) := (de4_v_nonneg de4_v hde4_v) (le_of_lt hv0)
  have he0 : (0 : ℝ) < ((P_e P) : ℝ) := Nat.cast_pos.mpr (P_he P)
  have h1mp_pos : 0 < 1 - (P_p P) := by rw [h1p]; exact div_pos hD0 hdm10
  have hvb_all := (vtable_eval_bounds om4_v hom4_v omdA4_v homdA4_v de4_v hde4_v dA4_v hdA4_v toR VRow VRow_r0 VRow_r1 VRow_r2 VRow_r3 VRow_r4 VRow_r5 VRow_r6 VTable VTable_mk VTableValid hVTableValid) hvt hva hvb
  rcases hvb_all with ⟨_, _, hvL, hvR, homL, _, homdL, homdR, hdeL, _, hdAL, hdAR⟩
  refine (computeDmuBox_extract nmin nmax band ngt fmulLo fmulHi fdivLo fdivHi betaLo betaHi c5Lo c5Hi VRow VTable VTable_mk DmuEp DmuBox DmuBox_mk fDmu hfDmu fDmuB hfDmuB fDmuP hfDmuP mkDE mkDmuBox hmkDmuBox computeU2 computeDmuBox hcomputeDmuBox) vL vR omL omR omdAL omdAR deL deR dAL dAR rows can_Dp1 wL wR pL pR sR_eff yL yR uL qL qR H0A_lo fun
    tm0 vwL tau_max tw0 tau_w1_hi can_U2 wR_u2 pR_u2 t2 tw2 tau_w_top yW_hi bW_lo bW_hi cW_hi cW_lo omr1_hi mvtA1_hi mvtE1_hi
    yW1_hi bW1_hi cW1_lo gW1_lo bW_mA bW_mE U0_c0 U0_omdA U0_sc U1_c0 U1_omdA U1_de U1_sc
    cap1 cap_top cap_e omr_all mvtA_all mvtE_all r_lo R_t0 R_t1 ip_hi ip_lo R_L2
    qw_hi e_gap_top e_gap_hi l2_cap dmuD_hi_box ep_tan_box u2_pair
    htm0_e hvwL_e htau_max_e htw0_e htau_w1_hi_e hcan_U2_e hwR_u2_e hpR_u2_e ht2_e htw2_e htau_w_top_e hyW_hi_e
    hbW_lo_e hbW_hi_e hcW_hi_e hcW_lo_e homr1_hi_e hmvtA1_hi_e hmvtE1_hi_e hyW1_hi_e hbW1_hi_e hcW1_lo_e hgW1_lo_e
    hbW_mA_e hbW_mE_e hU0_c0_e hU0_omdA_e hU0_sc_e hU1_c0_e hU1_omdA_e hU1_de_e hU1_sc_e hu2_pair_e
    hcap1_e hcap_top_e hcap_e_e homr_all_e hmvtA_all_e hmvtE_all_e hr_lo_e hR_t0_e hR_t1_e hip_hi_e hip_lo_e hR_L2_e
    hqw_hi_e he_gap_top_e he_gap_hi_e hl2_cap_e hdmuD_hi_box_e hep_tan_box_e hbox_eq => ?_
  rw [hbox_eq] at hres; clear hbox_eq; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hDmuBox_inj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hres
  let u2_eps := u2_pair.1
  let U2_sc := u2_pair.2
  have htm_le : tau_max ≤ 65536 := by
    have h0 : tm0 ≤ 65536 := by rw [htm0_e]; rw [(nmin_eq nmin hnmin)]; exact min_le_left _ _
    rw [htau_max_e]; cases ngt vwL 0
    · exact h0
    · rw [(nmin_eq nmin hnmin)]; exact le_trans (min_le_left _ _) h0
  refine ⟨htm_le, ?_⟩
  intro c hc_b hc_dm1 hc_e
  have h1mpR_pos : 0 < Nat.sub 65536 pR := nat_sub_pos_65536_c hpR_lt
  have h1mpR_eq : toR (Nat.sub 65536 pR) = 1 - toR pR := by rw [(toR_sub_eq toR htoR) (le_of_lt hpR_lt), show toR 65536 = 1 by norm_num [htoR]]
  have h1mpL_eq : toR (Nat.sub 65536 pL) = 1 - toR pL := by rw [(toR_sub_eq toR htoR) (le_trans hpL_le (le_of_lt hpR_lt)), show toR 65536 = 1 by norm_num [htoR]]
  have hDp1_props : c = (P_d P) - 1 → can_U2 = true ∧ (P_w P) ≤ toR wR_u2 ∧ (P_p P) ≤ toR pR_u2 ∧ pR_u2 < 65536 ∧ pL ≤ pR_u2 := by
    intro hceq
    have hdp_true : can_Dp1 = true := by
      cases hcd : can_Dp1
      · exact absurd (hceq ▸ hc_b) (nat_dm1_le_dm_c (hdp1 hcd) (P_hd P))
      · rfl
    have hm1 : (P_m P) = 1 := hdp1_t hdp_true
    have hb_eq : (P_b P) = (P_dm1 P) := by simp only [hP_b, hP_dm1]; rw [hm1]
    have hpw : (P_p P) = (P_w P) := by simp only [hP_p, hP_w]; rw [hb_eq]
    have hw_qv : (ngt vL 0 = true) → (P_w P) ≤ toR (fdivHi (fmulHi (Nat.sub 65536 pL) qR) vL) := fun hvg => by
      have hvLp : 0 < vL := (ngt_gt ngt hngt) hvg
      have hce : (P_D P) + 1 ≤ ((P_e P) : ℝ) := by rw [← hdm1, hP_dm1]; exact Nat.cast_le.mpr (hceq ▸ hc_e)
      have h1 : (P_w P) ≤ (1 - (P_p P)) * (P_q P) / (P_v P) := by
        rw [mul_div_assoc, ← heq, h1p]; simp only [hP_w]
        have hrew : (P_D P) / (P_dm1 P) * (((P_e P) : ℝ) / ((P_D P) * (P_b P))) = (((P_e P) : ℝ) / (P_dm1 P)) / (P_b P) := by
          rw [div_mul_div_comm, show (P_dm1 P) * ((P_D P) * (P_b P)) = (P_D P) * ((P_dm1 P) * (P_b P)) by ring,
              mul_div_mul_left _ _ (ne_of_gt hD0), div_div]
        rw [hrew]
        exact div_le_div_of_nonneg_right ((one_le_div hdm10).mpr (by linarith only [hce, hdm1])) (le_of_lt hb0)
      refine le_trans h1 ((fdivHi_sound S hS toR htoR fdivHi hfdivHi) (mul_nonneg (le_of_lt h1mp_pos) hq0) ?_ hvL hvLp)
      exact (fmulHi_s S hS toR htoR fmulHi hfmulHi) (le_of_lt h1mp_pos) hq0 (by rw [h1mpL_eq]; linarith only [hpL]) hqR
    have hcan : can_U2 = true := by
      rw [hcan_U2_e]; rw [hdp_true]
      cases hvg : ngt vL 0
      · rfl
      · have hle : toR wL ≤ toR (fdivHi (fmulHi (Nat.sub 65536 pL) qR) vL) := le_trans hwL (hw_qv hvg)
        exact Nat.ble_eq.mpr ((le_of_toR_le toR htoR) hle)
    have hwRu2 : (P_w P) ≤ toR wR_u2 := by
      rw [hwR_u2_e]; rw [hcan]; simp only [hband]
      cases hvg : ngt vL 0
      · exact hwR
      · rw [(toR_nmin toR htoR nmin hnmin)]; exact le_min hwR (hw_qv hvg)
    have hpRu2_eq : pR_u2 = wR_u2 := by rw [hpR_u2_e]; rw [hcan]
    have hwRu2_le : wR_u2 ≤ wR := by
      rw [hwR_u2_e]; rw [hcan]; simp only [hband]; cases ngt vL 0
      · exact le_refl _
      · rw [(nmin_eq nmin hnmin)]; exact min_le_left _ _
    have hpL_le_u2 : pL ≤ pR_u2 :=
      (le_of_toR_le toR htoR) (le_trans hpL (by rw [hpw, hpRu2_eq]; exact hwRu2))
    exact ⟨hcan, hwRu2, by rw [hpw, hpRu2_eq]; exact hwRu2, hpRu2_eq ▸ lt_of_le_of_lt hwRu2_le hwR_lt, hpL_le_u2⟩
  have hcan_imp : can_U2 = false → c ≤ (P_d P) - 2 := fun hcf => by
    by_contra hgt
    have hceq : c = (P_d P) - 1 := nat_eq_sub1_c hc_dm1 (lt_of_not_ge hgt) (P_hd P)
    have := (hDp1_props hceq).1; rw [hcf] at this; cases this
  have hleD_all : c ≤ (P_d P) - 2 →
      (c : ℝ) / (P_D P) ≤ toR tau_max ∧
      min ((1 - (5 + (P_y P)) / (5 + ((P_y P) + ((c : ℝ) / (P_D P)) / (P_b P)))) / 2)
          (12 * (P_v P) ^ 2 * (1 - (5 + (P_y P)) / (5 + ((P_y P) + ((c : ℝ) / (P_D P)) / (P_b P))))) ≤ toR mvtA1_hi ∧
      min (5 * (P_v P) * (1 - (5 + (P_y P)) / (5 + ((P_y P) + ((c : ℝ) / (P_D P)) / (P_b P)))) / 12)
          (12 * (P_v P) ^ 3 * (1 - (5 + (P_y P)) / (5 + ((P_y P) + ((c : ℝ) / (P_D P)) / (P_b P))))) ≤ toR mvtE1_hi ∧
      toR gW1_lo ≤
        (P_q P) * ((1 - (16 * ((P_y P) + ((c : ℝ) / (P_D P)) / (P_b P)) / (16 * ((P_y P) + ((c : ℝ) / (P_D P)) / (P_b P)) + 1)) * omdA4_v (P_v P)) / (5 + ((P_y P) + ((c : ℝ) / (P_D P)) / (P_b P))) +
               16 * om4_v (P_v P) / ((16 * (P_y P) + 1) * (16 * ((P_y P) + ((c : ℝ) / (P_D P)) / (P_b P)) + 1))) ∧
      (P_y P) + ((c : ℝ) / (P_D P)) / (P_b P) ≤ toR yW1_hi := fun hcD => by
    let τ : ℝ := (c : ℝ) / (P_D P)
    let yW : ℝ := (P_y P) + τ / (P_b P)
    have hτ0 : 0 ≤ τ := div_nonneg (Nat.cast_nonneg c) (le_of_lt hD0)
    have hτb0 : 0 ≤ τ / (P_b P) := div_nonneg hτ0 (le_of_lt hb0)
    have hτ1 : τ ≤ 1 := by dsimp only [τ]; rw [div_le_one hD0, hP_D]; exact_mod_cast hcD
    have hτ_s : τ ≤ (P_s P) / (1 - (P_p P)) := by
      have hcb : (c : ℝ) ≤ (P_b P) := by rw [hP_b]; exact Nat.cast_le.mpr hc_b
      have : (P_s P) / (1 - (P_p P)) = (P_b P) / (P_D P) := by rw [h1p]; simp only [hP_s]; rw [div_div_div_cancel_right₀ (ne_of_gt hdm10)]
      rw [this]; exact div_le_div_of_nonneg_right hcb (le_of_lt hD0)
    have hτ_q : τ / (P_b P) ≤ (P_q P) / (P_v P) := by
      rw [← heq, div_div]; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hc_e) (mul_nonneg (le_of_lt hD0) (le_of_lt hb0))
    have htm0 : τ ≤ toR tm0 := by
      rw [htm0_e]; rw [(toR_nmin toR htoR nmin hnmin), show toR 65536 = 1 by norm_num [htoR]]
      exact le_min hτ1 (le_trans hτ_s ((fdivHi_sound S hS toR htoR fdivHi hfdivHi) hs0 hsR (by rw [h1mpR_eq]; linarith only [hpR]) h1mpR_pos))
    have hτ_tm : τ ≤ toR tau_max := by
      rw [htau_max_e]; cases hvw : ngt vwL 0
      · exact htm0
      · rw [(toR_nmin toR htoR nmin hnmin)]; refine le_min htm0 ?_
        have hvw_pos : 0 < vwL := (ngt_gt ngt hngt) hvw
        have hτ_vw : τ ≤ (P_q P) / ((P_v P) * (P_w P)) := by
          have : τ / (P_b P) = τ * (P_w P) := by simp only [hP_w]; ring
          rw [this] at hτ_q; rw [le_div_iff₀ (mul_pos hv0 hw0)]
          have h1 := (le_div_iff₀ hv0).mp hτ_q; linarith only [h1]
        have hvw_le : toR vwL ≤ (P_v P) * (P_w P) := by rw [hvwL_e]; exact (fmulLo_sound S hS toR htoR fmulLo hfmulLo) hvL hwL
        exact le_trans hτ_vw ((fdivHi_sound S hS toR htoR fdivHi hfdivHi) hq0 hqR hvw_le hvw_pos)
    have htw1 : τ / (P_b P) ≤ toR tau_w1_hi := by
      have h0 : τ / (P_b P) ≤ toR (fmulHi tau_max wR) := by
        have : τ / (P_b P) = τ * (P_w P) := by simp only [hP_w]; ring
        rw [this]; exact (fmulHi_s S hS toR htoR fmulHi hfmulHi) hτ0 (le_of_lt hw0) hτ_tm hwR
      rw [htau_w1_hi_e, htw0_e]; cases hvg : ngt vL 0
      · exact h0
      · rw [(toR_nmin toR htoR nmin hnmin)]; refine le_min h0 ?_
        have hvLp : 0 < vL := (ngt_gt ngt hngt) hvg
        exact le_trans hτ_q ((fdivHi_sound S hS toR htoR fdivHi hfdivHi) hq0 hqR hvL hvLp)
    have hyW_le1 : yW ≤ 1 := by
      have hrc : ((P_r1 P) : ℝ) + (c : ℝ) ≤ ((P_D P) + 1) * (P_b P) := by
        have : (P_r1 P) + c ≤ ((P_d P) - 1) * ((P_d P) - (P_m P)) := nat_r1c_le_c (P_hr1e P) hc_e
        have h' : (((P_r1 P) + c : ℕ) : ℝ) ≤ ((((P_d P) - 1) * ((P_d P) - (P_m P)) : ℕ) : ℝ) := Nat.cast_le.mpr this
        push_cast at h'; rw [← hP_dm1, ← hP_b] at h'; rw [hdm1] at h'; exact h'
      have hyW_eq : yW = (((P_r1 P) : ℝ) + (c : ℝ) - (P_b P)) / ((P_D P) * (P_b P)) := by
        simp only [yW, hP_y, τ]; rw [div_div, ← add_div]; congr 1; ring
      rw [hyW_eq, div_le_one (mul_pos hD0 hb0)]; linarith only [hrc]
    have hyW1 : yW ≤ toR yW1_hi := by
      rw [hyW1_hi_e]; rw [(toR_nmin toR htoR nmin hnmin), (toR_add toR htoR), show toR 65536 = 1 by norm_num [htoR]]
      exact le_min hyW_le1 (by dsimp only [yW]; linarith only [hyR, htw1])
    have hyW_nn : 0 ≤ yW := by dsimp only [yW]; linarith only [hy0, hτb0]
    have h1mr : 1 - (5 + (P_y P)) / (5 + yW) ≤ toR omr1_hi := by
      have h1r : 1 - (5 + (P_y P)) / (5 + yW) = (τ / (P_b P)) / (5 + yW) := one_sub_ratio_five (by linarith only [hy0, hτb0])
      rw [h1r, homr1_hi_e]; exact (fdivHi_sound S hS toR htoR fdivHi hfdivHi) hτb0 htw1
        (by rw [(toR_add toR htoR), show toR 327680 = 5 by norm_num [htoR]]; dsimp only [yW]; linarith only [hyL, hτb0])
        (nat_add_pos_327680_c yL)
    have h1mr_nn : 0 ≤ 1 - (5 + (P_y P)) / (5 + yW) := by
      rw [sub_nonneg, div_le_one (by linarith only [hyW_nn])]; dsimp only [yW]; linarith only [hτb0]
    have hmA : min ((1 - (5 + (P_y P)) / (5 + yW)) / 2) (12 * (P_v P) ^ 2 * (1 - (5 + (P_y P)) / (5 + yW))) ≤ toR mvtA1_hi := by
      rw [hmvtA1_hi_e]; rw [(toR_nmin toR htoR nmin hnmin)]
      refine le_min ?_ ?_
      · refine le_trans (min_le_left _ _) ?_
        linarith only [h1mr, (toR_div2_add1 toR htoR) omr1_hi]
      · refine le_trans (min_le_right _ _) ?_
        have hv2 : (P_v P) ^ 2 ≤ toR (fmulHi vR vR) := by rw [sq]; exact (fmulHi_s S hS toR htoR fmulHi hfmulHi) (le_of_lt hv0) (le_of_lt hv0) hvR hvR
        have h12 : 12 * (P_v P) ^ 2 ≤ toR (Nat.mul 12 (fmulHi vR vR)) := by rw [(toR_mul_nat toR htoR)]; push_cast; linarith only [hv2]
        exact (fmulHi_s S hS toR htoR fmulHi hfmulHi) (mul_nonneg (by norm_num) (sq_nonneg (P_v P))) h1mr_nn h12 h1mr
    have hmE : min (5 * (P_v P) * (1 - (5 + (P_y P)) / (5 + yW)) / 12) (12 * (P_v P) ^ 3 * (1 - (5 + (P_y P)) / (5 + yW))) ≤ toR mvtE1_hi := by
      rw [hmvtE1_hi_e]; rw [(toR_nmin toR htoR nmin hnmin)]
      refine le_min ?_ ?_
      · refine le_trans (min_le_left _ _) ?_
        have hnum : 5 * (P_v P) * (1 - (5 + (P_y P)) / (5 + yW)) ≤ toR (Nat.mul 5 (fmulHi vR omr1_hi)) := by
          rw [(toR_mul_nat toR htoR)]; push_cast; linarith only [(fmulHi_s S hS toR htoR fmulHi hfmulHi) (le_of_lt hv0) h1mr_nn hvR h1mr]
        exact (fdivHi_sound S hS toR htoR fdivHi hfdivHi) (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hv0)) h1mr_nn) hnum (by norm_num [htoR]) (by norm_num)
      · refine le_trans (min_le_right _ _) ?_
        have hv2 : (P_v P) * (P_v P) ≤ toR (fmulHi vR vR) := (fmulHi_s S hS toR htoR fmulHi hfmulHi) (le_of_lt hv0) (le_of_lt hv0) hvR hvR
        have hv3 : (P_v P) ^ 3 ≤ toR (fmulHi vR (fmulHi vR vR)) := by
          rw [show (P_v P) ^ 3 = (P_v P) * ((P_v P) * (P_v P)) by ring]; exact (fmulHi_s S hS toR htoR fmulHi hfmulHi) (le_of_lt hv0) (mul_nonneg (le_of_lt hv0) (le_of_lt hv0)) hvR hv2
        have h12 : 12 * (P_v P) ^ 3 ≤ toR (Nat.mul 12 (fmulHi vR (fmulHi vR vR))) := by rw [(toR_mul_nat toR htoR)]; push_cast; linarith only [hv3]
        exact (fmulHi_s S hS toR htoR fmulHi hfmulHi) (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hv0) 3)) h1mr_nn h12 h1mr
    have hgW : toR gW1_lo ≤
        (P_q P) * ((1 - (16 * yW / (16 * yW + 1)) * omdA4_v (P_v P)) / (5 + yW) + 16 * om4_v (P_v P) / ((16 * (P_y P) + 1) * (16 * yW + 1))) := by
      rw [hgW1_lo_e]
      have hbW_hi1 : 16 * yW / (16 * yW + 1) ≤ toR bW1_hi := by rw [hbW1_hi_e]; exact (le_betaHi S hS toR htoR fdivHi hfdivHi betaHi hbetaHi) hyW_nn hyW1
      have h1 : toR (fdivLo (Nat.sub 65536 (fmulHi bW1_hi omdAR)) (Nat.add 327680 yW1_hi)) ≤
          (1 - (16 * yW / (16 * yW + 1)) * omdA4_v (P_v P)) / (5 + yW) := by
        refine (fdivLo_sound S hS toR htoR fdivLo hfdivLo) ?_ (by linarith only [hyW_nn]) (by rw [(toR_add toR htoR), show toR 327680 = 5 by norm_num [htoR]]; linarith only [hyW1])
        rw [(toR_sub_eq_max toR htoR), show toR 65536 = 1 by norm_num [htoR]]
        have hbm : 16 * yW / (16 * yW + 1) * omdA4_v (P_v P) ≤ toR (fmulHi bW1_hi omdAR) :=
          (fmulHi_s S hS toR htoR fmulHi hfmulHi) (beta_nonneg hyW_nn) homd_nn hbW_hi1 homdR
        have hnn : 0 ≤ 1 - (16 * yW / (16 * yW + 1)) * omdA4_v (P_v P) :=
          one_sub_mul_nonneg (beta_nonneg hyW_nn) (beta_le_one hyW_nn) homd_nn homd_le1
        exact max_le hnn (by linarith only [hbm])
      have h2 : toR (fdivLo (Nat.mul 16 omL) (fmulHi (Nat.add (Nat.mul 16 yR) 65536) (Nat.add (Nat.mul 16 yW1_hi) 65536))) ≤
          16 * om4_v (P_v P) / ((16 * (P_y P) + 1) * (16 * yW + 1)) := by
        refine (fdivLo_sound S hS toR htoR fdivLo hfdivLo) (by rw [(toR_mul_nat toR htoR)]; push_cast; linarith only [homL])
          (mul_pos (by linarith only [hy0]) (by linarith only [hyW_nn])) ?_
        exact (fmulHi_s S hS toR htoR fmulHi hfmulHi) (by linarith only [hy0]) (by linarith only [hyW_nn])
          (by rw [(toR_add toR htoR), (toR_mul_nat toR htoR), show toR 65536 = 1 by norm_num [htoR]]; push_cast; linarith only [hyR])
          (by rw [(toR_add toR htoR), (toR_mul_nat toR htoR), show toR 65536 = 1 by norm_num [htoR]]; push_cast; linarith only [hyW1])
      exact (fmulLo_sound S hS toR htoR fmulLo hfmulLo) hqL (by rw [(toR_add toR htoR)]; linarith only [h1, h2])
    exact ⟨hτ_tm, hmA, hmE, hgW, hyW1⟩
  have hU0_nn : 0 ≤ DmuEpEval (P_v P) (mkDE U0_c0 0 0 0 U0_omdA 0 0) := by
    have hy_le : yL ≤ yW1_hi := by
      rw [hyW1_hi_e]; rw [(nmin_eq nmin hnmin)]
      exact le_min (le_trans hyL_le hyR_le) (le_trans hyL_le (Nat.le_add_right yR tau_w1_hi))
    rw [hU0_c0_e, hU0_omdA_e, hbW_mA_e, hcW_hi_e, hcW1_lo_e, hbW_lo_e, hbW1_hi_e]; exact (u0_nonneg om4_v omdA4_v homdA4_v de4_v S hS toR htoR fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi betaLo hbetaLo c5Lo hc5Lo c5Hi hc5Hi DmuEp DmuEp_mk H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_D hP_D P_dm1 hP_dm1 P_p hP_p P_w hP_w P_s hP_s P_y hP_y P_A0 hP_A0 P_v hP_v P_q hP_q P_u hP_u DmuEpEval hDmuEpEval fDE hfDE mkDE hmkDE) P hy_le
  have hU0_sc : DmuEpEval (P_v P) (mkDE U0_c0 0 0 0 U0_omdA 0 0) ≤ toR U0_sc := by
    rw [(DmuEpEval_u0 om4_v omdA4_v de4_v toR htoR DmuEp DmuEp_mk DmuEpEval hDmuEpEval fDE hfDE mkDE hmkDE)]; rw [hU0_sc_e]
    have h1 : toR (fmulLo U0_omdA omdAL) ≤ toR U0_omdA * omdA4_v (P_v P) := (fmulLo_sound S hS toR htoR fmulLo hfmulLo) (le_refl _) homdL
    exact le_trans (by linarith only [h1]) ((toR_sub_ge toR htoR) _ _)
  have hU1_sc : DmuEpEval (P_v P) (mkDE U1_c0 0 0 0 U1_omdA U1_de 0) ≤ toR U1_sc := by
    rw [(DmuEpEval_u1 om4_v omdA4_v de4_v toR htoR DmuEp DmuEp_mk DmuEpEval hDmuEpEval fDE hfDE mkDE hmkDE)]; rw [hU1_sc_e]
    have h1 : toR (fmulLo U1_omdA omdAL) ≤ toR U1_omdA * omdA4_v (P_v P) := (fmulLo_sound S hS toR htoR fmulLo hfmulLo) (le_refl _) homdL
    have h2 : toR (fmulLo U1_de deL) ≤ toR U1_de * de4_v (P_v P) := (fmulLo_sound S hS toR htoR fmulLo hfmulLo) (le_refl _) hdeL
    have h3 : toR U1_c0 - toR (fmulLo U1_omdA omdAL) ≤ toR (Nat.sub U1_c0 (fmulLo U1_omdA omdAL)) := (toR_sub_ge toR htoR) _ _
    exact le_trans (by linarith only [h1, h2, h3]) ((toR_sub_ge toR htoR) _ _)
  have htan_and_Usc : (∃ ep ∈ (mkDE U0_c0 0 0 0 U0_omdA 0 0 :: mkDE U1_c0 0 0 0 U1_omdA U1_de 0 :: u2_eps), dmuD P c ≤ DmuEpEval (P_v P) ep) ∧
      dmuD P c ≤ toR (nmax U0_sc (nmax U1_sc U2_sc)) := by
    by_cases hraw : dmuRaw P c ≤ 0
    · have hd0 : dmuD P c = 0 := by simp only [hdmuD]; rw [max_eq_left hraw, zero_div]
      rw [hd0]
      exact ⟨⟨mkDE U0_c0 0 0 0 U0_omdA 0 0, List.mem_cons_self .., hU0_nn⟩, (toR_nonneg toR htoR) _⟩
    · replace hraw : 0 < dmuRaw P c := lt_of_not_ge hraw
      have hd_eq : dmuD P c = dmuRaw P c / (P_D P) := by simp only [hdmuD]; rw [max_eq_right (le_of_lt hraw)]
      rcases le_or_gt c ((P_d P) - 2) with hcD | hcgt
      · obtain ⟨hτ_tm, hmA, hmE, hgW, hyW1⟩ := hleD_all hcD
        have hu01 := (u0_u1_le_D_sound srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef om4_v hom4_v omdA4_v homdA4_v de4_v hde4_v S hS toR htoR fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi betaLo hbetaLo betaHi hbetaHi c5Lo hc5Lo c5Hi hc5Hi DmuEp DmuEp_mk H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_D hP_D P_dm1 hP_dm1 P_p hP_p P_w hP_w P_s hP_s P_y hP_y P_A0 hP_A0 P_v hP_v P_H0 hP_H0 P_q hP_q P_u hP_u DmuEpEval hDmuEpEval dmuRaw hdmuRaw fDE hfDE mkDE hmkDE) P hc_b hcD hc_e homdL hdeL hyL hyW1 hmA hmE hgW
        dsimp only at hu01
        let U0v := DmuEpEval (P_v P) (mkDE U0_c0 0 0 0 U0_omdA 0 0)
        let U1v := DmuEpEval (P_v P) (mkDE U1_c0 0 0 0 U1_omdA U1_de 0)
        let U1p := 1 + toR bW_mE * toR mvtE1_hi - toR gW1_lo - toR bW_lo * de4_v (P_v P)
        have hU1_ge : (1 - toR tau_max) * U0v + toR tau_max * U1p ≤ U1v := by dsimp only [U0v, U1v, U1p]; rw [hU1_c0_e, hU1_omdA_e, hU1_de_e, hU0_c0_e, hU0_omdA_e, hbW_mA_e, hbW_mE_e, hcW_hi_e, hcW1_lo_e, hbW_lo_e, hbW1_hi_e]; exact hu01.2 tau_max htm_le
        have hu01_1 : dmuRaw P c / (P_D P) ≤ (1 - (c : ℝ) / (P_D P)) * U0v + (c : ℝ) / (P_D P) * U1p := by dsimp only [U0v, U1p]; rw [hU0_c0_e, hU0_omdA_e, hbW_mA_e, hbW_mE_e, hcW_hi_e, hcW1_lo_e, hbW_lo_e, hbW1_hi_e]; exact hu01.1
        have hτ0 : 0 ≤ (c : ℝ) / (P_D P) := div_nonneg (Nat.cast_nonneg c) (le_of_lt hD0)
        have hle_max : dmuD P c ≤ max U0v U1v := by
          rw [hd_eq]
          rcases le_total U1p U0v with hle | hle
          · exact le_trans hu01_1 (le_trans (by nlinarith only [hτ0, hle]) (le_max_left _ _))
          · exact le_trans hu01_1 (le_trans (by nlinarith only [hτ_tm, hle, hU1_ge]) (le_max_right _ _))
        constructor
        · rcases le_total U0v U1v with hle | hle
          · exact ⟨mkDE U1_c0 0 0 0 U1_omdA U1_de 0, List.mem_cons_of_mem _ List.mem_cons_self, by rw [max_eq_right hle] at hle_max; exact hle_max⟩
          · exact ⟨mkDE U0_c0 0 0 0 U0_omdA 0 0, List.mem_cons_self, by rw [max_eq_left hle] at hle_max; exact hle_max⟩
        · rw [(toR_nmax toR htoR nmax hnmax), (toR_nmax toR htoR nmax hnmax)]
          exact le_trans hle_max (max_le (le_trans hU0_sc (le_max_left _ _)) (le_trans hU1_sc (le_trans (le_max_left _ _) (le_max_right _ _))))
      · have hceq : c = (P_d P) - 1 := nat_eq_sub1_c hc_dm1 hcgt (P_hd P)
        obtain ⟨hcan, hwRu2, hpRu2, hpRu2_lt, hpL_u2⟩ := hDp1_props hceq
        have hu2 := (computeU2_sound srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef om4_v hom4_v omdA4_v homdA4_v de4_v hde4_v dA4_v hdA4_v S hS toR htoR nmin hnmin nmax hnmax ngt hngt fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi betaLo hbetaLo betaHi hbetaHi c5Lo hc5Lo c5Hi hc5Hi VRow VRow_r0 VRow_r1 VRow_r2 VRow_r3 VRow_r4 VRow_r5 VRow_r6 VTable VTable_mk DmuEp DmuEp_mk H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hm P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_D hP_D P_dm1 hP_dm1 P_p hP_p P_w hP_w P_s hP_s P_y hP_y P_A0 hP_A0 P_v hP_v P_H0 hP_H0 P_q hP_q P_u hP_u VTableValid hVTableValid VTableTight hVTableTight DmuEpEval hDmuEpEval dmuRaw hdmuRaw dmuD hdmuD fDE hfDE fU2 hfU2 fU2P hfU2P mkDE hmkDE mkU2Ep hmkU2Ep computeU2 hcomputeU2) P hvt hvtT hva hvb (hceq ▸ hc_b) (hceq ▸ hc_e) hpRu2_lt hpL_u2 hwL hwRu2 hpL hpRu2 hyL hyR hqL hqR
        dsimp only at hu2
        have hu2_eq : u2_pair = computeU2 vL vR omL omdAL omdAR deL deR wL wR_u2 pL pR_u2 yL yR qL qR := by rw [hu2_pair_e]; rw [hcan]
        rw [hceq] at hraw ⊢
        obtain ⟨ep, hep_mem, hd_ep⟩ := hu2.2 hraw
        refine ⟨⟨ep, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by dsimp only [u2_eps]; rw [hu2_eq]; exact hep_mem)), hd_ep⟩, ?_⟩
        rw [(toR_nmax toR htoR nmax hnmax), (toR_nmax toR htoR nmax hnmax)]
        exact le_trans hu2.1 (le_trans (by dsimp only [U2_sc]; rw [hu2_eq]; exact le_max_right _ _) (le_max_right _ _))
  have hcap1 : dmuD P c ≤ toR cap1 := by
    rw [hcap1_e]
    rcases le_or_gt c ((P_d P) - 2) with hcD | hcgt
    · have h1 : dmuD P c ≤ 1 := by
        have := ((dmu_bound_H4_le_D srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef) (P_d P) (P_m P) (P_r1 P) (P_r0 P) (P_e P) c (P_hd P) (P_hmd P) (P_hr1 P) (P_hr0 P) (P_he P) (P_hr1e P) hc_b hcD hc_e (P_hH4 P)).1
        simp only [← hP_D, ← hP_H0] at this; simp only [hdmuD, hdmuRaw]; rw [div_le_one hD0]; exact this
      cases hcu : can_U2
      · rw [show toR 65536 = 1 by norm_num [htoR]]; exact h1
      · have hpRu2_lt : pR_u2 < 65536 := by
          rw [hpR_u2_e]; rw [hcu]; rw [hwR_u2_e]; rw [hcu]; simp only [hband]
          cases ngt vL 0
          · exact hwR_lt
          · rw [(nmin_eq nmin hnmin)]; exact lt_of_le_of_lt (min_le_left _ _) hwR_lt
        have hge1 : 1 ≤ toR (fdivHi 65536 (Nat.sub 65536 pR_u2)) := by
          have h1p : toR (Nat.sub 65536 pR_u2) ≤ 1 := by rw [(toR_sub_eq toR htoR) (le_of_lt hpRu2_lt), show toR 65536 = 1 by norm_num [htoR]]; linarith only [(toR_nonneg toR htoR) pR_u2]
          rw [← div_one (1 : ℝ)]
          exact (fdivHi_sound S hS toR htoR fdivHi hfdivHi) (by norm_num) (by norm_num [htoR]) h1p (nat_sub_pos_65536_c hpRu2_lt)
        exact le_trans h1 hge1
    · have hceq : c = (P_d P) - 1 := nat_eq_sub1_c hc_dm1 hcgt (P_hd P)
      obtain ⟨hcan, _, hpRu2, hpRu2_lt, _⟩ := hDp1_props hceq
      rw [hcan, hceq]
      have h1 : dmuD P ((P_d P) - 1) ≤ 1 / (1 - (P_p P)) := by
        have := ((dmu_bound_H4_eq_Dp1 srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef) (P_d P) (P_m P) (P_r1 P) (P_r0 P) (P_e P) (P_hd P) (P_hm P) (P_hmd P) (P_hr1 P) (P_hr0 P) (P_he P) (P_hr1e P) (hceq ▸ hc_b) (hceq ▸ hc_e) (P_hH4 P)).2.1
        simp only [← hP_D, ← hP_H0] at this; simp only [hdmuD, hdmuRaw]
        have hdiv := div_le_div_of_nonneg_right this (le_of_lt hD0)
        have heq' : ((P_D P) + 1) / (P_D P) = 1 / (1 - (P_p P)) := by rw [h1p, hdm1, one_div_div]
        linarith only [hdiv, heq']
      exact le_trans h1 ((fdivHi_sound S hS toR htoR fdivHi hfdivHi) (by norm_num) (by norm_num [htoR])
        (by rw [(toR_sub_eq toR htoR) (le_of_lt hpRu2_lt), show toR 65536 = 1 by norm_num [htoR]]; linarith only [hpRu2])
        (nat_sub_pos_65536_c hpRu2_lt))
  have hdmu_e_and_top : dmuD P c ≤ (((P_e P) : ℝ) - (P_H0 P)) / (P_D P) ∧ dmuD P c ≤ (((P_D P) + 1) * (P_b P) - (((P_r1 P) : ℝ) + (P_H0 P))) / (P_D P) := by
    rcases le_or_gt c ((P_d P) - 2) with hcD | hcgt
    · have hdm := (dmu_bound_H4_le_D srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef) (P_d P) (P_m P) (P_r1 P) (P_r0 P) (P_e P) c (P_hd P) (P_hmd P) (P_hr1 P) (P_hr0 P) (P_he P) (P_hr1e P) hc_b hcD hc_e (P_hH4 P)
      dsimp only at hdm; simp only [← hP_b, ← hP_D, ← hP_H0] at hdm; simp only [hdmuD, hdmuRaw]; exact ⟨div_le_div_of_nonneg_right hdm.2.1 (le_of_lt hD0), div_le_div_of_nonneg_right hdm.2.2.1 (le_of_lt hD0)⟩
    · have hceq : c = (P_d P) - 1 := nat_eq_sub1_c hc_dm1 hcgt (P_hd P)
      rw [hceq]
      have hdm := (dmu_bound_H4_eq_Dp1 srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef) (P_d P) (P_m P) (P_r1 P) (P_r0 P) (P_e P) (P_hd P) (P_hm P) (P_hmd P) (P_hr1 P) (P_hr0 P) (P_he P) (P_hr1e P) (hceq ▸ hc_b) (hceq ▸ hc_e) (P_hH4 P)
      dsimp only at hdm; simp only [← hP_b, ← hP_D, ← hP_H0] at hdm; simp only [hdmuD, hdmuRaw]; exact ⟨div_le_div_of_nonneg_right hdm.2.2.1 (le_of_lt hD0), div_le_div_of_nonneg_right hdm.2.2.2.1 (le_of_lt hD0)⟩
  have hdmu_le2 : dmuD P c ≤ 2 := by
    rcases le_or_gt c ((P_d P) - 2) with hcD | hcgt
    · have hdm1' := ((dmu_bound_H4_le_D srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef) (P_d P) (P_m P) (P_r1 P) (P_r0 P) (P_e P) c (P_hd P) (P_hmd P) (P_hr1 P) (P_hr0 P) (P_he P) (P_hr1e P) hc_b hcD hc_e (P_hH4 P)).1
      simp only [← hP_D, ← hP_H0] at hdm1'; simp only [hdmuD, hdmuRaw]; rw [div_le_iff₀ hD0]; linarith only [hdm1', hD0]
    · have hceq : c = (P_d P) - 1 := nat_eq_sub1_c hc_dm1 hcgt (P_hd P)
      rw [hceq]
      have hdm1' := ((dmu_bound_H4_eq_Dp1 srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef) (P_d P) (P_m P) (P_r1 P) (P_r0 P) (P_e P) (P_hd P) (P_hm P) (P_hmd P) (P_hr1 P) (P_hr0 P) (P_he P) (P_hr1e P) (hceq ▸ hc_b) (hceq ▸ hc_e) (P_hH4 P)).2.1
      simp only [← hP_D, ← hP_H0] at hdm1'; simp only [hdmuD, hdmuRaw]; rw [div_le_iff₀ hD0]
      have hD6 : (6 : ℝ) ≤ (P_D P) := by rw [hP_D]; exact_mod_cast (Nat.le_sub_of_add_le (by exact (P_hd P)) : 6 ≤ (P_d P) - 2)
      linarith only [hdm1', hD6]
  have hcap_top : dmuD P c ≤ toR cap_top := by
    rw [hcap_top_e]; cases hwg : ngt wL 0
    · have h100 : (2 : ℝ) ≤ toR 6553600 := by norm_num [htoR]
      linarith only [hdmu_le2, h100]
    · have hwLp : 0 < wL := (ngt_gt ngt hngt) hwg
      have heq_top : (((P_D P) + 1) * (P_b P) - (((P_r1 P) : ℝ) + (P_H0 P))) / (P_D P) = (1 - (P_y P)) * (1 - (P_H0A P) * (P_u P)) / (P_w P) := by
        have hr1_eq : ((P_r1 P) : ℝ) = (P_b P) * (1 + (P_D P) * (P_y P)) := by
          simp only [hP_y]; rw [mul_add, mul_one, ← mul_assoc, mul_comm (P_b P) (P_D P), mul_div_cancel₀ _ (ne_of_gt (mul_pos hD0 hb0))]; ring
        have hH0_eq : (P_H0 P) = (P_A0 P) * (P_H0A P) := by simp only [hP_H0A]; exact (mul_div_cancel₀ _ (ne_of_gt hA0)).symm
        have hA0_eq : (P_A0 P) = (P_D P) * (P_b P) * ((P_u P) * (1 - (P_y P))) := by rw [← hqu]; simp only [hP_q]; exact (mul_div_cancel₀ _ (ne_of_gt (mul_pos hD0 hb0))).symm
        rw [hr1_eq, hH0_eq, hA0_eq]; simp only [hP_w]; rw [div_one_div_c]
        rw [show (((P_D P) + 1) * (P_b P) - ((P_b P) * (1 + (P_D P) * (P_y P)) + (P_D P) * (P_b P) * ((P_u P) * (1 - (P_y P))) * (P_H0A P))) / (P_D P) =
            ((P_D P) / (P_D P)) * ((1 - (P_y P)) * (1 - (P_H0A P) * (P_u P)) * (P_b P)) by ring, div_self (ne_of_gt hD0), one_mul]
      have h1 : dmuD P c ≤ (1 - (P_y P)) * (1 - (P_H0A P) * (P_u P)) / (P_w P) := by rw [← heq_top]; exact hdmu_e_and_top.2
      have hnn : 0 ≤ (1 - (P_y P)) * (1 - (P_H0A P) * (P_u P)) := by
        have hnn0 : 0 ≤ dmuD P c := by rw [hdmuD]; exact div_nonneg (le_max_left _ _) (le_of_lt hD0)
        have hmul := mul_nonneg (le_trans hnn0 h1) (le_of_lt hw0)
        rwa [div_mul_cancel₀ _ (ne_of_gt hw0)] at hmul
      refine le_trans h1 ((fdivHi_sound S hS toR htoR fdivHi hfdivHi) hnn ?_ hwL hwLp)
      have h1y : 1 - (P_y P) ≤ toR (Nat.sub 65536 yL) := by
        rw [(toR_sub_eq toR htoR) (le_trans hyL_le hyR_le), show toR 65536 = 1 by norm_num [htoR]]; linarith only [hyL]
      have h1hu : 1 - (P_H0A P) * (P_u P) ≤ toR (Nat.sub 65536 (fmulLo H0A_lo uL)) := by
        rw [(toR_sub_eq_max toR htoR), show toR 65536 = 1 by norm_num [htoR]]
        exact le_trans (by linarith only [(fmulLo_sound S hS toR htoR fmulLo hfmulLo) hH0AL huL]) (le_max_right _ _)
      exact (fmulHi_s S hS toR htoR fmulHi hfmulHi) (by linarith only [hy1]) (by nlinarith only [hnn, hy1]) h1y h1hu
  have hcap_e : dmuD P c ≤ toR cap_e := by
    rw [hcap_e_e]; cases hband' : band (ngt wL 0) (ngt vL 0)
    · have h100 : (2 : ℝ) ≤ toR 6553600 := by norm_num [htoR]
      linarith only [hdmu_le2, h100]
    · have hwLp : 0 < wL := (ngt_gt ngt hngt) ((band_eq_true_c band hband) hband').1
      have hvLp : 0 < vL := (ngt_gt ngt hngt) ((band_eq_true_c band hband) hband').2
      have heq_e : (((P_e P) : ℝ) - (P_H0 P)) / (P_D P) = ((P_q P) / (P_w P)) * (1 / (P_v P) - (P_H0A P)) := by
        have hH0_eq : (P_H0 P) = (P_A0 P) * (P_H0A P) := by simp only [hP_H0A]; exact (mul_div_cancel₀ _ (ne_of_gt hA0)).symm
        have he_eq : ((P_e P) : ℝ) = (P_A0 P) / (P_v P) := by
          have h : ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → b = a / (a / b) := fun a b ha hb => by field_simp
          rw [hP_v]; exact h (P_A0 P) ((P_e P) : ℝ) (ne_of_gt hA0) (ne_of_gt he0)
        rw [hH0_eq, he_eq]; simp only [hP_q, hP_w]; rw [div_one_div_c]
        rw [show (P_A0 P) / ((P_D P) * (P_b P)) * (P_b P) = ((P_A0 P) / (P_D P)) * ((P_b P) / (P_b P)) by ring, div_self (ne_of_gt hb0)]; ring
      have h1 : dmuD P c ≤ ((P_q P) / (P_w P)) * (1 / (P_v P) - (P_H0A P)) := by rw [← heq_e]; exact hdmu_e_and_top.1
      have hnn_rhs : 0 ≤ 1 / (P_v P) - (P_H0A P) := by
        have hnn0 : 0 ≤ dmuD P c := by rw [hdmuD]; exact div_nonneg (le_max_left _ _) (le_of_lt hD0)
        have hqw0 : 0 < (P_q P) / (P_w P) := by rw [hP_q]; exact div_pos (div_pos hA0 (mul_pos hD0 hb0)) hw0
        nlinarith only [hnn0, h1, hqw0]
      refine le_trans h1 ((fmulHi_s S hS toR htoR fmulHi hfmulHi) (div_nonneg hq0 (le_of_lt hw0)) hnn_rhs
        ((fdivHi_sound S hS toR htoR fdivHi hfdivHi) hq0 hqR hwL hwLp) ?_)
      rw [(toR_sub_eq_max toR htoR)]
      have hinv : 1 / (P_v P) ≤ toR (fdivHi 65536 vL) := (fdivHi_sound S hS toR htoR fdivHi hfdivHi) (by norm_num) (by norm_num [htoR]) hvL hvLp
      exact le_trans (sub_le_sub hinv hH0AL) (le_max_right _ _)
  have hl2_cap : dmuD P c ≤ toR l2_cap := by
    rw [hl2_cap_e]; cases hbl2 : band (ngt wL 0) (ngt vR 16384)
    · have h100 : (2 : ℝ) ≤ toR 6553600 := by norm_num [htoR]
      linarith only [hdmu_le2, h100]
    · have hwLp : 0 < wL := (ngt_gt ngt hngt) ((band_eq_true_c band hband) hbl2).1
      by_cases hraw : dmuRaw P c ≤ 0
      · simp only [hdmuD]; rw [max_eq_left hraw, zero_div]; exact (toR_nonneg toR htoR) _
      · replace hraw : 0 < dmuRaw P c := lt_of_not_ge hraw
        have hd_eq : dmuD P c = dmuRaw P c / (P_D P) := by simp only [hdmuD]; rw [max_eq_right (le_of_lt hraw)]
        rw [hd_eq]
        let τ : ℝ := (c : ℝ) / (P_D P)
        let yW : ℝ := (P_y P) + τ / (P_b P)
        let cW : ℝ := 5 / (5 + yW)
        let βW : ℝ := 16 * yW / (16 * yW + 1)
        let r : ℝ := (5 + (P_y P)) / (5 + yW)
        let A0' : ℝ := 5 * ((P_r0 P) : ℝ) / (5 + yW)
        have hτ0 : 0 ≤ τ := div_nonneg (Nat.cast_nonneg c) (le_of_lt hD0)
        have hτb0 : 0 ≤ τ / (P_b P) := div_nonneg hτ0 (le_of_lt hb0)
        have hyW_le1 : yW ≤ 1 := by
          have hrc : ((P_r1 P) : ℝ) + (c : ℝ) ≤ ((P_D P) + 1) * (P_b P) := by
            have : (P_r1 P) + c ≤ ((P_d P) - 1) * ((P_d P) - (P_m P)) := nat_r1c_le_c (P_hr1e P) hc_e
            have h' : (((P_r1 P) + c : ℕ) : ℝ) ≤ ((((P_d P) - 1) * ((P_d P) - (P_m P)) : ℕ) : ℝ) := Nat.cast_le.mpr this
            push_cast at h'; rw [← hP_dm1, ← hP_b] at h'; rw [hdm1] at h'; exact h'
          have hyW_eq : yW = (((P_r1 P) : ℝ) + (c : ℝ) - (P_b P)) / ((P_D P) * (P_b P)) := by
            simp only [yW, hP_y, τ]; rw [div_div, ← add_div]; congr 1; ring
          rw [hyW_eq, div_le_one (mul_pos hD0 hb0)]; linarith only [hrc]
        have hτb_top : τ / (P_b P) ≤ toR tau_w_top ∧ yW ≤ toR yW_hi := by
          have ht : τ / (P_b P) ≤ toR tau_w_top := by
            rcases le_or_gt c ((P_d P) - 2) with hcD | hcgt
            · have hτ_tm := (hleD_all hcD).1
              have hτ_q : τ / (P_b P) ≤ (P_q P) / (P_v P) := by
                rw [← heq, div_div]; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hc_e) (mul_nonneg (le_of_lt hD0) (le_of_lt hb0))
              have htw1 : τ / (P_b P) ≤ toR tau_w1_hi := by
                have h0 : τ / (P_b P) ≤ toR (fmulHi tau_max wR) := by
                  have : τ / (P_b P) = τ * (P_w P) := by simp only [hP_w]; ring
                  rw [this]; exact (fmulHi_s S hS toR htoR fmulHi hfmulHi) hτ0 (le_of_lt hw0) hτ_tm hwR
                rw [htau_w1_hi_e, htw0_e]; cases hvg : ngt vL 0
                · exact h0
                · rw [(toR_nmin toR htoR nmin hnmin)]; refine le_min h0 ?_
                  have hvLp : 0 < vL := (ngt_gt ngt hngt) hvg
                  exact le_trans hτ_q ((fdivHi_sound S hS toR htoR fdivHi hfdivHi) hq0 hqR hvL hvLp)
              rw [htau_w_top_e]; cases can_U2
              · exact htw1
              · rw [(toR_nmax toR htoR nmax hnmax)]; exact le_trans htw1 (le_max_left _ _)
            · have hceq : c = (P_d P) - 1 := nat_eq_sub1_c hc_dm1 hcgt (P_hd P)
              obtain ⟨hcan, hwRu2, hpRu2, hpRu2_lt, _⟩ := hDp1_props hceq
              have hτb_eq : τ / (P_b P) = (P_w P) / (1 - (P_p P)) := by
                dsimp only [τ]; rw [hceq, show (((P_d P) - 1 : ℕ) : ℝ) = (P_dm1 P) by rw [hP_dm1], h1p]; simp only [hP_w]
                exact div_div_eq_one_div_div
              have hτ_q : τ / (P_b P) ≤ (P_q P) / (P_v P) := by
                rw [← heq, div_div]; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hc_e) (mul_nonneg (le_of_lt hD0) (le_of_lt hb0))
              rw [htau_w_top_e]; rw [hcan, (toR_nmax toR htoR nmax hnmax)]
              refine le_trans ?_ (le_max_right _ _)
              have ht2 : τ / (P_b P) ≤ toR (fdivHi wR_u2 (Nat.sub 65536 pR_u2)) := by
                rw [hτb_eq]; exact (fdivHi_sound S hS toR htoR fdivHi hfdivHi) (le_of_lt hw0) hwRu2
                  (by rw [(toR_sub_eq toR htoR) (le_of_lt hpRu2_lt), show toR 65536 = 1 by norm_num [htoR]]; linarith only [hpRu2])
                  (nat_sub_pos_65536_c hpRu2_lt)
              rw [htw2_e, ht2_e]
              cases hvg : ngt vL 0
              · exact ht2
              · rw [(toR_nmin toR htoR nmin hnmin)]; refine le_min ht2 ?_
                have hvLp : 0 < vL := (ngt_gt ngt hngt) hvg
                exact le_trans hτ_q ((fdivHi_sound S hS toR htoR fdivHi hfdivHi) hq0 hqR hvL hvLp)
          refine ⟨ht, ?_⟩
          rw [hyW_hi_e]; rw [(toR_nmin toR htoR nmin hnmin), (toR_add toR htoR), show toR 65536 = 1 by norm_num [htoR]]
          exact le_min hyW_le1 (by dsimp only [yW]; linarith only [hyR, ht])
        have hyW_ge : (P_y P) ≤ yW := by dsimp only [yW]; linarith only [hτb0]
        have hyW_nn : 0 ≤ yW := le_trans (le_of_lt hy0) hyW_ge
        have hr_ge : toR r_lo ≤ r := by
          rw [hr_lo_e]; dsimp only [r]; refine (fdivLo_sound S hS toR htoR fdivLo hfdivLo) ?_ (by linarith only [hyW_nn]) ?_
          · rw [(toR_add toR htoR), show toR 327680 = 5 by norm_num [htoR]]; linarith only [hyL]
          · rw [(toR_add toR htoR), show toR 327680 = 5 by norm_num [htoR]]; linarith only [hτb_top.2]
        have h1mr : 1 - r ≤ toR omr_all := by
          have h1r : 1 - r = (τ / (P_b P)) / (5 + yW) := one_sub_ratio_five (by linarith only [hy0, hτb0])
          rw [h1r, homr_all_e]; exact (fdivHi_sound S hS toR htoR fdivHi hfdivHi) hτb0 hτb_top.1
            (by rw [(toR_add toR htoR), show toR 327680 = 5 by norm_num [htoR]]; linarith only [hyL, hyW_ge]) (nat_add_pos_327680_c yL)
        have h1mr_nn : 0 ≤ 1 - r := by dsimp only [r]; rw [sub_nonneg, div_le_one (by linarith only [hyW_nn])]; linarith only [hyW_ge]
        have hmA_all : min ((1 - r) / 2) (12 * (P_v P) ^ 2 * (1 - r)) ≤ toR mvtA_all := by
          rw [hmvtA_all_e]; rw [(toR_nmin toR htoR nmin hnmin)]; refine le_min ?_ ?_
          · refine le_trans (min_le_left _ _) ?_
            linarith only [h1mr, (toR_div2_add1 toR htoR) omr_all]
          · refine le_trans (min_le_right _ _) ?_
            have hv2 : (P_v P) ^ 2 ≤ toR (fmulHi vR vR) := by rw [sq]; exact (fmulHi_s S hS toR htoR fmulHi hfmulHi) (le_of_lt hv0) (le_of_lt hv0) hvR hvR
            have h12 : 12 * (P_v P) ^ 2 ≤ toR (Nat.mul 12 (fmulHi vR vR)) := by rw [(toR_mul_nat toR htoR)]; push_cast; linarith only [hv2]
            exact (fmulHi_s S hS toR htoR fmulHi hfmulHi) (mul_nonneg (by norm_num) (sq_nonneg (P_v P))) h1mr_nn h12 h1mr
        have hmE_all : min (5 * (P_v P) * (1 - r) / 12) (12 * (P_v P) ^ 3 * (1 - r)) ≤ toR mvtE_all := by
          rw [hmvtE_all_e]; rw [(toR_nmin toR htoR nmin hnmin)]; refine le_min ?_ ?_
          · refine le_trans (min_le_left _ _) ?_
            have hnum : 5 * (P_v P) * (1 - r) ≤ toR (Nat.mul 5 (fmulHi vR omr_all)) := by
              rw [(toR_mul_nat toR htoR)]; push_cast; linarith only [(fmulHi_s S hS toR htoR fmulHi hfmulHi) (le_of_lt hv0) h1mr_nn hvR h1mr]
            exact (fdivHi_sound S hS toR htoR fdivHi hfdivHi) (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hv0)) h1mr_nn) hnum (by norm_num [htoR]) (by norm_num)
          · refine le_trans (min_le_right _ _) ?_
            have hv2 : (P_v P) * (P_v P) ≤ toR (fmulHi vR vR) := (fmulHi_s S hS toR htoR fmulHi hfmulHi) (le_of_lt hv0) (le_of_lt hv0) hvR hvR
            have hv3 : (P_v P) ^ 3 ≤ toR (fmulHi vR (fmulHi vR vR)) := by
              rw [show (P_v P) ^ 3 = (P_v P) * ((P_v P) * (P_v P)) by ring]; exact (fmulHi_s S hS toR htoR fmulHi hfmulHi) (le_of_lt hv0) (mul_nonneg (le_of_lt hv0) (le_of_lt hv0)) hvR hv2
            have h12 : 12 * (P_v P) ^ 3 ≤ toR (Nat.mul 12 (fmulHi vR (fmulHi vR vR))) := by rw [(toR_mul_nat toR htoR)]; push_cast; linarith only [hv3]
            exact (fmulHi_s S hS toR htoR fmulHi hfmulHi) (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hv0) 3)) h1mr_nn h12 h1mr
        have hA0'_eq : A0' = r * (P_A0 P) := by
          simp only [A0', r, hP_A0]
          rw [div_mul_div_comm, mul_comm (5 + (P_y P)), ← div_mul_div_comm, div_self (show 5 + (P_y P) ≠ 0 by linarith only [hy0]), mul_one]
        have hr_le1 : r ≤ 1 := by linarith only [h1mr_nn]
        have heA_nn : 0 ≤ (((P_e P) : ℝ) - A0') / (P_D P) := by
          have hA0'le : A0' ≤ (P_A0 P) := by rw [hA0'_eq]; exact mul_le_of_le_one_left (le_of_lt hA0) hr_le1
          exact div_nonneg (by linarith only [hA0'le, hA0e]) (le_of_lt hD0)
        have he_gap : (((P_e P) : ℝ) - A0') / (P_D P) ≤ toR e_gap_hi := by
          have htop : (((P_e P) : ℝ) - A0') / (P_D P) ≤ toR e_gap_top := by
            rw [he_gap_top_e]
            have h1 : (((P_e P) : ℝ) - A0') / (P_D P) ≤ (1 - (P_y P)) * (1 - r * (P_u P)) / (P_w P) := by
              have he_le : ((P_e P) : ℝ) ≤ (P_D P) * (P_b P) * (1 - (P_y P)) := by
                have hr1_eq : ((P_r1 P) : ℝ) = (P_b P) * (1 + (P_D P) * (P_y P)) := by
                  simp only [hP_y]; rw [mul_add, mul_one, ← mul_assoc, mul_comm (P_b P) (P_D P), mul_div_cancel₀ _ (ne_of_gt (mul_pos hD0 hb0))]; ring
                have hr1e : ((P_r1 P) : ℝ) + ((P_e P) : ℝ) ≤ ((P_D P) + 1) * (P_b P) := by
                  have : (((P_r1 P) + (P_e P) : ℕ) : ℝ) ≤ ((((P_d P) - 1) * ((P_d P) - (P_m P)) : ℕ) : ℝ) := Nat.cast_le.mpr (P_hr1e P)
                  push_cast at this; rw [← hP_dm1, ← hP_b] at this; rw [hdm1] at this; exact this
                linarith only [hr1_eq, hr1e]
              have hA0_eq : A0' = (P_D P) * (P_b P) * (r * (P_u P) * (1 - (P_y P))) := by
                rw [hA0'_eq, show (P_A0 P) = (P_D P) * (P_b P) * (P_q P) by simp only [hP_q]; exact (mul_div_cancel₀ _ (ne_of_gt (mul_pos hD0 hb0))).symm, hqu]; ring
              rw [hA0_eq]; simp only [hP_w]
              rw [div_one_div_c, div_le_iff₀ hD0]
              have hid : (1 - (P_y P)) * (1 - r * (P_u P)) * (P_b P) * (P_D P) = (P_D P) * (P_b P) * (1 - (P_y P)) - (P_D P) * (P_b P) * (r * (P_u P) * (1 - (P_y P))) := by ring
              linarith only [he_le, hid]
            have hnn1 : 0 ≤ (1 - (P_y P)) * (1 - r * (P_u P)) := by
              have hmul := mul_nonneg (le_trans heA_nn h1) (le_of_lt hw0)
              rwa [div_mul_cancel₀ _ (ne_of_gt hw0)] at hmul
            refine le_trans h1 ((fdivHi_sound S hS toR htoR fdivHi hfdivHi) hnn1 ?_ hwL hwLp)
            have h1y : 1 - (P_y P) ≤ toR (Nat.sub 65536 yL) := by rw [(toR_sub_eq toR htoR) (le_trans hyL_le hyR_le), show toR 65536 = 1 by norm_num [htoR]]; linarith only [hyL]
            have h1ru : 1 - r * (P_u P) ≤ toR (Nat.sub 65536 (fmulLo r_lo uL)) := by
              rw [(toR_sub_eq_max toR htoR), show toR 65536 = 1 by norm_num [htoR]]; exact le_trans (by linarith only [(fmulLo_sound S hS toR htoR fmulLo hfmulLo) hr_ge huL]) (le_max_right _ _)
            exact (fmulHi_s S hS toR htoR fmulHi hfmulHi) (by linarith only [hy1]) (by nlinarith only [hnn1, hy1]) h1y h1ru
          rw [he_gap_hi_e, hqw_hi_e]; cases hvg : ngt vL 0
          · exact htop
          · rw [(toR_nmin toR htoR nmin hnmin)]; refine le_min ?_ htop
            have hvLp : 0 < vL := (ngt_gt ngt hngt) hvg
            have heq2 : (((P_e P) : ℝ) - A0') / (P_D P) = ((P_q P) / (P_w P)) * (1 / (P_v P) - r) := by
              have he_eq : ((P_e P) : ℝ) = (P_A0 P) / (P_v P) := by
                have h : ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → b = a / (a / b) := fun a b ha hb => by field_simp
                rw [hP_v]; exact h (P_A0 P) ((P_e P) : ℝ) (ne_of_gt hA0) (ne_of_gt he0)
              rw [hA0'_eq, he_eq]; simp only [hP_q, hP_w]; rw [div_one_div_c]
              rw [show (P_A0 P) / ((P_D P) * (P_b P)) * (P_b P) = ((P_A0 P) / (P_D P)) * ((P_b P) / (P_b P)) by ring, div_self (ne_of_gt hb0)]; ring
            rw [heq2]
            have h1vr : 0 ≤ 1 / (P_v P) - r := by have h1v : 1 ≤ 1 / (P_v P) := (one_le_div hv0).mpr hv1; linarith only [h1v, hr_le1]
            refine (fmulHi_s S hS toR htoR fmulHi hfmulHi) (div_nonneg hq0 (le_of_lt hw0)) h1vr
              ((fdivHi_sound S hS toR htoR fdivHi hfdivHi) hq0 hqR hwL hwLp) ?_
            rw [(toR_sub_eq_max toR htoR)]
            have hinv : 1 / (P_v P) ≤ toR (fdivHi 65536 vL) := (fdivHi_sound S hS toR htoR fdivHi hfdivHi) (by norm_num) (by norm_num [htoR]) hvL hvLp
            exact le_trans (sub_le_sub hinv hr_ge) (le_max_right _ _)
        have hmain_l2 : dmuRaw P c / (P_D P) ≤ (1 - βW) * toR e_gap_hi + βW * toR R_L2 := by
          have hβW_nn : 0 ≤ βW := beta_nonneg hyW_nn
          have hβW_le1 : βW ≤ 1 := beta_le_one hyW_nn
          have hcW_nn : 0 ≤ cW := div_nonneg (by norm_num) (by linarith only [hyW_nn])
          have hcW_hi : cW ≤ toR cW_hi := by rw [hcW_hi_e]; exact (le_c5Hi S hS toR htoR fdivHi hfdivHi c5Hi hc5Hi) (le_trans hyL hyW_ge)
          have hcW_lo : toR cW_lo ≤ cW := by rw [hcW_lo_e]; exact (c5Lo_le S hS toR htoR fdivLo hfdivLo c5Lo hc5Lo) hyW_nn hτb_top.2
          have hde_eq : dRde (P_A0 P) ((P_e P) : ℝ) = de4_v (P_v P) := by rw [hP_v]; exact (de4_eq dRde hdRde de4_v hde4_v) hA0 he0
          have hdA_eq : dRdA (P_A0 P) ((P_e P) : ℝ) = dA4_v (P_v P) := by rw [hP_v]; exact (dA4_eq dRdA hdRdA dA4_v hdA4_v) hA0 he0
          have h1de : 1 - de4_v (P_v P) ≤ toR (Nat.sub 65536 deL) := by
            rw [(toR_sub_eq_max toR htoR), show toR 65536 = 1 by norm_num [htoR]]; exact le_trans (by linarith only [hdeL]) (le_max_right _ _)
          have hde_le1 : de4_v (P_v P) ≤ 1 := (de4_v_le_one de4_v hde4_v) (le_of_lt hv0)
          have hgW_nn : 0 ≤ ((P_A0 P) * (1 - βW * (1 - dRdA (P_A0 P) ((P_e P) : ℝ))) / (5 + yW) +
              16 * ((P_A0 P) - srR (P_A0 P) ((P_e P) : ℝ)) / ((16 * (P_y P) + 1) * (16 * yW + 1))) * (τ / (P_b P)) / (P_D P) := by
            have h1 : 0 ≤ 1 - βW * (1 - dRdA (P_A0 P) ((P_e P) : ℝ)) := by
              rw [(omdA4_eq dRdA hdRdA omdA4_v homdA4_v) hA0 he0, ← hP_v]; exact one_sub_mul_nonneg hβW_nn hβW_le1 homd_nn homd_le1
            have h2 : 0 ≤ (P_A0 P) - srR (P_A0 P) ((P_e P) : ℝ) := by linarith only [le_trans ((srR_le_min' srR hsrR) (le_of_lt hA0) (le_of_lt he0)) (min_le_left _ _)]
            exact div_nonneg (mul_nonneg (add_nonneg (div_nonneg (mul_nonneg (le_of_lt hA0) h1) (by linarith only [hyW_nn]))
              (div_nonneg (mul_nonneg (by norm_num) h2) (mul_nonneg (by linarith only [hy0]) (by linarith only [hyW_nn])))) hτb0) (le_of_lt hD0)
          rcases le_or_gt c ((P_d P) - 2) with hcD | hcgt
          · have hdm := (dmu_bound_H4_le_D srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef) (P_d P) (P_m P) (P_r1 P) (P_r0 P) (P_e P) c (P_hd P) (P_hmd P) (P_hr1 P) (P_hr0 P) (P_he P) (P_hr1e P) hc_b hcD hc_e (P_hH4 P)
            dsimp only at hdm; simp only [← hP_b, ← hP_D, ← hP_y, ← hP_A0, ← hP_v, ← hP_H0] at hdm; have h5 := div_le_div_of_nonneg_right hdm.2.2.2.2 (le_of_lt hD0)
            have hr56 : 5 / 6 ≤ r := by
              dsimp only [r]; rw [div_le_div_iff₀ (by norm_num) (by linarith only [hyW_nn])]; linarith only [hy0, hyW_le1]
            have hdA' : dRdA A0' ((P_e P) : ℝ) ≤ dA4_v (P_v P) + min ((1 - r) / 2) (12 * (P_v P) ^ 2 * (1 - r)) := by
              rw [hA0'_eq, ← hdA_eq]; have hdr := (dRdA_ratio_le_H4 dRdA hdRdA) hr56 hr_le1 (le_of_lt hA0) he0 hA0e; rw [← hP_v] at hdr; linarith only [hdr]
            have hcW_t0 : cW * dRdA A0' ((P_e P) : ℝ) ≤ toR R_t0 := by
              rw [hR_t0_e]
              have hA0'_pos : 0 ≤ A0' := div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by linarith only [hyW_nn])
              have hdA'_nn : 0 ≤ dRdA A0' ((P_e P) : ℝ) := (dRdA_nonneg dRdA hdRdA) hA0'_pos (le_of_lt he0)
              refine (fmulHi_s S hS toR htoR fmulHi hfmulHi) hcW_nn hdA'_nn hcW_hi ?_
              rw [(toR_add toR htoR)]; linarith only [hdA', hdAR, hmA_all]
            have hτ_tm := (hleD_all hcD).1
            have hτ1 : τ ≤ 1 := by dsimp only [τ]; rw [div_le_one hD0, hP_D]; exact_mod_cast hcD
            have hβ_part : ((c : ℝ) * (1 - dRde (P_A0 P) ((P_e P) : ℝ) + min (5 * (P_v P) * (1 - r) / 12) (12 * (P_v P) ^ 3 * (1 - r))) +
                ((P_D P) - (c : ℝ)) * cW * dRdA A0' ((P_e P) : ℝ)) / (P_D P) ≤ toR R_L2 := by
              have hrew : ((c : ℝ) * (1 - dRde (P_A0 P) ((P_e P) : ℝ) + min (5 * (P_v P) * (1 - r) / 12) (12 * (P_v P) ^ 3 * (1 - r))) +
                  ((P_D P) - (c : ℝ)) * cW * dRdA A0' ((P_e P) : ℝ)) / (P_D P) =
                  τ * (1 - de4_v (P_v P) + min (5 * (P_v P) * (1 - r) / 12) (12 * (P_v P) ^ 3 * (1 - r))) + (1 - τ) * (cW * dRdA A0' ((P_e P) : ℝ)) := by
                rw [hde_eq, mul_assoc ((P_D P) - (c : ℝ))]; exact split_div_D (ne_of_gt hD0)
              rw [hrew]
              let B1 := toR (Nat.sub 65536 deL) + toR mvtE_all
              have hB1 : 1 - de4_v (P_v P) + min (5 * (P_v P) * (1 - r) / 12) (12 * (P_v P) ^ 3 * (1 - r)) ≤ B1 := by linarith only [h1de, hmE_all]
              have hstep : τ * (1 - de4_v (P_v P) + min (5 * (P_v P) * (1 - r) / 12) (12 * (P_v P) ^ 3 * (1 - r))) + (1 - τ) * (cW * dRdA A0' ((P_e P) : ℝ)) ≤
                  τ * B1 + (1 - τ) * toR R_t0 := by
                nlinarith only [hB1, hcW_t0, hτ0, hτ1]
              have hRt1_ge : toR tau_max * B1 + (1 - toR tau_max) * toR R_t0 ≤ toR R_t1 := by
                rw [hR_t1_e]; rw [(toR_add toR htoR)]
                have h1 : toR tau_max * B1 ≤ toR (fmulHi tau_max (Nat.add (Nat.sub 65536 deL) mvtE_all)) := by
                  dsimp only [B1]; rw [← (toR_add toR htoR)]; exact (toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) _ _
                have h2 : (1 - toR tau_max) * toR R_t0 ≤ toR (fmulHi (Nat.sub 65536 tau_max) R_t0) := by
                  rw [← show toR (Nat.sub 65536 tau_max) = 1 - toR tau_max by rw [(toR_sub_eq toR htoR) htm_le, show toR 65536 = 1 by norm_num [htoR]]]
                  exact (toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) _ _
                linarith only [h1, h2]
              have hle_max : τ * B1 + (1 - τ) * toR R_t0 ≤ max (toR R_t0) (toR R_t1) := by
                rcases le_total B1 (toR R_t0) with hle | hle
                · exact le_trans (by nlinarith only [hτ0, hle]) (le_max_left _ _)
                · exact le_trans (by nlinarith only [hτ_tm, hle, hRt1_ge]) (le_max_right _ _)
              have hRL2_ge : max (toR R_t0) (toR R_t1) ≤ toR R_L2 := by
                rw [hR_L2_e]; cases can_U2
                · rw [(toR_nmax toR htoR nmax hnmax)]
                · rw [(toR_nmax toR htoR nmax hnmax), (toR_nmax toR htoR nmax hnmax)]; exact le_max_left _ _
              exact le_trans (le_trans hstep hle_max) hRL2_ge
            have hsub_div : ((1 - βW) * (((P_e P) : ℝ) - A0') +
                βW * ((c : ℝ) * (1 - dRde (P_A0 P) ((P_e P) : ℝ) + min (5 * (P_v P) * (1 - r) / 12) (12 * (P_v P) ^ 3 * (1 - r))) + ((P_D P) - (c : ℝ)) * cW * dRdA A0' ((P_e P) : ℝ)) -
                ((P_A0 P) * (1 - βW * (1 - dRdA (P_A0 P) ((P_e P) : ℝ))) / (5 + yW) + 16 * ((P_A0 P) - srR (P_A0 P) ((P_e P) : ℝ)) / ((16 * (P_y P) + 1) * (16 * yW + 1))) * (τ / (P_b P))) / (P_D P) =
                (1 - βW) * ((((P_e P) : ℝ) - A0') / (P_D P)) +
                βW * (((c : ℝ) * (1 - dRde (P_A0 P) ((P_e P) : ℝ) + min (5 * (P_v P) * (1 - r) / 12) (12 * (P_v P) ^ 3 * (1 - r))) + ((P_D P) - (c : ℝ)) * cW * dRdA A0' ((P_e P) : ℝ)) / (P_D P)) -
                ((P_A0 P) * (1 - βW * (1 - dRdA (P_A0 P) ((P_e P) : ℝ))) / (5 + yW) + 16 * ((P_A0 P) - srR (P_A0 P) ((P_e P) : ℝ)) / ((16 * (P_y P) + 1) * (16 * yW + 1))) * (τ / (P_b P)) / (P_D P) := by ring
            rw [← hdmuRaw] at h5
            rw [hsub_div] at h5
            nlinarith only [h5, he_gap, hβ_part, hgW_nn, hβW_nn, hβW_le1]
          · have hceq : c = (P_d P) - 1 := nat_eq_sub1_c hc_dm1 hcgt (P_hd P)
            obtain ⟨hcan, _, hpRu2, hpRu2_lt, _⟩ := hDp1_props hceq
            have hdm := (dmu_bound_H4_eq_Dp1 srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef) (P_d P) (P_m P) (P_r1 P) (P_r0 P) (P_e P) (P_hd P) (P_hm P) (P_hmd P) (P_hr1 P) (P_hr0 P) (P_he P) (P_hr1e P) (hceq ▸ hc_b) (hceq ▸ hc_e) (P_hH4 P)
            dsimp only at hdm; simp only [← hP_b, ← hP_D, ← hP_y, ← hP_A0, ← hP_v, ← hP_H0] at hdm; have h6 := div_le_div_of_nonneg_right hdm.2.2.2.2.2 (le_of_lt hD0)
            have hτ_eq : τ = ((P_D P) + 1) / (P_D P) := by dsimp only [τ]; rw [hceq, show (((P_d P) - 1 : ℕ) : ℝ) = (P_dm1 P) by rw [hP_dm1], hdm1]
            have hβ_part : (((P_D P) + 1) * (1 - dRde (P_A0 P) ((P_e P) : ℝ) + min (5 * (P_v P) * (1 - r) / 12) (12 * (P_v P) ^ 3 * (1 - r))) - cW * dRdA (P_A0 P) ((P_e P) : ℝ)) / (P_D P) ≤ toR R_L2 := by
              have h1d : ((P_D P) + 1) / (P_D P) = 1 / (1 - (P_p P)) := by rw [h1p, hdm1, one_div_div]
              have hpd : 1 / (P_D P) = (P_p P) / (1 - (P_p P)) := by rw [h1p]; simp only [hP_p]; rw [div_div_div_cancel_right₀ (ne_of_gt hdm10)]
              have hrew : (((P_D P) + 1) * (1 - dRde (P_A0 P) ((P_e P) : ℝ) + min (5 * (P_v P) * (1 - r) / 12) (12 * (P_v P) ^ 3 * (1 - r))) - cW * dRdA (P_A0 P) ((P_e P) : ℝ)) / (P_D P) =
                  (1 / (1 - (P_p P))) * (1 - de4_v (P_v P) + min (5 * (P_v P) * (1 - r) / 12) (12 * (P_v P) ^ 3 * (1 - r))) - ((P_p P) / (1 - (P_p P))) * (cW * dA4_v (P_v P)) := by
                rw [hde_eq, hdA_eq, sub_div, mul_div_right_comm, ← h1d, ← mul_one_div (cW * dA4_v (P_v P)), mul_comm (cW * dA4_v (P_v P)), ← hpd]
              rw [hrew, hR_L2_e, hcan, hip_hi_e, hip_lo_e, (toR_nmax toR htoR nmax hnmax)]
              refine le_trans ?_ (le_max_right _ _)
              refine le_trans ?_ ((toR_sub_ge toR htoR) _ _)
              have hip : 1 / (1 - (P_p P)) ≤ toR (fdivHi 65536 (Nat.sub 65536 pR_u2)) :=
                (fdivHi_sound S hS toR htoR fdivHi hfdivHi) (by norm_num) (by norm_num [htoR])
                  (by rw [(toR_sub_eq toR htoR) (le_of_lt hpRu2_lt), show toR 65536 = 1 by norm_num [htoR]]; linarith only [hpRu2])
                  (nat_sub_pos_65536_c hpRu2_lt)
              have hipp : toR (fdivLo pL (Nat.sub 65536 pL)) ≤ (P_p P) / (1 - (P_p P)) :=
                (fdivLo_sound S hS toR htoR fdivLo hfdivLo) hpL h1mp_pos (by rw [h1mpL_eq]; linarith only [hpL])
              have hA : (1 / (1 - (P_p P))) * (1 - de4_v (P_v P) + min (5 * (P_v P) * (1 - r) / 12) (12 * (P_v P) ^ 3 * (1 - r))) ≤
                  toR (fmulHi (fdivHi 65536 (Nat.sub 65536 pR_u2)) (Nat.add (Nat.sub 65536 deL) mvtE_all)) := by
                have hm_nn : 0 ≤ min (5 * (P_v P) * (1 - r) / 12) (12 * (P_v P) ^ 3 * (1 - r)) := le_min
                  (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hv0)) h1mr_nn) (by norm_num))
                  (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hv0) 3)) h1mr_nn)
                refine (fmulHi_s S hS toR htoR fmulHi hfmulHi) (div_nonneg zero_le_one (le_of_lt h1mp_pos)) (by linarith only [hde_le1, hm_nn]) hip ?_
                rw [(toR_add toR htoR)]; linarith only [h1de, hmE_all]
              have hB' : toR (fmulLo (fdivLo pL (Nat.sub 65536 pL)) (fmulLo cW_lo dAL)) ≤ ((P_p P) / (1 - (P_p P))) * (cW * dA4_v (P_v P)) :=
                (fmulLo_sound S hS toR htoR fmulLo hfmulLo) hipp ((fmulLo_sound S hS toR htoR fmulLo hfmulLo) hcW_lo hdAL)
              linarith only [hA, hB']
            have hsub_div : ((1 - βW) * (((P_e P) : ℝ) - A0') +
                βW * (((P_D P) + 1) * (1 - dRde (P_A0 P) ((P_e P) : ℝ) + min (5 * (P_v P) * (1 - r) / 12) (12 * (P_v P) ^ 3 * (1 - r))) - cW * dRdA (P_A0 P) ((P_e P) : ℝ)) -
                ((P_A0 P) * (1 - βW * (1 - dRdA (P_A0 P) ((P_e P) : ℝ))) / (5 + yW) + 16 * ((P_A0 P) - srR (P_A0 P) ((P_e P) : ℝ)) / ((16 * (P_y P) + 1) * (16 * yW + 1))) * (τ / (P_b P))) / (P_D P) =
                (1 - βW) * ((((P_e P) : ℝ) - A0') / (P_D P)) +
                βW * ((((P_D P) + 1) * (1 - dRde (P_A0 P) ((P_e P) : ℝ) + min (5 * (P_v P) * (1 - r) / 12) (12 * (P_v P) ^ 3 * (1 - r))) - cW * dRdA (P_A0 P) ((P_e P) : ℝ)) / (P_D P)) -
                ((P_A0 P) * (1 - βW * (1 - dRdA (P_A0 P) ((P_e P) : ℝ))) / (5 + yW) + 16 * ((P_A0 P) - srR (P_A0 P) ((P_e P) : ℝ)) / ((16 * (P_y P) + 1) * (16 * yW + 1))) * (τ / (P_b P)) / (P_D P) := by ring
            rw [show ((P_D P) + 1) / (P_D P) = τ from hτ_eq.symm] at h6
            rw [← hdmuRaw] at h6
            rw [hceq]; rw [hsub_div] at h6
            nlinarith only [h6, he_gap, hβ_part, hgW_nn, hβW_nn, hβW_le1]
        have hbW_lo_le : toR bW_lo ≤ βW := by rw [hbW_lo_e]; exact (betaLo_le S hS toR htoR fdivLo hfdivLo betaLo hbetaLo) (le_trans hyL hyW_ge)
        have hbW_hi_ge : βW ≤ toR bW_hi := by rw [hbW_hi_e]; exact (le_betaHi S hS toR htoR fdivHi hfdivHi betaHi hbetaHi) hyW_nn hτb_top.2
        have hbW_lo_1 : toR bW_lo ≤ 1 := by rw [hbW_lo_e]; exact le_trans (betaLo_le S hS toR htoR fdivLo hfdivLo betaLo hbetaLo (y := toR yL) (le_refl _)) (beta_le_one ((toR_nonneg toR htoR) yL))
        have hbW_hi_1 : toR bW_hi ≤ 1 := by rw [hbW_hi_e]; exact (betaHi_le_one S hS toR htoR fdivHi hfdivHi betaHi hbetaHi) yW_hi
        have h1mb : ∀ bN : Nat, toR bN ≤ 1 →
            (1 - toR bN) * toR e_gap_hi + toR bN * toR R_L2 ≤
              toR (Nat.add (fmulHi (Nat.sub 65536 bN) e_gap_hi) (fmulHi bN R_L2)) := fun bN hb1 => by
          rw [(toR_add toR htoR)]
          have h1 : 1 - toR bN ≤ toR (Nat.sub 65536 bN) := by
            rw [(toR_sub_eq_max toR htoR), show toR 65536 = 1 by norm_num [htoR]]; exact le_max_right _ _
          have ha : (1 - toR bN) * toR e_gap_hi ≤ toR (fmulHi (Nat.sub 65536 bN) e_gap_hi) :=
            (fmulHi_s S hS toR htoR fmulHi hfmulHi) (by linarith only [hb1]) ((toR_nonneg toR htoR) e_gap_hi) h1 (le_refl _)
          have hb : toR bN * toR R_L2 ≤ toR (fmulHi bN R_L2) := (toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) bN R_L2
          linarith only [ha, hb]
        rw [(toR_nmax toR htoR nmax hnmax)]
        rcases le_total (toR R_L2) (toR e_gap_hi) with hle | hle
        · exact le_trans hmain_l2 (le_trans (by nlinarith only [hbW_lo_le, hle]) (le_trans (h1mb bW_lo hbW_lo_1) (le_max_left _ _)))
        · exact le_trans hmain_l2 (le_trans (by nlinarith only [hbW_hi_ge, hle]) (le_trans (h1mb bW_hi hbW_hi_1) (le_max_right _ _)))
  have hu2_dp1 : c = (P_d P) - 1 → 0 < dmuRaw P c → ∃ ep ∈ u2_pair.1, dmuD P c ≤ DmuEpEval (P_v P) ep := fun hceq hpos => by
    obtain ⟨hcan, hwRu2, hpRu2, hpRu2_lt, hpL_u2⟩ := hDp1_props hceq
    have hu2 := (computeU2_sound srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef om4_v hom4_v omdA4_v homdA4_v de4_v hde4_v dA4_v hdA4_v S hS toR htoR nmin hnmin nmax hnmax ngt hngt fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi betaLo hbetaLo betaHi hbetaHi c5Lo hc5Lo c5Hi hc5Hi VRow VRow_r0 VRow_r1 VRow_r2 VRow_r3 VRow_r4 VRow_r5 VRow_r6 VTable VTable_mk DmuEp DmuEp_mk H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hm P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_D hP_D P_dm1 hP_dm1 P_p hP_p P_w hP_w P_s hP_s P_y hP_y P_A0 hP_A0 P_v hP_v P_H0 hP_H0 P_q hP_q P_u hP_u VTableValid hVTableValid VTableTight hVTableTight DmuEpEval hDmuEpEval dmuRaw hdmuRaw dmuD hdmuD fDE hfDE fU2 hfU2 fU2P hfU2P mkDE hmkDE mkU2Ep hmkU2Ep computeU2 hcomputeU2) P hvt hvtT hva hvb (hceq ▸ hc_b) (hceq ▸ hc_e) hpRu2_lt hpL_u2 hwL hwRu2 hpL hpRu2 hyL hyR hqL hqR
    dsimp only at hu2
    have hu2_eq : u2_pair = computeU2 vL vR omL omdAL omdAR deL deR wL wR_u2 pL pR_u2 yL yR qL qR := by
      rw [hu2_pair_e, hcan]
    rw [hceq] at hpos ⊢
    obtain ⟨ep, hep_mem, hd_ep⟩ := hu2.2 hpos
    exact ⟨ep, by rw [hu2_eq]; exact hep_mem, hd_ep⟩
  refine ⟨hcan_imp, fun hcD => let h := hleD_all hcD; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, ?_, by rw [hep_tan_box_e]; exact htan_and_Usc.1, hu2_dp1⟩
  rw [hdmuD_hi_box_e]; simp only [(toR_nmin toR htoR nmin hnmin)]
  exact le_min hcap1 (le_min hcap_top (le_min hcap_e (le_min hl2_cap htan_and_Usc.2)))
end
section
include om4_v hom4_v S hS toR htoR nmin hnmin band hband ngt hngt fmulLo hfmulLo fmulHi hfmulHi fdivLo hfdivLo fdivHi hfdivHi T3Opt T3Opt_mk hT3Opt_inj H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_D hP_D P_dm1 hP_dm1 P_p hP_p P_w hP_w P_s hP_s P_y hP_y P_A0 hP_A0 P_v hP_v P_aD P_q hP_q P_u hP_u P_X0 fT3 hfT3 fT3B hfT3B mkT3 hmkT3 mkT3Opt hmkT3Opt
lemma mkT3Opt_sound (P : H4Prm)
    {oid t3 st t_top wL wR pL T2_c0 t2_c0_extra T2_c0_2 t2_c0_2 cad xL extra_lo aD_lo aD_hi Q_om Q_om2 : Nat}
    {dmuD_v T2 T3 : ℝ}
    (hwL : toR wL ≤ (P_w P)) (hwR : (P_w P) ≤ toR wR) (hpL : toR pL ≤ (P_p P))
    (hQ2 : toR Q_om / (1 + (P_w P)) ≤ toR Q_om2)
    (hT2c : toR T2_c0 / (1 + (P_w P)) ≤ toR T2_c0_2)
    (ht2e : toR t2_c0_extra / (1 + (P_w P)) ≤ toR t2_c0_2)
    (hdmu_nn : 0 ≤ dmuD_v) (ht_le : (1 - (P_p P)) * dmuD_v ≤ toR t_top)
    (hX0_ge : (P_aD P) + toR extra_lo ≤ (P_X0 P)) (hxL : toR xL ≤ (P_X0 P))
    (hT2_le : T2 ≤ toR T2_c0 * dmuD_v + toR t2_c0_extra + toR Q_om * om4_v (P_v P))
    (hT3_le : T3 ≤ toR t3 - toR st * (toR t_top - (1 - (P_p P)) * dmuD_v) - toR cad * ((P_X0 P) - toR xL))
    (hT3_plain : T3 ≤ toR t3 - toR cad * ((P_X0 P) - toR xL))
    {sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 : Nat}
    (hres : mkT3Opt oid t3 st t_top wL wR pL T2_c0 t2_c0_extra T2_c0_2 t2_c0_2 cad xL extra_lo aD_lo aD_hi = T3Opt_mk sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2) :
      (∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → (P_aD P) = (1 - θ) * toR aD_lo + θ * toR aD_hi →
        T2 + T3 ≤ toR qc1 + toR Q_om * om4_v (P_v P) + ((1 - θ) * (toR lp1 - toR ln1) + θ * (-toR hn1)) + toR sl1 * dmuD_v) ∧
      (∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → (P_aD P) = (1 - θ) * toR aD_lo + θ * toR aD_hi →
        (T2 + T3) / (1 + (P_w P)) ≤ toR qc2 + toR Q_om2 * om4_v (P_v P) + ((1 - θ) * (toR lp2 - toR ln2) + θ * (-toR hn2)) + toR sl2 * dmuD_v) := by
  rcases (P_basics H4Prm P_d P_m P_r1 P_r0 P_e P_hd P_hmd P_hr1 P_hr0 P_he P_hr1e P_hH4 P_b hP_b P_D hP_D P_dm1 hP_dm1 P_p hP_p P_w hP_w P_s hP_s P_y hP_y P_A0 hP_A0 P_v hP_v P_q hP_q P_u hP_u) P with ⟨hb3, hD0, _, hdm10, _, _, hv0, _, _, _, h1p, _, _, _⟩
  have hw0 : 0 < (P_w P) := by simp only [hP_w]; exact div_pos one_pos (by linarith only [hb3])
  have h1w : 0 < 1 + (P_w P) := by linarith only [hw0]
  have h1mp_nn : 0 ≤ 1 - (P_p P) := by rw [h1p]; exact div_nonneg (le_of_lt hD0) (le_of_lt hdm10)
  have h1pL_ge : 1 - (P_p P) ≤ toR (Nat.sub 65536 pL) := by
    rw [(toR_sub_eq_max toR htoR), show toR 65536 = 1 by norm_num [htoR]]; exact le_trans (by linarith only [hpL]) (le_max_right _ _)
  let GoalP : T3Opt → Prop := fun res =>
      res = T3Opt_mk sl1 qc1 sl2 qc2 hn1 ln1 lp1 hn2 ln2 lp2 →
        (∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → (P_aD P) = (1 - θ) * toR aD_lo + θ * toR aD_hi →
          T2 + T3 ≤ toR qc1 + toR Q_om * om4_v (P_v P) + ((1 - θ) * (toR lp1 - toR ln1) + θ * (-toR hn1)) + toR sl1 * dmuD_v) ∧
        (∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → (P_aD P) = (1 - θ) * toR aD_lo + θ * toR aD_hi →
          (T2 + T3) / (1 + (P_w P)) ≤ toR qc2 + toR Q_om2 * om4_v (P_v P) + ((1 - θ) * (toR lp2 - toR ln2) + θ * (-toR hn2)) + toR sl2 * dmuD_v)
  suffices h : GoalP (mkT3Opt oid t3 st t_top wL wR pL T2_c0 t2_c0_extra T2_c0_2 t2_c0_2 cad xL extra_lo aD_lo aD_hi) from h hres
  clear hres
  conv => arg 1; rw [hmkT3Opt]
  refine (fT3_elim T3Opt fT3 hfT3) _ _ fun t3_2 ht3_2_e => ?_
  refine (fT3_elim T3Opt fT3 hfT3) _ _ fun aD_hi_x haD_hi_x_e => ?_
  refine (fT3_elim T3Opt fT3 hfT3) _ _ fun aD_lo_x haD_lo_x_e => ?_
  refine (fT3B_elim T3Opt fT3B hfT3B) _ _ fun use_cad huse_cad_e => ?_
  refine (fT3_elim T3Opt fT3 hfT3) _ _ fun hn1 hhn1_e => ?_
  refine (fT3_elim T3Opt fT3 hfT3) _ _ fun ln1 hln1_e => ?_
  refine (fT3_elim T3Opt fT3 hfT3) _ _ fun lp1 hlp1_e => ?_
  refine (fT3_elim T3Opt fT3 hfT3) _ _ fun c2_lo hc2_lo_e => ?_
  refine (fT3_elim T3Opt fT3 hfT3) _ _ fun c2_hi hc2_hi_e => ?_
  refine (fT3_elim T3Opt fT3 hfT3) _ _ fun hn2 hhn2_e => ?_
  refine (fT3_elim T3Opt fT3 hfT3) _ _ fun ln2 hln2_e => ?_
  refine (fT3_elim T3Opt fT3 hfT3) _ _ fun lp2 hlp2_e => ?_
  have hcad_le : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → (P_aD P) = (1 - θ) * toR aD_lo + θ * toR aD_hi →
      (-toR cad * ((P_X0 P) - toR xL) ≤ (1 - θ) * (toR lp1 - toR ln1) + θ * (-toR hn1)) ∧
      ((-toR cad * ((P_X0 P) - toR xL)) / (1 + (P_w P)) ≤ (1 - θ) * (toR lp2 - toR ln2) + θ * (-toR hn2)) := fun θ hθ0 hθ1 haD_θ => by
    have hcad_step : -toR cad * ((P_X0 P) - toR xL) ≤ -toR cad * ((P_aD P) + toR extra_lo - toR xL) := by
      nlinarith only [hX0_ge, (toR_nonneg toR htoR) cad]
    cases huc : use_cad
    ·
      have hnonpos : -toR cad * ((P_X0 P) - toR xL) ≤ 0 := by
        nlinarith only [hxL, (toR_nonneg toR htoR) cad]
      have h0 : toR 0 = 0 := by norm_num [htoR]
      rw [hhn1_e, hln1_e, hlp1_e, hhn2_e, hln2_e, hlp2_e, huc, h0]
      exact ⟨by linarith only [hnonpos], by have := div_nonpos_of_nonpos_of_nonneg hnonpos (le_of_lt h1w); linarith only [this]⟩
    · have hhi_gt : xL < aD_hi_x := (ngt_gt ngt hngt) ((band_eq_true_c band hband) (huse_cad_e.symm.trans huc)).2
      have hhi_sub : toR (Nat.sub aD_hi_x xL) = toR aD_hi + toR extra_lo - toR xL := by
        rw [(toR_sub_eq toR htoR) (le_of_lt hhi_gt), haD_hi_x_e, (toR_add toR htoR)]
      have hhi1 : toR hn1 ≤ toR cad * (toR aD_hi + toR extra_lo - toR xL) := by
        rw [hhn1_e, huc, ← hhi_sub]; exact (toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) _ _
      have hlo1 : -toR cad * (toR aD_lo + toR extra_lo - toR xL) ≤ toR lp1 - toR ln1 := by
        rw [hlp1_e, hln1_e, huc]
        rcases le_total xL aD_lo_x with hle | hle
        · have hsub1 : toR (Nat.sub aD_lo_x xL) = toR aD_lo + toR extra_lo - toR xL := by rw [(toR_sub_eq toR htoR) hle, haD_lo_x_e, (toR_add toR htoR)]
          have h1 := (toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) cad (Nat.sub aD_lo_x xL)
          rw [hsub1] at h1; linarith only [h1, (toR_nonneg toR htoR) (fmulHi cad (Nat.sub xL aD_lo_x))]
        · have hsub2 : toR (Nat.sub xL aD_lo_x) = toR xL - (toR aD_lo + toR extra_lo) := by rw [(toR_sub_eq toR htoR) hle, haD_lo_x_e, (toR_add toR htoR)]
          have hsub0 : Nat.sub aD_lo_x xL = 0 := Nat.sub_eq_zero_of_le hle
          rw [hsub0, show fmulLo cad 0 = 0 by simp only [hfmulLo]; change (cad * 0) / S = 0; simp, show toR 0 = 0 by norm_num [htoR]]
          have h2 := (toR_le_fmulHi S hS toR htoR fmulHi hfmulHi) cad (Nat.sub xL aD_lo_x); rw [hsub2] at h2; linarith only [h2]
      have hc2L : toR c2_lo ≤ toR cad / (1 + (P_w P)) := by
        rw [hc2_lo_e, huc]
        exact (fdivLo_sound S hS toR htoR fdivLo hfdivLo) (le_refl _) h1w (by rw [(toR_add toR htoR), show toR 65536 = 1 by norm_num [htoR]]; linarith only [hwR])
      have hc2H : toR cad / (1 + (P_w P)) ≤ toR c2_hi := by
        rw [hc2_hi_e, huc]
        exact (fdivHi_sound S hS toR htoR fdivHi hfdivHi) ((toR_nonneg toR htoR) _) (le_refl _) (by rw [(toR_add toR htoR), show toR 65536 = 1 by norm_num [htoR]]; linarith only [hwL]) (by change 0 < 65536 + wL; omega)
      have hhi2 : toR hn2 ≤ (toR cad / (1 + (P_w P))) * (toR aD_hi + toR extra_lo - toR xL) := by
        rw [hhn2_e, huc]
        have := (fmulLo_sound S hS toR htoR fmulLo hfmulLo) hc2L (le_refl (toR (Nat.sub aD_hi_x xL))); rw [hhi_sub] at this; exact this
      have hlo2 : -(toR cad / (1 + (P_w P))) * (toR aD_lo + toR extra_lo - toR xL) ≤ toR lp2 - toR ln2 := by
        rw [hlp2_e, hln2_e, huc]
        rcases le_total xL aD_lo_x with hle | hle
        · have hsub1 : toR (Nat.sub aD_lo_x xL) = toR aD_lo + toR extra_lo - toR xL := by rw [(toR_sub_eq toR htoR) hle, haD_lo_x_e, (toR_add toR htoR)]
          have h1 := (fmulLo_sound S hS toR htoR fmulLo hfmulLo) hc2L (le_refl (toR (Nat.sub aD_lo_x xL)))
          rw [hsub1] at h1; linarith only [h1, (toR_nonneg toR htoR) (fmulHi c2_hi (Nat.sub xL aD_lo_x))]
        · have hsub2 : toR (Nat.sub xL aD_lo_x) = toR xL - (toR aD_lo + toR extra_lo) := by rw [(toR_sub_eq toR htoR) hle, haD_lo_x_e, (toR_add toR htoR)]
          have hsub0 : Nat.sub aD_lo_x xL = 0 := Nat.sub_eq_zero_of_le hle
          rw [hsub0, show fmulLo c2_lo 0 = 0 by simp only [hfmulLo]; change (c2_lo * 0) / S = 0; simp, show toR 0 = 0 by norm_num [htoR]]
          have h2 := (fmulHi_s S hS toR htoR fmulHi hfmulHi) (div_nonneg ((toR_nonneg toR htoR) cad) (le_of_lt h1w)) ((toR_nonneg toR htoR) (Nat.sub xL aD_lo_x)) hc2H (le_refl _)
          rw [hsub2] at h2; linarith only [h2]
      have hlin : (P_aD P) + toR extra_lo - toR xL =
          (1 - θ) * (toR aD_lo + toR extra_lo - toR xL) + θ * (toR aD_hi + toR extra_lo - toR xL) := by rw [haD_θ]; ring
      constructor
      · have hsplit1 : -toR cad * ((P_aD P) + toR extra_lo - toR xL) =
            (1 - θ) * (-toR cad * (toR aD_lo + toR extra_lo - toR xL)) + θ * (-toR cad * (toR aD_hi + toR extra_lo - toR xL)) := by
          rw [hlin]; ring
        nlinarith only [hcad_step, hsplit1, hhi1, hlo1, hθ0, hθ1]
      · have hdiv1 : (-toR cad * ((P_X0 P) - toR xL)) / (1 + (P_w P)) ≤ -(toR cad / (1 + (P_w P))) * ((P_aD P) + toR extra_lo - toR xL) := by
          have hdiv0 := div_le_div_of_nonneg_right hcad_step (le_of_lt h1w)
          linarith only [hdiv0, show (-toR cad * ((P_aD P) + toR extra_lo - toR xL)) / (1 + (P_w P)) = -(toR cad / (1 + (P_w P))) * ((P_aD P) + toR extra_lo - toR xL) by ring]
        have hsplit2 : -(toR cad / (1 + (P_w P))) * ((P_aD P) + toR extra_lo - toR xL) =
            (1 - θ) * (-(toR cad / (1 + (P_w P))) * (toR aD_lo + toR extra_lo - toR xL)) +
            θ * (-(toR cad / (1 + (P_w P))) * (toR aD_hi + toR extra_lo - toR xL)) := by rw [hlin]; ring
        nlinarith only [hdiv1, hsplit2, hhi2, hlo2, hθ0, hθ1]
  have ht3_2_ge : toR t3 / (1 + (P_w P)) ≤ toR t3_2 := by
    rw [ht3_2_e]
    exact (fdivHi_sound S hS toR htoR fdivHi hfdivHi) ((toR_nonneg toR htoR) _) (le_refl _) (by rw [(toR_add toR htoR), show toR 65536 = 1 by norm_num [htoR]]; linarith only [hwL]) (by change 0 < 65536 + wL; omega)
  have hom_nn : 0 ≤ om4_v (P_v P) := (om4_v_nonneg om4_v hom4_v) (le_of_lt hv0)
  cases oid with
  | zero =>
    change GoalP (mkT3 T2_c0 (Nat.add t3 t2_c0_extra) T2_c0_2 (Nat.add t3_2 t2_c0_2) hn1 ln1 lp1 hn2 ln2 lp2)
    rw [(mkT3_eq_c T3Opt T3Opt_mk fT3 hfT3 mkT3 hmkT3)]; intro hres'; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hT3Opt_inj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hres'
    constructor
    · intro θ hθ0 hθ1 haD_θ
      have hc1 := (hcad_le θ hθ0 hθ1 haD_θ).1
      rw [(toR_add toR htoR)]; linarith only [hT2_le, hT3_plain, hc1]
    · intro θ hθ0 hθ1 haD_θ
      have hc2 := (hcad_le θ hθ0 hθ1 haD_θ).2
      have hdiv2 := div_le_div_of_nonneg_right hT2_le (le_of_lt h1w)
      have hdiv3 := div_le_div_of_nonneg_right hT3_plain (le_of_lt h1w)
      rw [(toR_add toR htoR)]
      have hrew2 : (toR T2_c0 * dmuD_v + toR t2_c0_extra + toR Q_om * om4_v (P_v P)) / (1 + (P_w P)) =
          (toR T2_c0 / (1 + (P_w P))) * dmuD_v + toR t2_c0_extra / (1 + (P_w P)) + (toR Q_om / (1 + (P_w P))) * om4_v (P_v P) := by ring
      have hrew3 : (toR t3 - toR cad * ((P_X0 P) - toR xL)) / (1 + (P_w P)) = toR t3 / (1 + (P_w P)) + (-toR cad * ((P_X0 P) - toR xL)) / (1 + (P_w P)) := by ring
      have h1 := mul_le_mul_of_nonneg_right hT2c hdmu_nn
      have h2 := mul_le_mul_of_nonneg_right hQ2 hom_nn
      rw [add_div]; linarith only [hdiv2, hdiv3, hrew2, hrew3, h1, h2, ht2e, ht3_2_ge, hc2]
  | succ o' =>
    refine (fT3_elim T3Opt fT3 hfT3) _ _ fun frac hfrac_e => ?_
    refine (fT3_elim T3Opt fT3 hfT3) _ _ fun sstar hsstar_e => ?_
    refine (fT3_elim T3Opt fT3 hfT3) _ _ fun st_2 hst_2_e => ?_
    refine (fT3_elim T3Opt fT3 hfT3) _ _ fun ss2 hss2_e => ?_
    refine (fT3_elim T3Opt fT3 hfT3) _ _ fun v1 hv1_e => ?_
    refine (fT3_elim T3Opt fT3 hfT3) _ _ fun v2 hv2_e => ?_
    refine (fT3_elim T3Opt fT3 hfT3) _ _ fun sl1 hsl1_e => ?_
    refine (fT3_elim T3Opt fT3 hfT3) _ _ fun sl2 hsl2_e => ?_
    rw [(mkT3_eq_c T3Opt T3Opt_mk fT3 hfT3 mkT3 hmkT3)]; intro hres'; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hT3Opt_inj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hres'
    have hfrac_le8 : frac ≤ 8 := by
      rw [hfrac_e]; rcases o' with _ | _ | _ | _
      · exact (by decide : 8 ≤ 8)
      · exact (by decide : 6 ≤ 8)
      · exact (by decide : 4 ≤ 8)
      · exact (by decide : 2 ≤ 8)
    have hss_le_st : sstar ≤ st := by
      rw [hsstar_e]; change (st * frac) / 8 ≤ st; rw [Nat.div_le_iff_le_mul_add_pred (by norm_num)]
      have : st * frac ≤ st * 8 := Nat.mul_le_mul_left st hfrac_le8; omega
    have hmin_eq : nmin st sstar = sstar := by rw [(nmin_eq nmin hnmin)]; exact min_eq_right hss_le_st
    have hss_le : toR sstar ≤ toR st := (toR_mono toR htoR) hss_le_st
    have hss2_le : toR ss2 ≤ toR st / (1 + (P_w P)) := by
      rw [hss2_e, (toR_nmin toR htoR nmin hnmin), hst_2_e]
      exact le_trans (min_le_left _ _) ((fdivLo_sound S hS toR htoR fdivLo hfdivLo) (le_refl _) h1w (by rw [(toR_add toR htoR), show toR 65536 = 1 by norm_num [htoR]]; linarith only [hwR]))
    have hT3_tan1 : T3 + toR cad * ((P_X0 P) - toR xL) ≤ toR v1 + toR (fmulHi sstar (Nat.sub 65536 pL)) * dmuD_v := by
      have htan := T3_tangent_le (T3_top := toR t3) (T3 := T3 + toR cad * ((P_X0 P) - toR xL)) (by linarith only [hT3_le]) hss_le ht_le
      have hv1_ge : max 0 (toR t3 - toR sstar * toR t_top) ≤ toR v1 := by
        rw [hv1_e, hmin_eq, (toR_sub_eq_max toR htoR)]
        exact max_le (le_max_left _ _) (le_trans (by linarith only [(toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) sstar t_top]) (le_max_right _ _))
      have hsl : toR sstar * ((1 - (P_p P)) * dmuD_v) ≤ toR (fmulHi sstar (Nat.sub 65536 pL)) * dmuD_v := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((fmulHi_s S hS toR htoR fmulHi hfmulHi) ((toR_nonneg toR htoR) _) h1mp_nn (le_refl _) h1pL_ge) hdmu_nn
      linarith only [htan, hv1_ge, hsl]
    have hT3_tan2 : (T3 + toR cad * ((P_X0 P) - toR xL)) / (1 + (P_w P)) ≤ toR v2 + toR (fmulHi ss2 (Nat.sub 65536 pL)) * dmuD_v := by
      have hdiv3 : (T3 + toR cad * ((P_X0 P) - toR xL)) / (1 + (P_w P)) ≤ toR t3_2 - (toR st / (1 + (P_w P))) * (toR t_top - (1 - (P_p P)) * dmuD_v) := by
        have h1 := div_le_div_of_nonneg_right (show T3 + toR cad * ((P_X0 P) - toR xL) ≤ toR t3 - toR st * (toR t_top - (1 - (P_p P)) * dmuD_v) by linarith only [hT3_le]) (le_of_lt h1w)
        have hrew : (toR t3 - toR st * (toR t_top - (1 - (P_p P)) * dmuD_v)) / (1 + (P_w P)) =
            toR t3 / (1 + (P_w P)) - (toR st / (1 + (P_w P))) * (toR t_top - (1 - (P_p P)) * dmuD_v) := by ring
        linarith only [h1, hrew, ht3_2_ge]
      have htan := T3_tangent_le hdiv3 hss2_le ht_le
      have hv2_ge : max 0 (toR t3_2 - toR ss2 * toR t_top) ≤ toR v2 := by
        rw [hv2_e, (toR_sub_eq_max toR htoR)]
        exact max_le (le_max_left _ _) (le_trans (by linarith only [(toR_fmulLo_le S hS toR htoR fmulLo hfmulLo) ss2 t_top]) (le_max_right _ _))
      have hsl : toR ss2 * ((1 - (P_p P)) * dmuD_v) ≤ toR (fmulHi ss2 (Nat.sub 65536 pL)) * dmuD_v := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((fmulHi_s S hS toR htoR fmulHi hfmulHi) ((toR_nonneg toR htoR) _) h1mp_nn (le_refl _) h1pL_ge) hdmu_nn
      linarith only [htan, hv2_ge, hsl]
    constructor
    · intro θ hθ0 hθ1 haD_θ
      have hc1 := (hcad_le θ hθ0 hθ1 haD_θ).1
      rw [hsl1_e, (toR_add toR htoR), (toR_add toR htoR)]; linarith only [hT2_le, hT3_tan1, hc1]
    · intro θ hθ0 hθ1 haD_θ
      have hc2 := (hcad_le θ hθ0 hθ1 haD_θ).2
      have hdiv2 := div_le_div_of_nonneg_right hT2_le (le_of_lt h1w)
      have hrew2 : (toR T2_c0 * dmuD_v + toR t2_c0_extra + toR Q_om * om4_v (P_v P)) / (1 + (P_w P)) =
          (toR T2_c0 / (1 + (P_w P))) * dmuD_v + toR t2_c0_extra / (1 + (P_w P)) + (toR Q_om / (1 + (P_w P))) * om4_v (P_v P) := by ring
      have h1 := mul_le_mul_of_nonneg_right hT2c hdmu_nn
      have h2 := mul_le_mul_of_nonneg_right hQ2 hom_nn
      rw [hsl2_e, (toR_add toR htoR), (toR_add toR htoR), add_div]
      have hsplit : T3 / (1 + (P_w P)) = (T3 + toR cad * ((P_X0 P) - toR xL)) / (1 + (P_w P)) + (-toR cad * ((P_X0 P) - toR xL)) / (1 + (P_w P)) := by ring
      linarith only [hdiv2, hrew2, h1, h2, ht2e, hT3_tan2, hc2, hsplit]
end
end SoundS2
end OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1
