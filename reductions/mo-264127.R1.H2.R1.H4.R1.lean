import OMAReductions.R_mo_264127_R1_H2_R1
import Mathlib

namespace OMA.R_mo_264127_R1_H2_R1_H4_R1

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
  5 * r0 ≤ (5 + y) * e → xV m (th m r1 r0 e) / ↑(d - 1) ≤ 1 / 1024 →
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
  5 * r0 ≤ (5 + y) * e → 1 / 1024 < xV m (th m r1 r0 e) / ↑(d - 1) →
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

theorem main : H1 → H2 → OMA.R_mo_264127_R1_H2_R1.H4 := by
  intro h1 h2 d m r1 r0 e hd hm hmd hr1 hr0 he hr1e srH th xV y h5
  rcases le_or_gt (xV m (th m r1 r0 e) / ↑(d - 1)) (1 / 1024 : ℝ) with hX | hX
  · exact h1 d m r1 r0 e hd hm hmd hr1 hr0 he hr1e h5 hX
  · exact h2 d m r1 r0 e hd hm hmd hr1 hr0 he hr1e h5 hX

section Analytic
variable (srR : ℝ → ℝ → ℝ) (hsrR : ∀ A e, srR A e = if A + e = 0 then 0 else A * e * (A ^ 2 + 3 * A * e + e ^ 2) / (A + e) ^ 3)
variable (dRdA : ℝ → ℝ → ℝ) (hdRdA : ∀ A e, dRdA A e = e ^ 3 * (4 * A + e) / (A + e) ^ 4)
variable (dRde : ℝ → ℝ → ℝ) (hdRde : ∀ A e, dRde A e = A ^ 3 * (4 * e + A) / (A + e) ^ 4)
variable (srHY : ℝ → ℝ → ℝ → ℝ) (hsrHY : ∀ ys a0 ae, srHY ys a0 ae = let A := 5 * a0 / (5 + ys); let β := 16 * ys / (16 * ys + 1); (1 - β) * min A ae + β * srR A ae)
variable (srHDef : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (hsrHDef : ∀ d k a1 a0 ae, srHDef d k a1 a0 ae = if a1 ≤ d - k then min (a0 : ℝ) ae else let ys := ((a1 : ℝ) - ↑(d - k)) / (↑(d - 2) * ↑(d - k)); let A := 5 * (a0 : ℝ) / (5 + ys); let β := 16 * ys / (16 * ys + 1); (1 - β) * min A ae + β * srR A ae)
variable (thDef : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (hthDef : ∀ d k a1 a0 ae, thDef d k a1 a0 ae = if k ≤ d - 2 then (((a1 : ℝ) + srHDef d k a1 a0 ae) / ↑(d - k) - k) / ↑(d - 1 - k) else 0)
variable (xVDef : ℕ → ℕ → ℝ → ℝ) (hxVDef : ∀ d k θ, xVDef d k θ = (k : ℝ) + θ * ((d : ℝ) - 1 - k))
variable (cwY : ℝ → ℝ → ℝ → ℝ) (hcwY : ∀ z A0 e, cwY z A0 e = let c := 5 / (5 + z); let β := 16 * z / (16 * z + 1); (1 - c) + β * (c * (1 - dRdA A0 e) + dRde A0 e))
variable (ValidAlpha : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → Prop) (hValidAlpha : ∀ d m r1 r0 e α, ValidAlpha d m r1 r0 e α ↔ 0 ≤ α ∧ ∀ (a du w : Fin (d - m) → ℕ), (∑ r, a r = r1) → (∑ r, w r = e) → (∀ r, a r + du r + w r ≤ d - 1 ∧ du r ≤ d - m - 1 ∧ r1 - a r + du r + (e - w r) ≤ (d - 1) * (d - m - 1)) → -α ≤ ∑ r, (a r : ℝ) * (thDef d m r1 r0 e - thDef d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r)))
variable (om4_v : ℝ → ℝ) (hom4_v : ∀ v, om4_v v = v ^ 2 * (v + 2) / (v + 1) ^ 3)
variable (omdA4_v : ℝ → ℝ) (homdA4_v : ∀ v, omdA4_v v = v ^ 2 * (v ^ 2 + 4 * v + 6) / (v + 1) ^ 4)
variable (de4_v : ℝ → ℝ) (hde4_v : ∀ v, de4_v v = v ^ 3 * (v + 4) / (v + 1) ^ 4)
variable (dA4_v : ℝ → ℝ) (hdA4_v : ∀ v, dA4_v v = (4 * v + 1) / (v + 1) ^ 4)
variable (hFun : ℝ → ℝ) (hhFun : ∀ x, hFun x = Real.log (1 / x) / (1 - x))
variable (Phi0 : ℝ → ℝ) (hPhi0 : ∀ x, Phi0 x = 1 / (1 - x) - x * Real.log (1 / x) / (1 - x) ^ 2)
variable (FExp : ℝ → ℝ) (hFExp : ∀ y, FExp y = hFun (Real.exp (-y)))
variable (fExp : ℝ → ℝ) (hfExp : ∀ y, fExp y = Phi0 (Real.exp (-y)))

section
include srR hsrR dRdA hdRdA dRde hdRde
lemma euler_srR {A e : ℝ} (hpos : 0< A+e) :
 A*dRdA A e+e*dRde A e=srR A e := by
 simp only [hdRdA, hdRde, hsrR];rw [if_neg (ne_of_gt hpos)];have hne : A+e ≠ 0 := ne_of_gt hpos;field_simp [hne];ring
end

section
include dRdA hdRdA
lemma dRdA_le_one {A e : ℝ} (hA : 0≤ A) (he : 0≤ e) (hpos : 0< A+e) :
 dRdA A e≤ 1 := by
 simp only [hdRdA];rw [div_le_one (pow_pos hpos 4)];have hid : (A+e) ^ 4 - e ^ 3*(4*A+e)=A ^ 2*(A ^ 2+4*A*e+6*e ^ 2) := by ring
 have hnn : 0≤ A ^ 2*(A ^ 2+4*A*e+6*e ^ 2) := by positivity
 linarith
end

section
include srR hsrR
lemma srR_le_min' {A e : ℝ} (hA : 0≤ A) (he : 0≤ e) : srR A e≤ min A e := by
 simp only [hsrR];split_ifs with h
 · exact le_min hA he
 · have hpos : 0< A+e := lt_of_le_of_ne (add_nonneg hA he) (Ne.symm h)
   have hpow : 0< (A+e) ^ 3 := pow_pos hpos 3;refine le_min ?_ ?_
   · rw [div_le_iff₀ hpow]
     have hid : A*(A+e) ^ 3 - A*e*(A ^ 2+3*A*e+e ^ 2)=A ^ 3*(A+2*e) := by ring
     have hnn : 0≤ A ^ 3*(A+2*e) := by positivity
     linarith
   · rw [div_le_iff₀ hpow]
     have hid : e*(A+e) ^ 3 - A*e*(A ^ 2+3*A*e+e ^ 2)=e ^ 3*(e+2*A) := by ring
     have hnn : 0≤ e ^ 3*(e+2*A) := by positivity
     linarith
end

section
include srR hsrR
lemma srR_mono_left' {A₁ A₂ e : ℝ} (hA1 : 0≤ A₁) (hA : A₁≤ A₂) (he : 0≤ e) :
 srR A₁ e≤ srR A₂ e := by
 by_cases he0 : e=0
 · subst he0;simp only [hsrR];split_ifs <;> simp
 have z0 : 0< e := lt_of_le_of_ne he (Ne.symm he0);have hp1 : 0< A₁+e := by linarith
 have hp2 : 0< A₂+e := by linarith
 simp only [hsrR];rw [if_neg (ne_of_gt hp1),if_neg (ne_of_gt hp2)];rw [div_le_div_iff₀ (pow_pos hp1 3) (pow_pos hp2 3)];set δ : ℝ := A₂ - A₁;have hδ : 0≤ δ := sub_nonneg.mpr hA;have hA2 : A₂=A₁+δ := by dsimp only [δ];ring
 have z1 : A₂*e*(A₂ ^ 2+3*A₂*e+e ^ 2)*(A₁+e) ^ 3 - A₁*e*(A₁ ^ 2+3*A₁*e+e ^ 2)*(A₂+e) ^ 3=e ^ 3*δ*((4*A₁+e)*(A₁+e) ^ 2+(2*A₁+e)*(3*(A₁+e)*δ+δ ^ 2)) := by
  rw [hA2];ring
 have hnn : 0≤ e ^ 3*δ*((4*A₁+e)*(A₁+e) ^ 2+(2*A₁+e)*(3*(A₁+e)*δ+δ ^ 2)) := by
  positivity
 linarith
end

section
include srR hsrR
lemma A_sub_srR_mono_left {A₁ A₂ e : ℝ} (hA1 : 0≤ A₁) (hA : A₁≤ A₂) (he : 0≤ e) :
 A₁ - srR A₁ e≤ A₂ - srR A₂ e := by
 by_cases he0 : e=0
 · subst he0;simp only [hsrR];split_ifs <;> simp [hA]
 have z0 : 0< e := lt_of_le_of_ne he (Ne.symm he0);have hp1 : 0< A₁+e := by linarith
 have hp2 : 0< A₂+e := by linarith
 have hrew : ∀ A : ℝ,0< A+e→ A - srR A e=A ^ 3*(A+2*e) / (A+e) ^ 3 := by
  intro A hp;simp only [hsrR];rw [if_neg (ne_of_gt hp)];field_simp [ne_of_gt hp];ring
 rw [hrew A₁ hp1,hrew A₂ hp2,div_le_div_iff₀ (pow_pos hp1 3) (pow_pos hp2 3)];set δ : ℝ := A₂ - A₁;have hδ : 0≤ δ := sub_nonneg.mpr hA;have hA2 : A₂=A₁+δ := by dsimp only [δ];ring
 have hid2 : A₂ ^ 3*(A₂+2*e)*(A₁+e) ^ 3 - A₁ ^ 3*(A₁+2*e)*(A₂+e) ^ 3=A₁*δ ^ 2*e ^ 4*6+A₁*δ ^ 3*e ^ 3*10+A₁*δ ^ 4*e ^ 2*3+A₁ ^ 2*δ*e ^ 4*6+A₁ ^ 2*δ ^ 2*e ^ 3*24+A₁ ^ 2*δ ^ 3*e ^ 2*18+A₁ ^ 2*δ ^ 4*e*3+A₁ ^ 3*δ*e ^ 3*16+A₁ ^ 3*δ ^ 2*e ^ 2*30+A₁ ^ 3*δ ^ 3*e*12+A₁ ^ 3*δ ^ 4+A₁ ^ 4*δ*e ^ 2*15+A₁ ^ 4*δ ^ 2*e*15+A₁ ^ 4*δ ^ 3*3+A₁ ^ 5*δ*e*6+A₁ ^ 5*δ ^ 2*3+A₁ ^ 6*δ+δ ^ 3*e ^ 4*2+δ ^ 4*e ^ 3 := by
  rw [hA2];ring
 have hnn : 0≤ A₁*δ ^ 2*e ^ 4*6+A₁*δ ^ 3*e ^ 3*10+A₁*δ ^ 4*e ^ 2*3+A₁ ^ 2*δ*e ^ 4*6+A₁ ^ 2*δ ^ 2*e ^ 3*24+A₁ ^ 2*δ ^ 3*e ^ 2*18+A₁ ^ 2*δ ^ 4*e*3+A₁ ^ 3*δ*e ^ 3*16+A₁ ^ 3*δ ^ 2*e ^ 2*30+A₁ ^ 3*δ ^ 3*e*12+A₁ ^ 3*δ ^ 4+A₁ ^ 4*δ*e ^ 2*15+A₁ ^ 4*δ ^ 2*e*15+A₁ ^ 4*δ ^ 3*3+A₁ ^ 5*δ*e*6+A₁ ^ 5*δ ^ 2*3+A₁ ^ 6*δ+δ ^ 3*e ^ 4*2+δ ^ 4*e ^ 3 := by
  positivity
 linarith
end

section
include srR hsrR dRdA hdRdA dRde hdRde
lemma srR_concave {A e A' e' : ℝ} (hA : 0< A) (he : 0< e)
 (hA' : 0≤ A') (he' : 0≤ e') :
 srR A' e'≤ A'*dRdA A e+e'*dRde A e := by
 have hpos : 0< A+e := by linarith
 simp only [hsrR, hdRdA, hdRde];split_ifs with h0
 · positivity
 · have hpos' : 0< A'+e' := lt_of_le_of_ne (add_nonneg hA' he') (Ne.symm h0)
   rw [← sub_nonneg];have hrew : A'*(e ^ 3*(4*A+e) / (A+e) ^ 4)+e'*(A ^ 3*(4*e+A) / (A+e) ^ 4) - A'*e'*(A' ^ 2+3*A'*e'+e' ^ 2) / (A'+e') ^ 3=(A*e' - A'*e) ^ 2*(2*A ^ 2*A'*e'+A ^ 2*e' ^ 2+4*A*A' ^ 2*e+10*A*A'*e*e'+4*A*e*e' ^ 2+A' ^ 2*e ^ 2+2*A'*e ^ 2*e') / ((A+e) ^ 4*(A'+e') ^ 3) := by
    field_simp [ne_of_gt hpos,ne_of_gt hpos']
    ring
   rw [hrew];positivity
end

section
include srR hsrR dRdA hdRdA dRde hdRde
lemma srR_sub_le_tangent {A e A' e' : ℝ} (hA : 0< A) (he : 0< e)
 (hA' : 0≤ A') (he' : 0≤ e') :
 srR A' e' - srR A e≤ (A' - A)*dRdA A e+(e' - e)*dRde A e := by
 have h1 := (srR_concave srR hsrR dRdA hdRdA dRde hdRde) hA he hA' he';have h2 := (euler_srR srR hsrR dRdA hdRdA dRde hdRde) (by linarith : 0< A+e);linarith
end

section
include dRdA hdRdA
lemma dRdA_anti_A {A₁ A₂ e : ℝ} (hA1 : 0< A₁) (hA : A₁≤ A₂) (he : 0< e) :
 dRdA A₂ e≤ dRdA A₁ e := by
 simp only [hdRdA];have hp1 : 0< A₁+e := by linarith
 have hp2 : 0< A₂+e := by linarith
 rw [div_le_div_iff₀ (pow_pos hp2 4) (pow_pos hp1 4)];set δ : ℝ := A₂ - A₁;have hδ : 0≤ δ := sub_nonneg.mpr hA;have hA2 : A₂=A₁+δ := by dsimp only [δ];ring
 have hid : e ^ 3*(4*A₁+e)*(A₂+e) ^ 4 - e ^ 3*(4*A₂+e)*(A₁+e) ^ 4=e ^ 3*δ*(12*A₁*(A₁+e) ^ 3+(4*A₁+e)*(6*(A₁+e) ^ 2*δ+4*(A₁+e)*δ ^ 2+δ ^ 3)) := by
  rw [hA2];ring
 have hnn : 0≤ e ^ 3*δ*(12*A₁*(A₁+e) ^ 3+(4*A₁+e)*(6*(A₁+e) ^ 2*δ+4*(A₁+e)*δ ^ 2+δ ^ 3)) := by
  positivity
 linarith
end

section
include dRde hdRde
lemma dRde_mono_A {A₁ A₂ e : ℝ} (hA1 : 0< A₁) (hA : A₁≤ A₂) (he : 0< e) :
 dRde A₁ e≤ dRde A₂ e := by
 simp only [hdRde];have hp1 : 0< A₁+e := by linarith
 have hp2 : 0< A₂+e := by linarith
 rw [div_le_div_iff₀ (pow_pos hp1 4) (pow_pos hp2 4)];set δ : ℝ := A₂ - A₁;have hδ : 0≤ δ := sub_nonneg.mpr hA;have hA2 : A₂=A₁+δ := by dsimp only [δ];ring
 have hid : A₂ ^ 3*(4*e+A₂)*(A₁+e) ^ 4 - A₁ ^ 3*(4*e+A₁)*(A₂+e) ^ 4=12*A₁*δ ^ 2*e ^ 5+20*A₁*δ ^ 3*e ^ 4+4*A₁*δ ^ 4*e ^ 3+12*A₁ ^ 2*δ*e ^ 5+54*A₁ ^ 2*δ ^ 2*e ^ 4+40*A₁ ^ 2*δ ^ 3*e ^ 3+6*A₁ ^ 2*δ ^ 4*e ^ 2+36*A₁ ^ 3*δ*e ^ 4+72*A₁ ^ 3*δ ^ 2*e ^ 3+24*A₁ ^ 3*δ ^ 3*e ^ 2+36*A₁ ^ 4*δ*e ^ 3+30*A₁ ^ 4*δ ^ 2*e ^ 2+12*A₁ ^ 5*δ*e ^ 2+4*δ ^ 3*e ^ 5+δ ^ 4*e ^ 4 := by
  rw [hA2];ring
 have hnn : 0≤ 12*A₁*δ ^ 2*e ^ 5+20*A₁*δ ^ 3*e ^ 4+4*A₁*δ ^ 4*e ^ 3+12*A₁ ^ 2*δ*e ^ 5+54*A₁ ^ 2*δ ^ 2*e ^ 4+40*A₁ ^ 2*δ ^ 3*e ^ 3+6*A₁ ^ 2*δ ^ 4*e ^ 2+36*A₁ ^ 3*δ*e ^ 4+72*A₁ ^ 3*δ ^ 2*e ^ 3+24*A₁ ^ 3*δ ^ 3*e ^ 2+36*A₁ ^ 4*δ*e ^ 3+30*A₁ ^ 4*δ ^ 2*e ^ 2+12*A₁ ^ 5*δ*e ^ 2+4*δ ^ 3*e ^ 5+δ ^ 4*e ^ 4 := by
  positivity
 linarith
end

section
include srR hsrR srHY hsrHY
lemma srHY_antitone {y₁ y₂ a0 ae : ℝ} (hy1 : 0≤ y₁) (hy : y₁≤ y₂)
 (ha0 : 0≤ a0) (hae : 0≤ ae) :
 srHY y₂ a0 ae≤ srHY y₁ a0 ae := by
 simp only [hsrHY];set A₁ := 5*a0 / (5+y₁);set A₂ := 5*a0 / (5+y₂);set β₁ := 16*y₁ / (16*y₁+1);set β₂ := 16*y₂ / (16*y₂+1);have z0 : 0≤ A₂ := by dsimp only [A₂];exact div_nonneg (by linarith) (by linarith)
 have z1 : A₂≤ A₁ := by
  dsimp only [A₁,A₂];exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
 have hβ1_nn : 0≤ β₁ := by dsimp only [β₁];exact div_nonneg (by linarith) (by linarith)
 have hβ1_le1 : β₁≤ 1 := by
  dsimp only [β₁];rw [div_le_one (by linarith)];linarith
 have hβ2_nn : 0≤ β₂ := by dsimp only [β₂];exact div_nonneg (by linarith) (by linarith)
 have hβ2_le1 : β₂≤ 1 := by
  dsimp only [β₂];rw [div_le_one (by linarith)];linarith
 have hβ_le : β₁≤ β₂ := by
  dsimp only [β₁,β₂];rw [div_le_div_iff₀ (by linarith) (by linarith)];nlinarith
 have z2 : min A₂ ae≤ min A₁ ae := min_le_min_right ae z1;have z3 : srR A₂ ae≤ srR A₁ ae := (srR_mono_left' srR hsrR) z0 z1 hae;have z4 : srR A₂ ae≤ min A₂ ae := (srR_le_min' srR hsrR) z0 hae;have z5 : (1 - β₂)*min A₂ ae+β₂*srR A₂ ae≤ (1 - β₁)*min A₂ ae+β₁*srR A₂ ae := by
  nlinarith
 have z6 : (1 - β₁)*min A₂ ae+β₁*srR A₂ ae≤ (1 - β₁)*min A₁ ae+β₁*srR A₁ ae := by
  nlinarith
 exact le_trans z5 z6
end

section
include srR srHY hsrHY srHDef hsrHDef
lemma srHDef_eq_srHY {d k a1 a0 ae : ℕ} (hd3 : 3≤ d) (hk : k< d) :
 srHDef d k a1 a0 ae=srHY (max 0 (((a1 : ℝ) - ↑(d - k)) / (↑(d - 2)*↑(d - k)))) (a0 : ℝ) (ae : ℝ) := by
 simp only [hsrHDef, hsrHY];split_ifs with h1
 · have hden : 0< ((d - 2 : ℕ) : ℝ)*((d - k : ℕ) : ℝ) := mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
   have hnum : (a1 : ℝ) - ((d - k : ℕ) : ℝ)≤ 0 := by
    have : (a1 : ℝ)≤ ((d - k : ℕ) : ℝ) := Nat.cast_le.mpr h1;linarith
   have hmax : max 0 (((a1 : ℝ) - ((d - k : ℕ) : ℝ)) / (((d - 2 : ℕ) : ℝ)*((d - k : ℕ) : ℝ)))=0 := max_eq_left (div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hden));rw [hmax];norm_num
 · have hden : 0< ((d - 2 : ℕ) : ℝ)*((d - k : ℕ) : ℝ) := mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
   have hnum : 0≤ (a1 : ℝ) - ((d - k : ℕ) : ℝ) := by
    have : ((d - k : ℕ) : ℝ)< (a1 : ℝ) := Nat.cast_lt.mpr (by omega);linarith
   have hmax : max 0 (((a1 : ℝ) - ((d - k : ℕ) : ℝ)) / (((d - 2 : ℕ) : ℝ)*((d - k : ℕ) : ℝ)))=((a1 : ℝ) - ((d - k : ℕ) : ℝ)) / (((d - 2 : ℕ) : ℝ)*((d - k : ℕ) : ℝ)) := max_eq_right (div_nonneg hnum (le_of_lt hden));rw [hmax]
end

section
include dRdA hdRdA dRde hdRde cwY hcwY
lemma cwY_nonneg {z A0 e : ℝ} (hz : 0≤ z) (hA0 : 0< A0) (he : 0< e) :
 0≤ cwY z A0 e := by
 simp only [hcwY];have z0 : 5 / (5+z)≤ 1 := by rw [div_le_one (by linarith)];linarith
 have z1 : 0≤ 5 / (5+z) := by positivity
 have hβ_nn : 0≤ 16*z / (16*z+1) := by positivity
 have z2 : dRdA A0 e≤ 1 := (dRdA_le_one dRdA hdRdA) (le_of_lt hA0) (le_of_lt he) (by linarith);have z3 : 0≤ dRde A0 e := by simp only [hdRde];positivity
 nlinarith [mul_nonneg z1 (sub_nonneg.mpr z2)]
end

section
include dRdA hdRdA dRde hdRde cwY hcwY
lemma cwY_mono {y₁ y₂ A0 e : ℝ} (hy1 : 0≤ y₁) (hy : y₁≤ y₂)
 (hA0 : 0< A0) (he : 0< e) :
 cwY y₁ A0 e≤ cwY y₂ A0 e := by
 simp only [hcwY];set u := 1 - dRdA A0 e;set v := dRde A0 e;have hu0 : 0≤ u := sub_nonneg.mpr ((dRdA_le_one dRdA hdRdA) (le_of_lt hA0) (le_of_lt he) (by linarith));have hu1 : u≤ 1 := by
  dsimp only [u];have hdA0 : 0≤ dRdA A0 e := by simp only [hdRdA];positivity
  linarith
 have hv0 : 0≤ v := by unfold v; simp only [hdRde];positivity
 set c₁ := 5 / (5+y₁);set c₂ := 5 / (5+y₂);set β₁ := 16*y₁ / (16*y₁+1);set β₂ := 16*y₂ / (16*y₂+1);have z0 : 0≤ c₂ := div_nonneg (by norm_num) (by linarith);have z1 : c₂≤ c₁ := div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith);have hβ1_le1 : β₁≤ 1 := by dsimp only [β₁];rw [div_le_one (by linarith)];linarith
 have hβ2_le1 : β₂≤ 1 := by dsimp only [β₂];rw [div_le_one (by linarith)];linarith
 have hβ_le : β₁≤ β₂ := by
  dsimp only [β₁,β₂];rw [div_le_div_iff₀ (by linarith) (by linarith)];nlinarith
 have h1 : 1 - β₂*u≤ 1 - β₁*u := by nlinarith
 have h2 : 0≤ 1 - β₂*u := by nlinarith
 have z2 : c₂*(1 - β₂*u)≤ c₁*(1 - β₁*u) := mul_le_mul z1 h1 h2 (by dsimp only [c₁];positivity);have hid1 : 1 - c₁+β₁*(c₁*u+v)=1 - c₁*(1 - β₁*u)+β₁*v := by ring
 have hid2 : 1 - c₂+β₂*(c₂*u+v)=1 - c₂*(1 - β₂*u)+β₂*v := by ring
 rw [hid1,hid2];nlinarith
end

section
include srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY cwY hcwY
lemma srHY_w_step_H4 {y y_eff r0 e w : ℝ}
 (hy0 : 0≤ y_eff) (hye : y_eff≤ y) (hr0 : 0< r0) (he : 0< e) (hw0 : 0≤ w) (hwe : w≤ e) :
 srHY y_eff (r0+w) (e - w) - srHY y_eff r0 e - w≤ -cwY y_eff (5*r0 / (5+y)) e*w := by
 have z0 : 0≤ y := le_trans hy0 hye;set A0 := 5*r0 / (5+y);set A_eff := 5*r0 / (5+y_eff);set c_eff := 5 / (5+y_eff);set β_eff := 16*y_eff / (16*y_eff+1);have z1 : 0< A0 := by dsimp only [A0];positivity
 have z2 : A0≤ A_eff := div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith);have z3 : 0< A_eff := lt_of_lt_of_le z1 z2;have z4 : 0≤ c_eff := by dsimp only [c_eff];positivity
 have hβ_nn : 0≤ β_eff := by dsimp only [β_eff];positivity
 have hβ_le1 : β_eff≤ 1 := by dsimp only [β_eff];rw [div_le_one (by linarith)];linarith
 have z5 : 5*(r0+w) / (5+y_eff)=A_eff+c_eff*w := by
  dsimp only [A_eff,c_eff];ring
 have z6 : min (A_eff+c_eff*w) (e - w) - min A_eff e≤ c_eff*w := by
  rcases le_total A_eff e with hAe | hAe
  · rw [min_eq_left hAe];linarith [min_le_left (A_eff+c_eff*w) (e - w)]
  · rw [min_eq_right hAe]
    have h1 : min (A_eff+c_eff*w) (e - w)≤ e - w := min_le_right _ _;nlinarith
 have z7 : srR (A_eff+c_eff*w) (e - w) - srR A_eff e≤ (c_eff*dRdA A0 e - dRde A0 e)*w := by
  have ht := srR_sub_le_tangent srR hsrR dRdA hdRdA dRde hdRde (A' := A_eff+c_eff*w) (e' := e - w)
   z3 he (by positivity) (by linarith)
  have h1 : dRdA A_eff e≤ dRdA A0 e := (dRdA_anti_A dRdA hdRdA) z1 z2 he;have h2 : dRde A0 e≤ dRde A_eff e := (dRde_mono_A dRde hdRde) z1 z2 he;have hsub : (A_eff+c_eff*w - A_eff)*dRdA A_eff e+(e - w - e)*dRde A_eff e=(c_eff*dRdA A_eff e - dRde A_eff e)*w := by ring
  rw [hsub] at ht;have z8 : c_eff*dRdA A_eff e - dRde A_eff e≤ c_eff*dRdA A0 e - dRde A0 e := by nlinarith
  exact le_trans ht (mul_le_mul_of_nonneg_right z8 hw0)
 have z9 : srHY y_eff (r0+w) (e - w) - srHY y_eff r0 e - w=(1 - β_eff)*(min (A_eff+c_eff*w) (e - w) - min A_eff e - w)+β_eff*(srR (A_eff+c_eff*w) (e - w) - srR A_eff e - w) := by
  simp only [hsrHY];rw [z5];ring
 rw [z9];have z10 : (1 - β_eff)*(min (A_eff+c_eff*w) (e - w) - min A_eff e - w)+β_eff*(srR (A_eff+c_eff*w) (e - w) - srR A_eff e - w)≤ (1 - β_eff)*(c_eff*w - w)+β_eff*((c_eff*dRdA A0 e - dRde A0 e)*w - w) := by
  nlinarith
 have hid : (1 - β_eff)*(c_eff*w - w)+β_eff*((c_eff*dRdA A0 e - dRde A0 e)*w - w)=-cwY y_eff A0 e*w := by
  simp only [hcwY];dsimp only [c_eff,β_eff];ring
 linarith
end

section
include srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY
lemma srHY_lip_y_H4 {y_lo y_eff y r0 e : ℝ}
 (hlo0 : 0≤ y_lo) (hlo_eff : y_lo≤ y_eff) (heff_y : y_eff≤ y)
 (hr0 : 0< r0) (he : 0< e) (hH4 : 5*r0≤ (5+y)*e) :
 let A0 := 5*r0 / (5+y)
 let β_lo := 16*y_lo / (16*y_lo+1)
 let L_y := A0*(1 - β_lo*(1 - dRdA A0 e)) / (5+y_lo)+16*(A0 - srR A0 e) / ((16*y+1)*(16*y_lo+1))
 srHY y_eff r0 e - srHY y r0 e≤ L_y*(y - y_eff) := by
 intro A0 β_lo L_y;have z0 : 0≤ y := le_trans hlo0 (le_trans hlo_eff heff_y);have z1 : 0≤ y_eff := le_trans hlo0 hlo_eff;have z2 : 0< A0 := by dsimp only [A0];positivity
 have z3 : A0≤ e := by dsimp only [A0];rw [div_le_iff₀ (by linarith)];linarith
 set A_eff := 5*r0 / (5+y_eff);set β0 := 16*y / (16*y+1);set β_eff := 16*y_eff / (16*y_eff+1);have z4 : A0≤ A_eff := div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith);have z5 : 0≤ A_eff := le_trans (le_of_lt z2) z4;have hβ_eff_nn : 0≤ β_eff := by dsimp only [β_eff];positivity
 have hβ_eff_le1 : β_eff≤ 1 := by dsimp only [β_eff];rw [div_le_one (by linarith)];linarith
 have hβ_lo_le : β_lo≤ β_eff := by
  dsimp only [β_lo,β_eff];rw [div_le_div_iff₀ (by linarith) (by linarith)];nlinarith
 have z6 : min A0 e=A0 := min_eq_left z3;have z7 : srHY y_eff r0 e - srHY y r0 e=(1 - β_eff)*(min A_eff e - A0)+β_eff*(srR A_eff e - srR A0 e)+(β0 - β_eff)*(A0 - srR A0 e) := by
  simp only [hsrHY];rw [z6];ring
 rw [z7];have z8 : min A_eff e - A0≤ A_eff - A0 := by linarith [min_le_left A_eff e]
 have z9 : srR A_eff e - srR A0 e≤ (A_eff - A0)*dRdA A0 e := by
  have ht := srR_sub_le_tangent srR hsrR dRdA hdRdA dRde hdRde (A' := A_eff) (e' := e) z2 he z5 (le_of_lt he);linarith
 have z10 : A_eff - A0=A0*(y - y_eff) / (5+y_eff) := by
  dsimp only [A_eff,A0];field_simp [ne_of_gt (by linarith : 0< 5+y),ne_of_gt (by linarith : 0< 5+y_eff)];ring
 have z11 : A_eff - A0≤ A0*(y - y_eff) / (5+y_lo) := by
  rw [z10];exact div_le_div_of_nonneg_left (mul_nonneg (le_of_lt z2) (by linarith)) (by linarith) (by linarith)
 have z12 : dRdA A0 e≤ 1 := (dRdA_le_one dRdA hdRdA) (le_of_lt z2) (le_of_lt he) (by linarith);have z13 : 1 - β_eff*(1 - dRdA A0 e)≤ 1 - β_lo*(1 - dRdA A0 e) := by nlinarith
 have z14 : 0≤ 1 - β_lo*(1 - dRdA A0 e) := by
  have hβlo1 : β_lo≤ 1 := by dsimp only [β_lo];rw [div_le_one (by linarith)];linarith
  have hdA0 : 0≤ dRdA A0 e := by simp only [hdRdA];positivity
  nlinarith
 have ht1 : (1 - β_eff)*(min A_eff e - A0)+β_eff*(srR A_eff e - srR A0 e)≤ A0*(1 - β_lo*(1 - dRdA A0 e)) / (5+y_lo)*(y - y_eff) := by
  have z15 : (1 - β_eff)*(min A_eff e - A0)+β_eff*(srR A_eff e - srR A0 e)≤ (1 - β_eff*(1 - dRdA A0 e))*(A_eff - A0) := by nlinarith
  have z16 : (1 - β_eff*(1 - dRdA A0 e))*(A_eff - A0)≤ (1 - β_lo*(1 - dRdA A0 e))*(A0*(y - y_eff) / (5+y_lo)) := mul_le_mul z13 z11 (sub_nonneg.mpr z4) z14;linarith [show (1 - β_lo*(1 - dRdA A0 e))*(A0*(y - y_eff) / (5+y_lo))=A0*(1 - β_lo*(1 - dRdA A0 e)) / (5+y_lo)*(y - y_eff) by ring]
 have hβ_diff : β0 - β_eff=16*(y - y_eff) / ((16*y+1)*(16*y_eff+1)) := by
  dsimp only [β0,β_eff];field_simp [ne_of_gt (by linarith : 0< 16*y+1),ne_of_gt (by linarith : 0< 16*y_eff+1)];ring
 have hβ_le : β0 - β_eff≤ 16*(y - y_eff) / ((16*y+1)*(16*y_lo+1)) := by
  rw [hβ_diff];exact div_le_div_of_nonneg_left (by linarith) (by positivity)
   (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
 have z17 : 0≤ A0 - srR A0 e := by
  have := le_trans ((srR_le_min' srR hsrR) (le_of_lt z2) (le_of_lt he)) (min_le_left A0 e);linarith
 have ht2 : (β0 - β_eff)*(A0 - srR A0 e)≤ 16*(A0 - srR A0 e) / ((16*y+1)*(16*y_lo+1))*(y - y_eff) := by
  have hmul := mul_le_mul_of_nonneg_right hβ_le z17;linarith [show 16*(y - y_eff) / ((16*y+1)*(16*y_lo+1))*(A0 - srR A0 e)=16*(A0 - srR A0 e) / ((16*y+1)*(16*y_lo+1))*(y - y_eff) by ring]
 dsimp only [L_y];linarith
end

section
include srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY
lemma srHY_gain_y_H4 {y y_hi r0 e : ℝ}
 (hy0 : 0≤ y) (hy_le : y≤ y_hi) (hr0 : 0< r0) (he : 0< e) (hH4 : 5*r0≤ (5+y)*e) :
 let A0 := 5*r0 / (5+y)
 let β_hi := 16*y_hi / (16*y_hi+1)
 let g_y := A0*(1 - β_hi*(1 - dRdA A0 e)) / (5+y_hi)+16*(A0 - srR A0 e) / ((16*y+1)*(16*y_hi+1))
 srHY y_hi r0 e - srHY y r0 e≤ -g_y*(y_hi - y) := by
 intro A0 β_hi g_y;have z0 : 0< A0 := by dsimp only [A0];positivity
 have z1 : A0≤ e := by dsimp only [A0];rw [div_le_iff₀ (by linarith)];linarith
 set A_hi := 5*r0 / (5+y_hi);set β0 := 16*y / (16*y+1);have z2 : 0≤ A_hi := div_nonneg (by linarith) (by linarith);have z3 : A_hi≤ A0 := div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith);have z4 : min A0 e=A0 := min_eq_left z1;have z5 : min A_hi e=A_hi := min_eq_left (le_trans z3 z1);have hβ_hi_nn : 0≤ β_hi := div_nonneg (by linarith) (by linarith);have z6 : srHY y_hi r0 e - srHY y r0 e=(1 - β_hi)*(A_hi - A0)+β_hi*(srR A_hi e - srR A0 e) - (β_hi - β0)*(A0 - srR A0 e) := by
  simp only [hsrHY];rw [z4,z5];ring
 rw [z6];have z7 : srR A_hi e - srR A0 e≤ (A_hi - A0)*dRdA A0 e := by
  have ht := srR_sub_le_tangent srR hsrR dRdA hdRdA dRde hdRde (A' := A_hi) (e' := e) z0 he z2 (le_of_lt he);linarith
 have z8 : A_hi - A0=-(A0*(y_hi - y) / (5+y_hi)) := by
  dsimp only [A_hi,A0];field_simp [ne_of_gt (by linarith : 0< 5+y),ne_of_gt (by linarith : 0< 5+y_hi)];ring
 have hβ_diff : β_hi - β0=16*(y_hi - y) / ((16*y+1)*(16*y_hi+1)) := by
  dsimp only [β_hi,β0];field_simp [ne_of_gt (by linarith : 0< 16*y+1),ne_of_gt (by linarith : 0< 16*y_hi+1)];ring
 have z9 : (1 - β_hi)*(A_hi - A0)+β_hi*(srR A_hi e - srR A0 e)≤ (1 - β_hi*(1 - dRdA A0 e))*(A_hi - A0) := by nlinarith
 rw [z8] at z9 ⊢;rw [hβ_diff];dsimp only [g_y];linarith [show (1 - β_hi*(1 - dRdA A0 e))*-(A0*(y_hi - y) / (5+y_hi)) - 16*(y_hi - y) / ((16*y+1)*(16*y_hi+1))*(A0 - srR A0 e)=-(A0*(1 - β_hi*(1 - dRdA A0 e)) / (5+y_hi)+16*(A0 - srR A0 e) / ((16*y+1)*(16*y_hi+1)))*(y_hi - y) by ring]
end

section
include dRdA hdRdA
lemma r_sq_dRdA_le {r A0 e : ℝ} (hr0 : 0< r) (hr1 : r≤ 1) (hA0 : 0< A0) (hAe : A0≤ e) :
 r ^ 2*dRdA (r*A0) e≤ dRdA A0 e := by
 have he : 0< e := lt_of_lt_of_le hA0 hAe;set v := A0 / e;have hv0 : 0< v := div_pos hA0 he;have hv1 : v≤ 1 := (div_le_one he).mpr hAe;have z0 : A0=v*e := by dsimp only [v];field_simp [ne_of_gt he]
 have z1 : ∀ x : ℝ,0< x→ dRdA (x*e) e=(4*x+1) / (x+1) ^ 4 := by
  intro x hx;simp only [hdRdA];have h1 : x*e+e=(x+1)*e := by ring
  rw [h1];field_simp [ne_of_gt he,ne_of_gt (by linarith : 0< x+1)]
 rw [z0,← mul_assoc,z1 (r*v) (mul_pos hr0 hv0),z1 v hv0];rw [mul_div_assoc',div_le_div_iff₀ (pow_pos (by positivity : 0< r*v+1) 4) (pow_pos (by positivity : 0< v+1) 4)];set s := 1 / r - 1;have hs0 : 0≤ s := by dsimp only [s];rw [sub_nonneg,le_div_iff₀ hr0];linarith
 have z2 : r=1 / (1+s) := by dsimp only [s];field_simp [ne_of_gt hr0];ring
 have h1s : 0< 1+s := by linarith
 have hmul : (1+s) ^ 4*((4*v+1)*(r*v+1) ^ 4 - r ^ 2*(4*(r*v)+1)*(v+1) ^ 4)=s ^ 4*(4*v+1)+s ^ 3*(16*v ^ 2+20*v+4)+s ^ 2*(19*v ^ 3+v ^ 3*(1 - v)+48*v ^ 2+32*v+5)+s*(14*v ^ 3+6*v ^ 3*(1 - v)+4*v ^ 4*(1 - v)+32*v ^ 2+16*v+2) := by
  rw [z2];field_simp [ne_of_gt h1s];ring
 have hnn : 0≤ (1+s) ^ 4*((4*v+1)*(r*v+1) ^ 4 - r ^ 2*(4*(r*v)+1)*(v+1) ^ 4) := by
  rw [hmul];have h1v : 0≤ 1 - v := sub_nonneg.mpr hv1;positivity
 have hsub : 0≤ (4*v+1)*(r*v+1) ^ 4 - r ^ 2*(4*(r*v)+1)*(v+1) ^ 4 := nonneg_of_mul_nonneg_right hnn (pow_pos h1s 4);linarith
end

section
include srR hsrR dRdA hdRdA
lemma hasDerivAt_srR_left {A e : ℝ} (hpos : 0< A+e) :
 HasDerivAt (fun a => srR a e) (dRdA A e) A := by
 have z0 : (fun a => srR a e) =ᶠ[nhds A]
  (fun a => a*e*(a ^ 2+3*a*e+e ^ 2) / (a+e) ^ 3) := by
  filter_upwards [Ioi_mem_nhds (show -e< A by linarith)] with a ha
  have hap : 0< a+e := by linarith [Set.mem_Ioi.mp ha]
  simp only [hsrR];rw [if_neg (ne_of_gt hap)]
 refine HasDerivAt.congr_of_eventuallyEq ?_ z0
 have h1 : HasDerivAt (fun a => a*e*(a ^ 2+3*a*e+e ^ 2))
  (e*(3*A ^ 2+6*A*e+e ^ 2)) A := by
  have ha : HasDerivAt (fun a : ℝ => a) 1 A := hasDerivAt_id A;have z1 : HasDerivAt (fun a => a*e) (1*e) A := ha.mul_const e;have z2 : HasDerivAt (fun a => a ^ 2+3*a*e+e ^ 2) (2*A+3*e) A := by
   have hp1 : HasDerivAt (fun a : ℝ => a ^ 2) (2*A ^ (2 - 1)*1) A := ha.pow 2;have hp2 : HasDerivAt (fun a : ℝ => 3*a*e) (3*1*e) A := (ha.const_mul 3).mul_const e;have hp3 : HasDerivAt (fun _ : ℝ => e ^ 2) 0 A := hasDerivAt_const A (e ^ 2);exact ((hp1.add hp2).add hp3).congr_deriv (by ring)
  exact (z1.mul z2).congr_deriv (by ring)
 have h2 : HasDerivAt (fun a => (a+e) ^ 3) (3*(A+e) ^ 2) A := by
  have ha : HasDerivAt (fun a : ℝ => a+e) 1 A := (hasDerivAt_id A).add_const e;exact (ha.pow 3).congr_deriv (by ring)
 have hdiv := h1.div h2 (ne_of_gt (pow_pos hpos 3));refine hdiv.congr_deriv ?_;simp only [hdRdA];have hne : A+e ≠ 0 := ne_of_gt hpos;field_simp [hne];ring
end

section
include srR hsrR dRdA hdRdA
lemma hasDerivAt_srR_of_y {r0 e z : ℝ} (hr0 : 0< r0) (he : 0< e) (hz : 0≤ z) :
 HasDerivAt (fun t => srR (5*r0 / (5+t)) e)
  (-(5*r0 / (5+z)) / (5+z)*dRdA (5*r0 / (5+z)) e) z := by
 have h5z : 0< 5+z := by linarith
 have hA : 0< 5*r0 / (5+z) := by positivity
 have z0 : HasDerivAt (fun t => 5*r0 / (5+t)) (-(5*r0 / (5+z)) / (5+z)) z := by
  have h1 : HasDerivAt (fun t => 5+t) 1 z := (hasDerivAt_id z).const_add 5;have h2 : HasDerivAt (fun t => 5*r0*(5+t)⁻¹) (5*r0*(-1 / (5+z) ^ 2)) z := (h1.inv (ne_of_gt h5z)).const_mul (5*r0);have hfn : (fun t : ℝ => 5*r0*(5+t)⁻¹)=(fun t : ℝ => 5*r0 / (5+t)) := by
   ext t;rw [div_eq_mul_inv]
  rw [hfn] at h2;refine h2.congr_deriv ?_;field_simp [ne_of_gt h5z]
 have z1 := ((hasDerivAt_srR_left srR hsrR dRdA hdRdA) (by linarith : 0< 5*r0 / (5+z)+e)).comp z z0;exact z1.congr_deriv (by ring)
end

section
include srR hsrR dRdA hdRdA
lemma srR_sub_le_y_H4 {y u y_hi r0 e : ℝ}
 (hy0 : 0≤ y) (hyu : y≤ u) (huhi : u≤ y_hi) (hr0 : 0< r0) (he : 0< e)
 (hH4 : 5*r0≤ (5+y)*e) :
 let A0 := 5*r0 / (5+y)
 srR (5*r0 / (5+u)) e - srR (5*r0 / (5+y_hi)) e≤ A0 / (5+y)*dRdA A0 e*(y_hi - u) := by
 intro A0
 rcases eq_or_lt_of_le huhi with rfl | hlt
 · simp
 have z0 : 0< A0 := by dsimp only [A0];positivity
 have z1 : A0≤ e := by dsimp only [A0];rw [div_le_iff₀ (by linarith)];linarith
 have z2 : ContinuousOn (fun t => srR (5*r0 / (5+t)) e) (Set.Icc u y_hi) := fun t ht =>
  ((hasDerivAt_srR_of_y srR hsrR dRdA hdRdA) hr0 he (by linarith [ht.1])).continuousAt.continuousWithinAt
 have z3 : ∀ t ∈ Set.Ioo u y_hi,HasDerivAt (fun s => srR (5*r0 / (5+s)) e)
  (-(5*r0 / (5+t)) / (5+t)*dRdA (5*r0 / (5+t)) e) t := fun t ht =>
  (hasDerivAt_srR_of_y srR hsrR dRdA hdRdA) hr0 he (by linarith [ht.1])
 obtain ⟨c,hc,hslope⟩ := exists_hasDerivAt_eq_slope (fun s => srR (5*r0 / (5+s)) e)
  (fun t => -(5*r0 / (5+t)) / (5+t)*dRdA (5*r0 / (5+t)) e) hlt z2 z3
 have hyc : y≤ c := by linarith [hc.1]
 set r := (5+y) / (5+c);have hr0' : 0< r := div_pos (by linarith) (by linarith);have hr1 : r≤ 1 := by dsimp only [r];rw [div_le_one (by linarith)];linarith
 have hAc : 5*r0 / (5+c)=r*A0 := by
  dsimp only [r,A0];field_simp [ne_of_gt (by linarith : 0< 5+y),ne_of_gt (by linarith : 0< 5+c)]
 have z4 : (5*r0 / (5+c)) / (5+c)*dRdA (5*r0 / (5+c)) e=A0 / (5+y)*(r ^ 2*dRdA (r*A0) e) := by
  rw [hAc];dsimp only [r];field_simp [ne_of_gt (by linarith : 0< 5+y),ne_of_gt (by linarith : 0< 5+c)]
 have z5 : (5*r0 / (5+c)) / (5+c)*dRdA (5*r0 / (5+c)) e≤ A0 / (5+y)*dRdA A0 e := by
  rw [z4];exact mul_le_mul_of_nonneg_left ((r_sq_dRdA_le dRdA hdRdA) hr0' hr1 z0 z1) (by positivity)
 have z6 : srR (5*r0 / (5+u)) e - srR (5*r0 / (5+y_hi)) e=(5*r0 / (5+c)) / (5+c)*dRdA (5*r0 / (5+c)) e*(y_hi - u) := by
  have hne : y_hi - u ≠ 0 := ne_of_gt (sub_pos.mpr hlt);have hmul := congrArg (fun x => x*(y_hi - u)) hslope;rw [div_mul_cancel₀ _ hne,neg_div,neg_mul,neg_mul] at hmul;linarith
 rw [z6];exact mul_le_mul_of_nonneg_right z5 (le_of_lt (sub_pos.mpr hlt))
end

section
include srR hsrR dRdA hdRdA srHY hsrHY
lemma srHY_lip_y_above_H4 {y_lo y u y_hi r0 e : ℝ}
 (hlo0 : 0≤ y_lo) (hlo_y : y_lo≤ y) (hyu : y≤ u) (huhi : u≤ y_hi)
 (hr0 : 0< r0) (he : 0< e) (hH4 : 5*r0≤ (5+y)*e) :
 let A0 := 5*r0 / (5+y)
 let β_lo := 16*y_lo / (16*y_lo+1)
 let L_y := A0*(1 - β_lo*(1 - dRdA A0 e)) / (5+y_lo)+16*(A0 - srR A0 e) / ((16*y+1)*(16*y_lo+1))
 srHY u r0 e - srHY y_hi r0 e≤ L_y*(y_hi - u) := by
 intro A0 β_lo L_y;have hy0 : 0≤ y := le_trans hlo0 hlo_y;have hu0 : 0≤ u := le_trans hy0 hyu;have z0 : 0< A0 := by dsimp only [A0];positivity
 have z1 : A0≤ e := by dsimp only [A0];rw [div_le_iff₀ (by linarith)];linarith
 set Au := 5*r0 / (5+u);set Ahi := 5*r0 / (5+y_hi);set βu := 16*u / (16*u+1);set βhi := 16*y_hi / (16*y_hi+1);have z2 : Au≤ A0 := div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith);have z3 : Ahi≤ Au := div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith);have z4 : 0≤ Ahi := div_nonneg (by linarith) (by linarith);have z5 : min Au e=Au := min_eq_left (le_trans z2 z1);have z6 : min Ahi e=Ahi := min_eq_left (le_trans (le_trans z3 z2) z1);have hβu_nn : 0≤ βu := by dsimp only [βu];positivity
 have hβu_le1 : βu≤ 1 := by dsimp only [βu];rw [div_le_one (by linarith)];linarith
 have hβ_lo_le : β_lo≤ βu := by
  dsimp only [β_lo,βu];rw [div_le_div_iff₀ (by linarith) (by linarith)];nlinarith
 have z7 : srHY u r0 e - srHY y_hi r0 e=(1 - βu)*(Au - Ahi)+βu*(srR Au e - srR Ahi e)+(βhi - βu)*(Ahi - srR Ahi e) := by
  simp only [hsrHY];rw [z5,z6];ring
 rw [z7];have z8 : Au - Ahi≤ A0 / (5+y)*(y_hi - u) := by
  have heq : Au - Ahi=A0*(5+y) / ((5+u)*(5+y_hi))*(y_hi - u) := by
   dsimp only [Au,Ahi,A0];field_simp [ne_of_gt (by linarith : 0< 5+y),ne_of_gt (by linarith : 0< 5+u),ne_of_gt (by linarith : 0< 5+y_hi)];ring
  rw [heq];have z9 : A0*(5+y) / ((5+u)*(5+y_hi))≤ A0 / (5+y) := by
   rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)];have : (5+y) ^ 2≤ (5+u)*(5+y_hi) := by nlinarith
   nlinarith
  exact mul_le_mul_of_nonneg_right z9 (sub_nonneg.mpr huhi)
 have z10 := (srR_sub_le_y_H4 srR hsrR dRdA hdRdA) hy0 hyu huhi hr0 he hH4;dsimp only at z10;have z11 : dRdA A0 e≤ 1 := (dRdA_le_one dRdA hdRdA) (le_of_lt z0) (le_of_lt he) (by linarith);have z12 : 1 - βu*(1 - dRdA A0 e)≤ 1 - β_lo*(1 - dRdA A0 e) := by nlinarith
 have z13 : 0≤ 1 - β_lo*(1 - dRdA A0 e) := by
  have hβlo1 : β_lo≤ 1 := by dsimp only [β_lo];rw [div_le_one (by linarith)];linarith
  have hdA0 : 0≤ dRdA A0 e := by simp only [hdRdA];positivity
  nlinarith
 have ht1 : (1 - βu)*(Au - Ahi)+βu*(srR Au e - srR Ahi e)≤ A0*(1 - β_lo*(1 - dRdA A0 e)) / (5+y_lo)*(y_hi - u) := by
  have h1 : (1 - βu)*(Au - Ahi)+βu*(srR Au e - srR Ahi e)≤ (1 - βu*(1 - dRdA A0 e))*(A0 / (5+y)*(y_hi - u)) := by nlinarith
  have h2 : A0 / (5+y)≤ A0 / (5+y_lo) := div_le_div_of_nonneg_left (le_of_lt z0) (by linarith) (by linarith);have h3 : (1 - βu*(1 - dRdA A0 e))*(A0 / (5+y)*(y_hi - u))≤ (1 - β_lo*(1 - dRdA A0 e))*(A0 / (5+y_lo)*(y_hi - u)) := mul_le_mul z12 (mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr huhi)) (by positivity) z13;linarith [show (1 - β_lo*(1 - dRdA A0 e))*(A0 / (5+y_lo)*(y_hi - u))=A0*(1 - β_lo*(1 - dRdA A0 e)) / (5+y_lo)*(y_hi - u) by ring]
 have hβ_diff : βhi - βu=16*(y_hi - u) / ((16*u+1)*(16*y_hi+1)) := by
  dsimp only [βhi,βu];field_simp [ne_of_gt (by linarith : 0< 16*u+1),ne_of_gt (by linarith : 0< 16*y_hi+1)];ring
 have hβ_le : βhi - βu≤ 16*(y_hi - u) / ((16*y+1)*(16*y_lo+1)) := by
  rw [hβ_diff];have hden : (16*y+1)*(16*y_lo+1)≤ (16*u+1)*(16*y_hi+1) := by nlinarith
  exact div_le_div_of_nonneg_left (by linarith) (by positivity) hden
 have z14 : Ahi - srR Ahi e≤ A0 - srR A0 e := (A_sub_srR_mono_left srR hsrR) z4 (le_trans z3 z2) (le_of_lt he);have z15 : 0≤ Ahi - srR Ahi e := by
  have := le_trans ((srR_le_min' srR hsrR) z4 (le_of_lt he)) (min_le_left Ahi e);linarith
 have ht2 : (βhi - βu)*(Ahi - srR Ahi e)≤ 16*(A0 - srR A0 e) / ((16*y+1)*(16*y_lo+1))*(y_hi - u) := by
  have h1 : (βhi - βu)*(Ahi - srR Ahi e)≤ 16*(y_hi - u) / ((16*y+1)*(16*y_lo+1))*(A0 - srR A0 e) := mul_le_mul hβ_le z14 z15 (by positivity);linarith [show 16*(y_hi - u) / ((16*y+1)*(16*y_lo+1))*(A0 - srR A0 e)=16*(A0 - srR A0 e) / ((16*y+1)*(16*y_lo+1))*(y_hi - u) by ring]
 dsimp only [L_y];linarith
end

section
include srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY
lemma srHY_lip_to_yhi_H4 {y_lo y u y_hi r0 e : ℝ}
 (hlo0 : 0≤ y_lo) (hlo_y : y_lo≤ y) (hy_hi : y≤ y_hi)
 (hlo_u : y_lo≤ u) (hu_hi : u≤ y_hi)
 (hr0 : 0< r0) (he : 0< e) (hH4 : 5*r0≤ (5+y)*e) :
 let A0 := 5*r0 / (5+y)
 let β_lo := 16*y_lo / (16*y_lo+1)
 let L_y := A0*(1 - β_lo*(1 - dRdA A0 e)) / (5+y_lo)+16*(A0 - srR A0 e) / ((16*y+1)*(16*y_lo+1))
 srHY u r0 e - srHY y_hi r0 e≤ L_y*(y_hi - u) := by
 rcases le_total y u with hyu | huy
 · exact (srHY_lip_y_above_H4 srR hsrR dRdA hdRdA srHY hsrHY) hlo0 hlo_y hyu hu_hi hr0 he hH4
 · have h1 := (srHY_lip_y_H4 srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY) hlo0 hlo_u huy hr0 he hH4
   have h2 := (srHY_lip_y_above_H4 srR hsrR dRdA hdRdA srHY hsrHY) hlo0 hlo_y (le_refl y) hy_hi hr0 he hH4;dsimp only at h1 h2 ⊢;linarith
end

lemma dual_quad_bound_H4 {n : ℕ} (hn : 0< n) (a w : Fin n→ ℝ)
 (b abar M0t K C_lin lam dm1 e : ℝ)
 (hcard : (Finset.univ : Finset (Fin n)).card=n)
 (hb : (n : ℝ)=b)
 (ha_nn : ∀ r,0≤ a r) (hw_nn : ∀ r,0≤ w r)
 (haw_le : ∀ r,a r+w r≤ dm1)
 (ha_sum : ∑ r,a r=b*abar) (hw_sum : ∑ r,w r=e)
 (hM0t_nn : 0≤ M0t) (hlam_nn : 0≤ lam) (hlam_le2 : lam≤ 2) :
 let R_rem := dm1 - abar
 let pen := min (lam ^ 2 / (8 - 3*lam)*R_rem) (lam ^ 2 / 8*dm1)
 (∑ r : Fin n,(-2*(a r - abar) ^ 2+(if a r - abar≤ 0 then -lam*(a r - abar)*w r
  else a r*min M0t (K*(a r - abar))+C_lin*(a r - abar))))≤ b*(abar*M0t+C_lin ^ 2 / 8)+pen*e∧(K< 2→ (∑ r : Fin n,(-2*(a r - abar) ^ 2+(if a r - abar≤ 0 then -lam*(a r - abar)*w r
   else a r*min M0t (K*(a r - abar))+C_lin*(a r - abar))))≤ b*((abar*K+C_lin) ^ 2 / (4*(2 - K)))+pen*e) := by
 intro R_rem pen;have h83 : 0< 8 - 3*lam := by linarith
 have z0 : 0< b := by rw [← hb];exact Nat.cast_pos.mpr hn
 have z1 : ∀ c : ℝ,∑ _r : Fin n,c=b*c := by
  intro c;rw [Finset.sum_const,hcard,nsmul_eq_mul,hb]
 have z2 : ∀ r : Fin n,a r - abar≤ 0→ -2*(a r - abar) ^ 2 - lam*(a r - abar)*w r≤ pen*w r := by
  intro r hδ;set δ := a r - abar;have z3 : 0≤ w r := hw_nn r;have z4 : w r≤ dm1 := by linarith [ha_nn r,haw_le r]
  have z5 : w r+δ≤ R_rem := by dsimp only [δ,R_rem];linarith [haw_le r]
  have hle1 : -2*δ ^ 2 - lam*δ*w r≤ lam ^ 2 / (8 - 3*lam)*R_rem*w r := by
   set c := lam ^ 2 / (8 - 3*lam);have z6 : 0≤ c := div_nonneg (sq_nonneg lam) (le_of_lt h83);have z7 : c*(w r+δ)*w r≤ c*R_rem*w r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z5 z6) z3;have z8 : 0≤ c*(w r+δ)*w r - (-2*δ ^ 2 - lam*δ*w r) := by
    have hrew : c*(w r+δ)*w r - (-2*δ ^ 2 - lam*δ*w r)=2*(δ+(lam+c) / 4*w r) ^ 2+(lam ^ 3*(2 - lam) / (2*(8 - 3*lam) ^ 2))*w r ^ 2 := by
     dsimp only [c];have z9 : 8 - 3*lam ≠ 0 := ne_of_gt h83;have z10 : (8 - 3*lam) ^ 2 ≠ 0 := pow_ne_zero 2 z9;apply mul_left_cancel₀ z10;have h1 : (8 - 3*lam) ^ 2*(lam ^ 2 / (8 - 3*lam)*(w r+δ)*w r - (-2*δ ^ 2 - lam*δ*w r))=(8 - 3*lam)*lam ^ 2*(w r+δ)*w r - (8 - 3*lam) ^ 2*(-2*δ ^ 2 - lam*δ*w r) := by
      field_simp [z9]
     have h2 : (8 - 3*lam) ^ 2*(2*(δ+(lam+lam ^ 2 / (8 - 3*lam)) / 4*w r) ^ 2+lam ^ 3*(2 - lam) / (2*(8 - 3*lam) ^ 2)*w r ^ 2)=2*((8 - 3*lam)*δ+(lam*(8 - 3*lam)+lam ^ 2) / 4*w r) ^ 2+lam ^ 3*(2 - lam) / 2*w r ^ 2 := by
      field_simp [z9]
     rw [h1,h2];ring
    rw [hrew];have z11 : 0≤ 2 - lam := sub_nonneg.mpr hlam_le2;positivity
   linarith
  have hle2 : -2*δ ^ 2 - lam*δ*w r≤ lam ^ 2 / 8*dm1*w r := by
   have hsq : 0≤ (4*δ+lam*w r) ^ 2 / 8 := div_nonneg (sq_nonneg _) (by norm_num);have hmul : lam ^ 2 / 8*w r ^ 2≤ lam ^ 2 / 8*dm1*w r := by
    have : w r ^ 2≤ dm1*w r := by nlinarith
    nlinarith [sq_nonneg lam]
   linarith [show lam ^ 2 / 8*w r ^ 2 - (-2*δ ^ 2 - lam*δ*w r)=(4*δ+lam*w r) ^ 2 / 8 by ring]
  dsimp only [pen]
  rcases le_total (lam ^ 2 / (8 - 3*lam)*R_rem) (lam ^ 2 / 8*dm1) with h | h
  · rw [min_eq_left h];exact hle1
  · rw [min_eq_right h];exact hle2
 have z12 : 0≤ pen := by
  dsimp only [pen];refine le_min ?_ ?_
  · have z13 : 0≤ R_rem := by
     dsimp only [R_rem];have z14 : ∑ r : Fin n,a r≤ ∑ _r : Fin n,dm1 := Finset.sum_le_sum fun r _ => by linarith [hw_nn r,haw_le r]
     rw [ha_sum,z1] at z14;nlinarith
    exact mul_nonneg (div_nonneg (sq_nonneg lam) (le_of_lt h83)) z13
  · have z15 : 0≤ dm1 := by
     have h0 : Fin n := ⟨0,hn⟩;linarith [ha_nn h0,hw_nn h0,haw_le h0]
    exact mul_nonneg (div_nonneg (sq_nonneg lam) (by norm_num)) z15
 constructor
 · have z16 : ∀ r : Fin n,-2*(a r - abar) ^ 2+(if a r - abar≤ 0 then -lam*(a r - abar)*w r
    else a r*min M0t (K*(a r - abar))+C_lin*(a r - abar))≤ a r*M0t+C_lin ^ 2 / 8+pen*w r := by
    intro r;split_ifs with hδ
    · have h1 := z2 r hδ
      have h2 : 0≤ a r*M0t := mul_nonneg (ha_nn r) hM0t_nn;have h3 : 0≤ C_lin ^ 2 / 8 := by positivity
      linarith
    · have h1 : a r*min M0t (K*(a r - abar))≤ a r*M0t := mul_le_mul_of_nonneg_left (min_le_left _ _) (ha_nn r)
      have h2 : -2*(a r - abar) ^ 2+C_lin*(a r - abar)≤ C_lin ^ 2 / 8 := by
       have hsq : 0≤ (4*(a r - abar) - C_lin) ^ 2 / 8 := by positivity
       linarith [show C_lin ^ 2 / 8 - (-2*(a r - abar) ^ 2+C_lin*(a r - abar))=(4*(a r - abar) - C_lin) ^ 2 / 8 by ring]
      have h3 : 0≤ pen*w r := mul_nonneg z12 (hw_nn r);linarith
   calc ∑ r,(-2*(a r - abar) ^ 2+(if a r - abar≤ 0 then -lam*(a r - abar)*w r
    else a r*min M0t (K*(a r - abar))+C_lin*(a r - abar)))
    ≤ ∑ r,(a r*M0t+C_lin ^ 2 / 8+pen*w r) := Finset.sum_le_sum fun r _ => z16 r
    _=(∑ r,a r)*M0t+(∑ _r : Fin n,C_lin ^ 2 / 8)+pen*(∑ r,w r) := by
     rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]
    _=b*(abar*M0t+C_lin ^ 2 / 8)+pen*e := by
     rw [ha_sum,hw_sum,z1];ring
 · intro hK
   have h2K : 0< 2 - K := sub_pos.mpr hK
   have z16 : ∀ r : Fin n,-2*(a r - abar) ^ 2+(if a r - abar≤ 0 then -lam*(a r - abar)*w r
    else a r*min M0t (K*(a r - abar))+C_lin*(a r - abar))≤ (abar*K+C_lin) ^ 2 / (4*(2 - K))+pen*w r := by
    intro r;split_ifs with hδ
    · have h1 := z2 r hδ
      have h2 : 0≤ (abar*K+C_lin) ^ 2 / (4*(2 - K)) := div_nonneg (sq_nonneg _) (by linarith);linarith
    · set δ := a r - abar
      have z17 : a r=abar+δ := by dsimp only [δ];ring
      have h1 : a r*min M0t (K*δ)≤ a r*(K*δ) := mul_le_mul_of_nonneg_left (min_le_right _ _) (ha_nn r);have z8 : -2*δ ^ 2+(abar+δ)*(K*δ)+C_lin*δ≤ (abar*K+C_lin) ^ 2 / (4*(2 - K)) := by
       rw [le_div_iff₀ (mul_pos (by norm_num) h2K)];have hid : (abar*K+C_lin) ^ 2 - (-2*δ ^ 2+(abar+δ)*(K*δ)+C_lin*δ)*(4*(2 - K))=(2*(2 - K)*δ - (abar*K+C_lin)) ^ 2 := by ring
       exact sub_nonneg.mp (hid ▸ sq_nonneg _)
      have h3 : 0≤ pen*w r := mul_nonneg z12 (hw_nn r);rw [z17] at h1;linarith
   calc ∑ r,(-2*(a r - abar) ^ 2+(if a r - abar≤ 0 then -lam*(a r - abar)*w r
    else a r*min M0t (K*(a r - abar))+C_lin*(a r - abar)))
    ≤ ∑ r,((abar*K+C_lin) ^ 2 / (4*(2 - K))+pen*w r) := Finset.sum_le_sum fun r _ => z16 r
    _=b*((abar*K+C_lin) ^ 2 / (4*(2 - K)))+pen*e := by
     rw [Finset.sum_add_distrib,z1,← Finset.mul_sum,hw_sum]

section
include srR srHY hsrHY srHDef hsrHDef thDef hthDef
lemma dual_coord_exact_H4 (d m r1 r0 e : ℕ)
 (hd : 8≤ d) (hmd : m+3≤ d) (hr1 : d - m< r1)
 (a du w : Fin (d - m)→ ℕ) (ha_sum : ∑ r,a r=r1) (r : Fin (d - m)) :
 let b : ℝ := (d - m : ℕ)
 let b1 : ℝ := b - 1
 let b2 : ℝ := b - 2
 let D : ℝ := (d - 2 : ℕ)
 let y : ℝ := ((r1 : ℝ) - b) / (D*b)
 let H0 : ℝ := srHY y (r0 : ℝ) (e : ℝ)
 let s : ℝ := ((d - 1 : ℕ) : ℝ) - (a r : ℝ) - (du r : ℝ) - (w r : ℝ)
 b*b1*b2*(thDef d (m+1) (r1 - a r+du r) (r0+w r) (e - w r) - thDef d m r1 r0 e)=2*((r1 : ℝ) - b*(a r : ℝ))+2*H0+b*(srHDef d (m+1) (r1 - a r+du r) (r0+w r) (e - w r) - H0 - (w r : ℝ) - s) := by
 intro b b1 b2 D y H0 s;have z0 : 0< b := by dsimp only [b];exact Nat.cast_pos.mpr (by omega)
 have z1 : 0< b1 := by
  have : (3 : ℝ)≤ b := by dsimp only [b];exact_mod_cast (show 3≤ d - m by omega)
  dsimp only [b1];linarith
 have z2 : 0< b2 := by
  have : (3 : ℝ)≤ b := by dsimp only [b];exact_mod_cast (show 3≤ d - m by omega)
  dsimp only [b2];linarith
 have z3 : 0< D := by dsimp only [D];exact Nat.cast_pos.mpr (by omega)
 have z4 : 0< y := by
  dsimp only [y];have : b< (r1 : ℝ) := by dsimp only [b];exact_mod_cast hr1
  exact div_pos (by linarith) (mul_pos z3 z0)
 have z5 : ((d - (m+1) : ℕ) : ℝ)=b1 := by
  dsimp only [b1,b];have h1 : d - (m+1)=d - m - 1 := by omega
  rw [h1,Nat.cast_sub (by omega : 1≤ d - m)];norm_num
 have z6 : ((d - 1 - (m+1) : ℕ) : ℝ)=b2 := by
  dsimp only [b2,b];have h1 : d - 1 - (m+1)=d - m - 2 := by omega
  rw [h1,Nat.cast_sub (by omega : 2≤ d - m)];norm_num
 have z5' : ((d - 1 - m : ℕ) : ℝ)=b1 := by
  dsimp only [b1,b];have h1 : d - 1 - m=d - m - 1 := by omega
  rw [h1,Nat.cast_sub (by omega : 1≤ d - m)];norm_num
 have z7 : ((d - 1 : ℕ) : ℝ)=(m : ℝ)+b1 := by
  dsimp only [b1,b];have h1 : d - 1=m+(d - m - 1) := by omega
  rw [h1,Nat.cast_add,Nat.cast_sub (by omega : 1≤ d - m)];push_cast;ring
 have z8 : srHDef d m r1 r0 e=H0 := by
  rw [(srHDef_eq_srHY srR srHY hsrHY srHDef hsrHDef) (by omega) (by omega)];have hmax : max 0 (((r1 : ℝ) - b) / (D*b))=y := max_eq_right (le_of_lt z4);dsimp only [H0,b,D] at hmax ⊢;rw [hmax]
 have z9 : a r≤ r1 := by
  rw [← ha_sum];exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
 have z10 : ((r1 - a r+du r : ℕ) : ℝ)=(r1 : ℝ) - (a r : ℝ)+(du r : ℝ) := by
  rw [Nat.cast_add,Nat.cast_sub z9]
 simp only [hthDef];rw [if_pos (by omega : m+1≤ d - 2),if_pos (by omega : m≤ d - 2),z5,z6,z5',z8,z10];have z11 : (du r : ℝ)=(m : ℝ)+b1 - (a r : ℝ) - (w r : ℝ) - s := by
  dsimp only [s];linarith [z7]
 rw [z11];have z12 : ((d - m : ℕ) : ℝ)=b := rfl;rw [z12];dsimp only [b1,b2] at z1 z2 ⊢;push_cast;field_simp [ne_of_gt z0,ne_of_gt z1,ne_of_gt z2];ring
end

section
include srR srHY hsrHY srHDef hsrHDef thDef hthDef ValidAlpha hValidAlpha
lemma dual_sum_of_step_H4 (d m r1 r0 e : ℕ)
 (hd : 8≤ d) (hmd : m+3≤ d) (hr1 : d - m< r1)
 (lead M0t K C_lin lam : ℝ)
 (hM0t_nn : 0≤ M0t) (hlam_nn : 0≤ lam) (hlam_le2 : lam≤ 2)
 (hstep : ∀ (a du w : Fin (d - m)→ ℕ),(∑ r,a r=r1)→ (∑ r,w r=e)→ (∀ r,a r+du r+w r≤ d - 1∧du r≤ d - m - 1∧r1 - a r+du r+(e - w r)≤ (d - 1)*(d - m - 1))→ ∀ r : Fin (d - m),
  let b : ℝ := (d - m : ℕ)
  let D : ℝ := (d - 2 : ℕ)
  let y : ℝ := ((r1 : ℝ) - b) / (D*b)
  let H0 : ℝ := srHY y (r0 : ℝ) (e : ℝ)
  let abar : ℝ := (r1 : ℝ) / b
  let δ : ℝ := (a r : ℝ) - abar
  let s : ℝ := ((d - 1 : ℕ) : ℝ) - (a r : ℝ) - (du r : ℝ) - (w r : ℝ)
  (a r : ℝ)*(2*H0+b*(srHDef d (m+1) (r1 - a r+du r) (r0+w r) (e - w r) - H0 - (w r : ℝ) - s))≤ (a r : ℝ)*lead+b*(-lam*abar*(w r : ℝ)+(if δ≤ 0 then -lam*δ*(w r : ℝ)
   else (a r : ℝ)*min M0t (K*δ)+C_lin*δ))) :
 let b : ℝ := (d - m : ℕ)
 let b1 : ℝ := b - 1
 let b2 : ℝ := b - 2
 let dm1 : ℝ := (d - 1 : ℕ)
 let abar : ℝ := (r1 : ℝ) / b
 let R_rem : ℝ := dm1 - abar
 let pen : ℝ := min (lam ^ 2 / (8 - 3*lam)*R_rem) (lam ^ 2 / 8*dm1)
 ValidAlpha d m r1 r0 e
  (max 0 ((lead*abar+b*(abar*M0t+C_lin ^ 2 / 8) - (lam*abar - pen)*(e : ℝ)) / (b1*b2)))∧(K< 2→ ValidAlpha d m r1 r0 e
   (max 0 ((lead*abar+b*((abar*K+C_lin) ^ 2 / (4*(2 - K))) - (lam*abar - pen)*(e : ℝ)) / (b1*b2)))) := by
 intro b b1 b2 dm1 abar R_rem pen;have z0 : 0< b := by dsimp only [b];exact Nat.cast_pos.mpr (by omega)
 have z1 : 0< b1 := by
  have : (3 : ℝ)≤ b := by dsimp only [b];exact_mod_cast (show 3≤ d - m by omega)
  dsimp only [b1];linarith
 have z2 : 0< b2 := by
  have : (3 : ℝ)≤ b := by dsimp only [b];exact_mod_cast (show 3≤ d - m by omega)
  dsimp only [b2];linarith
 have z3 : ∀ (a du w : Fin (d - m)→ ℕ),(∑ r,a r=r1)→ (∑ r,w r=e)→ (∀ r,a r+du r+w r≤ d - 1∧du r≤ d - m - 1∧r1 - a r+du r+(e - w r)≤ (d - 1)*(d - m - 1)) →
  let S := ∑ r : Fin (d - m),(a r : ℝ)*(thDef d (m+1) (r1 - a r+du r) (r0+w r) (e - w r) - thDef d m r1 r0 e)
  b*b1*b2*S≤ b*(lead*abar+b*(abar*M0t+C_lin ^ 2 / 8) - (lam*abar - pen)*(e : ℝ))∧(K< 2→ b*b1*b2*S≤ b*(lead*abar+b*((abar*K+C_lin) ^ 2 / (4*(2 - K))) - (lam*abar - pen)*(e : ℝ))) := by
  intro a du w ha_sum hw_sum hvec S;have z4 : ∑ r : Fin (d - m),(a r : ℝ)=(r1 : ℝ) := by exact_mod_cast ha_sum
  have z5 : ∑ r : Fin (d - m),(w r : ℝ)=(e : ℝ) := by exact_mod_cast hw_sum
  have z6 : (Finset.univ : Finset (Fin (d - m))).card=d - m := by simp
  have z7 : ∀ c : ℝ,∑ _r : Fin (d - m),c=b*c := by
   intro c;rw [Finset.sum_const,z6,nsmul_eq_mul]
  have z8 : (r1 : ℝ)=b*abar := by dsimp only [abar];field_simp [ne_of_gt z0]
  have hsum_δ : ∑ r : Fin (d - m),((a r : ℝ) - abar)=0 := by
   rw [Finset.sum_sub_distrib,z4,z7,z8];ring
  have z9 : ∑ r : Fin (d - m),(a r : ℝ)*(2*((r1 : ℝ) - b*(a r : ℝ)))=b*∑ r : Fin (d - m),(-2*((a r : ℝ) - abar) ^ 2) := by
   rw [Finset.mul_sum];have h1 : ∀ r : Fin (d - m),(a r : ℝ)*(2*((r1 : ℝ) - b*(a r : ℝ)))=b*(-2*((a r : ℝ) - abar) ^ 2)+(-2*(r1 : ℝ))*((a r : ℝ) - abar) := by
    intro r;rw [z8];ring
   simp_rw [h1]
   have hz : ∑ r : Fin (d - m),(-2*(r1 : ℝ))*((a r : ℝ) - abar)=0 := by
    rw [← Finset.mul_sum,hsum_δ,mul_zero]
   rw [Finset.sum_add_distrib,hz,add_zero,← Finset.mul_sum]
  have z10 : b*b1*b2*S=∑ r : Fin (d - m),(a r : ℝ)*(2*((r1 : ℝ) - b*(a r : ℝ)))+∑ r : Fin (d - m),(a r : ℝ)*(2*srHY (((r1 : ℝ) - b) / (((d - 2 : ℕ) : ℝ)*b)) (r0 : ℝ) (e : ℝ)+b*(srHDef d (m+1) (r1 - a r+du r) (r0+w r) (e - w r) - srHY (((r1 : ℝ) - b) / (((d - 2 : ℕ) : ℝ)*b)) (r0 : ℝ) (e : ℝ) - (w r : ℝ) - (((d - 1 : ℕ) : ℝ) - (a r : ℝ) - (du r : ℝ) - (w r : ℝ)))) := by
   dsimp only [S];rw [Finset.mul_sum,← Finset.sum_add_distrib];refine Finset.sum_congr rfl fun r _ => ?_;have hce := (dual_coord_exact_H4 srR srHY hsrHY srHDef hsrHDef thDef hthDef) d m r1 r0 e hd hmd hr1 a du w ha_sum r;dsimp only at hce;have hmul : b*b1*b2*((a r : ℝ)*(thDef d (m+1) (r1 - a r+du r) (r0+w r) (e - w r) - thDef d m r1 r0 e))=(a r : ℝ)*(b*b1*b2*(thDef d (m+1) (r1 - a r+du r) (r0+w r) (e - w r) - thDef d m r1 r0 e)) := by ring
   rw [hmul,hce];ring
  have z11 : ∑ r : Fin (d - m),(a r : ℝ)*(2*srHY (((r1 : ℝ) - b) / (((d - 2 : ℕ) : ℝ)*b)) (r0 : ℝ) (e : ℝ)+b*(srHDef d (m+1) (r1 - a r+du r) (r0+w r) (e - w r) - srHY (((r1 : ℝ) - b) / (((d - 2 : ℕ) : ℝ)*b)) (r0 : ℝ) (e : ℝ) - (w r : ℝ) - (((d - 1 : ℕ) : ℝ) - (a r : ℝ) - (du r : ℝ) - (w r : ℝ))))≤ b*(lead*abar) - b*(lam*abar*(e : ℝ))+b*∑ r : Fin (d - m),(if (a r : ℝ) - abar≤ 0 then -lam*((a r : ℝ) - abar)*(w r : ℝ)
   else (a r : ℝ)*min M0t (K*((a r : ℝ) - abar))+C_lin*((a r : ℝ) - abar)) := by
   have h1 := Finset.sum_le_sum (s := Finset.univ) fun r _ => hstep a du w ha_sum hw_sum hvec r
   calc _≤ ∑ r : Fin (d - m),((a r : ℝ)*lead+b*(-lam*abar*(w r : ℝ)+(if (a r : ℝ) - abar≤ 0 then -lam*((a r : ℝ) - abar)*(w r : ℝ)
    else (a r : ℝ)*min M0t (K*((a r : ℝ) - abar))+C_lin*((a r : ℝ) - abar)))) := h1
    _=(∑ r,(a r : ℝ))*lead+b*(-(lam*abar)*(∑ r,(w r : ℝ))+∑ r,(if (a r : ℝ) - abar≤ 0 then -lam*((a r : ℝ) - abar)*(w r : ℝ)
     else (a r : ℝ)*min M0t (K*((a r : ℝ) - abar))+C_lin*((a r : ℝ) - abar))) := by
     rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,Finset.sum_add_distrib];congr 1;congr 1;congr 1;rw [Finset.mul_sum];exact Finset.sum_congr rfl fun r _ => by ring
    _=b*(lead*abar) - b*(lam*abar*(e : ℝ))+b*∑ r : Fin (d - m),(if (a r : ℝ) - abar≤ 0 then -lam*((a r : ℝ) - abar)*(w r : ℝ)
     else (a r : ℝ)*min M0t (K*((a r : ℝ) - abar))+C_lin*((a r : ℝ) - abar)) := by
     rw [z4,z5,z8];ring
  have hq := dual_quad_bound_H4 (show 0< d - m by omega) (fun r => (a r : ℝ)) (fun r => (w r : ℝ))
   b abar M0t K C_lin lam dm1 (e : ℝ) z6 rfl
   (fun r => Nat.cast_nonneg _) (fun r => Nat.cast_nonneg _)
   (fun r => by
    have h1 : a r+w r≤ d - 1 := by have := (hvec r).1;omega
    have h2 : ((a r+w r : ℕ) : ℝ)≤ dm1 := Nat.cast_le.mpr h1
    push_cast at h2;exact h2)
   (by rw [z4,z8]) z5 hM0t_nn hlam_nn hlam_le2
  dsimp only at hq
  have z12 : b*b1*b2*S≤ b*(lead*abar) - b*(lam*abar*(e : ℝ))+b*∑ r : Fin (d - m),(-2*((a r : ℝ) - abar) ^ 2+(if (a r : ℝ) - abar≤ 0 then -lam*((a r : ℝ) - abar)*(w r : ℝ)
   else (a r : ℝ)*min M0t (K*((a r : ℝ) - abar))+C_lin*((a r : ℝ) - abar))) := by
   rw [z10,z9]
   have hadd : b*∑ r : Fin (d - m),(-2*((a r : ℝ) - abar) ^ 2)+b*∑ r : Fin (d - m),(if (a r : ℝ) - abar≤ 0 then -lam*((a r : ℝ) - abar)*(w r : ℝ)
    else (a r : ℝ)*min M0t (K*((a r : ℝ) - abar))+C_lin*((a r : ℝ) - abar))=b*∑ r : Fin (d - m),(-2*((a r : ℝ) - abar) ^ 2+(if (a r : ℝ) - abar≤ 0 then -lam*((a r : ℝ) - abar)*(w r : ℝ)
     else (a r : ℝ)*min M0t (K*((a r : ℝ) - abar))+C_lin*((a r : ℝ) - abar))) := by
    rw [← mul_add,← Finset.sum_add_distrib]
   linarith
  constructor
  · have := mul_le_mul_of_nonneg_left hq.1 (le_of_lt z0)
    dsimp only [R_rem,pen] at this ⊢;linarith
  · intro hK
    have := mul_le_mul_of_nonneg_left (hq.2 hK) (le_of_lt z0);dsimp only [R_rem,pen] at this ⊢;linarith
 have hfin : ∀ U : ℝ,(∀ (a du w : Fin (d - m)→ ℕ),(∑ r,a r=r1)→ (∑ r,w r=e)→ (∀ r,a r+du r+w r≤ d - 1∧du r≤ d - m - 1∧r1 - a r+du r+(e - w r)≤ (d - 1)*(d - m - 1))→ b*b1*b2*(∑ r : Fin (d - m),(a r : ℝ)*(thDef d (m+1) (r1 - a r+du r) (r0+w r) (e - w r) - thDef d m r1 r0 e))≤ b*U)→ ValidAlpha d m r1 r0 e (max 0 (U / (b1*b2))) := by
  intro U hU;rw [hValidAlpha];refine ⟨le_max_left _ _,fun a du w ha hw hvec => ?_⟩;have h1 := hU a du w ha hw hvec;have hden : 0< b*(b1*b2) := mul_pos z0 (mul_pos z1 z2);have z13 : ∑ r : Fin (d - m),(a r : ℝ)*(thDef d (m+1) (r1 - a r+du r) (r0+w r) (e - w r) - thDef d m r1 r0 e)≤ U / (b1*b2) := by
   rw [le_div_iff₀ (mul_pos z1 z2)];have : b*((∑ r : Fin (d - m),(a r : ℝ)*(thDef d (m+1) (r1 - a r+du r) (r0+w r) (e - w r) - thDef d m r1 r0 e))*(b1*b2))≤ b*U := by
    linarith
   exact le_of_mul_le_mul_left this z0
  have hneg : ∑ r : Fin (d - m),(a r : ℝ)*(thDef d m r1 r0 e - thDef d (m+1) (r1 - a r+du r) (r0+w r) (e - w r))=-(∑ r : Fin (d - m),(a r : ℝ)*(thDef d (m+1) (r1 - a r+du r) (r0+w r) (e - w r) - thDef d m r1 r0 e)) := by
   rw [← Finset.sum_neg_distrib];exact Finset.sum_congr rfl fun r _ => by ring
  rw [hneg];linarith [le_max_right (0 : ℝ) (U / (b1*b2))]
 constructor
 · exact hfin _ fun a du w ha hw hvec => (z3 a du w ha hw hvec).1
 · intro hK
   exact hfin _ fun a du w ha hw hvec => (z3 a du w ha hw hvec).2 hK
end

lemma dual_ys_facts_H4 (d m r1 : ℕ)
 (hd : 8≤ d) (hmd : m+3≤ d) (hr1 : d - m< r1) (hr1_lt : r1≤ (d - 1)*(d - m))
 (ar dur wr : ℕ) (ha_le : ar≤ r1) (hsum : ar+dur+wr≤ d - 1) :
 let b : ℝ := (d - m : ℕ)
 let b1 : ℝ := b - 1
 let D : ℝ := (d - 2 : ℕ)
 let y : ℝ := ((r1 : ℝ) - b) / (D*b)
 let y_lo : ℝ := max 0 ((y - 1 / b) / (1 - 1 / b))
 let y_hi : ℝ := y+(1 - y) / b1
 let abar : ℝ := (r1 : ℝ) / b
 let δ : ℝ := (ar : ℝ) - abar
 let s : ℝ := ((d - 1 : ℕ) : ℝ) - (ar : ℝ) - (dur : ℝ) - (wr : ℝ)
 let ys' : ℝ := (((r1 - ar+dur : ℕ) : ℝ) - ((d - (m+1) : ℕ) : ℝ)) / (D*((d - (m+1) : ℕ) : ℝ))
 0< y∧y≤ 1∧0≤ y_lo∧y_lo≤ y∧y≤ y_hi∧0≤ s∧y - ys'=(δ - (dur : ℝ)) / (D*b1)∧y_hi - ys'=(2*δ+(wr : ℝ)+s) / (D*b1)∧y_lo≤ max 0 ys' := by
 intro b b1 D y y_lo y_hi abar δ s ys';have z0 : (3 : ℝ)≤ b := by dsimp only [b];exact_mod_cast (show 3≤ d - m by omega)
 have z1 : 0< b := by linarith
 have z2 : 0< b1 := by dsimp only [b1];linarith
 have z3 : 0< D := by dsimp only [D];exact Nat.cast_pos.mpr (by omega)
 have z4 : ((d - (m+1) : ℕ) : ℝ)=b1 := by
  dsimp only [b1,b];have h1 : d - (m+1)=d - m - 1 := by omega
  rw [h1,Nat.cast_sub (by omega : 1≤ d - m)];norm_num
 have hdm1 : ((d - 1 : ℕ) : ℝ)=D+1 := by
  dsimp only [D];rw [Nat.cast_sub (by omega : 1≤ d),Nat.cast_sub (by omega : 2≤ d)];push_cast;ring
 have z5 : 0< y := by
  dsimp only [y];have : b< (r1 : ℝ) := by dsimp only [b];exact_mod_cast hr1
  exact div_pos (by linarith) (mul_pos z3 z1)
 have z6 : y≤ 1 := by
  dsimp only [y];rw [div_le_one (mul_pos z3 z1)];have h1 : (r1 : ℝ)≤ ((d - 1 : ℕ) : ℝ)*b := by dsimp only [b];exact_mod_cast hr1_lt
  rw [hdm1] at h1;linarith
 have z7 : 0≤ y_lo := le_max_left _ _;have z8 : y_lo≤ y := by
  dsimp only [y_lo];refine max_le (le_of_lt z5) ?_;have h1b : 0< 1 - 1 / b := by rw [sub_pos,div_lt_one z1];linarith
  rw [div_le_iff₀ h1b];have : 0≤ (1 - y) / b := div_nonneg (by linarith) (le_of_lt z1);linarith [show y*(1 - 1 / b) - (y - 1 / b)=(1 - y) / b by field_simp [ne_of_gt z1];ring]
 have z9 : y≤ y_hi := by
  dsimp only [y_hi];linarith [div_nonneg (sub_nonneg.mpr z6) (le_of_lt z2)]
 have z10 : 0≤ s := by
  dsimp only [s];have : ((ar+dur+wr : ℕ) : ℝ)≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hsum;push_cast at this;linarith
 have z11 : ((r1 - ar+dur : ℕ) : ℝ)=(r1 : ℝ) - (ar : ℝ)+(dur : ℝ) := by
  rw [Nat.cast_add,Nat.cast_sub ha_le]
 have z12 : (r1 : ℝ)=b*(1+D*y) := by
  dsimp only [y];field_simp [ne_of_gt z3,ne_of_gt z1];ring
 have z13 : abar=1+D*y := by
  dsimp only [abar];rw [z12];field_simp [ne_of_gt z1]
 have z14 : y - ys'=(δ - (dur : ℝ)) / (D*b1) := by
  dsimp only [ys',δ];rw [z4,z11,z12,z13];dsimp only [b1] at z2 ⊢;field_simp [ne_of_gt z3,ne_of_gt z2];ring
 have z15 : y_hi - ys'=(2*δ+(wr : ℝ)+s) / (D*b1) := by
  have hdu : (dur : ℝ)=D*(1 - y) - δ - (wr : ℝ) - s := by
   dsimp only [s,δ];linarith [hdm1,z13]
  dsimp only [y_hi];have h1 : y+(1 - y) / b1 - ys'=(y - ys')+(1 - y) / b1 := by ring
  rw [h1,z14,hdu];field_simp [ne_of_gt z3,ne_of_gt z2];ring
 have z16 : y_lo≤ max 0 ys' := by
  dsimp only [y_lo];refine max_le_max_left 0 ?_;have z17 : (y - 1 / b) / (1 - 1 / b)=y - (1 - y) / b1 := by
   have h1b : 1 - 1 / b=b1 / b := by dsimp only [b1];field_simp [ne_of_gt z1]
   rw [h1b];dsimp only [b1] at z2 ⊢;field_simp [ne_of_gt z1,ne_of_gt z2];ring
  rw [z17];have hδ_le : δ - (dur : ℝ)≤ D*(1 - y) := by
   have h1 : (ar : ℝ)≤ D+1 := by
    have : ar≤ d - 1 := by omega
    have h2 : (ar : ℝ)≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_le.mpr this;linarith [hdm1]
   dsimp only [δ];linarith [z13,Nat.cast_nonneg (α := ℝ) dur]
  have hdiv : (δ - (dur : ℝ)) / (D*b1)≤ (1 - y) / b1 := by
   have : (1 - y) / b1=D*(1 - y) / (D*b1) := by field_simp [ne_of_gt z3,ne_of_gt z2]
   rw [this];exact div_le_div_of_nonneg_right hδ_le (mul_nonneg (le_of_lt z3) (le_of_lt z2))
  linarith [z14]
 exact ⟨z5,z6,z7,z8,z9,z10,z14,z15,z16⟩

section
include srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef thDef hthDef cwY hcwY ValidAlpha hValidAlpha
set_option maxHeartbeats 800000 in
lemma validAlpha_of_a1_H4 (d m r1 r0 e : ℕ)
 (hd : 8≤ d) (hmd : m+3≤ d) (hr1 : d - m< r1) (hr0 : 1≤ r0) (he : 1≤ e)
 (hr1e : r1+e≤ (d - 1)*(d - m))
 (hH4 : 5*(r0 : ℝ)≤ (5+((r1 : ℝ) - ↑(d - m)) / (↑(d - 2)*↑(d - m)))*(e : ℝ))
 (lam : ℝ) (hlam_nn : 0≤ lam) (hlam_le2 : lam≤ 2)
 (hlam_cw : lam≤ cwY (max 0 ((((r1 : ℝ) - ↑(d - m)) / (↑(d - 2)*↑(d - m)) - 1 / ↑(d - m)) / (1 - 1 / ↑(d - m))))
  (5*(r0 : ℝ) / (5+((r1 : ℝ) - ↑(d - m)) / (↑(d - 2)*↑(d - m)))) (e : ℝ)) :
 let b : ℝ := (d - m : ℕ)
 let b1 : ℝ := b - 1
 let b2 : ℝ := b - 2
 let D : ℝ := (d - 2 : ℕ)
 let dm1 : ℝ := (d - 1 : ℕ)
 let y : ℝ := ((r1 : ℝ) - b) / (D*b)
 let y_lo : ℝ := max 0 ((y - 1 / b) / (1 - 1 / b))
 let A0 : ℝ := 5*(r0 : ℝ) / (5+y)
 let H0 : ℝ := srHY y (r0 : ℝ) (e : ℝ)
 let β_lo : ℝ := 16*y_lo / (16*y_lo+1)
 let L_y : ℝ := A0*(1 - β_lo*(1 - dRdA A0 (e : ℝ))) / (5+y_lo)+16*(A0 - srR A0 (e : ℝ)) / ((16*y+1)*(16*y_lo+1))
 let K : ℝ := L_y / (D*b1)
 let M0t : ℝ := min (L_y*(y - y_lo)) (5*(r0 : ℝ) / (5+y_lo) - H0)
 let abar : ℝ := (r1 : ℝ) / b
 let R_rem : ℝ := dm1 - abar
 let pen : ℝ := min (lam ^ 2 / (8 - 3*lam)*R_rem) (lam ^ 2 / 8*dm1)
 ValidAlpha d m r1 r0 e
  (max 0 ((2*H0*abar+b*(abar*M0t) - (lam*abar - pen)*(e : ℝ)) / (b1*b2)))∧(K< 2→ ValidAlpha d m r1 r0 e
   (max 0 ((2*H0*abar+b*((abar*K) ^ 2 / (4*(2 - K))) - (lam*abar - pen)*(e : ℝ)) / (b1*b2)))) := by
 intro b b1 b2 D dm1 y y_lo A0 H0 β_lo L_y K M0t abar R_rem pen;have z0 : (3 : ℝ)≤ b := by dsimp only [b];exact_mod_cast (show 3≤ d - m by omega)
 have z1 : 0< b := by linarith
 have z2 : 0< b1 := by dsimp only [b1];linarith
 have z3 : 0< D := by dsimp only [D];exact Nat.cast_pos.mpr (by omega)
 have z4 : (0 : ℝ)< (r0 : ℝ) := Nat.cast_pos.mpr (by omega);have z5 : (0 : ℝ)< (e : ℝ) := Nat.cast_pos.mpr (by omega);have z6 : 0< y := by
  dsimp only [y];have : b< (r1 : ℝ) := by dsimp only [b];exact_mod_cast hr1
  exact div_pos (by linarith) (mul_pos z3 z1)
 have z7 : y≤ 1 := by
  dsimp only [y];rw [div_le_one (mul_pos z3 z1)];have h1 : (r1 : ℝ)≤ dm1*b := by dsimp only [dm1,b];exact_mod_cast (show r1≤ (d - 1)*(d - m) by omega)
  have hdm1 : dm1=D+1 := by
   dsimp only [dm1,D];rw [Nat.cast_sub (by omega : 1≤ d),Nat.cast_sub (by omega : 2≤ d)];push_cast;ring
  rw [hdm1] at h1;linarith
 have z8 : 0≤ y_lo := le_max_left _ _;have z9 : y_lo≤ y := by
  dsimp only [y_lo];refine max_le (le_of_lt z6) ?_;have h1b : 0< 1 - 1 / b := by rw [sub_pos,div_lt_one z1];linarith
  rw [div_le_iff₀ h1b];have : 0≤ (1 - y) / b := div_nonneg (by linarith) (le_of_lt z1);linarith [show y*(1 - 1 / b) - (y - 1 / b)=(1 - y) / b by field_simp [ne_of_gt z1];ring]
 have z10 : 0< A0 := div_pos (by linarith) (by linarith);have z11 : A0≤ (e : ℝ) := by dsimp only [A0];rw [div_le_iff₀ (by linarith)];dsimp only [y,D,b];linarith [hH4]
 have z12 : 0≤ L_y := by
  dsimp only [L_y];have hβ1 : β_lo≤ 1 := by dsimp only [β_lo];rw [div_le_one (by linarith)];linarith
  have hdA0 : 0≤ dRdA A0 (e : ℝ) := by simp only [hdRdA];positivity
  have hdA1 : dRdA A0 (e : ℝ)≤ 1 := (dRdA_le_one dRdA hdRdA) (le_of_lt z10) (le_of_lt z5) (by linarith);have hAR : 0≤ A0 - srR A0 (e : ℝ) := by
   have := le_trans ((srR_le_min' srR hsrR) (le_of_lt z10) (le_of_lt z5)) (min_le_left A0 (e : ℝ));linarith
  have ht1 : 0≤ A0*(1 - β_lo*(1 - dRdA A0 (e : ℝ))) / (5+y_lo) := div_nonneg (mul_nonneg (le_of_lt z10) (by nlinarith [div_nonneg (by linarith : 0≤ 16*y_lo) (by linarith : 0≤ 16*y_lo+1)])) (by linarith);have ht2 : 0≤ 16*(A0 - srR A0 (e : ℝ)) / ((16*y+1)*(16*y_lo+1)) := div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith));linarith
 have z13 : 0≤ M0t := by
  dsimp only [M0t];refine le_min (mul_nonneg z12 (sub_nonneg.mpr z9)) ?_;have z14 : H0≤ A0 := by
   simp only [H0,hsrHY];have hmin : min A0 (e : ℝ)=A0 := min_eq_left z11;rw [hmin];have hR : srR A0 (e : ℝ)≤ A0 := le_trans ((srR_le_min' srR hsrR) (le_of_lt z10) (le_of_lt z5)) (min_le_left _ _);have hβ0 : 0≤ 16*y / (16*y+1) := div_nonneg (by linarith) (by linarith);nlinarith
  have z15 : A0≤ 5*(r0 : ℝ) / (5+y_lo) := div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith);linarith
 have hres := (dual_sum_of_step_H4 srR srHY hsrHY srHDef hsrHDef thDef hthDef ValidAlpha hValidAlpha) d m r1 r0 e hd hmd hr1 (2*H0) M0t K 0 lam z13 hlam_nn hlam_le2 ?_
 · dsimp only at hres
   simpa [mul_zero,add_zero,zero_pow (by norm_num : 2 ≠ 0),zero_div] using hres
 · intro a du w ha_sum hw_sum hvec r
   have z16 : a r≤ r1 := by
    rw [← ha_sum];exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
   have z17 : w r≤ e := by
    rw [← hw_sum];exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
   have hf := dual_ys_facts_H4 d m r1 hd hmd hr1 (by omega) (a r) (du r) (w r) z16 (hvec r).1;dsimp only at hf
   rcases hf with ⟨_,_,_,_,_,hs_nn,hy_sub,_,hylo_le_max⟩
   set ys' := (((r1 - a r+du r : ℕ) : ℝ) - ((d - (m+1) : ℕ) : ℝ)) / (D*((d - (m+1) : ℕ) : ℝ));set y_eff := max 0 ys';set δ := (a r : ℝ) - abar;have z18 : srHDef d (m+1) (r1 - a r+du r) (r0+w r) (e - w r)=srHY y_eff ((r0 : ℝ)+(w r : ℝ)) ((e : ℝ) - (w r : ℝ)) := by
    rw [(srHDef_eq_srHY srR srHY hsrHY srHDef hsrHDef) (by omega) (by omega),Nat.cast_add r0 (w r),Nat.cast_sub z17]
   have z19 : 0≤ y_eff := le_max_left _ _;have z20 : srHDef d (m+1) (r1 - a r+du r) (r0+w r) (e - w r) - H0 - (w r : ℝ)≤ (if δ≤ 0 then 0 else min M0t (K*δ)) - lam*(w r : ℝ) := by
    rw [z18]
    rcases le_total y_eff y with hye | hye
    · have h1 := (srHY_w_step_H4 srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY cwY hcwY) z19 hye z4 z5 (Nat.cast_nonneg _) (Nat.cast_le.mpr z17)
      have hcw : lam≤ cwY y_eff A0 (e : ℝ) := le_trans hlam_cw ((cwY_mono dRdA hdRdA dRde hdRde cwY hcwY) z8 hylo_le_max z10 z5);have z21 : srHY y_eff ((r0 : ℝ)+(w r : ℝ)) ((e : ℝ) - (w r : ℝ)) - srHY y_eff (r0 : ℝ) (e : ℝ) - (w r : ℝ)≤ -lam*(w r : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) (w r)]
      split_ifs with hδ
      · have z22 : y≤ ys' := by
         have : (δ - (du r : ℝ)) / (D*b1)≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (du r)]) (mul_nonneg (le_of_lt z3) (le_of_lt z2));linarith [hy_sub]
        have z23 : y≤ y_eff := le_trans z22 (le_max_right _ _);have z24 : y_eff=y := le_antisymm hye z23;rw [z24] at z21 ⊢;dsimp only [H0];linarith
      · have hlip := (srHY_lip_y_H4 srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY) z8 hylo_le_max hye z4 z5 hH4
        dsimp only at hlip;have z25 : y - y_eff≤ y - y_lo := by linarith
        have z26 : y - y_eff≤ δ / (D*b1) := by
         have h1 : y - y_eff≤ y - ys' := by linarith [le_max_right (0 : ℝ) ys']
         have h2 : (δ - (du r : ℝ)) / (D*b1)≤ δ / (D*b1) := div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (du r)]) (mul_nonneg (le_of_lt z3) (le_of_lt z2));linarith [hy_sub]
        have z27 : srHY y_eff (r0 : ℝ) (e : ℝ) - H0≤ L_y*(y - y_lo) := le_trans hlip (mul_le_mul_of_nonneg_left z25 z12);have z28 : srHY y_eff (r0 : ℝ) (e : ℝ) - H0≤ 5*(r0 : ℝ) / (5+y_lo) - H0 := by
         have h1 : srHY y_eff (r0 : ℝ) (e : ℝ)≤ 5*(r0 : ℝ) / (5+y_eff) := by
          simp only [hsrHY];set Ae := 5*(r0 : ℝ) / (5+y_eff);have z29 : 0≤ Ae := div_nonneg (by linarith) (by linarith);have z30 : min Ae (e : ℝ)≤ Ae := min_le_left _ _;have z31 : srR Ae (e : ℝ)≤ Ae := le_trans ((srR_le_min' srR hsrR) z29 (le_of_lt z5)) z30;have hβ_nn : 0≤ 16*y_eff / (16*y_eff+1) := div_nonneg (by linarith) (by linarith);have hβ_le1 : 16*y_eff / (16*y_eff+1)≤ 1 := by rw [div_le_one (by linarith)];linarith
          nlinarith
         have h2 : 5*(r0 : ℝ) / (5+y_eff)≤ 5*(r0 : ℝ) / (5+y_lo) := div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith);linarith
        have z32 : srHY y_eff (r0 : ℝ) (e : ℝ) - H0≤ K*δ := by
         have h1 := le_trans hlip (mul_le_mul_of_nonneg_left z26 z12);dsimp only [K];linarith [show L_y*(δ / (D*b1))=L_y / (D*b1)*δ by ring]
        have z33 : srHY y_eff (r0 : ℝ) (e : ℝ) - H0≤ min M0t (K*δ) := le_min (le_min z27 z28) z32;linarith
    · have z34 := (srHY_antitone srR hsrR srHY hsrHY) (le_of_lt z6) hye (by positivity : 0≤ (r0 : ℝ)+(w r : ℝ))
       (sub_nonneg.mpr (Nat.cast_le.mpr z17))
      have h1 := (srHY_w_step_H4 srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY cwY hcwY) (le_of_lt z6) (le_refl y) z4 z5 (Nat.cast_nonneg _) (Nat.cast_le.mpr z17);have hcw : lam≤ cwY y A0 (e : ℝ) := le_trans hlam_cw ((cwY_mono dRdA hdRdA dRde hdRde cwY hcwY) z8 z9 z10 z5);have z21 : srHY y_eff ((r0 : ℝ)+(w r : ℝ)) ((e : ℝ) - (w r : ℝ)) - H0 - (w r : ℝ)≤ -lam*(w r : ℝ) := by
       dsimp only [H0];nlinarith [Nat.cast_nonneg (α := ℝ) (w r)]
      split_ifs with hδ
      · linarith
      · have hKδ : 0≤ K*δ := mul_nonneg (div_nonneg z12 (mul_nonneg (le_of_lt z3) (le_of_lt z2))) (by linarith)
        linarith [le_min z13 hKδ]
   have z35 : srHDef d (m+1) (r1 - a r+du r) (r0+w r) (e - w r) - H0 - (w r : ℝ) - (((d - 1 : ℕ) : ℝ) - (a r : ℝ) - (du r : ℝ) - (w r : ℝ))≤ (if δ≤ 0 then 0 else min M0t (K*δ)) - lam*(w r : ℝ) := by linarith
   have z36 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left z35 (le_of_lt z1)) (Nat.cast_nonneg (α := ℝ) (a r));have z37 : (a r : ℝ)=abar+δ := by dsimp only [δ];ring
   dsimp only [b,D,y,H0,abar,δ] at z36 z37 ⊢
   by_cases hδ : (a r : ℝ) - (r1 : ℝ) / ((d - m : ℕ) : ℝ)≤ 0
   · rw [if_pos hδ] at z36 ⊢
     have hid : (a r : ℝ)*(((d - m : ℕ) : ℝ)*(0 - lam*(w r : ℝ)))=((d - m : ℕ) : ℝ)*(-lam*((r1 : ℝ) / ((d - m : ℕ) : ℝ))*(w r : ℝ)+-lam*((a r : ℝ) - (r1 : ℝ) / ((d - m : ℕ) : ℝ))*(w r : ℝ)) := by
      rw [z37];ring
     linarith
   · rw [if_neg hδ] at z36 ⊢
     have z38 : -lam*((a r : ℝ) - (r1 : ℝ) / ((d - m : ℕ) : ℝ))*(w r : ℝ)≤ 0 := by
      have : 0≤ lam*((a r : ℝ) - (r1 : ℝ) / ((d - m : ℕ) : ℝ))*(w r : ℝ) := mul_nonneg (mul_nonneg hlam_nn (by linarith)) (Nat.cast_nonneg _);linarith
     have hid : (a r : ℝ)*(((d - m : ℕ) : ℝ)*(min M0t (K*((a r : ℝ) - (r1 : ℝ) / ((d - m : ℕ) : ℝ))) - lam*(w r : ℝ)))=((d - m : ℕ) : ℝ)*(-lam*((r1 : ℝ) / ((d - m : ℕ) : ℝ))*(w r : ℝ)+((a r : ℝ)*min M0t (K*((a r : ℝ) - (r1 : ℝ) / ((d - m : ℕ) : ℝ)))+0*((a r : ℝ) - (r1 : ℝ) / ((d - m : ℕ) : ℝ))))+((d - m : ℕ) : ℝ)*(-lam*((a r : ℝ) - (r1 : ℝ) / ((d - m : ℕ) : ℝ))*(w r : ℝ)) := by
      rw [z37];ring
     have z39 : (0 : ℝ)≤ ((d - m : ℕ) : ℝ) := Nat.cast_nonneg _;nlinarith
end

section
include srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef thDef hthDef cwY hcwY ValidAlpha hValidAlpha
set_option maxHeartbeats 800000 in
lemma validAlpha_of_a3_H4 (d m r1 r0 e : ℕ)
 (hd : 8≤ d) (hmd : m+3≤ d) (hr1 : d - m< r1) (hr0 : 1≤ r0) (he : 1≤ e)
 (hr1e : r1+e≤ (d - 1)*(d - m))
 (hH4 : 5*(r0 : ℝ)≤ (5+((r1 : ℝ) - ↑(d - m)) / (↑(d - 2)*↑(d - m)))*(e : ℝ))
 (lam : ℝ) (hlam_nn : 0≤ lam) (hlam_le2 : lam≤ 2)
 (hK_lt1 :
  let b : ℝ := (d - m : ℕ)
  let D : ℝ := (d - 2 : ℕ)
  let y : ℝ := ((r1 : ℝ) - b) / (D*b)
  let y_lo : ℝ := max 0 ((y - 1 / b) / (1 - 1 / b))
  let A0 : ℝ := 5*(r0 : ℝ) / (5+y)
  let β_lo : ℝ := 16*y_lo / (16*y_lo+1)
  let L_y : ℝ := A0*(1 - β_lo*(1 - dRdA A0 (e : ℝ))) / (5+y_lo)+16*(A0 - srR A0 (e : ℝ)) / ((16*y+1)*(16*y_lo+1))
  L_y / (D*(b - 1))< 1)
 (hlam_cw :
  let b : ℝ := (d - m : ℕ)
  let D : ℝ := (d - 2 : ℕ)
  let y : ℝ := ((r1 : ℝ) - b) / (D*b)
  let y_lo : ℝ := max 0 ((y - 1 / b) / (1 - 1 / b))
  let y_hi : ℝ := y+(1 - y) / (b - 1)
  let A0 : ℝ := 5*(r0 : ℝ) / (5+y)
  let A_hi : ℝ := 5*(r0 : ℝ) / (5+y_hi)
  let β_lo : ℝ := 16*y_lo / (16*y_lo+1)
  let L_y : ℝ := A0*(1 - β_lo*(1 - dRdA A0 (e : ℝ))) / (5+y_lo)+16*(A0 - srR A0 (e : ℝ)) / ((16*y+1)*(16*y_lo+1))
  lam≤ cwY y_lo A_hi (e : ℝ) - L_y / (D*(b - 1))) :
 let b : ℝ := (d - m : ℕ)
 let b1 : ℝ := b - 1
 let b2 : ℝ := b - 2
 let D : ℝ := (d - 2 : ℕ)
 let dm1 : ℝ := (d - 1 : ℕ)
 let y : ℝ := ((r1 : ℝ) - b) / (D*b)
 let y_lo : ℝ := max 0 ((y - 1 / b) / (1 - 1 / b))
 let y_hi : ℝ := y+(1 - y) / b1
 let A0 : ℝ := 5*(r0 : ℝ) / (5+y)
 let H0 : ℝ := srHY y (r0 : ℝ) (e : ℝ)
 let β_lo : ℝ := 16*y_lo / (16*y_lo+1)
 let β_hi : ℝ := 16*y_hi / (16*y_hi+1)
 let L_y : ℝ := A0*(1 - β_lo*(1 - dRdA A0 (e : ℝ))) / (5+y_lo)+16*(A0 - srR A0 (e : ℝ)) / ((16*y+1)*(16*y_lo+1))
 let g_y : ℝ := A0*(1 - β_hi*(1 - dRdA A0 (e : ℝ))) / (5+y_hi)+16*(A0 - srR A0 (e : ℝ)) / ((16*y+1)*(16*y_hi+1))
 let K : ℝ := L_y / (D*b1)
 let lead3 : ℝ := 2*H0 - b*g_y*((1 - y) / b1)
 let abar : ℝ := (r1 : ℝ) / b
 let R_rem : ℝ := dm1 - abar
 let pen : ℝ := min (lam ^ 2 / (8 - 3*lam)*R_rem) (lam ^ 2 / 8*dm1)
 ValidAlpha d m r1 r0 e
  (max 0 ((lead3*abar+b*((abar*(2*K)) ^ 2 / (4*(2 - 2*K))) - (lam*abar - pen)*(e : ℝ)) / (b1*b2))) := by
 intro b b1 b2 D dm1 y y_lo y_hi A0 H0 β_lo β_hi L_y g_y K lead3 abar R_rem pen;have z0 : (3 : ℝ)≤ b := by dsimp only [b];exact_mod_cast (show 3≤ d - m by omega)
 have z1 : 0< b := by linarith
 have z2 : 0< b1 := by dsimp only [b1];linarith
 have z3 : 0< D := by dsimp only [D];exact Nat.cast_pos.mpr (by omega)
 have z4 : (0 : ℝ)< (r0 : ℝ) := Nat.cast_pos.mpr (by omega);have z5 : (0 : ℝ)< (e : ℝ) := Nat.cast_pos.mpr (by omega);have z6 : 0< y := by
  dsimp only [y];have : b< (r1 : ℝ) := by dsimp only [b];exact_mod_cast hr1
  exact div_pos (by linarith) (mul_pos z3 z1)
 have hdm1 : dm1=D+1 := by
  dsimp only [dm1,D];rw [Nat.cast_sub (by omega : 1≤ d),Nat.cast_sub (by omega : 2≤ d)];push_cast;ring
 have z7 : y≤ 1 := by
  dsimp only [y];rw [div_le_one (mul_pos z3 z1)];have h1 : (r1 : ℝ)≤ dm1*b := by dsimp only [dm1,b];exact_mod_cast (show r1≤ (d - 1)*(d - m) by omega)
  rw [hdm1] at h1;linarith
 have z8 : 0≤ y_lo := le_max_left _ _;have z9 : y_lo≤ y := by
  dsimp only [y_lo];refine max_le (le_of_lt z6) ?_;have h1b : 0< 1 - 1 / b := by rw [sub_pos,div_lt_one z1];linarith
  rw [div_le_iff₀ h1b];have : 0≤ (1 - y) / b := div_nonneg (by linarith) (le_of_lt z1);linarith [show y*(1 - 1 / b) - (y - 1 / b)=(1 - y) / b by field_simp [ne_of_gt z1];ring]
 have z10 : y≤ y_hi := by
  dsimp only [y_hi];linarith [div_nonneg (sub_nonneg.mpr z7) (le_of_lt z2)]
 have z11 : 0< A0 := div_pos (by linarith) (by linarith);have z12 : 0≤ R_rem := by
  dsimp only [R_rem,abar];have h1 : (r1 : ℝ)≤ dm1*b := by dsimp only [dm1,b];exact_mod_cast (show r1≤ (d - 1)*(d - m) by omega)
  rw [sub_nonneg,div_le_iff₀ z1];linarith
 have z13 : 0≤ L_y := by
  dsimp only [L_y];have hβ1 : β_lo≤ 1 := by dsimp only [β_lo];rw [div_le_one (by linarith)];linarith
  have hdA0 : 0≤ dRdA A0 (e : ℝ) := by simp only [hdRdA];positivity
  have hdA1 : dRdA A0 (e : ℝ)≤ 1 := (dRdA_le_one dRdA hdRdA) (le_of_lt z11) (le_of_lt z5) (by linarith);have hAR : 0≤ A0 - srR A0 (e : ℝ) := by
   have := le_trans ((srR_le_min' srR hsrR) (le_of_lt z11) (le_of_lt z5)) (min_le_left A0 (e : ℝ));linarith
  have ht1 : 0≤ A0*(1 - β_lo*(1 - dRdA A0 (e : ℝ))) / (5+y_lo) := div_nonneg (mul_nonneg (le_of_lt z11) (by nlinarith [div_nonneg (by linarith : 0≤ 16*y_lo) (by linarith : 0≤ 16*y_lo+1)])) (by linarith);have ht2 : 0≤ 16*(A0 - srR A0 (e : ℝ)) / ((16*y+1)*(16*y_lo+1)) := div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith));linarith
 have z14 : 0≤ K := div_nonneg z13 (mul_nonneg (le_of_lt z3) (le_of_lt z2));have hK_lt1' : K< 1 := hK_lt1;have z15 : 0≤ 2*K*R_rem := mul_nonneg (by linarith) z12
 have hres := ((dual_sum_of_step_H4 srR srHY hsrHY srHDef hsrHDef thDef hthDef ValidAlpha hValidAlpha) d m r1 r0 e hd hmd hr1 lead3 (2*K*R_rem) (2*K) 0 lam
  z15 hlam_nn hlam_le2 ?_).2 (by linarith : 2*K< 2)
 · have h0 : abar*(2*K)+0=abar*(2*K) := add_zero _
   rw [h0] at hres;exact hres
 · intro a du w ha_sum hw_sum hvec r
   have z16 : a r≤ r1 := by
    rw [← ha_sum];exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
   have z17 : w r≤ e := by
    rw [← hw_sum];exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
   have hf := dual_ys_facts_H4 d m r1 hd hmd hr1 (by omega) (a r) (du r) (w r) z16 (hvec r).1;dsimp only at hf
   rcases hf with ⟨_,_,_,_,_,hs_nn,_,hyhi_sub,hylo_le_max⟩
   set ys' := (((r1 - a r+du r : ℕ) : ℝ) - ((d - (m+1) : ℕ) : ℝ)) / (D*((d - (m+1) : ℕ) : ℝ));set y_eff := max 0 ys';set δ := (a r : ℝ) - abar;set s := dm1 - (a r : ℝ) - (du r : ℝ) - (w r : ℝ);have z18 : srHDef d (m+1) (r1 - a r+du r) (r0+w r) (e - w r)=srHY y_eff ((r0 : ℝ)+(w r : ℝ)) ((e : ℝ) - (w r : ℝ)) := by
    rw [(srHDef_eq_srHY srR srHY hsrHY srHDef hsrHDef) (by omega) (by omega),Nat.cast_add r0 (w r),Nat.cast_sub z17]
   have z19 : 0≤ y_eff := le_max_left _ _;have z20 := (srHY_gain_y_H4 srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY) (le_of_lt z6) z10 z4 z5 hH4;dsimp only at z20
   have z20' : srHY y_hi (r0 : ℝ) (e : ℝ) - H0≤ -g_y*((1 - y) / b1) := by
    have : y_hi - y=(1 - y) / b1 := by dsimp only [y_hi];ring
    rw [this] at z20;exact z20
   set z := min y_eff y_hi;set A_hi := 5*(r0 : ℝ) / (5+y_hi);have z21 : 0< A_hi := div_pos (by linarith) (by linarith);have z22 : y_lo≤ z := le_min hylo_le_max (le_trans z9 z10);have z23 : 0≤ z := le_trans z8 z22;have z24 : z≤ y_hi := min_le_right _ _;have z25 : z≤ y_eff := min_le_left _ _;have z26 : srHY y_eff ((r0 : ℝ)+(w r : ℝ)) ((e : ℝ) - (w r : ℝ))≤ srHY z ((r0 : ℝ)+(w r : ℝ)) ((e : ℝ) - (w r : ℝ)) := (srHY_antitone srR hsrR srHY hsrHY) z23 z25 (by positivity) (sub_nonneg.mpr (Nat.cast_le.mpr z17));have z27 := (srHY_w_step_H4 srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY cwY hcwY) z23 (le_refl z) z4 z5 (Nat.cast_nonneg _) (Nat.cast_le.mpr z17);have z28 : cwY y_lo A_hi (e : ℝ)≤ cwY z (5*(r0 : ℝ) / (5+z)) (e : ℝ) := by
    have z29 : A_hi≤ 5*(r0 : ℝ) / (5+z) := div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith);have z30 : dRdA (5*(r0 : ℝ) / (5+z)) (e : ℝ)≤ dRdA A_hi (e : ℝ) := (dRdA_anti_A dRdA hdRdA) z21 z29 z5;have z31 : dRde A_hi (e : ℝ)≤ dRde (5*(r0 : ℝ) / (5+z)) (e : ℝ) := (dRde_mono_A dRde hdRde) z21 z29 z5;have h1 : cwY y_lo A_hi (e : ℝ)≤ cwY z A_hi (e : ℝ) := (cwY_mono dRdA hdRdA dRde hdRde cwY hcwY) z8 z22 z21 z5;have h2 : cwY z A_hi (e : ℝ)≤ cwY z (5*(r0 : ℝ) / (5+z)) (e : ℝ) := by
     simp only [hcwY];have z32 : 0≤ 5 / (5+z) := div_nonneg (by norm_num) (by linarith);have hβ_nn : 0≤ 16*z / (16*z+1) := div_nonneg (by linarith) (by linarith);have hm1 : 5 / (5+z)*(1 - dRdA A_hi (e : ℝ))≤ 5 / (5+z)*(1 - dRdA (5*(r0 : ℝ) / (5+z)) (e : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) z32;have hm2 := mul_le_mul_of_nonneg_left (add_le_add hm1 z31) hβ_nn;linarith
    exact le_trans h1 h2
   have z33 := (srHY_lip_to_yhi_H4 srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY) z8 z9 z10 z22 z24 z4 z5 hH4;dsimp only at z33;have z34 : y_hi - z≤ ((if δ≤ 0 then 0 else 2*δ)+(w r : ℝ)+s) / (D*b1) := by
    have hDb1 : 0≤ D*b1 := mul_nonneg (le_of_lt z3) (le_of_lt z2)
    rcases le_total y_hi y_eff with hge | hle
    · have z35 : z=y_hi := min_eq_right hge
      rw [z35,sub_self];refine div_nonneg ?_ hDb1;split_ifs with hδ <;> linarith [Nat.cast_nonneg (α := ℝ) (w r)]
    · have z35 : z=y_eff := min_eq_left hle
      rw [z35];have h1 : y_hi - y_eff≤ y_hi - ys' := by linarith [le_max_right (0 : ℝ) ys']
      have h2 : (2*δ+(w r : ℝ)+s) / (D*b1)≤ ((if δ≤ 0 then 0 else 2*δ)+(w r : ℝ)+s) / (D*b1) := by
       refine div_le_div_of_nonneg_right ?_ hDb1
       split_ifs with hδ <;> linarith
      linarith [hyhi_sub]
   have z36 : srHY z (r0 : ℝ) (e : ℝ) - srHY y_hi (r0 : ℝ) (e : ℝ)≤ (if δ≤ 0 then 0 else 2*K*δ)+K*(w r : ℝ)+K*s := by
    have h1 := le_trans z33 (mul_le_mul_of_nonneg_left z34 z13);dsimp only [K];split_ifs at h1 ⊢ with hδ
    · linarith [show L_y*((0+(w r : ℝ)+s) / (D*b1))=L_y / (D*b1)*(w r : ℝ)+L_y / (D*b1)*s by ring]
    · linarith [show L_y*((2*δ+(w r : ℝ)+s) / (D*b1))=2*(L_y / (D*b1))*δ+L_y / (D*b1)*(w r : ℝ)+L_y / (D*b1)*s by ring]
   have hlam_cw' : lam≤ cwY y_lo A_hi (e : ℝ) - K := hlam_cw;have z37 : K*s - s≤ 0 := by nlinarith
   have z38 : (K - cwY z (5*(r0 : ℝ) / (5+z)) (e : ℝ))*(w r : ℝ)≤ -lam*(w r : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (w r)]
   have z39 : srHDef d (m+1) (r1 - a r+du r) (r0+w r) (e - w r) - H0 - (w r : ℝ) - s≤ -g_y*((1 - y) / b1)+(if δ≤ 0 then 0 else 2*K*δ) - lam*(w r : ℝ) := by
    rw [z18];linarith
   have z40 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left z39 (le_of_lt z1))
    (Nat.cast_nonneg (α := ℝ) (a r))
   have z41 : (a r : ℝ)=abar+δ := by dsimp only [δ];ring
   have hδ_le_R : δ≤ R_rem := by
    have h1 : (a r : ℝ)≤ dm1 := Nat.cast_le.mpr (by have := (hvec r).1;omega);dsimp only [δ,R_rem];linarith
   change (a r : ℝ)*(2*H0+b*(srHDef d (m+1) (r1 - a r+du r) (r0+w r) (e - w r) - H0 - (w r : ℝ) - s))≤ (a r : ℝ)*lead3+b*(-lam*abar*(w r : ℝ)+(if δ≤ 0 then -lam*δ*(w r : ℝ) else (a r : ℝ)*min (2*K*R_rem) (2*K*δ)+0*δ))
   by_cases hδ : δ≤ 0
   · rw [if_pos hδ] at z40 ⊢
     have hid : (a r : ℝ)*(2*H0+b*(-g_y*((1 - y) / b1)+0 - lam*(w r : ℝ)))=(a r : ℝ)*lead3+b*(-lam*abar*(w r : ℝ)+-lam*δ*(w r : ℝ)) := by
      dsimp only [lead3];rw [z41];ring
     linarith
   · rw [if_neg hδ] at z40 ⊢
     have z42 : min (2*K*R_rem) (2*K*δ)=2*K*δ := min_eq_right (mul_le_mul_of_nonneg_left hδ_le_R (by linarith));rw [z42];have z43 : -lam*δ*(w r : ℝ)≤ 0 := by
      have : 0≤ lam*δ*(w r : ℝ) := mul_nonneg (mul_nonneg hlam_nn (by linarith)) (Nat.cast_nonneg _);linarith
     have hid : (a r : ℝ)*(2*H0+b*(-g_y*((1 - y) / b1)+2*K*δ - lam*(w r : ℝ)))=(a r : ℝ)*lead3+b*(-lam*abar*(w r : ℝ)+((a r : ℝ)*(2*K*δ)+0*δ))+b*(-lam*δ*(w r : ℝ)) := by
      dsimp only [lead3];rw [z41];ring
     have hbw : b*(-lam*δ*(w r : ℝ))≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt z1) z43;linarith
end

lemma one_sub_prod_le_sum {ι : Type*} (s : Finset ι) (f : ι→ ℝ)
 (hf0 : ∀ i ∈ s,0≤ f i) (hf1 : ∀ i ∈ s,f i≤ 1) :
 1 - ∏ i ∈ s,(1 - f i)≤ ∑ i ∈ s,f i := by
 classical
 induction s using Finset.induction with
 | empty => simp
 | insert a t ha ih =>
  rw [Finset.prod_insert ha,Finset.sum_insert ha];have hfa0 : 0≤ f a := hf0 a (Finset.mem_insert_self a t);have hfa1 : f a≤ 1 := hf1 a (Finset.mem_insert_self a t);have z0 : ∏ i ∈ t,(1 - f i)≤ 1 := Finset.prod_le_one (fun i hi => sub_nonneg.mpr (hf1 i (Finset.mem_insert_of_mem hi)))
   (fun i hi => by linarith [hf0 i (Finset.mem_insert_of_mem hi)])
  have hih := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
   (fun i hi => hf1 i (Finset.mem_insert_of_mem hi))
  nlinarith

section
include xVDef hxVDef
lemma one_sub_P1_exp_le (d m : ℕ) (θ0 θW : ℝ) (hm3 : m+3≤ d)
 (hθ0_le1 : θ0≤ 1) (hx0_gt1 : 1< xVDef d m θ0) :
 let Δ := max 0 (θW - θ0)
 let Su := ∑ j ∈ Finset.Ico (m+1) (d - 1),↑(d - 1 - j)*Δ / (xVDef d j (max θ0 θW)*(xVDef d j θ0 - 1))
 let P1 := ∏ j ∈ Finset.Ico (m+1) (d - 1),xVDef d j (max θ0 θW)*(xVDef d j θ0 - 1) / (xVDef d j θ0*(xVDef d j (max θ0 θW) - 1))
 1 - P1≤ 1 - Real.exp (-Su) := by
 intro Δ Su P1;have hΔ_nn : 0≤ Δ := le_max_left _ _;have hmx : max θ0 θW=θ0+Δ := by
  dsimp only [Δ];rcases le_total θW θ0 with h | h
  · rw [max_eq_left h,max_eq_left (by linarith)];ring
  · rw [max_eq_right h,max_eq_right (by linarith)];ring
 have z0 : ∀ j ∈ Finset.Ico (m+1) (d - 1),1< xVDef d j θ0 := by
  intro j hj;simp only [Finset.mem_Ico] at hj;have z1 : xVDef d j θ0 - xVDef d m θ0=((j : ℝ) - (m : ℝ))*(1 - θ0) := by simp only [hxVDef];ring
  have hjm : (0 : ℝ)≤ (j : ℝ) - (m : ℝ) := by
   have : (m : ℝ)≤ (j : ℝ) := Nat.cast_le.mpr (by omega);linarith
  nlinarith
 have z2 : ∀ j ∈ Finset.Ico (m+1) (d - 1),(xVDef d j (max θ0 θW)*(xVDef d j θ0 - 1) / (xVDef d j θ0*(xVDef d j (max θ0 θW) - 1)))⁻¹=1+((d - 1 - j : ℕ) : ℝ)*Δ / (xVDef d j (max θ0 θW)*(xVDef d j θ0 - 1)) := by
  intro j hj;have hxj0 := z0 j hj;simp only [Finset.mem_Ico] at hj;have hxjm : xVDef d j (max θ0 θW)=xVDef d j θ0+((d - 1 - j : ℕ) : ℝ)*Δ := by
   rw [hmx];simp only [hxVDef];have z3 : (d : ℝ) - 1 - (j : ℝ)=((d - 1 - j : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)];simp
   rw [z3];ring
  have z4 : 1< xVDef d j (max θ0 θW) := by
   rw [hxjm];have : 0≤ ((d - 1 - j : ℕ) : ℝ)*Δ := by positivity
   linarith
  rw [inv_div,hxjm];field_simp [ne_of_gt (by linarith : 0< xVDef d j θ0 - 1),ne_of_gt (by linarith : 0< xVDef d j θ0+((d - 1 - j : ℕ) : ℝ)*Δ)];ring
 have z5 : 0< P1 := by
  dsimp only [P1];refine Finset.prod_pos fun j hj => ?_;have hxj0 := z0 j hj;have hxjm : xVDef d j θ0≤ xVDef d j (max θ0 θW) := by
   rw [hmx];simp only [hxVDef];simp only [Finset.mem_Ico] at hj;have h1 : (0 : ℝ)≤ (d : ℝ) - 1 - (j : ℝ) := by
    have : (j : ℝ)+1≤ (d : ℝ) := by exact_mod_cast (by omega : j+1≤ d)
    linarith
   nlinarith
  have h1 : 0< xVDef d j θ0 - 1 := by linarith
  have h2 : 0< xVDef d j (max θ0 θW) - 1 := by linarith
  have h3 : 0< xVDef d j θ0 := by linarith
  have h4 : 0< xVDef d j (max θ0 θW) := by linarith
  positivity
 have z6 : P1⁻¹≤ Real.exp Su := by
  dsimp only [P1,Su];rw [← Finset.prod_inv_distrib,Real.exp_sum];refine Finset.prod_le_prod (fun j hj => ?_) (fun j hj => ?_)
  · rw [z2 j hj]
    have hxj0 := z0 j hj;have hxjm : xVDef d j θ0≤ xVDef d j (max θ0 θW) := by
     rw [hmx];simp only [hxVDef];simp only [Finset.mem_Ico] at hj;have h1 : (0 : ℝ)≤ (d : ℝ) - 1 - (j : ℝ) := by
      have : (j : ℝ)+1≤ (d : ℝ) := by exact_mod_cast (by omega : j+1≤ d)
      linarith
     nlinarith
    have hden : 0< xVDef d j (max θ0 θW)*(xVDef d j θ0 - 1) := mul_pos (by linarith) (by linarith);have z7 : 0≤ ((d - 1 - j : ℕ) : ℝ)*Δ / (xVDef d j (max θ0 θW)*(xVDef d j θ0 - 1)) := div_nonneg (by positivity) (le_of_lt hden);linarith
  · rw [z2 j hj]
    linarith [Real.add_one_le_exp (((d - 1 - j : ℕ) : ℝ)*Δ / (xVDef d j (max θ0 θW)*(xVDef d j θ0 - 1)))]
 have z8 : Real.exp (-Su)≤ P1 := by
  rw [Real.exp_neg];have h1 := inv_anti₀ (inv_pos.mpr z5) z6;rwa [inv_inv] at h1
 linarith
end

lemma twelve_u_sq_le_5_12 {u : ℝ} (hu : 0≤ u) :
 12*u ^ 2 / (u+1) ^ 5≤ 5 / 12 := by
 rw [div_le_div_iff₀ (pow_pos (by linarith) 5) (by norm_num)];have hid : 5*(u+1) ^ 5 - 12*u ^ 2*12=((3*u - 2) ^ 2*(15*u ^ 3+95*u ^ 2+270*u+30)+3*(4*u - 2) ^ 2+4*u ^ 2+3*u+3) / 27 := by ring
 have hnn : 0≤ ((3*u - 2) ^ 2*(15*u ^ 3+95*u ^ 2+270*u+30)+3*(4*u - 2) ^ 2+4*u ^ 2+3*u+3) / 27 := by positivity
 linarith

section
include dRdA hdRdA
lemma dRdA_ratio_le_H4 {r A0 e : ℝ} (hr : 5 / 6≤ r) (hr1 : r≤ 1)
 (hA0 : 0≤ A0) (he : 0< e) (hAe : A0≤ e) :
 dRdA (r*A0) e - dRdA A0 e≤ min ((1 - r) / 2) (12*(A0 / e) ^ 2*(1 - r)) := by
 set v := A0 / e;have hv0 : 0≤ v := div_nonneg hA0 (le_of_lt he);have hv1 : v≤ 1 := (div_le_one he).mpr hAe;have z0 : A0=v*e := by dsimp only [v];field_simp [ne_of_gt he]
 have z1 : ∀ s : ℝ,0≤ s→ dRdA (s*A0) e=(4*(s*v)+1) / (s*v+1) ^ 4 := by
  intro s hs;simp only [hdRdA];rw [z0];have h1 : s*(v*e)+e=(s*v+1)*e := by ring
  have hpos : 0< s*v+1 := by positivity
  rw [h1];field_simp [ne_of_gt he,ne_of_gt hpos]
 rw [z1 r (by linarith)];have z2 : dRdA A0 e=(4*(1*v)+1) / (1*v+1) ^ 4 := by
  have := z1 1 (by norm_num);rwa [one_mul] at this
 rw [z2]
 rcases eq_or_lt_of_le hr1 with rfl | hlt
 · simp
 have z3 : ∀ t ∈ Set.Icc r 1,HasDerivAt (fun s => (4*(s*v)+1) / (s*v+1) ^ 4)
  (-12*t*v ^ 2 / (t*v+1) ^ 5) t := by
  intro t ht;have ht0 : 0≤ t := by linarith [ht.1]
  have hpos : 0< t*v+1 := by positivity
  have h1 : HasDerivAt (fun s => 4*(s*v)+1) (4*v) t := ((((hasDerivAt_id t).mul_const v).const_mul 4).add_const 1).congr_deriv (by ring);have h2 : HasDerivAt (fun s => (s*v+1) ^ 4) (4*(t*v+1) ^ 3*v) t := ((((hasDerivAt_id t).mul_const v).add_const 1).pow 4).congr_deriv (by dsimp only [id];ring);refine (h1.div h2 (ne_of_gt (pow_pos hpos 4))).congr_deriv ?_;field_simp [ne_of_gt hpos];ring
 have z4 : ContinuousOn (fun s => (4*(s*v)+1) / (s*v+1) ^ 4) (Set.Icc r 1) := fun t ht => (z3 t ht).continuousAt.continuousWithinAt;obtain ⟨c,hc,hslope⟩ := exists_hasDerivAt_eq_slope (fun s => (4*(s*v)+1) / (s*v+1) ^ 4)
  (fun t => -12*t*v ^ 2 / (t*v+1) ^ 5) hlt z4
  (fun t ht => z3 t (Set.Ioo_subset_Icc_self ht))
 have z5 : 5 / 6≤ c := by linarith [hc.1]
 have z6 : c≤ 1 := le_of_lt hc.2;have z7 : 0< c := by linarith
 have z8 : 0≤ c*v := mul_nonneg (le_of_lt z7) hv0;have hbd1 : 12*c*v ^ 2 / (c*v+1) ^ 5≤ 1 / 2 := by
  have h1 := twelve_u_sq_le_5_12 z8;have hrew : 12*c*v ^ 2 / (c*v+1) ^ 5=(1 / c)*(12*(c*v) ^ 2 / (c*v+1) ^ 5) := by
   field_simp [ne_of_gt z7]
  rw [hrew];have hinv : 1 / c≤ 6 / 5 := by rw [div_le_div_iff₀ z7 (by norm_num)];linarith
  have h2 := mul_le_mul hinv h1 (by positivity) (by norm_num);linarith
 have hbd2 : 12*c*v ^ 2 / (c*v+1) ^ 5≤ 12*v ^ 2 := by
  have z9 : (1 : ℝ)≤ (c*v+1) ^ 5 := one_le_pow₀ (by linarith);have h1 : 12*c*v ^ 2 / (c*v+1) ^ 5≤ 12*c*v ^ 2 := div_le_self (by positivity) z9;nlinarith [sq_nonneg v]
 have hne : (1 : ℝ) - r ≠ 0 := ne_of_gt (sub_pos.mpr hlt);have hmul := congrArg (fun x => x*(1 - r)) hslope;rw [div_mul_cancel₀ _ hne] at hmul;have z10 : -12*c*v ^ 2 / (c*v+1) ^ 5*(1 - r)=-(12*c*v ^ 2 / (c*v+1) ^ 5*(1 - r)) := by ring
 refine le_min ?_ ?_
 · have z11 := mul_le_mul_of_nonneg_right hbd1 (le_of_lt (sub_pos.mpr hlt))
   linarith [hmul,z10,z11]
 · have z11 := mul_le_mul_of_nonneg_right hbd2 (le_of_lt (sub_pos.mpr hlt))
   linarith [hmul,z10,z11]
end

section
include dRde hdRde
lemma dRde_ratio_le_H4 {r A0 e : ℝ} (hr0 : 0≤ r) (hr1 : r≤ 1)
 (hA0 : 0≤ A0) (he : 0< e) (hAe : A0≤ e) :
 dRde A0 e - dRde (r*A0) e≤ min (5*(A0 / e)*(1 - r) / 12) (12*(A0 / e) ^ 3*(1 - r)) := by
 set v := A0 / e;have hv0 : 0≤ v := div_nonneg hA0 (le_of_lt he);have hv1 : v≤ 1 := (div_le_one he).mpr hAe;have z0 : A0=v*e := by dsimp only [v];field_simp [ne_of_gt he]
 have z1 : ∀ s : ℝ,0≤ s→ dRde (s*A0) e=(s*v) ^ 3*(4+s*v) / (s*v+1) ^ 4 := by
  intro s hs;simp only [hdRde];rw [z0];have h1 : s*(v*e)+e=(s*v+1)*e := by ring
  have hpos : 0< s*v+1 := by positivity
  rw [h1];field_simp [ne_of_gt he,ne_of_gt hpos]
 rw [z1 r hr0];have z2 : dRde A0 e=(1*v) ^ 3*(4+1*v) / (1*v+1) ^ 4 := by
  have := z1 1 (by norm_num);rwa [one_mul] at this
 rw [z2]
 rcases eq_or_lt_of_le hr1 with rfl | hlt
 · simp
 have z3 : ∀ t ∈ Set.Icc r 1,HasDerivAt (fun s => (s*v) ^ 3*(4+s*v) / (s*v+1) ^ 4)
  (12*t ^ 2*v ^ 3 / (t*v+1) ^ 5) t := by
  intro t ht;have ht0 : 0≤ t := by linarith [ht.1]
  have hpos : 0< t*v+1 := by positivity
  have h1a : HasDerivAt (fun s => (s*v) ^ 3) (3*(t*v) ^ 2*v) t := (((hasDerivAt_id t).mul_const v).pow 3).congr_deriv (by dsimp only [id];ring);have h1b : HasDerivAt (fun s => 4+s*v) v t := (((hasDerivAt_id t).mul_const v).const_add 4).congr_deriv (by ring);have h1 : HasDerivAt (fun s => (s*v) ^ 3*(4+s*v))
   (3*(t*v) ^ 2*v*(4+t*v)+(t*v) ^ 3*v) t := h1a.mul h1b
  have h2 : HasDerivAt (fun s => (s*v+1) ^ 4) (4*(t*v+1) ^ 3*v) t := ((((hasDerivAt_id t).mul_const v).add_const 1).pow 4).congr_deriv (by dsimp only [id];ring);refine (h1.div h2 (ne_of_gt (pow_pos hpos 4))).congr_deriv ?_;field_simp [ne_of_gt hpos];ring
 have z4 : ContinuousOn (fun s => (s*v) ^ 3*(4+s*v) / (s*v+1) ^ 4) (Set.Icc r 1) := fun t ht => (z3 t ht).continuousAt.continuousWithinAt;obtain ⟨c,hc,hslope⟩ := exists_hasDerivAt_eq_slope (fun s => (s*v) ^ 3*(4+s*v) / (s*v+1) ^ 4)
  (fun t => 12*t ^ 2*v ^ 3 / (t*v+1) ^ 5) hlt z4
  (fun t ht => z3 t (Set.Ioo_subset_Icc_self ht))
 have hc0 : 0≤ c := by linarith [hc.1]
 have hc1 : c≤ 1 := le_of_lt hc.2;have z5 : 0≤ c*v := mul_nonneg hc0 hv0;have hbd1 : 12*c ^ 2*v ^ 3 / (c*v+1) ^ 5≤ 5*v / 12 := by
  have h1 := twelve_u_sq_le_5_12 z5;have hrew : 12*c ^ 2*v ^ 3 / (c*v+1) ^ 5=v*(12*(c*v) ^ 2 / (c*v+1) ^ 5) := by ring
  rw [hrew];have h2 := mul_le_mul_of_nonneg_left h1 hv0;linarith
 have hbd2 : 12*c ^ 2*v ^ 3 / (c*v+1) ^ 5≤ 12*v ^ 3 := by
  have z6 : (1 : ℝ)≤ (c*v+1) ^ 5 := one_le_pow₀ (by linarith);have h1 : 12*c ^ 2*v ^ 3 / (c*v+1) ^ 5≤ 12*c ^ 2*v ^ 3 := div_le_self (by positivity) z6;have hc2 : c ^ 2≤ 1 := by nlinarith
  have hv3 : 0≤ v ^ 3 := pow_nonneg hv0 3;nlinarith
 have hne : (1 : ℝ) - r ≠ 0 := ne_of_gt (sub_pos.mpr hlt);have hmul := congrArg (fun x => x*(1 - r)) hslope;rw [div_mul_cancel₀ _ hne] at hmul;refine le_min ?_ ?_
 · have z7 := mul_le_mul_of_nonneg_right hbd1 (le_of_lt (sub_pos.mpr hlt))
   linarith [hmul,z7]
 · have z7 := mul_le_mul_of_nonneg_right hbd2 (le_of_lt (sub_pos.mpr hlt))
   linarith [hmul,z7]
end

section
include xVDef hxVDef
lemma B1_nonneg (d m : ℕ) (θ0 : ℝ) (hθ0_le1 : θ0≤ 1) (hx0_gt1 : 1< xVDef d m θ0) :
 0≤ ∑ j ∈ Finset.Ico (m+1) (d - 1),↑(d - 1 - j) / (xVDef d j θ0*(xVDef d j θ0 - 1)) := by
 refine Finset.sum_nonneg fun j hj => ?_
 simp only [Finset.mem_Ico] at hj
 have z0 : xVDef d j θ0 - xVDef d m θ0=((j : ℝ) - (m : ℝ))*(1 - θ0) := by simp only [hxVDef];ring
 have hjm : (0 : ℝ)≤ (j : ℝ) - (m : ℝ) := by
  have : (m : ℝ)≤ (j : ℝ) := Nat.cast_le.mpr (by omega);linarith
 have hxj : 1< xVDef d j θ0 := by nlinarith
 have h1 : 0< xVDef d j θ0 := by linarith
 have h2 : 0< xVDef d j θ0 - 1 := by linarith
 positivity
end

section
include srR hsrR srHY hsrHY srHDef hsrHDef thDef hthDef xVDef hxVDef
lemma H4_base_facts (d m r1 r0 e : ℕ)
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
 H0=srHY y (r0 : ℝ) (e : ℝ)∧b*xVDef d m θ0=(r1 : ℝ)+H0∧xVDef d m θ0=((r1 : ℝ)+H0) / b∧xVDef d (m+1) θ0=(b2*xVDef d m θ0+(D+1)) / b1∧xVDef d (m+2) θ0=((b2 - 1)*xVDef d m θ0+2*(D+1)) / b1∧0≤ H0∧H0≤ A0∧A0≤ (e : ℝ)∧H0≤ (r0 : ℝ)∧1< xVDef d m θ0∧xVDef d m θ0≤ D+1∧θ0≤ 1∧(∑ j ∈ Finset.Ico (m+1) (d - 1),↑(d - 1 - j) / (xVDef d j θ0*(xVDef d j θ0 - 1)))≤ b1*((D+1)*b2 / (D*(xVDef d m θ0+(D+1)))) / xVDef d m θ0 := by
 intro b b1 b2 D y A0 H0 θ0;have z0 : 0< b := Nat.cast_pos.mpr (by omega);have z1 : 0< b1 := Nat.cast_pos.mpr (by omega);have z2 : 0< D := Nat.cast_pos.mpr (by omega);have z3 : (0 : ℝ)< (r0 : ℝ) := Nat.cast_pos.mpr (by omega);have z4 : (0 : ℝ)< (e : ℝ) := Nat.cast_pos.mpr (by omega);have z5 : b1=b - 1 := by dsimp only [b1,b];rw [Nat.cast_sub (by omega : 1≤ d - m)];simp
 have z6 : b2=b - 2 := by dsimp only [b2,b];rw [Nat.cast_sub (by omega : 2≤ d - m)];simp
 have z7 : ((d - 1 : ℕ) : ℝ)=D+1 := by
  dsimp only [D];have hn : d - 1=d - 2+1 := by omega
  exact_mod_cast hn
 have hm_b : (m : ℝ)+b=D+2 := by
  dsimp only [b,D];have h1 : m+(d - m)=d := by omega
  have h2 : d - 2+2=d := by omega
  have h1' : (m : ℝ)+((d - m : ℕ) : ℝ)=(d : ℝ) := by exact_mod_cast h1
  have h2' : ((d - 2 : ℕ) : ℝ)+2=(d : ℝ) := by exact_mod_cast h2
  linarith
 have z8 : 0< y := by
  dsimp only [y];have : b< (r1 : ℝ) := by dsimp only [b];exact_mod_cast hr1
  exact div_pos (by linarith) (mul_pos z2 z0)
 have z9 : H0=srHY y (r0 : ℝ) (e : ℝ) := by
  simp only [H0,hsrHDef];rw [if_neg (by omega : ¬ r1≤ d - m)];simp only [hsrHY];rfl
 have hμ0_eq : b*xVDef d m θ0=(r1 : ℝ)+H0 := by
  simp only [θ0,hthDef,hxVDef,H0];rw [if_pos (by omega : m≤ d - 2)];have z10 : (d : ℝ) - 1 - (m : ℝ)=((d - 1 - m : ℕ) : ℝ) := by
   rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)];simp
  have hne1 : ((d - 1 - m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega);rw [z10,div_mul_cancel₀ _ hne1];have : (m : ℝ)+(((r1 : ℝ)+srHDef d m r1 r0 e) / b - (m : ℝ))=((r1 : ℝ)+srHDef d m r1 r0 e) / b := by ring
  rw [this,mul_div_cancel₀ _ (ne_of_gt z0)]
 have z11 : xVDef d m θ0=((r1 : ℝ)+H0) / b := by
  rw [eq_div_iff (ne_of_gt z0),mul_comm];exact hμ0_eq
 have z12 : xVDef d (m+1) θ0=(b2*xVDef d m θ0+(D+1)) / b1 := by
  have hθ : θ0=(xVDef d m θ0 - (m : ℝ)) / b1 := by
   rw [z11];simp only [θ0,hthDef,H0];rw [if_pos (by omega : m≤ d - 2)];have hsub : d - 1 - m=d - m - 1 := by omega
   rw [hsub]
  simp only [hxVDef];rw [hθ];have z13 : (d : ℝ)=D+2 := by
   dsimp only [D];have h2 : d - 2+2=d := by omega
   have h2' : ((d - 2 : ℕ) : ℝ)+2=(d : ℝ) := by exact_mod_cast h2
   linarith
  rw [z13];push_cast;field_simp [ne_of_gt z1];have z14 : (m : ℝ)=D+2 - b := by linarith [hm_b]
  rw [z5,z6,z14];ring
 have z15 : xVDef d (m+2) θ0=((b2 - 1)*xVDef d m θ0+2*(D+1)) / b1 := by
  have hθ : θ0=(xVDef d m θ0 - (m : ℝ)) / b1 := by
   rw [z11];simp only [θ0,hthDef,H0];rw [if_pos (by omega : m≤ d - 2)];have hsub : d - 1 - m=d - m - 1 := by omega
   rw [hsub]
  simp only [hxVDef];rw [hθ];have z13 : (d : ℝ)=D+2 := by
   dsimp only [D];have h2 : d - 2+2=d := by omega
   have h2' : ((d - 2 : ℕ) : ℝ)+2=(d : ℝ) := by exact_mod_cast h2
   linarith
  rw [z13];push_cast;field_simp [ne_of_gt z1];have z14 : (m : ℝ)=D+2 - b := by linarith [hm_b]
  rw [z5,z6,z14];ring
 have z16 : 0< A0 := div_pos (by linarith) (by linarith);have z17 : A0≤ (e : ℝ) := by dsimp only [A0];rw [div_le_iff₀ (by linarith)];linarith [hH4]
 have z18 : A0≤ (r0 : ℝ) := by dsimp only [A0];rw [div_le_iff₀ (by linarith)];nlinarith
 have z19 : 0≤ H0 := by
  rw [z9];simp only [hsrHY];have hβ_nn : 0≤ 16*y / (16*y+1) := by positivity
  have hβ_le1 : 16*y / (16*y+1)≤ 1 := by rw [div_le_one (by linarith)];linarith
  have z20 : 0≤ srR A0 (e : ℝ) := by simp only [hsrR];split_ifs <;> positivity
  have z21 : 0≤ min A0 (e : ℝ) := le_min (le_of_lt z16) (le_of_lt z4);nlinarith
 have z22 : H0≤ A0 := by
  rw [z9];simp only [hsrHY];rw [min_eq_left z17];have hβ_nn : 0≤ 16*y / (16*y+1) := by positivity
  have z23 : srR A0 (e : ℝ)≤ A0 := le_trans ((srR_le_min' srR hsrR) (le_of_lt z16) (le_of_lt z4)) (min_le_left _ _);nlinarith
 have z24 : H0≤ (r0 : ℝ) := le_trans z22 z18;have z25 : H0≤ (e : ℝ) := le_trans z22 z17;have z26 : 1< xVDef d m θ0 := by
  rw [z11,one_lt_div z0];have : b< (r1 : ℝ) := by dsimp only [b];exact_mod_cast hr1
  linarith
 have z27 : xVDef d m θ0≤ D+1 := by
  rw [z11,div_le_iff₀ z0];have h1 : ((r1+e : ℕ) : ℝ)≤ (((d - 1)*(d - m) : ℕ) : ℝ) := Nat.cast_le.mpr hr1e;push_cast at h1;rw [z7] at h1;dsimp only [b] at h1 ⊢;linarith
 have hθ0_le1 : θ0≤ 1 := by
  simp only [θ0,hthDef];rw [if_pos (by omega : m≤ d - 2)];have h1 : d - 1 - m=d - m - 1 := by omega
  rw [h1,div_le_one z1];rw [← z11];linarith [z5,hm_b]
 have z28 : (∑ j ∈ Finset.Ico (m+1) (d - 1),↑(d - 1 - j) / (xVDef d j θ0*(xVDef d j θ0 - 1)))≤ b1*((D+1)*b2 / (D*(xVDef d m θ0+(D+1)))) / xVDef d m θ0 := by
  have hB := OMA.R_mo_264127_R1_H2_R1.gap2_BStar_le_XB (d := d) (m := m) (θ := θ0)
   (by omega) hm hmd hθ0_le1 (by have h := z26; simp only [hxVDef] at h; exact h)
  have hmul := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB (le_of_lt z1))
   (le_of_lt (lt_trans zero_lt_one z26))
  have hL : b1*(xVDef d m θ0*(∑ j ∈ Finset.Ico (m+1) (d - 1),↑(d - 1 - j) / (xVDef d j θ0*(xVDef d j θ0 - 1))) / b1) / xVDef d m θ0=∑ j ∈ Finset.Ico (m+1) (d - 1),↑(d - 1 - j) / (xVDef d j θ0*(xVDef d j θ0 - 1)) := by
   field_simp [ne_of_gt z1,ne_of_gt (lt_trans zero_lt_one z26)]
  have hR : b1*(((d - 1 : ℕ) : ℝ)*b2 / (D*(xVDef d m θ0+((d - 1 : ℕ) : ℝ)))) / xVDef d m θ0=b1*((D+1)*b2 / (D*(xVDef d m θ0+(D+1)))) / xVDef d m θ0 := by
   rw [z7]
  rw [← hL,← hR];simp only [hxVDef] at hmul ⊢;exact hmul
 exact ⟨z9,hμ0_eq,z11,z12,z15,z19,z22,z17,z24,z26,z27,hθ0_le1,z28⟩
end

section
include srR hsrR srHY hsrHY
lemma srHY_le_e {y r0 e : ℝ} (hy : 0≤ y) (hr0 : 0≤ r0) (he : 0≤ e) :
 srHY y r0 e≤ e := by
 simp only [hsrHY];have z0 : 0≤ 5*r0 / (5+y) := div_nonneg (by linarith) (by linarith);have hβ_nn : 0≤ 16*y / (16*y+1) := div_nonneg (by linarith) (by linarith);have hβ_le1 : 16*y / (16*y+1)≤ 1 := by rw [div_le_one (by linarith)];linarith
 have hm : min (5*r0 / (5+y)) e≤ e := min_le_right _ _;have hR : srR (5*r0 / (5+y)) e≤ e := le_trans ((srR_le_min' srR hsrR) z0 he) (min_le_right _ _);nlinarith
end

section
include srR hsrR
lemma srR_comm' (A e : ℝ) : srR A e=srR e A := by
 simp only [hsrR];have h : A+e=e+A := add_comm A e;rw [h];split_ifs
 · rfl
 · congr 1;ring
end

section
include srR hsrR srHY hsrHY
lemma srHY_mono_r0_e {y r0 r0' e e' : ℝ} (hy : 0≤ y)
 (hr0 : 0≤ r0) (hr0_le : r0≤ r0') (he : 0≤ e) (he_le : e≤ e') :
 srHY y r0 e≤ srHY y r0' e' := by
 simp only [hsrHY];have z0 : 5*r0 / (5+y)≤ 5*r0' / (5+y) := div_le_div_of_nonneg_right (by linarith) (by linarith);have z1 : 0≤ 5*r0 / (5+y) := div_nonneg (by linarith) (by linarith);have hβ_nn : 0≤ 16*y / (16*y+1) := div_nonneg (by linarith) (by linarith);have hβ_le1 : 16*y / (16*y+1)≤ 1 := by rw [div_le_one (by linarith)];linarith
 have hm : min (5*r0 / (5+y)) e≤ min (5*r0' / (5+y)) e' := min_le_min z0 he_le;have hR1 : srR (5*r0 / (5+y)) e≤ srR (5*r0' / (5+y)) e := (srR_mono_left' srR hsrR) z1 z0 he;have hR2 : srR (5*r0' / (5+y)) e≤ srR (5*r0' / (5+y)) e' := by
  rw [(srR_comm' srR hsrR) (5*r0' / (5+y)) e,(srR_comm' srR hsrR) (5*r0' / (5+y)) e'];exact (srR_mono_left' srR hsrR) he he_le (le_trans z1 z0)
 have hR := le_trans hR1 hR2;nlinarith
end

section
include srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef
set_option maxHeartbeats 800000 in
lemma dmu_bound_H4_le_D (d m r1 r0 e c : ℕ)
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
 dmu≤ D∧dmu≤ (e : ℝ) - H0∧dmu≤ (D+1)*b - ((r1 : ℝ)+H0)∧(c : ℝ)+HW - H0≤ D*(τ*(1 - βW*(dRde A0 (e : ℝ) - mvtE))+(1 - τ)*cW*(1 - βW*(1 - dRdA A0 (e : ℝ) - mvtA))) - gW*(τ / b)∧(c : ℝ)+HW - H0≤ (1 - βW)*((e : ℝ) - A0')+βW*((c : ℝ)*(1 - dRde A0 (e : ℝ)+mvtE)+(D - (c : ℝ))*cW*dRdA A0' (e : ℝ)) - gW*(τ / b) := by
 intro b D y τ yW cW βW A0 A0' gW r mvtA mvtE H0 HW dmu;have z0 : 0< b := Nat.cast_pos.mpr (by omega);have z1 : 0< D := Nat.cast_pos.mpr (by omega);have z2 : (0 : ℝ)< (r0 : ℝ) := Nat.cast_pos.mpr (by omega);have z3 : (0 : ℝ)< (e : ℝ) := Nat.cast_pos.mpr (by omega);have z4 : 0< y := by
  dsimp only [y];have : b< (r1 : ℝ) := by dsimp only [b];exact_mod_cast hr1
  exact div_pos (by linarith) (mul_pos z1 z0)
 have hτ_nn : 0≤ τ := div_nonneg (Nat.cast_nonneg c) (le_of_lt z1);have hτ_le1 : τ≤ 1 := by
  dsimp only [τ,D];rw [div_le_one (Nat.cast_pos.mpr (by omega))];exact_mod_cast hc_D
 have z5 : y≤ yW := by dsimp only [yW];linarith [div_nonneg hτ_nn (le_of_lt z0)]
 have z6 : 0≤ yW := le_trans (le_of_lt z4) z5;have z7 : yW≤ 1 := by
  have hdm1 : ((d - 1 : ℕ) : ℝ)=D+1 := by
   dsimp only [D];have hn : d - 1=d - 2+1 := by omega
   exact_mod_cast hn
  have h1 : (r1 : ℝ)+(c : ℝ)≤ (D+1)*b := by
   have : r1+c≤ (d - 1)*(d - m) := by omega
   have h' : ((r1+c : ℕ) : ℝ)≤ (((d - 1)*(d - m) : ℕ) : ℝ) := Nat.cast_le.mpr this;push_cast at h';rw [hdm1] at h';exact h'
  have z8 : yW=((r1 : ℝ)+(c : ℝ) - b) / (D*b) := by
   dsimp only [yW,y,τ];field_simp [ne_of_gt z1,ne_of_gt z0];ring
  rw [z8,div_le_one (mul_pos z1 z0)];linarith
 have z9 : H0=srHY y (r0 : ℝ) (e : ℝ) := by
  simp only [H0,hsrHDef];rw [if_neg (by omega : ¬ r1≤ d - m)];simp only [hsrHY];rfl
 have z10 : HW=srHY yW ((r0 : ℝ)+(D - (c : ℝ))) ((e : ℝ) - (c : ℝ)) := by
  simp only [HW,hsrHDef];rw [if_neg (by omega : ¬ r1+c≤ d - m)];have z8 : (((r1+c : ℕ) : ℝ) - b) / (D*b)=yW := by
   dsimp only [yW,y,τ];push_cast;field_simp [ne_of_gt z1,ne_of_gt z0];ring
  have z11 : ((r0+d - 2 - c : ℕ) : ℝ)=(r0 : ℝ)+(D - (c : ℝ)) := by
   have h1 : r0+d - 2 - c+c=r0+(d - 2) := by omega
   have h1' : ((r0+d - 2 - c : ℕ) : ℝ)+(c : ℝ)=(r0 : ℝ)+((d - 2 : ℕ) : ℝ) := by exact_mod_cast h1
   dsimp only [D];linarith
  have z12 : ((e - c : ℕ) : ℝ)=(e : ℝ) - (c : ℝ) := Nat.cast_sub hc_e;dsimp only [b,D] at z8 z11 ⊢;rw [z8,z11,z12];simp only [hsrHY]
 have z13 : 0≤ D - (c : ℝ) := by
  have : (c : ℝ)≤ D := by dsimp only [D];exact_mod_cast hc_D
  linarith
 have z14 : 0≤ (e : ℝ) - (c : ℝ) := by
  have : (c : ℝ)≤ (e : ℝ) := Nat.cast_le.mpr hc_e;linarith
 have z15 : HW≤ (e : ℝ) - (c : ℝ) := by
  rw [z10];exact (srHY_le_e srR hsrR srHY hsrHY) z6 (by linarith) z14
 have z16 : 0< A0 := div_pos (by linarith) (by linarith);have z17 : A0≤ (e : ℝ) := by dsimp only [A0];rw [div_le_iff₀ (by linarith)];linarith [hH4]
 have z18 : 0< A0' := div_pos (by linarith) (by linarith);have z19 : A0'≤ A0 := div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith);have z20 : A0'≤ (e : ℝ) := le_trans z19 z17;have z21 : H0≤ (e : ℝ) := by rw [z9];exact (srHY_le_e srR hsrR srHY hsrHY) (le_of_lt z4) (le_of_lt z2) (le_of_lt z3)
 have z22 : 0≤ H0 := by
  rw [z9];simp only [hsrHY];have hβ_nn : 0≤ 16*y / (16*y+1) := by positivity
  have hβ_le1 : 16*y / (16*y+1)≤ 1 := by rw [div_le_one (by linarith)];linarith
  have z23 : 0≤ srR A0 (e : ℝ) := by simp only [hsrR];split_ifs <;> positivity
  have z24 : 0≤ min A0 (e : ℝ) := le_min (le_of_lt z16) (le_of_lt z3);nlinarith
 have z25 : dmu≤ (e : ℝ) - H0 := max_le (by linarith) (by linarith);have z26 : dmu≤ (D+1)*b - ((r1 : ℝ)+H0) := by
  have hdm1 : ((d - 1 : ℕ) : ℝ)=D+1 := by
   dsimp only [D];have hn : d - 1=d - 2+1 := by omega
   exact_mod_cast hn
  have h1 : (r1 : ℝ)+(e : ℝ)≤ (D+1)*b := by
   have h' : ((r1+e : ℕ) : ℝ)≤ (((d - 1)*(d - m) : ℕ) : ℝ) := Nat.cast_le.mpr hr1e;push_cast at h';rw [hdm1] at h';exact h'
  exact le_trans z25 (by linarith)
 have z27 := (srHY_gain_y_H4 srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY) (le_of_lt z4) z5 z2 z3 hH4;dsimp only at z27
 have z28 : yW - y=τ / b := by dsimp only [yW];ring
 rw [z28,← z9] at z27
 set AW := 5*((r0 : ℝ)+(D - (c : ℝ))) / (5+yW);have z29 : AW=A0'+cW*(D - (c : ℝ)) := by dsimp only [AW,A0',cW];ring
 have z30 : 0≤ cW := div_nonneg (by norm_num) (by linarith);have z31 : cW≤ 1 := by dsimp only [cW];rw [div_le_one (by linarith)];linarith
 have hβW_nn : 0≤ βW := div_nonneg (by linarith) (by linarith);have hβW_le1 : βW≤ 1 := by dsimp only [βW];rw [div_le_one (by linarith)];linarith
 have z32 : srR AW ((e : ℝ) - (c : ℝ)) - srR A0' (e : ℝ)≤ cW*(D - (c : ℝ))*dRdA A0' (e : ℝ) - (c : ℝ)*dRde A0' (e : ℝ) := by
  have ht := srR_sub_le_tangent srR hsrR dRdA hdRdA dRde hdRde (A' := AW) (e' := (e : ℝ) - (c : ℝ))
   z18 z3 (by rw [z29];positivity) z14
  have hrhs : (AW - A0')*dRdA A0' (e : ℝ)+((e : ℝ) - (c : ℝ) - (e : ℝ))*dRde A0' (e : ℝ)=cW*(D - (c : ℝ))*dRdA A0' (e : ℝ) - (c : ℝ)*dRde A0' (e : ℝ) := by
   rw [z29];ring
  linarith [ht,hrhs]
 have z33 : HW - srHY yW (r0 : ℝ) (e : ℝ)=(1 - βW)*(min AW ((e : ℝ) - (c : ℝ)) - A0')+βW*(srR AW ((e : ℝ) - (c : ℝ)) - srR A0' (e : ℝ)) := by
  rw [z10];simp only [hsrHY];rw [min_eq_left z20];change (1 - βW)*min AW ((e : ℝ) - (c : ℝ))+βW*srR AW ((e : ℝ) - (c : ℝ)) - ((1 - βW)*A0'+βW*srR A0' (e : ℝ))=_;ring
 have z34 : A0'=r*A0 := by
  dsimp only [A0',r,A0];field_simp [ne_of_gt (by linarith : 0< 5+y),ne_of_gt (by linarith : 0< 5+yW)]
 have z35 : 5 / 6≤ r := by
  dsimp only [r];rw [div_le_div_iff₀ (by norm_num) (by linarith)];linarith
 have z36 : r≤ 1 := by
  dsimp only [r];rw [div_le_one (by linarith)];linarith
 have z37 : dRdA A0' (e : ℝ)≤ dRdA A0 (e : ℝ)+mvtA := by
  rw [z34];linarith [(dRdA_ratio_le_H4 dRdA hdRdA) z35 z36 (le_of_lt z16) z3 z17]
 have z38 : dRde A0 (e : ℝ) - mvtE≤ dRde A0' (e : ℝ) := by
  rw [z34];linarith [(dRde_ratio_le_H4 dRde hdRde) (by linarith) z36 (le_of_lt z16) z3 z17]
 have z39 : min AW ((e : ℝ) - (c : ℝ)) - A0'≤ cW*(D - (c : ℝ)) := by
  have := min_le_left AW ((e : ℝ) - (c : ℝ));linarith [z29]
 have z40 : min AW ((e : ℝ) - (c : ℝ)) - A0'≤ (e : ℝ) - (c : ℝ) - A0' := by
  have := min_le_right AW ((e : ℝ) - (c : ℝ));linarith
 have z41 : (c : ℝ)+HW - H0≤ D*(τ*(1 - βW*(dRde A0 (e : ℝ) - mvtE))+(1 - τ)*cW*(1 - βW*(1 - dRdA A0 (e : ℝ) - mvtA))) - gW*(τ / b) := by
  have hm1 := mul_le_mul_of_nonneg_left z39 (sub_nonneg.mpr hβW_le1);have hm2 := mul_le_mul_of_nonneg_left z32 hβW_nn;have hid1 : (c : ℝ)+((1 - βW)*(cW*(D - (c : ℝ)))+βW*(cW*(D - (c : ℝ))*dRdA A0' (e : ℝ) - (c : ℝ)*dRde A0' (e : ℝ)))=(c : ℝ)*(1 - βW*dRde A0' (e : ℝ))+(D - (c : ℝ))*cW*(1 - βW*(1 - dRdA A0' (e : ℝ))) := by ring
  have h1 : (c : ℝ)+(HW - srHY yW (r0 : ℝ) (e : ℝ))≤ (c : ℝ)*(1 - βW*dRde A0' (e : ℝ))+(D - (c : ℝ))*cW*(1 - βW*(1 - dRdA A0' (e : ℝ))) := by
   rw [z33];linarith
  have h2 : (c : ℝ)*(1 - βW*dRde A0' (e : ℝ))≤ (c : ℝ)*(1 - βW*(dRde A0 (e : ℝ) - mvtE)) := by
   have : βW*(dRde A0 (e : ℝ) - mvtE)≤ βW*dRde A0' (e : ℝ) := mul_le_mul_of_nonneg_left z38 hβW_nn;exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg c)
  have h3 : (D - (c : ℝ))*cW*(1 - βW*(1 - dRdA A0' (e : ℝ)))≤ (D - (c : ℝ))*cW*(1 - βW*(1 - dRdA A0 (e : ℝ) - mvtA)) := by
   have : βW*(1 - dRdA A0 (e : ℝ) - mvtA)≤ βW*(1 - dRdA A0' (e : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hβW_nn;exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg z13 z30)
  have z42 : D*(τ*(1 - βW*(dRde A0 (e : ℝ) - mvtE))+(1 - τ)*cW*(1 - βW*(1 - dRdA A0 (e : ℝ) - mvtA)))=(c : ℝ)*(1 - βW*(dRde A0 (e : ℝ) - mvtE))+(D - (c : ℝ))*cW*(1 - βW*(1 - dRdA A0 (e : ℝ) - mvtA)) := by
   dsimp only [τ];field_simp [ne_of_gt z1]
  linarith [z27,h1,h2,h3,z42]
 have z43 : dmu≤ D := by
  refine max_le (le_of_lt z1) ?_
  have hm1 := mul_le_mul_of_nonneg_left z39 (sub_nonneg.mpr hβW_le1);have hm2 := mul_le_mul_of_nonneg_left z32 hβW_nn;have hid1 : (c : ℝ)+((1 - βW)*(cW*(D - (c : ℝ)))+βW*(cW*(D - (c : ℝ))*dRdA A0' (e : ℝ) - (c : ℝ)*dRde A0' (e : ℝ)))=(c : ℝ)*(1 - βW*dRde A0' (e : ℝ))+(D - (c : ℝ))*cW*(1 - βW*(1 - dRdA A0' (e : ℝ))) := by ring
  have h1 : (c : ℝ)+(HW - srHY yW (r0 : ℝ) (e : ℝ))≤ (c : ℝ)*(1 - βW*dRde A0' (e : ℝ))+(D - (c : ℝ))*cW*(1 - βW*(1 - dRdA A0' (e : ℝ))) := by
   rw [z33];linarith
  have z44 : 0≤ dRde A0' (e : ℝ) := by simp only [hdRde];positivity
  have z45 : 0≤ dRdA A0' (e : ℝ) := by simp only [hdRdA];positivity
  have z46 : dRdA A0' (e : ℝ)≤ 1 := (dRdA_le_one dRdA hdRdA) (le_of_lt z18) (le_of_lt z3) (by linarith);have z47 : srHY yW (r0 : ℝ) (e : ℝ)≤ H0 := by
   rw [z9];exact (srHY_antitone srR hsrR srHY hsrHY) (le_of_lt z4) z5 (le_of_lt z2) (le_of_lt z3)
  have z48 : 1 - βW*dRde A0' (e : ℝ)≤ 1 := by linarith [mul_nonneg hβW_nn z44]
  have hc1 : (c : ℝ)*(1 - βW*dRde A0' (e : ℝ))≤ (c : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg c) z48;have h0 : 1 - βW*(1 - dRdA A0' (e : ℝ))≤ 1 := by linarith [mul_nonneg hβW_nn (sub_nonneg.mpr z46)]
  have h0' : 0≤ 1 - βW*(1 - dRdA A0' (e : ℝ)) := by
   have : βW*(1 - dRdA A0' (e : ℝ))≤ 1 := mul_le_one₀ hβW_le1 (by linarith) (by linarith);linarith
  have hcW' : cW*(1 - βW*(1 - dRdA A0' (e : ℝ)))≤ 1 := mul_le_one₀ z31 h0' h0;have hc2 : (D - (c : ℝ))*cW*(1 - βW*(1 - dRdA A0' (e : ℝ)))≤ D - (c : ℝ) := by
   rw [mul_assoc];exact mul_le_of_le_one_right z13 hcW'
  linarith
 have z49 : (c : ℝ)+HW - H0≤ (1 - βW)*((e : ℝ) - A0')+βW*((c : ℝ)*(1 - dRde A0 (e : ℝ)+mvtE)+(D - (c : ℝ))*cW*dRdA A0' (e : ℝ)) - gW*(τ / b) := by
  have hm1 := mul_le_mul_of_nonneg_left z40 (sub_nonneg.mpr hβW_le1);have hm2 := mul_le_mul_of_nonneg_left z32 hβW_nn;have hid2 : (c : ℝ)+((1 - βW)*((e : ℝ) - (c : ℝ) - A0')+βW*(cW*(D - (c : ℝ))*dRdA A0' (e : ℝ) - (c : ℝ)*dRde A0' (e : ℝ)))=(1 - βW)*((e : ℝ) - A0')+βW*((c : ℝ)*(1 - dRde A0' (e : ℝ))+(D - (c : ℝ))*cW*dRdA A0' (e : ℝ)) := by ring
  have h1 : (c : ℝ)+(HW - srHY yW (r0 : ℝ) (e : ℝ))≤ (1 - βW)*((e : ℝ) - A0')+βW*((c : ℝ)*(1 - dRde A0' (e : ℝ))+(D - (c : ℝ))*cW*dRdA A0' (e : ℝ)) := by
   rw [z33];linarith
  have h2 : (c : ℝ)*(1 - dRde A0' (e : ℝ))≤ (c : ℝ)*(1 - dRde A0 (e : ℝ)+mvtE) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg c);have h3 : βW*((c : ℝ)*(1 - dRde A0' (e : ℝ))+(D - (c : ℝ))*cW*dRdA A0' (e : ℝ))≤ βW*((c : ℝ)*(1 - dRde A0 (e : ℝ)+mvtE)+(D - (c : ℝ))*cW*dRdA A0' (e : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hβW_nn;linarith [z27,h1,h3]
 exact ⟨z43,z25,z26,z41,z49⟩
end

section
include srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef
set_option maxHeartbeats 800000 in
lemma dmu_bound_H4_eq_Dp1 (d m r1 r0 e : ℕ)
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
 d - m=d - 1∧dmu≤ D+1∧dmu≤ (e : ℝ) - H0∧dmu≤ (D+1)*b - ((r1 : ℝ)+H0)∧((d - 1 : ℕ) : ℝ)+HW - H0≤ (D+1)*(1 - βW*(dRde A0 (e : ℝ) - mvtE)) - cW*(1 - βW*(1 - dRdA A0 (e : ℝ))) - gW*(τ / b)∧((d - 1 : ℕ) : ℝ)+HW - H0≤ (1 - βW)*((e : ℝ) - A0')+βW*((D+1)*(1 - dRde A0 (e : ℝ)+mvtE) - cW*dRdA A0 (e : ℝ)) - gW*(τ / b) := by
 intro b D y τ yW cW βW A0 A0' gW r mvtE H0 HW dmu;have z0 : d - m=d - 1 := by omega
 have z1 : 0< b := Nat.cast_pos.mpr (by omega);have z2 : 0< D := Nat.cast_pos.mpr (by omega);have z3 : (0 : ℝ)< (r0 : ℝ) := Nat.cast_pos.mpr (by omega);have z4 : (0 : ℝ)< (e : ℝ) := Nat.cast_pos.mpr (by omega);have hdm1 : ((d - 1 : ℕ) : ℝ)=D+1 := by
  dsimp only [D];have hn : d - 1=d - 2+1 := by omega
  exact_mod_cast hn
 have z5 : 0< y := by
  dsimp only [y];have : b< (r1 : ℝ) := by dsimp only [b];exact_mod_cast hr1
  exact div_pos (by linarith) (mul_pos z2 z1)
 have hτ_nn : 0≤ τ := div_nonneg (by linarith) (le_of_lt z2);have z6 : y≤ yW := by dsimp only [yW];linarith [div_nonneg hτ_nn (le_of_lt z1)]
 have z7 : 0≤ yW := le_trans (le_of_lt z5) z6;have z8 : yW≤ 1 := by
  have h1 : (r1 : ℝ)+(D+1)≤ (D+1)*b := by
   have : r1+(d - 1)≤ (d - 1)*(d - m) := by omega
   have h' : ((r1+(d - 1) : ℕ) : ℝ)≤ (((d - 1)*(d - m) : ℕ) : ℝ) := Nat.cast_le.mpr this;push_cast at h';rw [hdm1] at h';exact h'
  have z9 : yW=((r1 : ℝ)+(D+1) - b) / (D*b) := by
   dsimp only [yW,y,τ];field_simp [ne_of_gt z2,ne_of_gt z1];ring
  rw [z9,div_le_one (mul_pos z2 z1)];linarith
 have z10 : H0=srHY y (r0 : ℝ) (e : ℝ) := by
  simp only [H0,hsrHDef];rw [if_neg (by omega : ¬ r1≤ d - m)];simp only [hsrHY];rfl
 have z11 : r0+d - 2 - (d - 1)=r0 - 1 := by omega
 have z12 : HW=srHY yW ((r0 : ℝ) - 1) ((e : ℝ) - (D+1)) := by
  simp only [HW,hsrHDef];rw [if_neg (by omega : ¬ r1+(d - 1)≤ d - m),z11];have z9 : (((r1+(d - 1) : ℕ) : ℝ) - b) / (D*b)=yW := by
   dsimp only [yW,y,τ];push_cast;rw [hdm1];field_simp [ne_of_gt z2,ne_of_gt z1];ring
  have z13 : ((r0 - 1 : ℕ) : ℝ)=(r0 : ℝ) - 1 := by rw [Nat.cast_sub hr0];simp
  have z14 : ((e - (d - 1) : ℕ) : ℝ)=(e : ℝ) - (D+1) := by rw [Nat.cast_sub hc_e,hdm1]
  dsimp only [b,D] at z9 ⊢;rw [z9,z13,z14];simp only [hsrHY];rfl
 have z15 : 0≤ (r0 : ℝ) - 1 := by
  have : (1 : ℝ)≤ (r0 : ℝ) := by exact_mod_cast hr0
  linarith
 have z16 : 0≤ (e : ℝ) - (D+1) := by
  have : ((d - 1 : ℕ) : ℝ)≤ (e : ℝ) := Nat.cast_le.mpr hc_e;rw [hdm1] at this;linarith
 have z17 : HW≤ (e : ℝ) - (D+1) := by
  rw [z12];exact (srHY_le_e srR hsrR srHY hsrHY) z7 z15 z16
 have z18 : HW≤ H0 := by
  rw [z12,z10];have h1 := (srHY_mono_r0_e srR hsrR srHY hsrHY) z7 z15 (by linarith : (r0 : ℝ) - 1≤ (r0 : ℝ))
   z16 (by linarith : (e : ℝ) - (D+1)≤ (e : ℝ))
  have h2 := (srHY_antitone srR hsrR srHY hsrHY) (le_of_lt z5) z6 (le_of_lt z3) (le_of_lt z4);exact le_trans h1 h2
 have z19 : dmu≤ D+1 := max_le (by linarith) (by rw [hdm1];linarith);have z20 : H0≤ (e : ℝ) := by rw [z10];exact (srHY_le_e srR hsrR srHY hsrHY) (le_of_lt z5) (le_of_lt z3) (le_of_lt z4)
 have z21 : dmu≤ (e : ℝ) - H0 := max_le (by linarith) (by rw [hdm1];linarith);have z22 : dmu≤ (D+1)*b - ((r1 : ℝ)+H0) := by
  have h1 : (r1 : ℝ)+(e : ℝ)≤ (D+1)*b := by
   have h' : ((r1+e : ℕ) : ℝ)≤ (((d - 1)*(d - m) : ℕ) : ℝ) := Nat.cast_le.mpr hr1e;push_cast at h';rw [hdm1] at h';exact h'
  exact le_trans z21 (by linarith)
 have z23 : 0< A0 := div_pos (by linarith) (by linarith);have z24 : A0≤ (e : ℝ) := by dsimp only [A0];rw [div_le_iff₀ (by linarith)];linarith [hH4]
 have z25 : 0< A0' := div_pos (by linarith) (by linarith);have z26 : A0'≤ A0 := div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith);have z27 : A0'≤ (e : ℝ) := le_trans z26 z24;have z28 := (srHY_gain_y_H4 srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY) (le_of_lt z5) z6 z3 z4 hH4;dsimp only at z28
 have z29 : yW - y=τ / b := by dsimp only [yW];ring
 rw [z29,← z10] at z28
 set AW := 5*((r0 : ℝ) - 1) / (5+yW);have z30 : AW=A0' - cW := by dsimp only [AW,A0',cW];ring
 have z31 : 0≤ AW := div_nonneg (by linarith) (by linarith);have z32 : 0≤ cW := div_nonneg (by norm_num) (by linarith);have hβW_nn : 0≤ βW := div_nonneg (by linarith) (by linarith);have hβW_le1 : βW≤ 1 := by dsimp only [βW];rw [div_le_one (by linarith)];linarith
 have z33 : srR AW ((e : ℝ) - (D+1)) - srR A0' (e : ℝ)≤ -cW*dRdA A0' (e : ℝ) - (D+1)*dRde A0' (e : ℝ) := by
  have ht := srR_sub_le_tangent srR hsrR dRdA hdRdA dRde hdRde (A' := AW) (e' := (e : ℝ) - (D+1))
   z25 z4 z31 z16
  have hrhs : (AW - A0')*dRdA A0' (e : ℝ)+((e : ℝ) - (D+1) - (e : ℝ))*dRde A0' (e : ℝ)=-cW*dRdA A0' (e : ℝ) - (D+1)*dRde A0' (e : ℝ) := by
   rw [z30];ring
  linarith [ht,hrhs]
 have z34 : dRdA A0 (e : ℝ)≤ dRdA A0' (e : ℝ) := (dRdA_anti_A dRdA hdRdA) z25 z26 z4;have z35 : A0'=r*A0 := by
  dsimp only [A0',r,A0];field_simp [ne_of_gt (by linarith : 0< 5+y),ne_of_gt (by linarith : 0< 5+yW)]
 have z36 : 5 / 6≤ r := by
  dsimp only [r];rw [div_le_div_iff₀ (by norm_num) (by linarith)];linarith
 have z37 : r≤ 1 := by
  dsimp only [r];rw [div_le_one (by linarith)];linarith
 have z38 : dRde A0 (e : ℝ) - mvtE≤ dRde A0' (e : ℝ) := by
  rw [z35];linarith [(dRde_ratio_le_H4 dRde hdRde) (by linarith) z37 (le_of_lt z23) z4 z24]
 have z39 : HW - srHY yW (r0 : ℝ) (e : ℝ)=(1 - βW)*(min AW ((e : ℝ) - (D+1)) - A0')+βW*(srR AW ((e : ℝ) - (D+1)) - srR A0' (e : ℝ)) := by
  rw [z12];simp only [hsrHY];rw [min_eq_left z27];change (1 - βW)*min AW ((e : ℝ) - (D+1))+βW*srR AW ((e : ℝ) - (D+1)) - ((1 - βW)*A0'+βW*srR A0' (e : ℝ))=_;ring
 have z40 : min AW ((e : ℝ) - (D+1)) - A0'≤ -cW := by
  have := min_le_left AW ((e : ℝ) - (D+1));linarith [z30]
 have z41 : min AW ((e : ℝ) - (D+1)) - A0'≤ (e : ℝ) - (D+1) - A0' := by
  have := min_le_right AW ((e : ℝ) - (D+1));linarith
 have hR' : srR AW ((e : ℝ) - (D+1)) - srR A0' (e : ℝ)≤ -cW*dRdA A0 (e : ℝ) - (D+1)*(dRde A0 (e : ℝ) - mvtE) := by
  have h1 := mul_le_mul_of_nonneg_left z34 z32;have h2 := mul_le_mul_of_nonneg_left z38 (by linarith : 0≤ D+1);linarith [z33,h1,h2]
 have z42 : ((d - 1 : ℕ) : ℝ)+HW - H0≤ (D+1)*(1 - βW*(dRde A0 (e : ℝ) - mvtE)) - cW*(1 - βW*(1 - dRdA A0 (e : ℝ))) - gW*(τ / b) := by
  rw [hdm1];have hm1 := mul_le_mul_of_nonneg_left z40 (sub_nonneg.mpr hβW_le1);have hm2 := mul_le_mul_of_nonneg_left hR' hβW_nn;have hid1 : (D+1)+((1 - βW)*(-cW)+βW*(-cW*dRdA A0 (e : ℝ) - (D+1)*(dRde A0 (e : ℝ) - mvtE)))=(D+1)*(1 - βW*(dRde A0 (e : ℝ) - mvtE)) - cW*(1 - βW*(1 - dRdA A0 (e : ℝ))) := by ring
  linarith [z28,z39,hm1,hm2,hid1]
 have z43 : ((d - 1 : ℕ) : ℝ)+HW - H0≤ (1 - βW)*((e : ℝ) - A0')+βW*((D+1)*(1 - dRde A0 (e : ℝ)+mvtE) - cW*dRdA A0 (e : ℝ)) - gW*(τ / b) := by
  rw [hdm1];have hm1 := mul_le_mul_of_nonneg_left z41 (sub_nonneg.mpr hβW_le1);have hm2 := mul_le_mul_of_nonneg_left hR' hβW_nn;have hid2 : (D+1)+((1 - βW)*((e : ℝ) - (D+1) - A0')+βW*(-cW*dRdA A0 (e : ℝ) - (D+1)*(dRde A0 (e : ℝ) - mvtE)))=(1 - βW)*((e : ℝ) - A0')+βW*((D+1)*(1 - dRde A0 (e : ℝ)+mvtE) - cW*dRdA A0 (e : ℝ)) := by ring
  linarith [z28,z39,hm1,hm2,hid2]
 exact ⟨z0,z19,z21,z22,z42,z43⟩
end

lemma B1W_int_step {p X0 XW t Δ : ℝ} (hp : 0≤ p) (_hp1 : p< 1)
 (hX0 : p< X0) (hXW : X0≤ XW) (hXW1 : XW< 1)
 (hDW_pos : 0< (XW - X0)+p*(1 - XW)) (hΔ : 0≤ Δ)
 (htL : 0≤ t - Δ / 2) (htR : t+Δ / 2≤ 1) :
 Δ*((1 - t) / ((XW+t*(1 - XW))*(X0 - p+t*(1 - X0))))≤ ∫ s in (t - Δ / 2)..(t+Δ / 2),(1 - s) / ((XW+s*(1 - XW))*(X0 - p+s*(1 - X0))) := by
 have hle : t - Δ / 2≤ t+Δ / 2 := by linarith
 have z0 : X0< 1 := lt_of_le_of_lt hXW hXW1;set α0 := 1 - X0;set αW := 1 - XW;set DW := (XW - X0)+p*αW;have hDW_pos : 0< DW := hDW_pos;have hα0_pos : 0< α0 := sub_pos.mpr z0;have hαW_pos : 0< αW := sub_pos.mpr hXW1;have z1 : ∀ s ∈ Set.Icc (0 : ℝ) 1,0< X0 - p+s*α0 := fun s hs => by
  have : 0< X0 - p := sub_pos.mpr hX0;nlinarith [hs.1]
 have z2 : ∀ s ∈ Set.Icc (0 : ℝ) 1,0< XW+s*αW := fun s hs => by
  have : 0< XW := lt_of_lt_of_le (lt_of_le_of_lt hp hX0) hXW;nlinarith [hs.1]
 have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith,by linarith⟩
 set gW : ℝ→ ℝ := fun s => (1 - s) / ((XW+s*αW)*(X0 - p+s*α0));set fp : ℝ := (-(1 - p)*α0 / (X0 - p+t*α0) ^ 2+αW / (XW+t*αW) ^ 2) / DW;have hpf : ∀ s ∈ Set.Icc (0 : ℝ) 1,gW s=((1 - p) / (X0 - p+s*α0) - 1 / (XW+s*αW)) / DW := by
  intro s hs;have h1 := z1 s hs;have h2 := z2 s hs;dsimp only [gW];rw [div_sub_div _ _ (ne_of_gt h1) (ne_of_gt h2),div_div,mul_comm (X0 - p+s*α0) (XW+s*αW)];have hnum : (1 - p)*(XW+s*αW) - (X0 - p+s*α0)*1=(1 - s)*DW := by
   dsimp only [DW,α0,αW];ring
  rw [hnum,mul_div_mul_right _ _ (ne_of_gt hDW_pos)]
 have htan : ∀ s ∈ Set.Icc (t - Δ / 2) (t+Δ / 2),gW t+fp*(s - t)≤ gW s := by
  intro s hs;have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans htL hs.1,le_trans hs.2 htR⟩;have hu0s := z1 s hs01;have huWs := z2 s hs01;have hu0t := z1 t ht01;have huWt := z2 t ht01;rw [hpf s hs01,hpf t ht01];set a1 := X0 - p+s*α0;set a2 := X0 - p+t*α0;set b1 := XW+s*αW;set b2 := XW+t*αW;have ha1 : a1 ≠ 0 := ne_of_gt hu0s;have ha2 : a2 ≠ 0 := ne_of_gt hu0t;have hb1 : b1 ≠ 0 := ne_of_gt huWs;have hb2 : b2 ≠ 0 := ne_of_gt huWt;have z3 : 1 / a1 - 1 / a2+α0*(s - t) / a2 ^ 2=α0 ^ 2*(s - t) ^ 2 / (a1*a2 ^ 2) := by
   have z4 : a1 - a2=α0*(s - t) := by dsimp only [a1,a2];ring
   rw [eq_div_iff (mul_ne_zero ha1 (pow_ne_zero 2 ha2))];field_simp [ha1,ha2];nlinarith [z4]
  have z5 : 1 / b1 - 1 / b2+αW*(s - t) / b2 ^ 2=αW ^ 2*(s - t) ^ 2 / (b1*b2 ^ 2) := by
   have z6 : b1 - b2=αW*(s - t) := by dsimp only [b1,b2];ring
   rw [eq_div_iff (mul_ne_zero hb1 (pow_ne_zero 2 hb2))];field_simp [hb1,hb2];nlinarith [z6]
  have z7 : ((1 - p) / a1 - 1 / b1) / DW - (((1 - p) / a2 - 1 / b2) / DW+fp*(s - t))=(s - t) ^ 2 / DW*(((1 - p)*α0 ^ 2*b1*b2 ^ 2 - αW ^ 2*a1*a2 ^ 2) / (a1*a2 ^ 2*b1*b2 ^ 2)) := by
   have hfp : fp*(s - t)=(-(1 - p)*(α0*(s - t) / a2 ^ 2)+αW*(s - t) / b2 ^ 2) / DW := by
    dsimp only [fp,a2,b2];ring
   rw [hfp];have z8 : ((1 - p) / a1 - 1 / b1) / DW - (((1 - p) / a2 - 1 / b2) / DW+(-(1 - p)*(α0*(s - t) / a2 ^ 2)+αW*(s - t) / b2 ^ 2) / DW)=((1 - p)*(1 / a1 - 1 / a2+α0*(s - t) / a2 ^ 2) - (1 / b1 - 1 / b2+αW*(s - t) / b2 ^ 2)) / DW := by ring
   rw [z8,z3,z5];field_simp [ne_of_gt hDW_pos,ha1,ha2,hb1,hb2]
  have h1 : X0 - p+s*α0≤ (1 - p)*(XW+s*αW) := by
   have hs0 := hs01.1;have hs1 := hs01.2;dsimp only [α0,αW];nlinarith
  have h2 : X0 - p+t*α0≤ XW+t*αW := by
   have ht0 := ht01.1;have ht1 := ht01.2;dsimp only [α0,αW];nlinarith
  have h2sq : (X0 - p+t*α0) ^ 2≤ (XW+t*αW) ^ 2 := pow_le_pow_left₀ (le_of_lt hu0t) h2 2;have hα_sq : αW ^ 2≤ α0 ^ 2 := pow_le_pow_left₀ (le_of_lt hαW_pos) (by dsimp only [α0,αW];linarith) 2;have z9 : (X0 - p+s*α0)*(X0 - p+t*α0) ^ 2≤ (1 - p)*(XW+s*αW)*(XW+t*αW) ^ 2 := mul_le_mul h1 h2sq (sq_nonneg _) (mul_nonneg (by linarith) (le_of_lt huWs));have z10 : αW ^ 2*((X0 - p+s*α0)*(X0 - p+t*α0) ^ 2)≤ α0 ^ 2*((1 - p)*(XW+s*αW)*(XW+t*αW) ^ 2) := mul_le_mul hα_sq z9 (mul_nonneg (le_of_lt hu0s) (sq_nonneg _)) (sq_nonneg _);have z11 : 0≤ (1 - p)*α0 ^ 2*(XW+s*αW)*(XW+t*αW) ^ 2 - αW ^ 2*(X0 - p+s*α0)*(X0 - p+t*α0) ^ 2 := by linarith
  have z12 : 0< (X0 - p+s*α0)*(X0 - p+t*α0) ^ 2*(XW+s*αW)*(XW+t*αW) ^ 2 := by
   positivity
  have hnn : 0≤ (s - t) ^ 2 / DW*(((1 - p)*α0 ^ 2*(XW+s*αW)*(XW+t*αW) ^ 2 - αW ^ 2*(X0 - p+s*α0)*(X0 - p+t*α0) ^ 2) / ((X0 - p+s*α0)*(X0 - p+t*α0) ^ 2*(XW+s*αW)*(XW+t*αW) ^ 2)) := mul_nonneg (div_nonneg (sq_nonneg _) (le_of_lt hDW_pos)) (div_nonneg z11 (le_of_lt z12));linarith [z7,hnn]
 have z13 : (∫ s in (t - Δ / 2)..(t+Δ / 2),(gW t+fp*(s - t)))=Δ*gW t := by
  have z14 : ∀ s ∈ Set.uIcc (t - Δ / 2) (t+Δ / 2),HasDerivAt (fun s => gW t*(s - t)+fp*(s - t) ^ 2 / 2) (gW t+fp*(s - t)) s := by
   intro s _;have h1 : HasDerivAt (fun s : ℝ => gW t*(s - t)) (gW t) s := (((hasDerivAt_id s).sub_const t).const_mul _).congr_deriv (by ring);have h2 : HasDerivAt (fun s : ℝ => fp*(s - t) ^ 2 / 2) (fp*(s - t)) s := (((((hasDerivAt_id s).sub_const t).pow 2).const_mul fp).div_const 2).congr_deriv (by dsimp only [id];ring);exact h1.add h2
  have z15 : ContinuousOn (fun s => gW t+fp*(s - t)) (Set.uIcc (t - Δ / 2) (t+Δ / 2)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt z14 z15.intervalIntegrable];ring
 have z16 : ContinuousOn gW (Set.Icc (t - Δ / 2) (t+Δ / 2)) := by
  intro s hs;have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans htL hs.1,le_trans hs.2 htR⟩;exact (continuousAt_const.sub continuousAt_id).div
   ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).mul
    (continuousAt_const.add (continuousAt_id.mul continuousAt_const)))
   (ne_of_gt (mul_pos (z2 s hs01) (z1 s hs01))) |>.continuousWithinAt
 have z17 : ContinuousOn (fun s => gW t+fp*(s - t)) (Set.Icc (t - Δ / 2) (t+Δ / 2)) := by fun_prop
 change Δ*gW t≤ ∫ s in (t - Δ / 2)..(t+Δ / 2),gW s;rw [← z13];exact intervalIntegral.integral_mono_on hle
  (z17.intervalIntegrable_of_Icc hle) (z16.intervalIntegrable_of_Icc hle) htan

lemma B1W_int_eval {p X0 XW a c : ℝ} (hp : 0≤ p)
 (hX0 : p< X0) (hXW : X0≤ XW) (hXW1 : XW< 1)
 (hDW_pos : 0< (XW - X0)+p*(1 - XW))
 (ha0 : 0≤ a) (hac : a≤ c) (_hc1 : c≤ 1) :
 let α0 := 1 - X0
 let αW := 1 - XW
 let DW := (XW - X0)+p*αW
 let u0a := X0 - p+a*α0
 let uWa := XW+a*αW
 let uWc := XW+c*αW
 let zW := (c - a) / (u0a*uWc)
 (∫ s in a..c,(1 - s) / ((XW+s*αW)*(X0 - p+s*α0)))=(1 - p) / α0*(Real.log (1+DW*zW) / DW) - Real.log (uWc / uWa) / (α0*αW) := by
 intro α0 αW DW u0a uWa uWc zW;have z0 : X0< 1 := lt_of_le_of_lt hXW hXW1;have hα0_pos : 0< α0 := sub_pos.mpr z0;have hαW_pos : 0< αW := sub_pos.mpr hXW1;have hDW_pos : 0< DW := hDW_pos;have z1 : ∀ s ∈ Set.Icc a c,0< X0 - p+s*α0 := fun s hs => by
  have : 0< X0 - p := sub_pos.mpr hX0;have : 0≤ s := le_trans ha0 hs.1;nlinarith
 have z2 : ∀ s ∈ Set.Icc a c,0< XW+s*αW := fun s hs => by
  have : 0< XW := lt_of_lt_of_le (lt_of_le_of_lt hp hX0) hXW;have : 0≤ s := le_trans ha0 hs.1;nlinarith
 have z3 : ∀ s ∈ Set.uIcc a c,HasDerivAt (fun s => ((1 - p) / α0*Real.log (X0 - p+s*α0) - (1 / αW)*Real.log (XW+s*αW)) / DW)
  ((1 - s) / ((XW+s*αW)*(X0 - p+s*α0))) s := by
  intro s hs;rw [Set.uIcc_of_le hac] at hs;have h1p := z1 s hs;have h2p := z2 s hs;have ha1 : HasDerivAt (fun s : ℝ => X0 - p+s*α0) α0 s := (((hasDerivAt_id s).mul_const α0).const_add (X0 - p)).congr_deriv (by ring);have ha2 : HasDerivAt (fun s : ℝ => (1 - p) / α0*Real.log (X0 - p+s*α0))
   ((1 - p) / α0*(α0 / (X0 - p+s*α0))) s := (ha1.log (ne_of_gt h1p)).const_mul _
  have hb1 : HasDerivAt (fun s : ℝ => XW+s*αW) αW s := (((hasDerivAt_id s).mul_const αW).const_add XW).congr_deriv (by ring);have hb2 : HasDerivAt (fun s : ℝ => (1 / αW)*Real.log (XW+s*αW))
   ((1 / αW)*(αW / (XW+s*αW))) s := (hb1.log (ne_of_gt h2p)).const_mul _
  refine ((ha2.sub hb2).div_const DW).congr_deriv ?_
  set v0 := X0 - p+s*α0;set vW := XW+s*αW;have hv0 : v0 ≠ 0 := ne_of_gt h1p;have hvW : vW ≠ 0 := ne_of_gt h2p;have ht1 : (1 - p) / α0*(α0 / v0)=(1 - p) / v0 := by field_simp [ne_of_gt hα0_pos,hv0]
  have ht2 : 1 / αW*(αW / vW)=1 / vW := by field_simp [ne_of_gt hαW_pos,hvW]
  rw [ht1,ht2,div_sub_div _ _ hv0 hvW,div_div,mul_comm vW v0];have hnum : (1 - p)*vW - v0*1=(1 - s)*DW := by dsimp only [v0,vW,DW,α0,αW];ring
  rw [hnum];field_simp [ne_of_gt hDW_pos,hv0,hvW]
 have z4 : ContinuousOn (fun s => (1 - s) / ((XW+s*αW)*(X0 - p+s*α0))) (Set.Icc a c) := by
  intro s hs;exact (continuousAt_const.sub continuousAt_id).div
   ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).mul
    (continuousAt_const.add (continuousAt_id.mul continuousAt_const)))
   (ne_of_gt (mul_pos (z2 s hs) (z1 s hs))) |>.continuousWithinAt
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt z3 (z4.intervalIntegrable_of_Icc hac)];have z5 : 0< u0a := z1 a (Set.left_mem_Icc.mpr hac);have z6 : 0< X0 - p+c*α0 := z1 c (Set.right_mem_Icc.mpr hac);have z7 : 0< uWa := z2 a (Set.left_mem_Icc.mpr hac);have z8 : 0< uWc := z2 c (Set.right_mem_Icc.mpr hac);have z9 : Real.log (X0 - p+c*α0) - Real.log u0a=Real.log ((X0 - p+c*α0) / u0a) := (Real.log_div (ne_of_gt z6) (ne_of_gt z5)).symm;have z10 : Real.log uWc - Real.log uWa=Real.log (uWc / uWa) := (Real.log_div (ne_of_gt z8) (ne_of_gt z7)).symm;have hrat : (X0 - p+c*α0) / u0a=(uWc / uWa)*(1+DW*zW) := by
  have hmul : (uWc / uWa)*(1+DW*zW)=(u0a*uWc+(c - a)*DW) / (u0a*uWa) := by
   dsimp only [zW];field_simp [ne_of_gt z5,ne_of_gt z7,ne_of_gt z8]
  rw [hmul,eq_div_iff (ne_of_gt (mul_pos z5 z7)),div_mul_eq_mul_div,div_eq_iff (ne_of_gt z5)];dsimp only [DW,u0a,uWa,uWc,α0,αW];ring
 have h1pz : 0< 1+DW*zW := by
  have : 0≤ DW*zW := mul_nonneg (le_of_lt hDW_pos)
   (div_nonneg (sub_nonneg.mpr hac) (mul_nonneg (le_of_lt z5) (le_of_lt z8)))
  linarith
 have z11 : Real.log ((X0 - p+c*α0) / u0a)=Real.log (uWc / uWa)+Real.log (1+DW*zW) := by
  rw [hrat,Real.log_mul (ne_of_gt (div_pos z8 z7)) (ne_of_gt h1pz)]
 have z12 : (1 - p) / α0 - 1 / αW=-DW / (α0*αW) := by
  rw [div_sub_div _ _ (ne_of_gt hα0_pos) (ne_of_gt hαW_pos)];congr 1;dsimp only [DW,α0,αW];ring
 have hrew : ((1 - p) / α0*Real.log (X0 - p+c*α0) - 1 / αW*Real.log uWc) / DW - ((1 - p) / α0*Real.log u0a - 1 / αW*Real.log uWa) / DW=((1 - p) / α0*(Real.log (X0 - p+c*α0) - Real.log u0a) - 1 / αW*(Real.log uWc - Real.log uWa)) / DW := by ring
 rw [hrew,z9,z10,z11];have z13 : ((1 - p) / α0*(Real.log (uWc / uWa)+Real.log (1+DW*zW)) - 1 / αW*Real.log (uWc / uWa)) / DW=(1 - p) / α0*(Real.log (1+DW*zW) / DW)+((1 - p) / α0 - 1 / αW)*Real.log (uWc / uWa) / DW := by ring
 rw [z13,z12];field_simp [ne_of_gt hDW_pos,ne_of_gt hα0_pos,ne_of_gt hαW_pos];ring

lemma B1W_int_step_zero {X0 t Δ : ℝ} (hX0_pos : 0< X0) (hX0_lt1 : X0< 1)
 (hΔ : 0≤ Δ) (htL : 0≤ t - Δ / 2) (htR : t+Δ / 2≤ 1) :
 Δ*((1 - t) / (X0+t*(1 - X0)) ^ 2)≤ ∫ s in (t - Δ / 2)..(t+Δ / 2),(1 - s) / (X0+s*(1 - X0)) ^ 2 := by
 have hle : t - Δ / 2≤ t+Δ / 2 := by linarith
 set α := 1 - X0;have hα_pos : 0< α := sub_pos.mpr hX0_lt1;have z0 : ∀ s ∈ Set.Icc (0 : ℝ) 1,0< X0+s*α := fun s hs => by nlinarith [hs.1]
 have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith,by linarith⟩
 set g : ℝ→ ℝ := fun s => (1 - s) / (X0+s*α) ^ 2;set ut := X0+t*α;have z1 : 0< ut := z0 t ht01;set fp : ℝ := -(ut+2*α*(1 - t)) / ut ^ 3;have htan : ∀ s ∈ Set.Icc (t - Δ / 2) (t+Δ / 2),g t+fp*(s - t)≤ g s := by
  intro s hs;have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans htL hs.1,le_trans hs.2 htR⟩;set us := X0+s*α;have z2 : 0< us := z0 s hs01;have z3 : g s - (g t+fp*(s - t))=α*(s - t) ^ 2*(ut*(ut+us)+α*(1 - t)*(3*ut+2*α*(s - t))) / (us ^ 2*ut ^ 3) := by
   have z4 : us=ut+α*(s - t) := by dsimp only [us,ut];ring
   dsimp only [g,fp];have h1 : (1 - s) / us ^ 2 - ((1 - t) / ut ^ 2+-(ut+2*α*(1 - t)) / ut ^ 3*(s - t))=((1 - s)*ut ^ 3 - (1 - t)*ut*us ^ 2+(ut+2*α*(1 - t))*(s - t)*us ^ 2) / (us ^ 2*ut ^ 3) := by
    field_simp [ne_of_gt z2,ne_of_gt z1];ring
   change (1 - s) / us ^ 2 - ((1 - t) / ut ^ 2+-(ut+2*α*(1 - t)) / ut ^ 3*(s - t))=_;rw [h1];congr 1;rw [z4];ring
  have z5 : 0≤ ut*(ut+us)+α*(1 - t)*(3*ut+2*α*(s - t)) := by
   have h1 : 3*ut+2*α*(s - t)=ut+2*us := by dsimp only [us,ut];ring
   rw [h1];have h2 : 0≤ α*(1 - t) := mul_nonneg (le_of_lt hα_pos) (by linarith [ht01.2]);have h3 : 0≤ ut+2*us := by linarith
   have h4 : 0≤ ut*(ut+us) := mul_nonneg (le_of_lt z1) (by linarith);linarith [mul_nonneg h2 h3,h4]
  have hnn : 0≤ α*(s - t) ^ 2*(ut*(ut+us)+α*(1 - t)*(3*ut+2*α*(s - t))) / (us ^ 2*ut ^ 3) := div_nonneg (mul_nonneg (mul_nonneg (le_of_lt hα_pos) (sq_nonneg _)) z5)
   (mul_nonneg (sq_nonneg _) (pow_nonneg (le_of_lt z1) 3))
  linarith [z3,hnn]
 have z6 : (∫ s in (t - Δ / 2)..(t+Δ / 2),(g t+fp*(s - t)))=Δ*g t := by
  have z7 : ∀ s ∈ Set.uIcc (t - Δ / 2) (t+Δ / 2),HasDerivAt (fun s => g t*(s - t)+fp*(s - t) ^ 2 / 2) (g t+fp*(s - t)) s := by
   intro s _;have h1 : HasDerivAt (fun s : ℝ => g t*(s - t)) (g t) s := (((hasDerivAt_id s).sub_const t).const_mul _).congr_deriv (by ring);have h2 : HasDerivAt (fun s : ℝ => fp*(s - t) ^ 2 / 2) (fp*(s - t)) s := (((((hasDerivAt_id s).sub_const t).pow 2).const_mul fp).div_const 2).congr_deriv (by dsimp only [id];ring);exact h1.add h2
  have z8 : ContinuousOn (fun s => g t+fp*(s - t)) (Set.uIcc (t - Δ / 2) (t+Δ / 2)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt z7 z8.intervalIntegrable];ring
 have z9 : ContinuousOn g (Set.Icc (t - Δ / 2) (t+Δ / 2)) := by
  intro s hs;have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans htL hs.1,le_trans hs.2 htR⟩;exact (continuousAt_const.sub continuousAt_id).div
   ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).pow 2)
   (ne_of_gt (sq_pos_of_pos (z0 s hs01))) |>.continuousWithinAt
 have z10 : ContinuousOn (fun s => g t+fp*(s - t)) (Set.Icc (t - Δ / 2) (t+Δ / 2)) := by fun_prop
 change Δ*g t≤ ∫ s in (t - Δ / 2)..(t+Δ / 2),g s;rw [← z6];exact intervalIntegral.integral_mono_on hle
  (z10.intervalIntegrable_of_Icc hle) (z9.intervalIntegrable_of_Icc hle) htan

lemma mono_step_le {f : ℕ→ ℝ} {a b : ℕ} (hab : a≤ b)
 (hf : ∀ k,a≤ k→ k< b→ f k≤ f (k+1)) : f a≤ f b := by
 induction b with
 | zero =>
  have : a=0 := Nat.eq_zero_of_le_zero hab;subst this;exact le_refl _
 | succ m ih =>
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_refl _
  · have ham : a≤ m := Nat.lt_succ_iff.mp hlt
    exact le_trans (ih ham (fun k hk1 hk2 => hf k hk1 (Nat.lt_succ_of_lt hk2)))
     (hf m ham (Nat.lt_succ_self m))

lemma Ico_integral_sum {g : ℝ→ ℝ} {f : ℕ→ ℝ} {a b : ℕ} (hab : a≤ b)
 (hf_mono : ∀ k,a≤ k→ k< b→ f k≤ f (k+1))
 (hg : ContinuousOn g (Set.Icc (f a) (f b))) :
 ∑ k ∈ Finset.Ico a b,∫ s in f k..f (k+1),g s=∫ s in f a..f b,g s := by
 induction b with
 | zero =>
  have ha0 : a=0 := Nat.eq_zero_of_le_zero hab;subst ha0;simp
 | succ n ih =>
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have han : a≤ n := Nat.lt_succ_iff.mp hlt
    have z0 : f n≤ f (n+1) := hf_mono n han (Nat.lt_succ_self n);have z1 : f a≤ f n := mono_step_le han (fun k hk1 hk2 => hf_mono k hk1 (Nat.lt_succ_of_lt hk2));have z2 : Set.Icc (f a) (f n) ⊆ Set.Icc (f a) (f (n+1)) := fun x hx => ⟨hx.1,le_trans hx.2 z0⟩;have z3 : Set.Icc (f n) (f (n+1)) ⊆ Set.Icc (f a) (f (n+1)) := fun x hx => ⟨le_trans z1 hx.1,hx.2⟩;rw [Finset.sum_Ico_succ_top han,ih han (fun k hk1 hk2 => hf_mono k hk1 (Nat.lt_succ_of_lt hk2)) (hg.mono z2)];exact intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
     ((hg.mono z2).intervalIntegrable_of_Icc z1)
     ((hg.mono z3).intervalIntegrable_of_Icc z0)

section
include xVDef hxVDef
lemma B1W_sum_le_int (d m k0 : ℕ) (θ0 θW : ℝ) (fac p' X0' XW' a' c' : ℝ)
 (hmd : m+3≤ d) (hθ0W : θ0≤ θW) (hθW1 : θW≤ 1)
 (hx0_gt1 : 1< xVDef d m θ0)
 (hfac_pos : 0< fac)
 (hp' : 0≤ p') (hp'1 : p'< 1) (hX0' : p'< X0')
 (hX0'_le_XW' : X0'≤ XW') (hXW'_lt1 : XW'< 1)
 (hXW'_le : XW'≤ xVDef d m θW / ((d - 1 : ℕ) : ℝ))
 (haff : ∀ s ∈ Set.Icc (0 : ℝ) 1,X0' - p'+s*(1 - X0')≤ fac*(xVDef d m θ0 / ((d - 1 : ℕ) : ℝ) - 1 / ((d - 1 : ℕ) : ℝ)+s*(1 - xVDef d m θ0 / ((d - 1 : ℕ) : ℝ))))
 (ha'0 : 0≤ a') (ha'_le : a'≤ (2*(k0 : ℝ)+1) / (2*((d - 1 - m : ℕ) : ℝ)))
 (hc'_ge : 1 - 1 / (2*((d - 1 - m : ℕ) : ℝ))≤ c') (hc'_le1 : c'≤ 1)
 (ha'c' : a'≤ c') :
 (((d - 1 : ℕ) : ℝ) / ((d - 1 - m : ℕ) : ℝ)) ^ 2*(∑ j ∈ Finset.Ico (m+1+k0) (d - 1),↑(d - 1 - j) / (xVDef d j θW*(xVDef d j θ0 - 1)))≤ fac*∫ s in a'..c',(1 - s) / ((XW'+s*(1 - XW'))*(X0' - p'+s*(1 - X0'))) := by
 set D1 : ℝ := ↑(d - 1);set b1N : ℕ := d - 1 - m;set b1 : ℝ := ↑b1N;have z0 : 0< D1 := Nat.cast_pos.mpr (by omega);have z1 : 0< b1 := Nat.cast_pos.mpr (by omega);set g' : ℝ→ ℝ := fun s => (1 - s) / ((XW'+s*(1 - XW'))*(X0' - p'+s*(1 - X0')));have z2 : X0'< 1 := lt_of_le_of_lt hX0'_le_XW' hXW'_lt1;have z3 : 0< X0' := lt_of_le_of_lt hp' hX0';have hu0' : ∀ s ∈ Set.Icc (0 : ℝ) 1,0< X0' - p'+s*(1 - X0') := fun s hs =>
  add_pos_of_pos_of_nonneg (sub_pos.mpr hX0') (mul_nonneg hs.1 (sub_nonneg.mpr (le_of_lt z2)))
 have huW' : ∀ s ∈ Set.Icc (0 : ℝ) 1,0< XW'+s*(1 - XW') := fun s hs =>
  add_pos_of_pos_of_nonneg (lt_of_lt_of_le z3 hX0'_le_XW') (mul_nonneg hs.1 (sub_nonneg.mpr (le_of_lt hXW'_lt1)))
 have z4 : ContinuousOn g' (Set.Icc 0 1) := by
  intro s hs;exact (continuousAt_const.sub continuousAt_id).div
   ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).mul
    (continuousAt_const.add (continuousAt_id.mul continuousAt_const)))
   (ne_of_gt (mul_pos (huW' s hs) (hu0' s hs))) |>.continuousWithinAt
 have z5 : ∀ s ∈ Set.Icc (0 : ℝ) 1,0≤ g' s := fun s hs =>
  div_nonneg (sub_nonneg.mpr hs.2) (mul_nonneg (le_of_lt (huW' s hs)) (le_of_lt (hu0' s hs)))
 by_cases hne : m+1+k0< d - 1
 · set X0 := xVDef d m θ0 / D1
   set XW := xVDef d m θW / D1;have z6 : (d : ℝ) - 1=D1 := by dsimp only [D1];rw [Nat.cast_sub (by omega : 1≤ d)];simp
   have z7 : ∀ (θ : ℝ) (j : ℕ),m≤ j→ j≤ d - 1→ xVDef d j θ / D1=xVDef d m θ / D1+((j - m : ℕ) : ℝ) / b1*(1 - xVDef d m θ / D1) := by
    intro θ j hmj _;have hjm : ((j - m : ℕ) : ℝ)=(j : ℝ) - (m : ℝ) := Nat.cast_sub hmj;have z8 : b1=D1 - (m : ℝ) := by
     dsimp only [b1,b1N,D1];rw [Nat.cast_sub (by omega : m≤ d - 1)]
    rw [hjm];simp only [hxVDef];rw [z6];field_simp [ne_of_gt z0,ne_of_gt z1];rw [z8];ring
   have z9 : 1 / D1< X0 := by dsimp only [X0];exact div_lt_div_of_pos_right hx0_gt1 z0
   have z10 : X0≤ XW := by
    dsimp only [X0,XW];refine div_le_div_of_nonneg_right ?_ (le_of_lt z0);simp only [hxVDef];rw [z6];have hmD : (m : ℝ)≤ D1 := by dsimp only [D1];exact_mod_cast (by omega : m≤ d - 1)
    have h1 : 0≤ D1 - (m : ℝ) := sub_nonneg.mpr hmD;linarith only [mul_le_mul_of_nonneg_right hθ0W h1]
   have z11 : XW≤ 1 := by
    dsimp only [XW];rw [div_le_one z0];simp only [hxVDef];rw [z6];have hmD : (m : ℝ)≤ D1 := by dsimp only [D1];exact_mod_cast (by omega : m≤ d - 1)
    have h1 : 0≤ D1 - (m : ℝ) := sub_nonneg.mpr hmD;linarith only [mul_le_of_le_one_left h1 hθW1]
   have z12 : X0≤ 1 := le_trans z10 z11;have z13 :
    (D1 / b1) ^ 2*∑ j ∈ Finset.Ico (m+1+k0) (d - 1),↑(d - 1 - j) / (xVDef d j θW*(xVDef d j θ0 - 1))=∑ k ∈ Finset.Ico (k0+1) b1N,(1 / b1)*((1 - (k : ℝ) / b1) / ((XW+(k : ℝ) / b1*(1 - XW))*(X0 - 1 / D1+(k : ℝ) / b1*(1 - X0)))) := by
    rw [Finset.mul_sum];refine Finset.sum_bij (fun j _ => j - m) ?_ ?_ ?_ ?_
    · intro j hj;simp only [Finset.mem_Ico] at hj ⊢;omega
    · intro j1 hj1 j2 hj2 heq;simp only [Finset.mem_Ico] at hj1 hj2;omega
    · intro k hk;simp only [Finset.mem_Ico] at hk
      exact ⟨m+k,by simp only [Finset.mem_Ico];omega,by omega⟩
    · intro j hj;simp only [Finset.mem_Ico] at hj
      set k := j - m;have hdmj : ((d - 1 - j : ℕ) : ℝ)=b1*(1 - (k : ℝ) / b1) := by
       have : d - 1 - j+k=b1N := by dsimp only [k,b1N];omega
       have h' : ((d - 1 - j : ℕ) : ℝ)+(k : ℝ)=b1 := by dsimp only [b1];exact_mod_cast this
       field_simp [ne_of_gt z1];linarith only [h']
      have hx0j : xVDef d j θ0=D1*(X0+(k : ℝ) / b1*(1 - X0)) := by
       have h1 := z7 θ0 j (by omega) (by omega);rw [div_eq_iff (ne_of_gt z0)] at h1;dsimp only [X0,k];linarith only [h1]
      have hxWj : xVDef d j θW=D1*(XW+(k : ℝ) / b1*(1 - XW)) := by
       have h1 := z7 θW j (by omega) (by omega);rw [div_eq_iff (ne_of_gt z0)] at h1;dsimp only [XW,k];linarith only [h1]
      have z14 : xVDef d j θ0 - 1=D1*(X0 - 1 / D1+(k : ℝ) / b1*(1 - X0)) := by
       rw [hx0j];field_simp [ne_of_gt z0];ring
      rw [hdmj,hxWj,z14];have hk0 : 0≤ (k : ℝ) / b1 := div_nonneg (Nat.cast_nonneg k) (le_of_lt z1);have z15 : 0< XW := lt_of_lt_of_le (lt_trans (div_pos zero_lt_one z0) z9) z10;have z16 : 0< XW+(k : ℝ) / b1*(1 - XW) := add_pos_of_pos_of_nonneg z15 (mul_nonneg hk0 (sub_nonneg.mpr z11));have z17 : 0< X0 - 1 / D1+(k : ℝ) / b1*(1 - X0) := add_pos_of_pos_of_nonneg (sub_pos.mpr z9) (mul_nonneg hk0 (sub_nonneg.mpr z12));field_simp [ne_of_gt z0,ne_of_gt z1,ne_of_gt z16,ne_of_gt z17]
   rw [z13];have z18 : ∀ k ∈ Finset.Ico (k0+1) b1N,(1 / b1)*((1 - (k : ℝ) / b1) / ((XW+(k : ℝ) / b1*(1 - XW))*(X0 - 1 / D1+(k : ℝ) / b1*(1 - X0))))≤ fac*∫ s in (((k : ℝ) - 1 / 2) / b1)..(((k : ℝ)+1 / 2) / b1),g' s := by
    intro k hk;simp only [Finset.mem_Ico] at hk;set t := (k : ℝ) / b1;have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg k) (le_of_lt z1),(div_le_one z1).mpr (Nat.cast_le.mpr (by omega))⟩;have h1mt : 0≤ 1 - t := sub_nonneg.mpr ht01.2;have z19 : XW'+t*(1 - XW')≤ XW+t*(1 - XW) := by
     have hmul := mul_le_mul_of_nonneg_left hXW'_le h1mt;have hid1 : XW'+t*(1 - XW')=(1 - t)*XW'+t := by ring
     have hid2 : XW+t*(1 - XW)=(1 - t)*XW+t := by ring
     linarith only [hmul,hid1,hid2]
    have z20 : X0' - p'+t*(1 - X0')≤ fac*(X0 - 1 / D1+t*(1 - X0)) := haff t ht01;have z21 := hu0' t ht01;have z22 := huW' t ht01;have z23 : (1 - t) / ((XW+t*(1 - XW))*(X0 - 1 / D1+t*(1 - X0)))≤ fac*g' t := by
     dsimp only [g'];have z24 : 0< XW+t*(1 - XW) := lt_of_lt_of_le z22 z19;have z25 : 0< X0 - 1 / D1+t*(1 - X0) := pos_of_mul_pos_right (lt_of_lt_of_le z21 z20) (le_of_lt hfac_pos);rw [div_le_iff₀ (mul_pos z24 z25)];have z26 : (XW'+t*(1 - XW'))*(X0' - p'+t*(1 - X0'))≤ fac*((XW+t*(1 - XW))*(X0 - 1 / D1+t*(1 - X0))) := by
      have hm := mul_le_mul z19 z20 (le_of_lt z21) (le_of_lt z24);linarith only [hm,show (XW+t*(1 - XW))*(fac*(X0 - 1 / D1+t*(1 - X0)))=fac*((XW+t*(1 - XW))*(X0 - 1 / D1+t*(1 - X0))) by ring]
     have z27 : 1≤ fac*((XW+t*(1 - XW))*(X0 - 1 / D1+t*(1 - X0))) / ((XW'+t*(1 - XW'))*(X0' - p'+t*(1 - X0'))) := (one_le_div (mul_pos z22 z21)).mpr z26;have hrew : fac*((1 - t) / ((XW'+t*(1 - XW'))*(X0' - p'+t*(1 - X0'))))*((XW+t*(1 - XW))*(X0 - 1 / D1+t*(1 - X0)))=(1 - t)*(fac*((XW+t*(1 - XW))*(X0 - 1 / D1+t*(1 - X0))) / ((XW'+t*(1 - XW'))*(X0' - p'+t*(1 - X0')))) := by ring
     rw [hrew];exact le_mul_of_one_le_right h1mt z27
    have htL : 0≤ t - (1 / b1) / 2 := by
     dsimp only [t];have hk1 : (1 : ℝ)≤ (k : ℝ) := by exact_mod_cast (show 1≤ k by omega)
     have hrew : (k : ℝ) / b1 - (1 / b1) / 2=((k : ℝ) - 1 / 2) / b1 := by ring
     rw [hrew];exact div_nonneg (by linarith only [hk1]) (le_of_lt z1)
    have htR : t+(1 / b1) / 2≤ 1 := by
     dsimp only [t];have hkb : (k : ℝ)+1≤ b1 := by
      have h' : ((k+1 : ℕ) : ℝ)≤ (b1N : ℝ) := Nat.cast_le.mpr (by omega);push_cast at h';exact h'
     have hrew : (k : ℝ) / b1+(1 / b1) / 2=((k : ℝ)+1 / 2) / b1 := by ring
     rw [hrew,div_le_one z1];linarith only [hkb]
    have z28 : (1 / b1)*g' t≤ ∫ s in (t - (1 / b1) / 2)..(t+(1 / b1) / 2),g' s := by
     have z29 : 0≤ (XW' - X0')+p'*(1 - XW') := add_nonneg (sub_nonneg.mpr hX0'_le_XW') (mul_nonneg hp' (sub_nonneg.mpr (le_of_lt hXW'_lt1)))
     rcases eq_or_lt_of_le z29 with hDW0 | hDW_pos
     · have hp'0 : p'=0 := by
        have h1 : 0≤ XW' - X0' := sub_nonneg.mpr hX0'_le_XW';have h2 : 0≤ p'*(1 - XW') := mul_nonneg hp' (sub_nonneg.mpr (le_of_lt hXW'_lt1));have h3 : p'*(1 - XW')=0 := by linarith only [hDW0,h1,h2]
        rcases mul_eq_zero.mp h3 with hpz | h'
        · exact hpz
        · exfalso;linarith only [h',hXW'_lt1]
       have z30 : XW'=X0' := by rw [hp'0] at hDW0;linarith only [hDW0]
       have hgs : ∀ s,g' s=(1 - s) / (X0'+s*(1 - X0')) ^ 2 := fun s => by
        dsimp only [g'];rw [hp'0,z30];ring
       simp_rw [hgs]
       exact B1W_int_step_zero z3 z2 (div_nonneg zero_le_one (le_of_lt z1)) htL htR
     · exact B1W_int_step hp' hp'1 hX0' hX0'_le_XW' hXW'_lt1 hDW_pos (div_nonneg zero_le_one (le_of_lt z1)) htL htR
    have z31 : t - (1 / b1) / 2=((k : ℝ) - 1 / 2) / b1 := by dsimp only [t];ring
    have z32 : t+(1 / b1) / 2=((k : ℝ)+1 / 2) / b1 := by dsimp only [t];ring
    rw [z31,z32] at z28
    calc (1 / b1)*((1 - t) / ((XW+t*(1 - XW))*(X0 - 1 / D1+t*(1 - X0))))
     ≤ (1 / b1)*(fac*g' t) := mul_le_mul_of_nonneg_left z23 (div_nonneg zero_le_one (le_of_lt z1))
     _=fac*((1 / b1)*g' t) := by ring
     _≤ fac*∫ s in (((k : ℝ) - 1 / 2) / b1)..(((k : ℝ)+1 / 2) / b1),g' s := mul_le_mul_of_nonneg_left z28 (le_of_lt hfac_pos)
   have z33 := Finset.sum_le_sum z18;have z34 : ∑ k ∈ Finset.Ico (k0+1) b1N,fac*∫ s in (((k : ℝ) - 1 / 2) / b1)..(((k : ℝ)+1 / 2) / b1),g' s=fac*∑ k ∈ Finset.Ico (k0+1) b1N,∫ s in (((k : ℝ) - 1 / 2) / b1)..(((k : ℝ)+1 / 2) / b1),g' s := (Finset.mul_sum _ _ _).symm;rw [z34] at z33;set ff : ℕ→ ℝ := fun k => ((k : ℝ) - 1 / 2) / b1;have z35 : ∀ k : ℕ,((k : ℝ)+1 / 2) / b1=ff (k+1) := fun k => by
    dsimp only [ff];push_cast;ring
   simp_rw [z35] at z33
   have z36 : k0+1≤ b1N := by dsimp only [b1N];omega
   have z37 : ff (k0+1)=(2*(k0 : ℝ)+1) / (2*b1) := by
    dsimp only [ff];push_cast;field_simp [ne_of_gt z1];ring
   have z38 : ff b1N=1 - 1 / (2*b1) := by
    dsimp only [ff];field_simp [ne_of_gt z1];ring
   have z39 : Set.Icc (ff (k0+1)) (ff b1N) ⊆ Set.Icc 0 1 := by
    rw [z37,z38];intro s hs;have h0 : 0≤ (2*(k0 : ℝ)+1) / (2*b1) := div_nonneg (by positivity) (by linarith only [z1]);have h1 : 1 - 1 / (2*b1)≤ 1 := by linarith only [div_pos zero_lt_one (by linarith only [z1] : 0< 2*b1)]
    exact ⟨le_trans h0 hs.1,le_trans hs.2 h1⟩
   have z40 := Ico_integral_sum z36
    (fun k _ _ => by dsimp only [ff];push_cast;exact div_le_div_of_nonneg_right (by linarith only) (le_of_lt z1))
    (z4.mono z39)
   rw [z40,z37,z38] at z33;set aa := (2*(k0 : ℝ)+1) / (2*b1);set cc := 1 - 1 / (2*b1);have z41 : aa≤ cc := by
    dsimp only [aa,cc];have z42 : (k0 : ℝ)+1≤ b1 := by
     have h' : ((k0+1 : ℕ) : ℝ)≤ (b1N : ℝ) := Nat.cast_le.mpr z36;push_cast at h';exact h'
    rw [le_sub_iff_add_le,← add_div,div_le_one (by linarith only [z1])];linarith only [z42]
   have z43 : Set.Icc a' aa ⊆ Set.Icc 0 1 := fun s hs => ⟨le_trans ha'0 hs.1,le_trans hs.2 (le_trans z41 (le_trans hc'_ge hc'_le1))⟩;have z44 : Set.Icc aa cc ⊆ Set.Icc 0 1 := fun s hs => ⟨le_trans (le_trans ha'0 ha'_le) hs.1,le_trans hs.2 (le_trans hc'_ge hc'_le1)⟩;have z45 : Set.Icc cc c' ⊆ Set.Icc 0 1 := fun s hs => ⟨le_trans (le_trans ha'0 (le_trans ha'_le z41)) hs.1,le_trans hs.2 hc'_le1⟩;have z46 : Set.Icc a' cc ⊆ Set.Icc 0 1 := fun s hs => ⟨le_trans ha'0 hs.1,le_trans hs.2 (le_trans hc'_ge hc'_le1)⟩;have z47 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    ((z4.mono z43).intervalIntegrable_of_Icc ha'_le)
    ((z4.mono z44).intervalIntegrable_of_Icc z41)
   have z48 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    ((z4.mono z46).intervalIntegrable_of_Icc (le_trans ha'_le z41))
    ((z4.mono z45).intervalIntegrable_of_Icc hc'_ge)
   have hnn1 : 0≤ ∫ s in a'..aa,g' s := intervalIntegral.integral_nonneg ha'_le fun s hs => z5 s (z43 hs);have hnn3 : 0≤ ∫ s in cc..c',g' s := intervalIntegral.integral_nonneg hc'_ge fun s hs => z5 s (z45 hs);have z49 : (∫ s in aa..cc,g' s)≤ ∫ s in a'..c',g' s := by linarith only [z47,z48,hnn1,hnn3]
   exact le_trans z33 (mul_le_mul_of_nonneg_left z49 (le_of_lt hfac_pos))
 · have z50 : Finset.Ico (m+1+k0) (d - 1)=∅ := Finset.Ico_eq_empty hne
   rw [z50,Finset.sum_empty,mul_zero];have hsub : Set.Icc a' c' ⊆ Set.Icc 0 1 := fun s hs => ⟨le_trans ha'0 hs.1,le_trans hs.2 hc'_le1⟩;exact mul_nonneg (le_of_lt hfac_pos)
    (intervalIntegral.integral_nonneg ha'c' fun s hs => z5 s (hsub hs))
end

lemma g_S2_integral {P Q a c : ℝ} (hP : 0< P) (hQ : 0< Q) (ha : 0≤ a) (hac : a≤ c) :
 (∫ t in a..c,t / (P+t*Q) ^ 2)=(Real.log ((P+c*Q) / (P+a*Q)) - P*(c - a)*Q / ((P+a*Q)*(P+c*Q))) / Q ^ 2 := by
 have hden : ∀ t ∈ Set.Icc a c,0< P+t*Q := fun t ht => by
  have : 0≤ t := le_trans ha ht.1;nlinarith
 have z0 : ∀ t ∈ Set.uIcc a c,HasDerivAt (fun s => (Real.log (P+s*Q)+P / (P+s*Q)) / Q ^ 2)
  (t / (P+t*Q) ^ 2) t := by
  intro t ht;rw [Set.uIcc_of_le hac] at ht;have hp := hden t ht;have hlin : HasDerivAt (fun s : ℝ => P+s*Q) Q t := (((hasDerivAt_id t).mul_const Q).const_add P).congr_deriv (by ring);have hlog : HasDerivAt (fun s : ℝ => Real.log (P+s*Q)) (Q / (P+t*Q)) t := hlin.log (ne_of_gt hp);have hinv : HasDerivAt (fun s : ℝ => P / (P+s*Q)) (-P*Q / (P+t*Q) ^ 2) t := by
   refine ((hasDerivAt_const t P).div hlin (ne_of_gt hp)).congr_deriv ?_
   field_simp [ne_of_gt hp];ring
  refine ((hlog.add hinv).div_const (Q ^ 2)).congr_deriv ?_
  field_simp [ne_of_gt hp,ne_of_gt hQ];ring
 have z1 : ContinuousOn (fun t => t / (P+t*Q) ^ 2) (Set.Icc a c) := by
  intro t ht;exact continuousAt_id.div ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).pow 2)
   (ne_of_gt (sq_pos_of_pos (hden t ht))) |>.continuousWithinAt
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt z0 (z1.intervalIntegrable_of_Icc hac)];have hpa : 0< P+a*Q := hden a ⟨le_refl a,hac⟩;have hpc : 0< P+c*Q := hden c ⟨hac,le_refl c⟩;have hlog : Real.log (P+c*Q) - Real.log (P+a*Q)=Real.log ((P+c*Q) / (P+a*Q)) := (Real.log_div (ne_of_gt hpc) (ne_of_gt hpa)).symm;have hinv : P / (P+c*Q) - P / (P+a*Q)=-P*(c - a)*Q / ((P+a*Q)*(P+c*Q)) := by
  field_simp [ne_of_gt hpa,ne_of_gt hpc];ring
 have hrew : (Real.log (P+c*Q)+P / (P+c*Q)) / Q ^ 2 - (Real.log (P+a*Q)+P / (P+a*Q)) / Q ^ 2=((Real.log (P+c*Q) - Real.log (P+a*Q))+(P / (P+c*Q) - P / (P+a*Q))) / Q ^ 2 := by ring
 rw [hrew,hlog,hinv];ring

lemma S2_riemann_bound (b1 : ℕ) (hb1 : 3≤ b1) {P Q : ℝ} (hP : 0< P) (hQ : 0< Q) :
 let h : ℝ := 1 / (b1 : ℝ)
 let a : ℝ := 1 / (b1 : ℝ)
 let c : ℝ := ((b1 - 1 : ℕ) : ℝ) / (b1 : ℝ)
 let g : ℝ→ ℝ := fun t => t / (P+t*Q) ^ 2
 let I : ℝ := (Real.log ((P+c*Q) / (P+a*Q)) - P*(c - a)*Q / ((P+a*Q)*(P+c*Q))) / Q ^ 2
 let S2 : ℝ := ∑ k ∈ Finset.Ico 1 (b1 - 1),h*g ((k : ℝ) / (b1 : ℝ))
 (P≤ a*Q→ I≤ S2)∧(I+h*g a - h*(1 / (4*P*Q))≤ S2)∧(c*Q≤ P→ I+h*g a - h*g c≤ S2) := by
 intro h a c g I S2;have z0 : (0 : ℝ)< (b1 : ℝ) := Nat.cast_pos.mpr (by omega);have z1 : 0< h := div_pos zero_lt_one z0;have z2 : 0< a := z1;have hac : a≤ c := by
  dsimp only [a,c];refine div_le_div_of_nonneg_right ?_ (le_of_lt z0);exact_mod_cast (show 1≤ b1 - 1 by omega)
 have z3 : I=∫ t in a..c,g t := (g_S2_integral hP hQ (le_of_lt z2) hac).symm;have z4 : ContinuousOn g (Set.Icc a c) := by
  intro t ht;have hpt : 0< P+t*Q := by have : 0≤ t := le_trans (le_of_lt z2) ht.1;nlinarith
  exact continuousAt_id.div ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).pow 2)
   (ne_of_gt (sq_pos_of_pos hpt)) |>.continuousWithinAt
 have z5 : ∀ t,0≤ t→ g t≤ 1 / (4*P*Q) := fun t ht => by
  dsimp only [g];have hpt : 0< P+t*Q := by nlinarith
  rw [div_le_div_iff₀ (sq_pos_of_pos hpt) (by positivity)];nlinarith [sq_nonneg (P - t*Q)]
 have z6 : ∀ x y,0≤ x→ x≤ y→ y*Q≤ P→ g x≤ g y := fun x y hx hxy hyP => by
  dsimp only [g];have hpx : 0< P+x*Q := by nlinarith
  have hpy : 0< P+y*Q := by nlinarith
  rw [div_le_div_iff₀ (sq_pos_of_pos hpx) (sq_pos_of_pos hpy)];have hnum : y*(P+x*Q) ^ 2 - x*(P+y*Q) ^ 2=(y - x)*(P ^ 2 - x*y*Q ^ 2) := by ring
  have h1 : x*Q≤ P := by nlinarith
  have h2 : x*y*Q ^ 2≤ P ^ 2 := by nlinarith [mul_le_mul h1 hyP (mul_nonneg (by linarith) (le_of_lt hQ)) (le_of_lt hP)]
  nlinarith [hnum,mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr h2)]
 have z7 : ∀ x y,0≤ x→ x≤ y→ P≤ x*Q→ g y≤ g x := fun x y hx hxy hxP => by
  dsimp only [g];have hpx : 0< P+x*Q := by nlinarith
  have hpy : 0< P+y*Q := by nlinarith
  rw [div_le_div_iff₀ (sq_pos_of_pos hpy) (sq_pos_of_pos hpx)];have hnum : x*(P+y*Q) ^ 2 - y*(P+x*Q) ^ 2=(y - x)*(x*y*Q ^ 2 - P ^ 2) := by ring
  have h1 : P≤ y*Q := by nlinarith
  have h2 : P ^ 2≤ x*y*Q ^ 2 := by nlinarith [mul_le_mul hxP h1 (le_of_lt hP) (mul_nonneg (by linarith) (le_of_lt hQ))]
  nlinarith [hnum,mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr h2)]
 set tk : ℕ→ ℝ := fun k => (k : ℝ) / (b1 : ℝ);have z8 : ∀ k,tk (k+1) - tk k=h := fun k => by dsimp only [tk,h];push_cast;ring
 have z9 : ∀ k,1≤ k→ k< b1 - 1→ tk k≤ tk (k+1) := fun k _ _ => by
  have := z8 k;linarith
 have z10 : I=∑ k ∈ Finset.Ico 1 (b1 - 1),∫ t in tk k..tk (k+1),g t := by
  rw [z3];have h1 : tk 1=a := by dsimp only [tk,a];simp
  have h2 : tk (b1 - 1)=c := rfl;rw [← h1,← h2];exact (Ico_integral_sum (by omega : 1≤ b1 - 1) z9 (by rw [h1,h2];exact z4)).symm
 have z11 : ∀ k ∈ Finset.Ico 1 (b1 - 1),Set.Icc (tk k) (tk (k+1)) ⊆ Set.Icc a c := by
  intro k hk t ht;simp only [Finset.mem_Ico] at hk;refine ⟨le_trans ?_ ht.1,le_trans ht.2 ?_⟩
  · dsimp only [a,tk];exact div_le_div_of_nonneg_right (by exact_mod_cast hk.1) (le_of_lt z0)
  · dsimp only [c,tk];exact div_le_div_of_nonneg_right (by exact_mod_cast (show k+1≤ b1 - 1 by omega)) (le_of_lt z0)
 have z12 : ∀ (k : ℕ) (M : ℝ),k ∈ Finset.Ico 1 (b1 - 1)→ (∀ t ∈ Set.Icc (tk k) (tk (k+1)),g t≤ M)→ (∫ t in tk k..tk (k+1),g t)≤ h*M := by
  intro k M hk hle;have z13 : tk k≤ tk (k+1) := by linarith [z8 k]
  have z14 : IntervalIntegrable g MeasureTheory.volume (tk k) (tk (k+1)) := (z4.mono (z11 k hk)).intervalIntegrable_of_Icc z13;have z15 : IntervalIntegrable (fun _ : ℝ => M) MeasureTheory.volume (tk k) (tk (k+1)) := (continuousOn_const (c := M)).intervalIntegrable_of_Icc z13;have h1 := intervalIntegral.integral_mono_on z13 z14 z15 hle;have z16 : (∫ _ in tk k..tk (k+1),M)=h*M := by
   rw [intervalIntegral.integral_const,smul_eq_mul,z8 k]
  linarith only [h1,z16]
 have z17 : P≤ a*Q→ I≤ S2 := fun hPa => by
  rw [z10];refine Finset.sum_le_sum fun k hk => z12 k (g (tk k)) hk fun t ht => ?_;have z18 : a≤ tk k := by
   simp only [Finset.mem_Ico] at hk;dsimp only [a,tk]
   exact div_le_div_of_nonneg_right (by exact_mod_cast hk.1) (le_of_lt z0)
  exact z7 (tk k) t (le_trans (le_of_lt z2) z18) ht.1 (by nlinarith)
 have z19 : c*Q≤ P→ I+h*g a - h*g c≤ S2 := fun hPc => by
  rw [z10];have z20 : ∑ k ∈ Finset.Ico 1 (b1 - 1),∫ t in tk k..tk (k+1),g t≤ ∑ k ∈ Finset.Ico 1 (b1 - 1),h*g (tk (k+1)) := by
   refine Finset.sum_le_sum fun k hk => z12 k (g (tk (k+1))) hk fun t ht => ?_
   have ht0 : 0≤ t := le_trans (le_of_lt z2) (z11 k hk ht).1;have z21 : tk (k+1)≤ c := (z11 k hk ⟨by linarith [z8 k],le_refl _⟩).2;exact z6 t (tk (k+1)) ht0 ht.2 (by nlinarith)
  have z22 : ∑ k ∈ Finset.Ico 1 (b1 - 1),h*g (tk (k+1))=S2 - h*g a+h*g c := by
   have h1 : S2=h*g (tk 1)+∑ k ∈ Finset.Ico 2 (b1 - 1),h*g (tk k) := by
    dsimp only [S2];rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1< b1 - 1)]
   have h2 : ∑ k ∈ Finset.Ico 1 (b1 - 1),h*g (tk (k+1))=∑ j ∈ Finset.Ico 2 b1,h*g (tk j) := by
    refine Finset.sum_bij (fun k _ => k+1) ?_ ?_ ?_ ?_
    · intro k hk;simp only [Finset.mem_Ico] at hk ⊢;omega
    · intro k1 _ k2 _ heq;omega
    · intro j hj;simp only [Finset.mem_Ico] at hj;exact ⟨j - 1,by simp only [Finset.mem_Ico];omega,by omega⟩
    · intro k _;rfl
   have h3 : ∑ j ∈ Finset.Ico 2 b1,h*g (tk j)=(∑ j ∈ Finset.Ico 2 (b1 - 1),h*g (tk j))+h*g (tk (b1 - 1)) := by
    have : b1=(b1 - 1)+1 := by omega
    conv_lhs => rw [this]
    rw [Finset.sum_Ico_succ_top (by omega : 2≤ b1 - 1)]
   have htk1 : tk 1=a := by dsimp only [tk,a];simp
   have htkc : tk (b1 - 1)=c := rfl;rw [h2,h3,h1,htk1,htkc];ring
  linarith
 refine ⟨z17,?_,z19⟩
 rcases le_or_gt P (a*Q) with hPa | hPa
 · have h1 := z17 hPa
   have h2 : h*g a≤ h*(1 / (4*P*Q)) := mul_le_mul_of_nonneg_left (z5 a (le_of_lt z2)) (le_of_lt z1);linarith
 · rcases le_or_gt (c*Q) P with hPc | hPc
   · have h1 := z19 hPc
     have h2 : h*g c≤ h*(1 / (4*P*Q)) := mul_le_mul_of_nonneg_left (z5 c (le_trans (le_of_lt z2) hac)) (le_of_lt z1);linarith
   ·
    have hex : (Finset.filter (fun k => tk k*Q≤ P) (Finset.Ico 1 (b1 - 1))).Nonempty := by
     refine ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_refl 1,by omega⟩,?_⟩⟩
     have : tk 1=a := by dsimp only [tk,a];simp
     rw [this];exact le_of_lt hPa
    set F := Finset.filter (fun k => tk k*Q≤ P) (Finset.Ico 1 (b1 - 1));set m0 := F.max' hex;have z23 := Finset.mem_filter.mp (Finset.max'_mem F hex);have z24 := Finset.mem_Ico.mp z23.1;have z25 : tk m0*Q≤ P := z23.2;have z26 : P< tk (m0+1)*Q := by
     by_contra hnot;push Not at hnot
     rcases eq_or_lt_of_le (show m0+1≤ b1 - 1 by omega) with heq | hlt
     · have : tk (m0+1)=c := by rw [heq]
       rw [this] at hnot;linarith
     · have hmem : m0+1 ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,hlt⟩,hnot⟩
       have := Finset.le_max' F (m0+1) hmem;omega
    rw [z10];have z27 : ∑ k ∈ Finset.Ico 1 (b1 - 1),∫ t in tk k..tk (k+1),g t=(∑ k ∈ Finset.Ico 1 m0,∫ t in tk k..tk (k+1),g t)+(∫ t in tk m0..tk (m0+1),g t)+(∑ k ∈ Finset.Ico (m0+1) (b1 - 1),∫ t in tk k..tk (k+1),g t) := by
     rw [← Finset.sum_Ico_consecutive (f := fun k => ∫ t in tk k..tk (k+1),g t) z24.1 (le_of_lt z24.2),Finset.sum_eq_sum_Ico_succ_bot z24.2];ring
    have h1 : ∑ k ∈ Finset.Ico 1 m0,∫ t in tk k..tk (k+1),g t≤ ∑ k ∈ Finset.Ico 1 m0,h*g (tk (k+1)) := by
     refine Finset.sum_le_sum fun k hk => ?_
     have z28 : k ∈ Finset.Ico 1 (b1 - 1) := by simp only [Finset.mem_Ico] at hk ⊢;omega
     refine z12 k (g (tk (k+1))) z28 fun t ht => ?_
     have ht0 : 0≤ t := le_trans (le_of_lt z2) (z11 k z28 ht).1;have z29 : tk (k+1)≤ tk m0 := by
      simp only [Finset.mem_Ico] at hk;dsimp only [tk]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (show k+1≤ m0 by omega)) (le_of_lt z0)
     exact z6 t (tk (k+1)) ht0 ht.2 (by nlinarith)
    have h2 : (∫ t in tk m0..tk (m0+1),g t)≤ h*(1 / (4*P*Q)) := z12 m0 (1 / (4*P*Q)) z23.1 fun t ht =>
     z5 t (le_trans (le_of_lt z2) (z11 m0 z23.1 ht).1)
    have h3 : ∑ k ∈ Finset.Ico (m0+1) (b1 - 1),∫ t in tk k..tk (k+1),g t≤ ∑ k ∈ Finset.Ico (m0+1) (b1 - 1),h*g (tk k) := by
     refine Finset.sum_le_sum fun k hk => ?_
     have z28 : k ∈ Finset.Ico 1 (b1 - 1) := by simp only [Finset.mem_Ico] at hk ⊢;omega
     refine z12 k (g (tk k)) z28 fun t ht => ?_
     have z30 : tk (m0+1)≤ tk k := by
      simp only [Finset.mem_Ico] at hk;dsimp only [tk]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hk.1) (le_of_lt z0)
     have htk0 : 0≤ tk k := le_trans (le_of_lt z2) (z11 k z28 ⟨le_refl _,by linarith [z8 k]⟩).1
     exact z7 (tk k) t htk0 ht.1 (by nlinarith)
    have z31 : ∑ k ∈ Finset.Ico 1 m0,h*g (tk (k+1))=∑ j ∈ Finset.Ico 2 (m0+1),h*g (tk j) := by
     refine Finset.sum_bij (fun k _ => k+1) ?_ ?_ ?_ ?_
     · intro k hk;simp only [Finset.mem_Ico] at hk ⊢;omega
     · intro k1 _ k2 _ heq;omega
     · intro j hj;simp only [Finset.mem_Ico] at hj;exact ⟨j - 1,by simp only [Finset.mem_Ico];omega,by omega⟩
     · intro k _;rfl
    have z32 : (∑ j ∈ Finset.Ico 2 (m0+1),h*g (tk j))+(∑ k ∈ Finset.Ico (m0+1) (b1 - 1),h*g (tk k))=S2 - h*g a := by
     have hcon := Finset.sum_Ico_consecutive (f := fun j => h*g (tk j)) (show 2≤ m0+1 by omega) (show m0+1≤ b1 - 1 by omega)
     have hbot : S2=h*g (tk 1)+∑ j ∈ Finset.Ico 2 (b1 - 1),h*g (tk j) := by
      dsimp only [S2];rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1< b1 - 1)]
     have htk1 : tk 1=a := by dsimp only [tk,a];simp
     rw [hcon,hbot,htk1];ring
    linarith [z27,h1,h2,h3,z31,z32]

lemma sum_Ico_telescope (F : ℕ→ ℝ) {a b : ℕ} (hab : a≤ b) :
 ∑ k ∈ Finset.Ico a b,(F k - F (k+1))=F a - F b := by
 induction b with
 | zero =>
  have : a=0 := Nat.eq_zero_of_le_zero hab;subst this;simp
 | succ n ih =>
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · rw [Finset.sum_Ico_succ_top (Nat.lt_succ_iff.mp hlt),ih (Nat.lt_succ_iff.mp hlt)];ring

lemma K_T1_riemann_bound (b1 : ℕ) (hb1 : 3≤ b1) {P Q : ℝ} (hP : 0< P) (hQ : 0< Q) :
 let h : ℝ := 1 / (b1 : ℝ)
 let a : ℝ := 1 / (b1 : ℝ)
 let c : ℝ := ((b1 - 1 : ℕ) : ℝ) / (b1 : ℝ)
 ((b1 - 2 : ℕ) : ℝ) / ((b1 : ℝ)*(P+a*Q)*(P+c*Q))≤ ∑ k ∈ Finset.Ico 1 (b1 - 1),h / (P+((k : ℝ) / (b1 : ℝ))*Q) ^ 2 := by
 intro h a c;have z0 : (0 : ℝ)< (b1 : ℝ) := Nat.cast_pos.mpr (by omega);have z1 : 0< h := div_pos zero_lt_one z0;set tk : ℕ→ ℝ := fun k => (k : ℝ) / (b1 : ℝ);have htel : ∑ k ∈ Finset.Ico 1 (b1 - 1),(1 / (P+tk k*Q) - 1 / (P+tk (k+1)*Q))=1 / (P+a*Q) - 1 / (P+c*Q) := by
  have h1 : tk 1=a := by dsimp only [tk,a];simp
  have h2 : tk (b1 - 1)=c := rfl;rw [← h1,← h2];exact sum_Ico_telescope (fun k => 1 / (P+tk k*Q)) (by omega : 1≤ b1 - 1)
 have z2 : ∀ k ∈ Finset.Ico 1 (b1 - 1),(1 / (P+tk k*Q) - 1 / (P+tk (k+1)*Q)) / Q≤ h / (P+tk k*Q) ^ 2 := by
  intro k hk;simp only [Finset.mem_Ico] at hk;have hp1 : 0< P+tk k*Q := by dsimp only [tk];positivity
  have hp2 : 0< P+tk (k+1)*Q := by dsimp only [tk];positivity
  have z3 : tk (k+1) - tk k=h := by dsimp only [tk,h];push_cast;ring
  have hid : (1 / (P+tk k*Q) - 1 / (P+tk (k+1)*Q)) / Q=h / ((P+tk k*Q)*(P+tk (k+1)*Q)) := by
   rw [div_sub_div _ _ (ne_of_gt hp1) (ne_of_gt hp2),div_div];have hnum : 1*(P+tk (k+1)*Q) - (P+tk k*Q)*1=h*Q := by nlinarith [z3]
   rw [hnum];field_simp [ne_of_gt hp1,ne_of_gt hp2,ne_of_gt hQ]
  rw [hid];have hle : P+tk k*Q≤ P+tk (k+1)*Q := by nlinarith [z3]
  exact div_le_div_of_nonneg_left (le_of_lt z1) (sq_pos_of_pos hp1)
   (by nlinarith)
 have z4 := Finset.sum_le_sum z2;rw [← Finset.sum_div,htel] at z4;have hpa : 0< P+a*Q := by dsimp only [a];positivity
 have hpc : 0< P+c*Q := by dsimp only [c];positivity
 have hca : c - a=((b1 - 2 : ℕ) : ℝ) / (b1 : ℝ) := by
  dsimp only [c,a];have h1 : ((b1 - 1 : ℕ) : ℝ) - 1=((b1 - 2 : ℕ) : ℝ) := by
   have : b1 - 2+1=b1 - 1 := by omega
   have h' : ((b1 - 2 : ℕ) : ℝ)+1=((b1 - 1 : ℕ) : ℝ) := by exact_mod_cast this
   linarith
  rw [← sub_div,h1]
 have hid : (1 / (P+a*Q) - 1 / (P+c*Q)) / Q=((b1 - 2 : ℕ) : ℝ) / ((b1 : ℝ)*(P+a*Q)*(P+c*Q)) := by
  rw [div_sub_div _ _ (ne_of_gt hpa) (ne_of_gt hpc),div_div];have hnum : 1*(P+c*Q) - (P+a*Q)*1=(c - a)*Q := by ring
  rw [hnum,hca];field_simp [ne_of_gt hpa,ne_of_gt hpc,ne_of_gt hQ,ne_of_gt z0]
 linarith [z4,hid]

lemma P1_neg_tel (b1 : ℕ) (hb1 : 3≤ b1) {p X0 : ℝ} (hpX : p< X0) (hX1 : X0< 1) :
 let tk : ℕ→ ℝ := fun k => (k : ℝ) / (b1 : ℝ)
 ∑ k ∈ Finset.Ico 1 (b1 - 1),1 / ((X0 - p+tk (k+1)*(1 - X0))*(X0 - p+tk k*(1 - X0)))=((b1 - 2 : ℕ) : ℝ) / ((X0 - p+tk 1*(1 - X0))*(X0 - p+tk (b1 - 1)*(1 - X0))) := by
 intro tk;have z0 : (0 : ℝ)< (b1 : ℝ) := Nat.cast_pos.mpr (by omega);have hα : 0< 1 - X0 := sub_pos.mpr hX1;have hu : ∀ k : ℕ,0< X0 - p+tk k*(1 - X0) := fun k => by
  have : 0≤ tk k := by dsimp only [tk];positivity
  nlinarith
 have z1 : ∀ k : ℕ,1 / ((X0 - p+tk (k+1)*(1 - X0))*(X0 - p+tk k*(1 - X0)))=((b1 : ℝ) / (1 - X0))*(1 / (X0 - p+tk k*(1 - X0)) - 1 / (X0 - p+tk (k+1)*(1 - X0))) := by
  intro k;have h1 := hu k;have h2 := hu (k+1);have z2 : tk (k+1) - tk k=1 / (b1 : ℝ) := by dsimp only [tk];push_cast;ring
  rw [div_sub_div _ _ (ne_of_gt h1) (ne_of_gt h2)];have hnum : 1*(X0 - p+tk (k+1)*(1 - X0)) - (X0 - p+tk k*(1 - X0))*1=(tk (k+1) - tk k)*(1 - X0) := by ring
  rw [hnum,z2];field_simp [ne_of_gt h1,ne_of_gt h2,ne_of_gt hα,ne_of_gt z0]
 simp_rw [z1]
 rw [← Finset.mul_sum];have htel : ∑ k ∈ Finset.Ico 1 (b1 - 1),(1 / (X0 - p+tk k*(1 - X0)) - 1 / (X0 - p+tk (k+1)*(1 - X0)))=1 / (X0 - p+tk 1*(1 - X0)) - 1 / (X0 - p+tk (b1 - 1)*(1 - X0)) := sum_Ico_telescope (fun k => 1 / (X0 - p+tk k*(1 - X0))) (by omega : 1≤ b1 - 1);rw [htel];have h1 := hu 1;have h2 := hu (b1 - 1);have z2 : tk (b1 - 1) - tk 1=((b1 - 2 : ℕ) : ℝ) / (b1 : ℝ) := by
  dsimp only [tk];simp only [Nat.cast_one];have hsub : ((b1 - 1 : ℕ) : ℝ) - 1=((b1 - 2 : ℕ) : ℝ) := by
   have : b1 - 2+1=b1 - 1 := by omega
   have h' : ((b1 - 2 : ℕ) : ℝ)+1=((b1 - 1 : ℕ) : ℝ) := by exact_mod_cast this
   linarith
  rw [← sub_div,hsub]
 rw [div_sub_div _ _ (ne_of_gt h1) (ne_of_gt h2)];have hnum : 1*(X0 - p+tk (b1 - 1)*(1 - X0)) - (X0 - p+tk 1*(1 - X0))*1=(tk (b1 - 1) - tk 1)*(1 - X0) := by ring
 rw [hnum,z2];field_simp [ne_of_gt h1,ne_of_gt h2,ne_of_gt hα,ne_of_gt z0]

lemma prod_one_add_ge_one_add_sum {ι : Type*} (s : Finset ι) (f : ι→ ℝ)
 (hf : ∀ i ∈ s,0≤ f i) :
 1+∑ i ∈ s,f i≤ ∏ i ∈ s,(1+f i) := by
 classical
 induction s using Finset.induction with
 | empty => simp
 | insert a s ha ih =>
  rw [Finset.sum_insert ha,Finset.prod_insert ha];have hfa : 0≤ f a := hf a (Finset.mem_insert_self a s);have z0 : 0≤ ∑ i ∈ s,f i := Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi);have hih := ih fun i hi => hf i (Finset.mem_insert_of_mem hi);nlinarith

lemma P1_prod_split_bound {ι : Type*} (s : Finset ι) (p : ℝ) (hp : 0≤ p)
 (u v : ι→ ℝ) (hu : ∀ i ∈ s,0≤ u i) (hv : ∀ i ∈ s,0≤ v i)
 (hsumv : p*∑ i ∈ s,v i≤ 1) :
 1+p*((∑ i ∈ s,u i)*(1 - p*∑ i ∈ s,v i) - ∑ i ∈ s,v i)≤ ∏ i ∈ s,(1+p*(u i - v i)) := by
 have z0 : ∏ i ∈ s,((1 - p*v i)*(1+p*u i))≤ ∏ i ∈ s,(1+p*(u i - v i)) := by
  refine Finset.prod_le_prod (fun i hi => ?_) (fun i hi => ?_)
  · have hvi : v i≤ ∑ j ∈ s,v j := Finset.single_le_sum hv hi
    have h1 : 0≤ 1 - p*v i := by nlinarith
    have h2 : 0≤ 1+p*u i := by nlinarith [hu i hi]
    exact mul_nonneg h1 h2
  · have hnn : 0≤ p ^ 2*(u i*v i) := mul_nonneg (sq_nonneg p) (mul_nonneg (hu i hi) (hv i hi))
    linarith [show (1 - p*v i)*(1+p*u i)=1+p*(u i - v i) - p ^ 2*(u i*v i) by ring]
 rw [Finset.prod_mul_distrib] at z0;have z1 : 1 - p*∑ i ∈ s,v i≤ ∏ i ∈ s,(1 - p*v i) := by
  have h1 := one_sub_prod_le_sum s (fun i => p*v i) (fun i hi => mul_nonneg hp (hv i hi))
   (fun i hi => by have := Finset.single_le_sum hv hi;nlinarith)
  rw [← Finset.mul_sum] at h1;linarith
 have z2 : 1+p*∑ i ∈ s,u i≤ ∏ i ∈ s,(1+p*u i) := by
  have h1 := prod_one_add_ge_one_add_sum s (fun i => p*u i) (fun i hi => mul_nonneg hp (hu i hi));rw [← Finset.mul_sum] at h1;exact h1
 have hmul : (1 - p*∑ i ∈ s,v i)*(1+p*∑ i ∈ s,u i)≤ (∏ i ∈ s,(1 - p*v i))*(∏ i ∈ s,(1+p*u i)) := by
  have z3 : 0≤ 1+p*∑ i ∈ s,u i := by
   have : 0≤ ∑ i ∈ s,u i := Finset.sum_nonneg hu;nlinarith
  have z4 : 0≤ ∏ i ∈ s,(1 - p*v i) := by
   refine Finset.prod_nonneg fun i hi => ?_
   have := Finset.single_le_sum hv hi;nlinarith
  exact mul_le_mul z1 z2 z3 z4
 have hid : (1 - p*∑ i ∈ s,v i)*(1+p*∑ i ∈ s,u i)=1+p*((∑ i ∈ s,u i)*(1 - p*∑ i ∈ s,v i) - ∑ i ∈ s,v i) := by ring
 linarith [z0,hmul,hid]

section
include xVDef hxVDef
lemma P1_shifted_id (d m : ℕ) (θ0 θW : ℝ)
 (hmd : m+3≤ d) (hθ0W : θ0≤ θW) (hθW1 : θW≤ 1) (hx0_gt1 : 1< xVDef d m θ0) :
 let D1 : ℝ := ↑(d - 1)
 let p : ℝ := 1 / D1
 let b1N : ℕ := d - 1 - m
 let X0 : ℝ := xVDef d m θ0 / D1
 let XW : ℝ := xVDef d m θW / D1
 let Xk : ℕ→ ℝ := fun k => X0+(k : ℝ) / (b1N : ℝ)*(1 - X0)
 let XWk : ℕ→ ℝ := fun k => XW+(k : ℝ) / (b1N : ℝ)*(1 - XW)
 ∏ j ∈ Finset.Ico (m+1) (d - 1),xVDef d j θW*(xVDef d j θ0 - 1) / (xVDef d j θ0*(xVDef d j θW - 1))=((Xk 1 - p) / Xk 1)*(XWk (b1N - 1) / (XWk (b1N - 1) - p))*∏ k ∈ Finset.Ico 1 (b1N - 1),(1+p*((Xk (k+1) - XWk k) / (Xk (k+1)*(XWk k - p)))) := by
 intro D1 p b1N X0 XW Xk XWk;have z0 : 0< D1 := Nat.cast_pos.mpr (by omega);have z1 : (0 : ℝ)< (b1N : ℝ) := Nat.cast_pos.mpr (by omega);have z2 : (d : ℝ) - 1=D1 := by dsimp only [D1];rw [Nat.cast_sub (by omega : 1≤ d)];simp
 have z3 : ∀ (θ : ℝ) (k : ℕ),k≤ b1N→ xVDef d (m+k) θ=D1*(xVDef d m θ / D1+(k : ℝ) / (b1N : ℝ)*(1 - xVDef d m θ / D1)) := by
  intro θ k _;have z4 : (b1N : ℝ)=D1 - (m : ℝ) := by
   dsimp only [b1N,D1];rw [Nat.cast_sub (by omega : m≤ d - 1)]
  simp only [hxVDef];push_cast;rw [z2];field_simp [ne_of_gt z0,ne_of_gt z1];rw [z4];ring
 have z5 : p< X0 := by dsimp only [p,X0];exact div_lt_div_of_pos_right hx0_gt1 z0
 have z6 : X0≤ XW := by
  dsimp only [X0,XW];refine div_le_div_of_nonneg_right ?_ (le_of_lt z0);simp only [hxVDef];rw [z2];have : (m : ℝ)≤ D1 := by dsimp only [D1];exact_mod_cast (by omega : m≤ d - 1)
  nlinarith
 have z7 : XW≤ 1 := by
  dsimp only [XW];rw [div_le_one z0];simp only [hxVDef];rw [z2];have : (m : ℝ)≤ D1 := by dsimp only [D1];exact_mod_cast (by omega : m≤ d - 1)
  nlinarith
 have z8 : X0≤ 1 := le_trans z6 z7;have z9 : ∀ k : ℕ,p< Xk k := fun k => by
  dsimp only [Xk];have : 0≤ (k : ℝ) / (b1N : ℝ) := by positivity
  nlinarith
 have z10 : ∀ k : ℕ,p< XWk k := fun k => by
  dsimp only [XWk];have : 0≤ (k : ℝ) / (b1N : ℝ) := by positivity
  nlinarith
 have z11 : ∀ k : ℕ,0< Xk k := fun k => lt_trans (by dsimp only [p];positivity) (z9 k);have z12 : ∀ k : ℕ,0< XWk k := fun k => lt_trans (by dsimp only [p];positivity) (z10 k);have hbij : ∏ j ∈ Finset.Ico (m+1) (d - 1),xVDef d j θW*(xVDef d j θ0 - 1) / (xVDef d j θ0*(xVDef d j θW - 1))=∏ k ∈ Finset.Ico 1 b1N,(XWk k*(Xk k - p)) / (Xk k*(XWk k - p)) := by
  refine Finset.prod_bij (fun j _ => j - m) ?_ ?_ ?_ ?_
  · intro j hj;simp only [Finset.mem_Ico] at hj ⊢;omega
  · intro j1 hj1 j2 hj2 heq;simp only [Finset.mem_Ico] at hj1 hj2;omega
  · intro k hk;simp only [Finset.mem_Ico] at hk
    exact ⟨m+k,by simp only [Finset.mem_Ico];omega,by omega⟩
  · intro j hj;simp only [Finset.mem_Ico] at hj
    have z13 : j=m+(j - m) := by omega
    have hx0j := z3 θ0 (j - m) (by dsimp only [b1N];omega);have hxWj := z3 θW (j - m) (by dsimp only [b1N];omega);rw [← z13] at hx0j hxWj;change xVDef d j θW*(xVDef d j θ0 - 1) / (xVDef d j θ0*(xVDef d j θW - 1))=_;rw [hx0j,hxWj];have h1 : D1*Xk (j - m) - 1=D1*(Xk (j - m) - p) := by dsimp only [p];field_simp [ne_of_gt z0]
    have h2 : D1*XWk (j - m) - 1=D1*(XWk (j - m) - p) := by dsimp only [p];field_simp [ne_of_gt z0]
    change D1*XWk (j - m)*(D1*Xk (j - m) - 1) / (D1*Xk (j - m)*(D1*XWk (j - m) - 1))=_;rw [h1,h2];have hn1 := ne_of_gt (z11 (j - m));have hn2 := ne_of_gt (sub_pos.mpr (z10 (j - m)));field_simp [ne_of_gt z0,hn1,hn2]
 rw [hbij];have hfac : ∀ k ∈ Finset.Ico 1 (b1N - 1),1+p*((Xk (k+1) - XWk k) / (Xk (k+1)*(XWk k - p)))=(XWk k / (XWk k - p))*((Xk (k+1) - p) / Xk (k+1)) := by
  intro k _;have h1 := ne_of_gt (z11 (k+1));have h2 := ne_of_gt (sub_pos.mpr (z10 k));field_simp [h1,h2];ring
 rw [Finset.prod_congr rfl hfac,Finset.prod_mul_distrib];have z14 : ∏ k ∈ Finset.Ico 1 b1N,(XWk k*(Xk k - p)) / (Xk k*(XWk k - p))=(∏ k ∈ Finset.Ico 1 b1N,(XWk k / (XWk k - p)))*(∏ k ∈ Finset.Ico 1 b1N,((Xk k - p) / Xk k)) := by
  rw [← Finset.prod_mul_distrib];refine Finset.prod_congr rfl fun k _ => ?_;have h1 := ne_of_gt (z11 k);have h2 := ne_of_gt (sub_pos.mpr (z10 k));field_simp [h1,h2]
 rw [z14];have z4 : b1N=(b1N - 1)+1 := by dsimp only [b1N];omega
 have z15 : ∏ k ∈ Finset.Ico 1 b1N,(XWk k / (XWk k - p))=(∏ k ∈ Finset.Ico 1 (b1N - 1),(XWk k / (XWk k - p)))*(XWk (b1N - 1) / (XWk (b1N - 1) - p)) := by
  have hle1 : 1≤ b1N - 1 := by dsimp only [b1N];omega
  conv_lhs => rw [z4]
  exact Finset.prod_Ico_succ_top hle1 (f := fun k => XWk k / (XWk k - p))
 have z16 : ∏ k ∈ Finset.Ico 1 b1N,((Xk k - p) / Xk k)=((Xk 1 - p) / Xk 1)*∏ k ∈ Finset.Ico 1 (b1N - 1),((Xk (k+1) - p) / Xk (k+1)) := by
  have hlt1 : 1< b1N := by dsimp only [b1N];omega
  have hbot : ∏ k ∈ Finset.Ico 1 b1N,((Xk k - p) / Xk k)=((Xk 1 - p) / Xk 1)*∏ k ∈ Finset.Ico 2 b1N,((Xk k - p) / Xk k) := Finset.prod_eq_prod_Ico_succ_bot hlt1 (f := fun k => (Xk k - p) / Xk k);rw [hbot];congr 1;refine Finset.prod_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
  · intro j hj;simp only [Finset.mem_Ico] at hj ⊢;omega
  · intro j1 hj1 j2 hj2 heq;simp only [Finset.mem_Ico] at hj1 hj2;omega
  · intro k hk;simp only [Finset.mem_Ico] at hk
    exact ⟨k+1,by simp only [Finset.mem_Ico];omega,by omega⟩
  · intro j hj;simp only [Finset.mem_Ico] at hj
    have : j - 1+1=j := by omega
    rw [this]
 rw [z15,z16];ring
end

lemma ble_false_iff (a b : Nat) : Nat.ble a b=false ↔ b< a := by
 rw [Bool.eq_false_iff];simp [Nat.ble_eq]

lemma nat_div_le_real (a b : Nat) (hb : 0< b) : ((Nat.div a b : ℕ) : ℝ)≤ (a : ℝ) / (b : ℝ) := by
 rw [le_div_iff₀ (Nat.cast_pos.mpr hb)];have h : (a / b)*b≤ a := Nat.div_mul_le_self a b;exact_mod_cast h

lemma real_le_nat_div_ceil (a b : Nat) (hb : 0< b) :
 (a : ℝ) / (b : ℝ)≤ ((Nat.div (Nat.sub (Nat.add a b) 1) b : ℕ) : ℝ) := by
 rw [div_le_iff₀ (Nat.cast_pos.mpr hb)];have h : a≤ ((a+b - 1) / b)*b := by
  have hdm := Nat.div_add_mod (a+b - 1) b;have hmod : (a+b - 1) % b≤ b - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hb);have hmul : b*((a+b - 1) / b)=((a+b - 1) / b)*b := Nat.mul_comm _ _;omega
 exact_mod_cast h

section
include srR hsrR om4_v hom4_v
lemma om4_eq {A e : ℝ} (hA : 0< A) (he : 0< e) :
 (A - srR A e) / A=om4_v (A / e) := by
 simp only [hsrR, hom4_v];have hAe : A+e ≠ 0 := ne_of_gt (by linarith);rw [if_neg hAe];have hene : e ≠ 0 := ne_of_gt he;have hAne : A ≠ 0 := ne_of_gt hA;have hv1 : A / e+1 ≠ 0 := ne_of_gt (by positivity);field_simp [hAe,hene,hAne,hv1];ring
end

section
include dRdA hdRdA omdA4_v homdA4_v
lemma omdA4_eq {A e : ℝ} (hA : 0< A) (he : 0< e) :
 1 - dRdA A e=omdA4_v (A / e) := by
 simp only [hdRdA, homdA4_v];have hAe : A+e ≠ 0 := ne_of_gt (by linarith);have hene : e ≠ 0 := ne_of_gt he;have hv1 : A / e+1 ≠ 0 := ne_of_gt (by positivity);field_simp [hAe,hene,hv1];ring
end

section
include dRde hdRde de4_v hde4_v
lemma de4_eq {A e : ℝ} (hA : 0< A) (he : 0< e) :
 dRde A e=de4_v (A / e) := by
 simp only [hdRde, hde4_v];have hAe : A+e ≠ 0 := ne_of_gt (by linarith);have hene : e ≠ 0 := ne_of_gt he;have hv1 : A / e+1 ≠ 0 := ne_of_gt (by positivity);field_simp [hAe,hene,hv1];ring
end

section
include dRdA hdRdA dA4_v hdA4_v
lemma dA4_eq {A e : ℝ} (hA : 0< A) (he : 0< e) :
 dRdA A e=dA4_v (A / e) := by
 simp only [hdRdA, hdA4_v];have hAe : A+e ≠ 0 := ne_of_gt (by linarith);have hene : e ≠ 0 := ne_of_gt he;have hv1 : A / e+1 ≠ 0 := ne_of_gt (by positivity);field_simp [hAe,hene,hv1]
end

section
include om4_v hom4_v
lemma om4_v_mono {v1 v2 : ℝ} (hv1 : 0≤ v1) (h : v1≤ v2) : om4_v v1≤ om4_v v2 := by
 simp only [hom4_v];have hp1 : 0< (v1+1) ^ 3 := pow_pos (by linarith) 3;have hp2 : 0< (v2+1) ^ 3 := pow_pos (by linarith) 3;rw [div_le_div_iff₀ hp1 hp2];set δ := v2 - v1;have hδ : 0≤ δ := by linarith
 have hv2 : v2=v1+δ := by linarith
 rw [hv2];have hid : (v1+δ) ^ 2*(v1+δ+2)*(v1+1) ^ 3 - v1 ^ 2*(v1+2)*(v1+δ+1) ^ 3=v1*δ*4+v1*δ ^ 2*9+v1*δ ^ 3*3+v1 ^ 2*δ*9+v1 ^ 2*δ ^ 2*9+v1 ^ 2*δ ^ 3+v1 ^ 3*δ*6+v1 ^ 3*δ ^ 2*2+v1 ^ 4*δ+δ ^ 2*2+δ ^ 3 := by ring
 have hnn : 0≤ v1*δ*4+v1*δ ^ 2*9+v1*δ ^ 3*3+v1 ^ 2*δ*9+v1 ^ 2*δ ^ 2*9+v1 ^ 2*δ ^ 3+v1 ^ 3*δ*6+v1 ^ 3*δ ^ 2*2+v1 ^ 4*δ+δ ^ 2*2+δ ^ 3 := by positivity
 linarith
end

section
include dA4_v hdA4_v
lemma dA4_v_anti {v1 v2 : ℝ} (hv1 : 0≤ v1) (h : v1≤ v2) : dA4_v v2≤ dA4_v v1 := by
 simp only [hdA4_v];have hp1 : 0< (v1+1) ^ 4 := pow_pos (by linarith) 4;have hp2 : 0< (v2+1) ^ 4 := pow_pos (by linarith) 4;rw [div_le_div_iff₀ hp2 hp1];set δ := v2 - v1;have hδ : 0≤ δ := by linarith
 have hv2 : v2=v1+δ := by linarith
 rw [hv2];have hid : (4*v1+1)*(v1+δ+1) ^ 4 - (4*(v1+δ)+1)*(v1+1) ^ 4=δ*(12*v1*(v1+1) ^ 3+(4*v1+1)*(6*(v1+1) ^ 2*δ+4*(v1+1)*δ ^ 2+δ ^ 3)) := by ring
 have hnn : 0≤ δ*(12*v1*(v1+1) ^ 3+(4*v1+1)*(6*(v1+1) ^ 2*δ+4*(v1+1)*δ ^ 2+δ ^ 3)) := by positivity
 linarith
end

section
include omdA4_v homdA4_v dA4_v hdA4_v
lemma omdA4_v_mono {v1 v2 : ℝ} (hv1 : 0≤ v1) (h : v1≤ v2) : omdA4_v v1≤ omdA4_v v2 := by
 have heq : ∀ v : ℝ,0≤ v→ omdA4_v v=1 - dA4_v v := fun v hv => by
  simp only [homdA4_v, hdA4_v];field_simp [ne_of_gt (pow_pos (by linarith : 0< v+1) 4)];ring
 rw [heq v1 hv1,heq v2 (le_trans hv1 h)];linarith [(dA4_v_anti dA4_v hdA4_v) hv1 h]
end

section
include de4_v hde4_v
lemma de4_v_mono {v1 v2 : ℝ} (hv1 : 0≤ v1) (h : v1≤ v2) : de4_v v1≤ de4_v v2 := by
 simp only [hde4_v];have hp1 : 0< (v1+1) ^ 4 := pow_pos (by linarith) 4;have hp2 : 0< (v2+1) ^ 4 := pow_pos (by linarith) 4;rw [div_le_div_iff₀ hp1 hp2];set δ := v2 - v1;have hδ : 0≤ δ := by linarith
 have hv2 : v2=v1+δ := by linarith
 rw [hv2];have hid : (v1+δ) ^ 3*(v1+δ+4)*(v1+1) ^ 4 - v1 ^ 3*(v1+4)*(v1+δ+1) ^ 4=v1*δ ^ 2*12+v1*δ ^ 3*20+v1*δ ^ 4*4+v1 ^ 2*δ*12+v1 ^ 2*δ ^ 2*54+v1 ^ 2*δ ^ 3*40+v1 ^ 2*δ ^ 4*6+v1 ^ 3*δ*36+v1 ^ 3*δ ^ 2*72+v1 ^ 3*δ ^ 3*24+v1 ^ 4*δ*36+v1 ^ 4*δ ^ 2*30+v1 ^ 5*δ*12+δ ^ 3*4+δ ^ 4 := by ring
 have hnn : 0≤ v1*δ ^ 2*12+v1*δ ^ 3*20+v1*δ ^ 4*4+v1 ^ 2*δ*12+v1 ^ 2*δ ^ 2*54+v1 ^ 2*δ ^ 3*40+v1 ^ 2*δ ^ 4*6+v1 ^ 3*δ*36+v1 ^ 3*δ ^ 2*72+v1 ^ 3*δ ^ 3*24+v1 ^ 4*δ*36+v1 ^ 4*δ ^ 2*30+v1 ^ 5*δ*12+δ ^ 3*4+δ ^ 4 := by positivity
 linarith
end

section
include om4_v hom4_v
lemma om4_v_le_3_8 {v : ℝ} (hv0 : 0≤ v) (hv1 : v≤ 1) : om4_v v≤ 3 / 8 := by
 have h := (om4_v_mono om4_v hom4_v) hv0 hv1;have h1 : om4_v 1=3 / 8 := by simp only [hom4_v];norm_num
 linarith
end

section
include om4_v hom4_v
lemma om4_v_div_v_le {v : ℝ} (hv0 : 0≤ v) : om4_v v≤ (2 / 5)*v := by
 simp only [hom4_v];rw [div_le_iff₀ (pow_pos (by linarith) 3)];have hid : (2 / 5)*v*(v+1) ^ 3 - v ^ 2*(v+2)=v / 5*((2*v+1)*(v - 1) ^ 2+(2*v - 1) ^ 2) := by ring
 have hnn : 0≤ v / 5*((2*v+1)*(v - 1) ^ 2+(2*v - 1) ^ 2) := by positivity
 linarith
end

section
include xVDef hxVDef
lemma P1_Rprod_bound (d m : ℕ) (θ0 θW : ℝ)
 (hm : 1≤ m) (hb5 : m+5≤ d) (hθ0W : θ0≤ θW) (hθW1 : θW≤ 1) (hx0_gt1 : 1< xVDef d m θ0) (hX0_lt1 : xVDef d m θ0 / ↑(d - 1)< 1) :
 let D1 : ℝ := ↑(d - 1)
 let p : ℝ := 1 / D1
 let b : ℝ := ↑(d - m)
 let w : ℝ := 1 / b
 let b1N : ℕ := d - 1 - m
 let X0 : ℝ := xVDef d m θ0 / D1
 let XW : ℝ := xVDef d m θW / D1
 let Xk : ℕ→ ℝ := fun k => X0+(k : ℝ) / (b1N : ℝ)*(1 - X0)
 let XWk : ℕ→ ℝ := fun k => XW+(k : ℝ) / (b1N : ℝ)*(1 - XW)
 let t_pos : ℝ := (1 - X0) / (1 - w)
 let t_neg : ℝ := (XW - X0) / w
 let P_top : ℝ := ((Xk 1 - p)+XW) / 2
 let Q_top : ℝ := ((1 - X0)+(1 - XW)) / 2
 let L1 : ℝ := P_top+(1 : ℝ) / (b1N : ℝ)*Q_top
 let L2 : ℝ := P_top+((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ)*Q_top
 let K_T1 : ℝ := (1 - 3*w) / (L1*L2)
 let S2_val : ℝ := ∑ k ∈ Finset.Ico 1 (b1N - 1),((k : ℝ) / (b1N : ℝ))*(1 / (b1N : ℝ)) / (P_top+((k : ℝ) / (b1N : ℝ))*Q_top) ^ 2
 let Rprod := ∏ k ∈ Finset.Ico 1 (b1N - 1),(1+p*((Xk (k+1) - XWk k) / (Xk (k+1)*(XWk k - p))))
 (t_neg≤ t_pos→ 1+p*((t_pos - t_neg)*K_T1+t_neg*(1 - w)*S2_val)≤ Rprod)∧(t_pos< t_neg →
  let T1n_dir : ℝ := (1 - 3*w)*(t_neg - t_pos) / ((Xk 1 - p)*(Xk (b1N - 1) - p))
  p*T1n_dir≤ 1→ 1+p*((t_neg*(1 - w)*S2_val)*(1 - p*T1n_dir) - T1n_dir)≤ Rprod)∧(t_pos< t_neg→ t_neg≤ 1 / (1 - w) →
  let pos_b : ℝ := 1 / (1 - w) - t_neg
  let T1n_sp : ℝ := (1 - 3*w) / ((1 - 2*w)*(Xk (b1N - 1) - p))
  p*T1n_sp≤ 1→ 1+p*((pos_b*K_T1+t_neg*(1 - w)*S2_val)*(1 - p*T1n_sp) - T1n_sp)≤ Rprod) := by
 intro D1 p b w b1N X0 XW Xk XWk t_pos t_neg P_top Q_top L1 L2 K_T1 S2_val Rprod;have z0 : 0< D1 := Nat.cast_pos.mpr (by omega);have z1 : (5 : ℝ)≤ b := by dsimp only [b];exact_mod_cast (show 5≤ d - m by omega)
 have z2 : 0< b := by linarith
 have z3 : 4≤ b1N := by dsimp only [b1N];omega
 have z4 : (0 : ℝ)< (b1N : ℝ) := Nat.cast_pos.mpr (by omega);have z5 : (b1N : ℝ)=b - 1 := by
  dsimp only [b1N,b];have h1 : d - 1 - m=d - m - 1 := by omega
  rw [h1,Nat.cast_sub (by omega : 1≤ d - m)];simp
 have z6 : 0< w := div_pos zero_lt_one z2;have z7 : 1 - w=(b1N : ℝ) / b := by dsimp only [w];rw [z5];field_simp [ne_of_gt z2]
 have z8 : 0< 1 - w := by rw [z7];positivity
 have z9 : 1 - 2*w=(b - 2) / b := by dsimp only [w];field_simp [ne_of_gt z2]
 have z10 : 1 - 3*w=((b1N - 2 : ℕ) : ℝ) / b := by
  dsimp only [w];have h1 : ((b1N - 2 : ℕ) : ℝ)=b - 3 := by
   have : b1N - 2+2=b1N := by omega
   have h' : ((b1N - 2 : ℕ) : ℝ)+2=(b1N : ℝ) := by exact_mod_cast this
   linarith
  rw [h1];field_simp [ne_of_gt z2]
 have z11 : 0< p := div_pos zero_lt_one z0;have z12 : p< X0 := by dsimp only [p,X0];exact div_lt_div_of_pos_right hx0_gt1 z0
 have z13 : X0≤ XW := by
  dsimp only [X0,XW];refine div_le_div_of_nonneg_right ?_ (le_of_lt z0);simp only [hxVDef];have h1 : (m : ℝ)≤ (d : ℝ) - 1 := by
   have : (m : ℝ)≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega);rw [Nat.cast_sub (by omega : 1≤ d)] at this;simpa using this
  nlinarith
 have z14 : XW≤ 1 := by
  dsimp only [XW];rw [div_le_one z0];simp only [hxVDef];have z15 : (d : ℝ) - 1=D1 := by dsimp only [D1];rw [Nat.cast_sub (by omega : 1≤ d)];simp
  rw [z15];have : (m : ℝ)≤ D1 := by dsimp only [D1];exact_mod_cast (by omega : m≤ d - 1)
  nlinarith
 have z16 : 0≤ t_neg := div_nonneg (sub_nonneg.mpr z13) (le_of_lt z6);have z17 : 0< P_top := by
  dsimp only [P_top,Xk];have : 0≤ (1 : ℝ) / (b1N : ℝ)*(1 - X0) := by positivity
  linarith
 have z18 : 0< Q_top := by dsimp only [Q_top];linarith
 have z19 : ∀ k : ℕ,Xk (k+1)*(XWk k - p)≤ (P_top+((k : ℝ) / (b1N : ℝ))*Q_top) ^ 2 := by
  intro k;have h1 : Xk (k+1)=Xk 1+((k : ℝ) / (b1N : ℝ))*(1 - X0) := by
   dsimp only [Xk];push_cast;ring
  have h2 : XWk k - p=(XW - p)+((k : ℝ) / (b1N : ℝ))*(1 - XW) := by
   dsimp only [XWk];ring
  have hsum : (Xk (k+1)+(XWk k - p)) / 2=P_top+((k : ℝ) / (b1N : ℝ))*Q_top := by
   rw [h1,h2];dsimp only [P_top,Q_top];ring
  have h4 : 4*(Xk (k+1)*(XWk k - p))=(Xk (k+1)+(XWk k - p)) ^ 2 - (Xk (k+1) - (XWk k - p)) ^ 2 := by ring
  have hsq := sq_nonneg (Xk (k+1) - (XWk k - p));have hsq2 : (Xk (k+1)+(XWk k - p)) ^ 2=4*(P_top+((k : ℝ) / (b1N : ℝ))*Q_top) ^ 2 := by
   rw [show Xk (k+1)+(XWk k - p)=2*(P_top+((k : ℝ) / (b1N : ℝ))*Q_top) by linarith only [hsum]];ring
  linarith only [h4,hsq,hsq2]
 have z20 : ∀ k : ℕ,0< Xk (k+1)*(XWk k - p) := fun k => by
  have h1 : 0< Xk (k+1) := by dsimp only [Xk];positivity
  have h2 : 0< XWk k - p := by
   dsimp only [XWk];have : 0≤ (k : ℝ) / (b1N : ℝ)*(1 - XW) := by positivity
   linarith
  exact mul_pos h1 h2
 have z21 : ∀ k : ℕ,Xk (k+1) - XWk k=w*(t_pos - t_neg)+((k : ℝ) / (b1N : ℝ))*(w*t_neg) := by
  intro k;dsimp only [Xk,XWk,t_pos,t_neg];have z22 : w / (1 - w)=1 / (b1N : ℝ) := by rw [z7];dsimp only [w];field_simp [ne_of_gt z2,ne_of_gt z4]
  have hwt : w*((XW - X0) / w)=XW - X0 := mul_div_cancel₀ _ (ne_of_gt z6);have hwp : w*((1 - X0) / (1 - w))=(1 - X0) / (b1N : ℝ) := by
   have : w*((1 - X0) / (1 - w))=(w / (1 - w))*(1 - X0) := by ring
   rw [this,z22];ring
  have hrhs : w*((1 - X0) / (1 - w) - (XW - X0) / w)=(1 - X0) / (b1N : ℝ) - (XW - X0) := by
   rw [mul_sub,hwp,hwt]
  rw [hrhs,hwt];push_cast;ring
 have z23 : K_T1≤ ∑ k ∈ Finset.Ico 1 (b1N - 1),w / (P_top+((k : ℝ) / (b1N : ℝ))*Q_top) ^ 2 := by
  have hkr := K_T1_riemann_bound b1N (by omega) z17 z18;dsimp only at hkr;have hmul := mul_le_mul_of_nonneg_left hkr (le_of_lt z8);rw [Finset.mul_sum] at hmul;have z24 : ∀ k ∈ Finset.Ico 1 (b1N - 1),(1 - w)*(1 / (b1N : ℝ) / (P_top+((k : ℝ) / (b1N : ℝ))*Q_top) ^ 2)=w / (P_top+((k : ℝ) / (b1N : ℝ))*Q_top) ^ 2 := fun k _ => by
   rw [z7];dsimp only [w];field_simp [ne_of_gt z2,ne_of_gt z4]
  rw [Finset.sum_congr rfl z24] at hmul;have hlhs : (1 - w)*(((b1N - 2 : ℕ) : ℝ) / ((b1N : ℝ)*L1*L2))=K_T1 := by
   dsimp only [K_T1,L1,L2];rw [z7,z10];field_simp [ne_of_gt z2,ne_of_gt z4]
  linarith
 have z25 : t_neg*(1 - w)*S2_val≤ ∑ k ∈ Finset.Ico 1 (b1N - 1),((k : ℝ) / (b1N : ℝ))*(w*t_neg) / (Xk (k+1)*(XWk k - p)) := by
  dsimp only [S2_val];rw [Finset.mul_sum];refine Finset.sum_le_sum fun k _ => ?_;have heq : t_neg*(1 - w)*(((k : ℝ) / (b1N : ℝ))*(1 / (b1N : ℝ)) / (P_top+((k : ℝ) / (b1N : ℝ))*Q_top) ^ 2)=((k : ℝ) / (b1N : ℝ))*(w*t_neg) / (P_top+((k : ℝ) / (b1N : ℝ))*Q_top) ^ 2 := by
   rw [z7];dsimp only [w];field_simp [ne_of_gt z2,ne_of_gt z4]
  rw [heq];exact div_le_div_of_nonneg_left (by positivity) (z20 k) (z19 k)
 refine ⟨?_,?_,?_⟩
 · intro hle
   have hnn : ∀ k ∈ Finset.Ico 1 (b1N - 1),0≤ p*((Xk (k+1) - XWk k) / (Xk (k+1)*(XWk k - p))) := fun k _ => by
    rw [z21 k];have : 0≤ t_pos - t_neg := by linarith
    have := z20 k;positivity
   have z26 := prod_one_add_ge_one_add_sum (Finset.Ico 1 (b1N - 1))
    (fun k => p*((Xk (k+1) - XWk k) / (Xk (k+1)*(XWk k - p)))) hnn
   rw [← Finset.mul_sum] at z26;have z27 : ∑ k ∈ Finset.Ico 1 (b1N - 1),(Xk (k+1) - XWk k) / (Xk (k+1)*(XWk k - p))=(t_pos - t_neg)*(∑ k ∈ Finset.Ico 1 (b1N - 1),w / (Xk (k+1)*(XWk k - p)))+∑ k ∈ Finset.Ico 1 (b1N - 1),((k : ℝ) / (b1N : ℝ))*(w*t_neg) / (Xk (k+1)*(XWk k - p)) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib];refine Finset.sum_congr rfl fun k _ => ?_;rw [z21 k,add_div];ring
   have z28 : K_T1≤ ∑ k ∈ Finset.Ico 1 (b1N - 1),w / (Xk (k+1)*(XWk k - p)) := le_trans z23 (Finset.sum_le_sum fun k _ => div_le_div_of_nonneg_left (le_of_lt z6) (z20 k) (z19 k));have z29 : (t_pos - t_neg)*K_T1+t_neg*(1 - w)*S2_val≤ ∑ k ∈ Finset.Ico 1 (b1N - 1),(Xk (k+1) - XWk k) / (Xk (k+1)*(XWk k - p)) := by
    rw [z27];have h1 := mul_le_mul_of_nonneg_left z28 (sub_nonneg.mpr hle);linarith
   have := mul_le_mul_of_nonneg_left z29 (le_of_lt z11);linarith
 · intro hlt T1n_dir hpT
   set u : ℕ→ ℝ := fun k => ((k : ℝ) / (b1N : ℝ))*(w*t_neg) / (Xk (k+1)*(XWk k - p));set v : ℕ→ ℝ := fun k => w*(t_neg - t_pos) / (Xk (k+1)*(XWk k - p));have z30 : ∀ k ∈ Finset.Ico 1 (b1N - 1),0≤ u k := fun k _ => by
    dsimp only [u];exact div_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg k) (le_of_lt z4)) (mul_nonneg (le_of_lt z6) z16)) (le_of_lt (z20 k))
   have z31 : ∀ k ∈ Finset.Ico 1 (b1N - 1),0≤ v k := fun k _ => by
    dsimp only [v];exact div_nonneg (mul_nonneg (le_of_lt z6) (by linarith only [hlt])) (le_of_lt (z20 k))
   have z32 : ∑ k ∈ Finset.Ico 1 (b1N - 1),v k≤ T1n_dir := by
    have htel := P1_neg_tel b1N (by omega) z12 hX0_lt1;dsimp only at htel;have z24 : ∀ k ∈ Finset.Ico 1 (b1N - 1),v k≤ w*(t_neg - t_pos)*(1 / ((X0 - p+((k+1 : ℕ) : ℝ) / (b1N : ℝ)*(1 - X0))*(X0 - p+((k : ℝ) / (b1N : ℝ))*(1 - X0)))) := fun k hk => by
     simp only [Finset.mem_Ico] at hk
     dsimp only [v];rw [mul_one_div];have h1 : X0 - p+((k+1 : ℕ) : ℝ) / (b1N : ℝ)*(1 - X0)≤ Xk (k+1) := by
      dsimp only [Xk];linarith only [z11]
     have z33 : (k : ℝ) / (b1N : ℝ)≤ 1 := (div_le_one z4).mpr (by exact_mod_cast (show k≤ b1N by omega))
     have z34 : 0≤ (k : ℝ) / (b1N : ℝ) := div_nonneg (Nat.cast_nonneg k) (le_of_lt z4);have h2 : X0 - p+((k : ℝ) / (b1N : ℝ))*(1 - X0)≤ XWk k - p := by
      dsimp only [XWk];nlinarith only [z13,z33]
     have z35 : 0< X0 - p+((k+1 : ℕ) : ℝ) / (b1N : ℝ)*(1 - X0) := by
      have ht1 : 0≤ ((k+1 : ℕ) : ℝ) / (b1N : ℝ)*(1 - X0) := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt z4)) (by linarith only [hX0_lt1]);linarith only [z12,ht1]
     have z36 : 0< X0 - p+((k : ℝ) / (b1N : ℝ))*(1 - X0) := by
      have ht2 : 0≤ ((k : ℝ) / (b1N : ℝ))*(1 - X0) := mul_nonneg z34 (by linarith only [hX0_lt1]);linarith only [z12,ht2]
     exact div_le_div_of_nonneg_left (mul_nonneg (le_of_lt z6) (by linarith only [hlt]))
      (mul_pos z35 z36) (mul_le_mul h1 h2 (le_of_lt z36) (by linarith only [z35,h1]))
    have hsum := Finset.sum_le_sum z24;rw [← Finset.mul_sum,htel] at hsum;have heq : w*(t_neg - t_pos)*(((b1N - 2 : ℕ) : ℝ) / ((X0 - p+((1 : ℕ) : ℝ) / (b1N : ℝ)*(1 - X0))*(X0 - p+((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ)*(1 - X0))))=T1n_dir := by
     dsimp only [T1n_dir,Xk];rw [z10];dsimp only [w];have h1' : X0 - p+((1 : ℕ) : ℝ) / (b1N : ℝ)*(1 - X0)=X0+((1 : ℕ) : ℝ) / (b1N : ℝ)*(1 - X0) - p := by ring
     have h2' : X0 - p+((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ)*(1 - X0)=X0+((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ)*(1 - X0) - p := by ring
     rw [h1',h2'];ring
    linarith only [hsum,heq]
   have hps := P1_prod_split_bound (Finset.Ico 1 (b1N - 1)) p (le_of_lt z11) u v z30 z31
    (le_trans (mul_le_mul_of_nonneg_left z32 (le_of_lt z11)) hpT)
   have z37 : ∏ k ∈ Finset.Ico 1 (b1N - 1),(1+p*(u k - v k))=Rprod := by
    dsimp only [Rprod];refine Finset.prod_congr rfl fun k _ => ?_;dsimp only [u,v];rw [z21 k];ring
   rw [z37] at hps;have z38 : 0≤ t_neg*(1 - w)*S2_val := by
    have hs : 0≤ S2_val := Finset.sum_nonneg fun k _ =>
     div_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg k) (le_of_lt z4)) (div_nonneg zero_le_one (le_of_lt z4))) (sq_nonneg _)
    exact mul_nonneg (mul_nonneg z16 (le_of_lt z8)) hs
   have z39 : 0≤ 1 - p*T1n_dir := by linarith only [hpT]
   have z40 : (t_neg*(1 - w)*S2_val)*(1 - p*T1n_dir) - T1n_dir≤ (∑ k ∈ Finset.Ico 1 (b1N - 1),u k)*(1 - p*∑ k ∈ Finset.Ico 1 (b1N - 1),v k) - ∑ k ∈ Finset.Ico 1 (b1N - 1),v k := by
    have h1 : 1 - p*T1n_dir≤ 1 - p*∑ k ∈ Finset.Ico 1 (b1N - 1),v k := by
     have := mul_le_mul_of_nonneg_left z32 (le_of_lt z11);linarith only [this]
    have h2 : (t_neg*(1 - w)*S2_val)*(1 - p*T1n_dir)≤ (∑ k ∈ Finset.Ico 1 (b1N - 1),u k)*(1 - p*∑ k ∈ Finset.Ico 1 (b1N - 1),v k) := mul_le_mul z25 h1 z39 (le_trans z38 z25);linarith only [h2,z32]
   have hsc := mul_le_mul_of_nonneg_left z40 (le_of_lt z11);linarith only [hps,hsc]
 · intro hlt htn_le pos_b T1n_sp hpT
   set u : ℕ→ ℝ := fun k => (w*pos_b+((k : ℝ) / (b1N : ℝ))*(w*t_neg)) / (Xk (k+1)*(XWk k - p));set v : ℕ→ ℝ := fun k => w*(X0 / (1 - w)) / (Xk (k+1)*(XWk k - p));have z41 : 0≤ pos_b := sub_nonneg.mpr htn_le;have z42 : 0< X0 := lt_trans z11 z12;have z30 : ∀ k ∈ Finset.Ico 1 (b1N - 1),0≤ u k := fun k _ => by
    dsimp only [u]
    exact div_nonneg (add_nonneg (mul_nonneg (le_of_lt z6) z41)
     (mul_nonneg (div_nonneg (Nat.cast_nonneg k) (le_of_lt z4)) (mul_nonneg (le_of_lt z6) z16)))
     (le_of_lt (z20 k))
   have z31 : ∀ k ∈ Finset.Ico 1 (b1N - 1),0≤ v k := fun k _ => by
    dsimp only [v];exact div_nonneg (mul_nonneg (le_of_lt z6) (div_nonneg (le_of_lt z42) (le_of_lt z8))) (le_of_lt (z20 k))
   have z43 : ∀ k : ℕ,u k - v k=(Xk (k+1) - XWk k) / (Xk (k+1)*(XWk k - p)) := by
    intro k;dsimp only [u,v,pos_b];rw [z21 k,← sub_div];congr 1;dsimp only [t_pos];ring
   have z32 : ∑ k ∈ Finset.Ico 1 (b1N - 1),v k≤ T1n_sp := by
    have htel := P1_neg_tel b1N (by omega) z12 hX0_lt1;dsimp only at htel;have z24 : ∀ k ∈ Finset.Ico 1 (b1N - 1),v k≤ w*(X0 / (1 - w))*(1 / ((X0 - p+((k+1 : ℕ) : ℝ) / (b1N : ℝ)*(1 - X0))*(X0 - p+((k : ℝ) / (b1N : ℝ))*(1 - X0)))) := fun k hk => by
     simp only [Finset.mem_Ico] at hk
     dsimp only [v];rw [mul_one_div];have h1 : X0 - p+((k+1 : ℕ) : ℝ) / (b1N : ℝ)*(1 - X0)≤ Xk (k+1) := by dsimp only [Xk];linarith only [z11]
     have z33 : (k : ℝ) / (b1N : ℝ)≤ 1 := (div_le_one z4).mpr (by exact_mod_cast (show k≤ b1N by omega))
     have z34 : 0≤ (k : ℝ) / (b1N : ℝ) := div_nonneg (Nat.cast_nonneg k) (le_of_lt z4);have h2 : X0 - p+((k : ℝ) / (b1N : ℝ))*(1 - X0)≤ XWk k - p := by dsimp only [XWk];nlinarith only [z13,z33]
     have z35 : 0< X0 - p+((k+1 : ℕ) : ℝ) / (b1N : ℝ)*(1 - X0) := by
      have ht1 : 0≤ ((k+1 : ℕ) : ℝ) / (b1N : ℝ)*(1 - X0) := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt z4)) (by linarith only [hX0_lt1]);linarith only [z12,ht1]
     have z36 : 0< X0 - p+((k : ℝ) / (b1N : ℝ))*(1 - X0) := by
      have ht2 : 0≤ ((k : ℝ) / (b1N : ℝ))*(1 - X0) := mul_nonneg z34 (by linarith only [hX0_lt1]);linarith only [z12,ht2]
     exact div_le_div_of_nonneg_left (mul_nonneg (le_of_lt z6) (div_nonneg (le_of_lt z42) (le_of_lt z8)))
      (mul_pos z35 z36) (mul_le_mul h1 h2 (le_of_lt z36) (by linarith only [z35,h1]))
    have hsum := Finset.sum_le_sum z24;rw [← Finset.mul_sum,htel] at hsum;have z44 : p≤ w := by
     dsimp only [p,w];exact div_le_div_of_nonneg_left zero_le_one z2
      (by dsimp only [b,D1];exact_mod_cast (show d - m≤ d - 1 by omega))
    have z45 : ((1 - 2*w) / (1 - w))*X0≤ X0 - p+((1 : ℕ) : ℝ) / (b1N : ℝ)*(1 - X0) := by
     have z22 : ((1 : ℕ) : ℝ) / (b1N : ℝ)=w / (1 - w) := by
      rw [z7];dsimp only [w];push_cast;field_simp [ne_of_gt z2,ne_of_gt z4]
     rw [z22];have h1 : w / (1 - w) - p ≥ 0 := by
      have h1' : w≤ w / (1 - w) := by rw [le_div_iff₀ z8];nlinarith only [sq_nonneg w]
      linarith only [z44,h1']
     have h2 : X0 - p+w / (1 - w)*(1 - X0) - (1 - 2*w) / (1 - w)*X0=w / (1 - w) - p := by
      field_simp [ne_of_gt z8];ring
     linarith only [h1,h2]
    have z46 : 0< 1 - 2*w := by rw [z9];exact div_pos (by linarith only [z1]) z2
    have z47 : 0< Xk (b1N - 1) - p := by
     dsimp only [Xk];have ht : 0≤ ((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ)*(1 - X0) := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt z4)) (by linarith only [hX0_lt1]);linarith only [z12,ht]
    have z48 : (((1 - 2*w) / (1 - w))*X0)*(Xk (b1N - 1) - p)≤ (X0 - p+((1 : ℕ) : ℝ) / (b1N : ℝ)*(1 - X0))*(X0 - p+((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ)*(1 - X0)) := by
     have h2' : X0 - p+((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ)*(1 - X0)=Xk (b1N - 1) - p := by dsimp only [Xk];ring
     rw [h2'];exact mul_le_mul_of_nonneg_right z45 (le_of_lt z47)
    have z49 : 0< (((1 - 2*w) / (1 - w))*X0)*(Xk (b1N - 1) - p) := mul_pos (mul_pos (div_pos z46 z8) z42) z47
    have z50 := le_trans hsum (mul_le_mul_of_nonneg_left
     (div_le_div_of_nonneg_left (Nat.cast_nonneg _) z49 z48)
     (mul_nonneg (le_of_lt z6) (div_nonneg (le_of_lt z42) (le_of_lt z8))))
    have heq : w*(X0 / (1 - w))*(((b1N - 2 : ℕ) : ℝ) / ((((1 - 2*w) / (1 - w))*X0)*(Xk (b1N - 1) - p)))=T1n_sp := by
     dsimp only [T1n_sp];have z21 : ((b1N - 2 : ℕ) : ℝ)=b*(1 - 3*w) := by
      rw [z10];field_simp [ne_of_gt z2]
     have hwb : w*b=1 := by dsimp only [w];field_simp [ne_of_gt z2]
     rw [z21,show w*(X0 / (1 - w))*(b*(1 - 3*w) / ((((1 - 2*w) / (1 - w))*X0)*(Xk (b1N - 1) - p)))=(w*b)*(X0 / (1 - w))*((1 - 3*w) / ((((1 - 2*w) / (1 - w))*X0)*(Xk (b1N - 1) - p))) by ring,hwb,one_mul]
     field_simp [ne_of_gt z8,ne_of_gt z46,ne_of_gt z42,ne_of_gt z47]
    linarith only [z50,heq]
   have z51 : pos_b*K_T1+t_neg*(1 - w)*S2_val≤ ∑ k ∈ Finset.Ico 1 (b1N - 1),u k := by
    have z52 : ∑ k ∈ Finset.Ico 1 (b1N - 1),u k=pos_b*(∑ k ∈ Finset.Ico 1 (b1N - 1),w / (Xk (k+1)*(XWk k - p)))+∑ k ∈ Finset.Ico 1 (b1N - 1),((k : ℝ) / (b1N : ℝ))*(w*t_neg) / (Xk (k+1)*(XWk k - p)) := by
     rw [Finset.mul_sum,← Finset.sum_add_distrib];refine Finset.sum_congr rfl fun k _ => by dsimp only [u];rw [add_div];ring
    rw [z52];have z28 : K_T1≤ ∑ k ∈ Finset.Ico 1 (b1N - 1),w / (Xk (k+1)*(XWk k - p)) := le_trans z23 (Finset.sum_le_sum fun k _ => div_le_div_of_nonneg_left (le_of_lt z6) (z20 k) (z19 k));have hm1 := mul_le_mul_of_nonneg_left z28 z41;linarith only [hm1,z25]
   have hps := P1_prod_split_bound (Finset.Ico 1 (b1N - 1)) p (le_of_lt z11) u v z30 z31
    (le_trans (mul_le_mul_of_nonneg_left z32 (le_of_lt z11)) hpT)
   have z37 : ∏ k ∈ Finset.Ico 1 (b1N - 1),(1+p*(u k - v k))=Rprod := by
    dsimp only [Rprod];exact Finset.prod_congr rfl fun k _ => by rw [z43 k]
   rw [z37] at hps;have z53 : 0≤ pos_b*K_T1+t_neg*(1 - w)*S2_val := by
    have z54 : 0< L1 := add_pos z17 (mul_pos (div_pos zero_lt_one z4) z18);have z55 : 0< L2 := add_pos z17 (mul_pos (div_pos (Nat.cast_pos.mpr (by dsimp only [b1N];omega)) z4) z18);have z56 : 0≤ K_T1 := by dsimp only [K_T1];rw [z10];exact div_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt z2)) (le_of_lt (mul_pos z54 z55))
    have z57 : 0≤ S2_val := Finset.sum_nonneg fun k _ =>
     div_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg k) (le_of_lt z4)) (div_nonneg zero_le_one (le_of_lt z4))) (sq_nonneg _)
    exact add_nonneg (mul_nonneg z41 z56) (mul_nonneg (mul_nonneg z16 (le_of_lt z8)) z57)
   have z39 : 0≤ 1 - p*T1n_sp := by linarith only [hpT]
   have z40 : (pos_b*K_T1+t_neg*(1 - w)*S2_val)*(1 - p*T1n_sp) - T1n_sp≤ (∑ k ∈ Finset.Ico 1 (b1N - 1),u k)*(1 - p*∑ k ∈ Finset.Ico 1 (b1N - 1),v k) - ∑ k ∈ Finset.Ico 1 (b1N - 1),v k := by
    have h1 : 1 - p*T1n_sp≤ 1 - p*∑ k ∈ Finset.Ico 1 (b1N - 1),v k := by
     have := mul_le_mul_of_nonneg_left z32 (le_of_lt z11);linarith only [this]
    have h2 := mul_le_mul z51 h1 z39 (le_trans z53 z51);linarith only [h2,z32]
   have hsc := mul_le_mul_of_nonneg_left z40 (le_of_lt z11);linarith only [hps,hsc]
end

lemma log_le_sub_div_sqrt {t : ℝ} (ht : 1 ≤ t) :
    Real.log t ≤ (t - 1) / Real.sqrt t := by
  let f : ℝ → ℝ := fun x => (x - 1) / Real.sqrt x - Real.log x
  have hmono : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
      exact (((continuousAt_id.sub continuousAt_const).div
        (Real.continuous_sqrt.continuousAt) (ne_of_gt (Real.sqrt_pos.mpr hx0))).sub
        (Real.continuousAt_log (ne_of_gt hx0))).continuousWithinAt
    · intro x hx
      rw [interior_Ici, Set.mem_Ioi] at hx
      have hx0 : 0 < x := lt_trans one_pos hx
      have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
      have h1 : HasDerivAt (fun z : ℝ => (z - 1) / Real.sqrt z)
          ((1 * Real.sqrt x - (x - 1) * (1 / (2 * Real.sqrt x))) / Real.sqrt x ^ 2) x := by
        simpa [one_div] using ((hasDerivAt_id x).sub_const 1).fun_div (Real.hasDerivAt_sqrt (ne_of_gt hx0)) (ne_of_gt hs)
      exact (h1.fun_sub (Real.hasDerivAt_log (ne_of_gt hx0))).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici, Set.mem_Ioi] at hx
      have hx0 : 0 < x := lt_trans one_pos hx
      have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
      have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt (le_of_lt hx0)
      have h1 : HasDerivAt (fun z : ℝ => (z - 1) / Real.sqrt z)
          ((1 * Real.sqrt x - (x - 1) * (1 / (2 * Real.sqrt x))) / Real.sqrt x ^ 2) x := by
        simpa [one_div] using ((hasDerivAt_id x).sub_const 1).fun_div (Real.hasDerivAt_sqrt (ne_of_gt hx0)) (ne_of_gt hs)
      have hd : HasDerivAt f (((1 * Real.sqrt x - (x - 1) * (1 / (2 * Real.sqrt x))) / Real.sqrt x ^ 2) - x⁻¹) x :=
        h1.fun_sub (Real.hasDerivAt_log (ne_of_gt hx0))
      rw [hd.deriv]
      have heq : (1 * Real.sqrt x - (x - 1) * (1 / (2 * Real.sqrt x))) / Real.sqrt x ^ 2 - x⁻¹ =
          (Real.sqrt x - 1) ^ 2 / (2 * x * Real.sqrt x) := by
        rw [hsq]
        field_simp [ne_of_gt hx0, ne_of_gt hs]
        nlinarith [hsq]
      rw [heq]
      positivity
  have h1 : f 1 ≤ f t := hmono (Set.mem_Ici.mpr (le_refl 1)) ht ht
  simp only [f, sub_self, zero_div, Real.log_one] at h1
  linarith

lemma log_div_le_sub_div_sqrt {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    Real.log (B / A) ≤ (B - A) / Real.sqrt (A * B) := by
  have ht : 1 ≤ B / A := (one_le_div hA).mpr hAB
  have h := log_le_sub_div_sqrt ht
  have hB : 0 < B := lt_of_lt_of_le hA hAB
  have hsq : Real.sqrt (B / A) = Real.sqrt (A * B) / A := by
    rw [Real.sqrt_div (le_of_lt hB), Real.sqrt_mul (le_of_lt hA)]
    have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
    field_simp [ne_of_gt hA, ne_of_gt hsA]
    exact (Real.sq_sqrt (le_of_lt hA)).symm
  have heq : (B / A - 1) / Real.sqrt (B / A) = (B - A) / Real.sqrt (A * B) := by
    rw [hsq]
    have hs : 0 < Real.sqrt (A * B) := Real.sqrt_pos.mpr (mul_pos hA hB)
    field_simp [ne_of_gt hA, ne_of_gt hs]
  linarith



lemma three_sinh_le {v : ℝ} (hv : 0 ≤ v) :
    3 * Real.sinh v ≤ v * (Real.cosh v + 2) := by
  have h2 : ∀ x : ℝ, 0 ≤ x → Real.sinh x ≤ x * Real.cosh x := by
    intro x hx
    let g2 : ℝ → ℝ := fun t => Real.sinh t - t * Real.cosh t
    have ha : AntitoneOn g2 (Set.Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      · exact (Real.continuous_sinh.sub (continuous_id.mul Real.continuous_cosh)).continuousOn
      · exact ((Real.differentiable_sinh.sub (differentiable_id.mul Real.differentiable_cosh)).differentiableOn)
      · intro t ht
        rw [interior_Ici, Set.mem_Ioi] at ht
        have hd : HasDerivAt g2 (Real.cosh t - (1 * Real.cosh t + t * Real.sinh t)) t :=
          (Real.hasDerivAt_sinh t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t))
        rw [hd.deriv]
        have hs : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.mpr (le_of_lt ht)
        nlinarith [le_of_lt ht]
    have h0 := ha (Set.mem_Ici.mpr (le_refl 0)) hx hx
    simp [g2] at h0
    linarith
  have h1 : ∀ x : ℝ, 0 ≤ x → 2 * (Real.cosh x - 1) ≤ x * Real.sinh x := by
    intro x hx
    let g1 : ℝ → ℝ := fun t => 2 * (Real.cosh t - 1) - t * Real.sinh t
    have ha : AntitoneOn g1 (Set.Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      · exact ((continuous_const.mul (Real.continuous_cosh.sub continuous_const)).sub
          (continuous_id.mul Real.continuous_sinh)).continuousOn
      · exact (((Real.differentiable_cosh.sub_const 1).const_mul 2).sub
          (differentiable_id.mul Real.differentiable_sinh)).differentiableOn
      · intro t ht
        rw [interior_Ici, Set.mem_Ioi] at ht
        have hd : HasDerivAt g1 (2 * Real.sinh t - (1 * Real.sinh t + t * Real.cosh t)) t :=
          (((Real.hasDerivAt_cosh t).sub_const 1).const_mul 2).sub
            ((hasDerivAt_id t).mul (Real.hasDerivAt_sinh t))
        rw [hd.deriv]
        linarith [h2 t (le_of_lt ht)]
    have h0 := ha (Set.mem_Ici.mpr (le_refl 0)) hx hx
    simp [g1] at h0
    linarith
  let g0 : ℝ → ℝ := fun t => 3 * Real.sinh t - t * (Real.cosh t + 2)
  have ha : AntitoneOn g0 (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact ((continuous_const.mul Real.continuous_sinh).sub
        (continuous_id.mul (Real.continuous_cosh.add continuous_const))).continuousOn
    · exact ((Real.differentiable_sinh.const_mul 3).sub
        (differentiable_id.mul (Real.differentiable_cosh.add_const 2))).differentiableOn
    · intro t ht
      rw [interior_Ici, Set.mem_Ioi] at ht
      have hd : HasDerivAt g0 (3 * Real.cosh t - (1 * (Real.cosh t + 2) + t * Real.sinh t)) t :=
        ((Real.hasDerivAt_sinh t).const_mul 3).sub
          ((hasDerivAt_id t).mul ((Real.hasDerivAt_cosh t).add_const 2))
      rw [hd.deriv]
      linarith [h1 t (le_of_lt ht)]
  have h0 := ha (Set.mem_Ici.mpr (le_refl 0)) hv hv
  simp [g0] at h0
  linarith

section
include Phi0 hPhi0 fExp hfExp
lemma fExp_eq_sinh {y : ℝ} (hy : 0 < y) :
    fExp y = 1 / 2 + (Real.sinh y - y) / (4 * Real.sinh (y / 2) ^ 2) := by
  simp only [hfExp, hPhi0]
  set E := Real.exp y
  have hE : 0 < E := Real.exp_pos y
  have hE1 : 1 < E := Real.one_lt_exp_iff.mpr hy
  have hEm1 : E - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hE1)
  have hEm : Real.exp (-y) = E⁻¹ := Real.exp_neg y
  have hlog : Real.log (1 / Real.exp (-y)) = y := by
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  rw [hlog]
  have hsh2 : 4 * Real.sinh (y / 2) ^ 2 = (E - 1) ^ 2 / E := by
    rw [Real.sinh_eq]
    have h1 : Real.exp (y / 2) ^ 2 = E := by rw [sq, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(y / 2)) ^ 2 = E⁻¹ := by rw [sq, ← Real.exp_add, ← hEm]; congr 1; ring
    have h3 : Real.exp (y / 2) * Real.exp (-(y / 2)) = 1 := by rw [← Real.exp_add]; simp
    have h4 : 4 * ((Real.exp (y / 2) - Real.exp (-(y / 2))) / 2) ^ 2 = E + E⁻¹ - 2 := by
      nlinarith [h1, h2, h3]
    rw [h4]; field_simp [ne_of_gt hE]; ring
  have hsh : Real.sinh y = (E ^ 2 - 1) / (2 * E) := by
    rw [Real.sinh_eq, hEm]; field_simp [ne_of_gt hE]; ring
  have h1e : 1 - Real.exp (-y) = (E - 1) / E := by
    rw [hEm]; field_simp [ne_of_gt hE]
  rw [hsh2, hsh, h1e, hEm]
  field_simp [ne_of_gt hE, hEm1]
  ring
end

section
include Phi0 hPhi0 fExp hfExp
lemma hasDerivAt_fExp {y : ℝ} (hy : 0 < y) :
    HasDerivAt fExp (((y / 2) * Real.cosh (y / 2) - Real.sinh (y / 2)) / (2 * Real.sinh (y / 2) ^ 3)) y := by
  have hev : fExp =ᶠ[nhds y] (fun x => 1 / 2 + (Real.sinh x - x) / (4 * Real.sinh (x / 2) ^ 2)) := by
    filter_upwards [Ioi_mem_nhds hy] with x hx
    exact (fExp_eq_sinh Phi0 hPhi0 fExp hfExp) hx
  have hu : 0 < y / 2 := by linarith
  have hs : Real.sinh (y / 2) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hu)
  have hd_num : HasDerivAt (fun x : ℝ => Real.sinh x - x) (Real.cosh y - 1) y :=
    (Real.hasDerivAt_sinh y).sub (hasDerivAt_id y)
  have hd_s2 : HasDerivAt (fun x : ℝ => Real.sinh (x / 2)) (Real.cosh (y / 2) * (1 / 2)) y := by
    have h := (Real.hasDerivAt_sinh (y / 2)).comp y ((hasDerivAt_id y).div_const 2)
    simpa [Function.comp_def, one_div] using h
  have hd_den : HasDerivAt (fun x : ℝ => 4 * Real.sinh (x / 2) ^ 2)
      (4 * (2 * Real.sinh (y / 2) * (Real.cosh (y / 2) * (1 / 2)))) y := by
    have hsq := hd_s2.pow 2
    have h := hsq.const_mul 4
    simpa [mul_assoc, pow_one] using h
  have hd_q : HasDerivAt (fun x : ℝ => 1 / 2 + (Real.sinh x - x) / (4 * Real.sinh (x / 2) ^ 2))
      (((Real.cosh y - 1) * (4 * Real.sinh (y / 2) ^ 2) -
        (Real.sinh y - y) * (4 * (2 * Real.sinh (y / 2) * (Real.cosh (y / 2) * (1 / 2))))) /
       (4 * Real.sinh (y / 2) ^ 2) ^ 2) y :=
    (hd_num.div hd_den (by positivity)).const_add (1 / 2)
  have hval : ((Real.cosh y - 1) * (4 * Real.sinh (y / 2) ^ 2) -
      (Real.sinh y - y) * (4 * (2 * Real.sinh (y / 2) * (Real.cosh (y / 2) * (1 / 2))))) /
     (4 * Real.sinh (y / 2) ^ 2) ^ 2 =
     ((y / 2) * Real.cosh (y / 2) - Real.sinh (y / 2)) / (2 * Real.sinh (y / 2) ^ 3) := by
    have hcosh2 : Real.cosh y = 2 * Real.sinh (y / 2) ^ 2 + 1 := by
      have h := Real.cosh_two_mul (y / 2)
      rw [show 2 * (y / 2) = y by ring] at h
      linarith [Real.cosh_sq (y / 2)]
    have hsinh2 : Real.sinh y = 2 * Real.sinh (y / 2) * Real.cosh (y / 2) := by
      have h := Real.sinh_two_mul (y / 2)
      rw [show 2 * (y / 2) = y by ring] at h
      exact h
    have hsc : Real.cosh (y / 2) ^ 2 = Real.sinh (y / 2) ^ 2 + 1 := Real.cosh_sq (y / 2)
    have hsc3 : Real.sinh (y / 2) * Real.cosh (y / 2) ^ 2 = Real.sinh (y / 2) * (Real.sinh (y / 2) ^ 2 + 1) := by
      rw [hsc]
    rw [hcosh2, hsinh2]
    field_simp [hs]
    nlinarith [hsc, hsc3]
  rw [hval] at hd_q
  exact hd_q.congr_of_eventuallyEq hev
end

lemma fExp_deriv_antitone :
    AntitoneOn (fun y => ((y / 2) * Real.cosh (y / 2) - Real.sinh (y / 2)) / (2 * Real.sinh (y / 2) ^ 3))
      (Set.Ioi 0) := by
  let df : ℝ → ℝ := fun y => ((y / 2) * Real.cosh (y / 2) - Real.sinh (y / 2)) / (2 * Real.sinh (y / 2) ^ 3)
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · intro y hy
    have hs : Real.sinh (y / 2) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr (by linarith [Set.mem_Ioi.mp hy]))
    have h1 : ContinuousAt (fun x : ℝ => (x / 2) * Real.cosh (x / 2) - Real.sinh (x / 2)) y :=
      ((continuousAt_id.div_const 2).mul (Real.continuous_cosh.continuousAt.comp (continuousAt_id.div_const 2))).sub
        (Real.continuous_sinh.continuousAt.comp (continuousAt_id.div_const 2))
    have h2 : ContinuousAt (fun x : ℝ => 2 * Real.sinh (x / 2) ^ 3) y :=
      continuousAt_const.mul ((Real.continuous_sinh.continuousAt.comp (continuousAt_id.div_const 2)).pow 3)
    exact (h1.div h2 (by positivity)).continuousWithinAt
  · intro y hy
    have hy0 : 0 < y := by simpa [interior_Ioi] using hy
    have hs : Real.sinh (y / 2) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr (by linarith))
    have hd1 : DifferentiableAt ℝ (fun x : ℝ => (x / 2) * Real.cosh (x / 2) - Real.sinh (x / 2)) y :=
      ((differentiableAt_id.div_const 2).mul (Real.differentiable_cosh.differentiableAt.comp y (differentiableAt_id.div_const 2))).sub
        (Real.differentiable_sinh.differentiableAt.comp y (differentiableAt_id.div_const 2))
    have hd2 : DifferentiableAt ℝ (fun x : ℝ => 2 * Real.sinh (x / 2) ^ 3) y :=
      ((Real.differentiable_sinh.differentiableAt.comp y (differentiableAt_id.div_const 2)).pow 3).const_mul 2
    exact (hd1.div hd2 (by positivity)).differentiableWithinAt
  · intro y hy
    have hy0 : 0 < y := by simpa [interior_Ioi] using hy
    have hu : 0 < y / 2 := by linarith
    have hs : 0 < Real.sinh (y / 2) := Real.sinh_pos_iff.mpr hu
    have hd_u : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) y := by
      simpa [one_div] using (hasDerivAt_id y).div_const 2
    have hd_sh : HasDerivAt (fun x : ℝ => Real.sinh (x / 2)) (Real.cosh (y / 2) * (1 / 2)) y := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sinh (y / 2)).comp y hd_u
    have hd_ch : HasDerivAt (fun x : ℝ => Real.cosh (x / 2)) (Real.sinh (y / 2) * (1 / 2)) y := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cosh (y / 2)).comp y hd_u
    have hd_num : HasDerivAt (fun x : ℝ => (x / 2) * Real.cosh (x / 2) - Real.sinh (x / 2))
        (((1 / 2) * Real.cosh (y / 2) + (y / 2) * (Real.sinh (y / 2) * (1 / 2))) - Real.cosh (y / 2) * (1 / 2)) y :=
      (hd_u.mul hd_ch).sub hd_sh
    have hd_den : HasDerivAt (fun x : ℝ => 2 * Real.sinh (x / 2) ^ 3)
        (2 * (3 * Real.sinh (y / 2) ^ 2 * (Real.cosh (y / 2) * (1 / 2)))) y := by
      have h := (hd_sh.pow 3).const_mul 2
      simpa [mul_assoc] using h
    have hd : HasDerivAt df _ y := hd_num.div hd_den (by positivity)
    rw [hd.deriv]
    set u := y / 2
    have hsimp : (((1 / 2 * Real.cosh u + u * (Real.sinh u * (1 / 2))) - Real.cosh u * (1 / 2)) *
        (2 * Real.sinh u ^ 3) - (u * Real.cosh u - Real.sinh u) * (2 * (3 * Real.sinh u ^ 2 * (Real.cosh u * (1 / 2))))) /
        (2 * Real.sinh u ^ 3) ^ 2 =
        (3 * Real.sinh y - y * (Real.cosh y + 2)) / (8 * Real.sinh u ^ 4) := by
      have hsh2 : Real.sinh y = 2 * Real.sinh u * Real.cosh u := by
        have := Real.sinh_two_mul u
        rw [show 2 * u = y by ring] at this; exact this
      have hch2 : Real.cosh y = 2 * Real.cosh u ^ 2 - 1 := by
        have := Real.cosh_two_mul u
        rw [show 2 * u = y by ring] at this
        linarith [Real.cosh_sq u]
      have hsc := Real.cosh_sq u
      have hy2 : y = 2 * u := by ring
      rw [hsh2, hch2, hy2]
      field_simp [ne_of_gt hs]
      nlinarith [hsc]
    rw [hsimp]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [three_sinh_le (le_of_lt hy0)]) (by positivity)

section
include hFun hhFun Phi0 hPhi0 FExp hFExp fExp hfExp
lemma hasDerivAt_FExp {y : ℝ} (hy : 0 < y) : HasDerivAt FExp (fExp y) y := by
  have hev : FExp =ᶠ[nhds y] (fun x => x / (1 - Real.exp (-x))) := by
    filter_upwards [Ioi_mem_nhds hy] with x _
    simp only [hFExp, hhFun]
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have h1e : 1 - Real.exp (-y) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_one_iff.mpr (by linarith)))
  have hd_den : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) (Real.exp (-y)) y := by
    have h1 : HasDerivAt (fun x : ℝ => -x) (-1) y := (hasDerivAt_id y).neg
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-y) * (-1)) y := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-y)).comp y h1
    have h3 : HasDerivAt (fun x : ℝ => (1 : ℝ) - Real.exp (-x)) (0 - Real.exp (-y) * (-1)) y :=
      (hasDerivAt_const y (1 : ℝ)).sub h2
    rw [show 0 - Real.exp (-y) * (-1) = Real.exp (-y) by ring] at h3
    exact h3
  have hd0 : HasDerivAt (fun x : ℝ => x / (1 - Real.exp (-x)))
      ((1 * (1 - Real.exp (-y)) - y * Real.exp (-y)) / (1 - Real.exp (-y)) ^ 2) y :=
    (hasDerivAt_id y).div hd_den h1e
  have hval : (1 * (1 - Real.exp (-y)) - y * Real.exp (-y)) / (1 - Real.exp (-y)) ^ 2 = fExp y := by
    simp only [hfExp, hPhi0]
    rw [show Real.log (1 / Real.exp (-y)) = y by rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]]
    field_simp [h1e]
  rw [hval] at hd0
  exact hd0.congr_of_eventuallyEq hev


end

section
include hFun hhFun Phi0 hPhi0 FExp hFExp fExp hfExp
lemma FExp_sub_le_midpoint {m t : ℝ} (ht : 0 ≤ t) (htm : t < m) :
    FExp (m + t) - FExp (m - t) ≤ 2 * t * fExp m := by
  let D : ℝ → ℝ := fun s => FExp (m + s) - FExp (m - s) - 2 * s * fExp m
  let D1 : ℝ → ℝ := fun s => fExp (m + s) + fExp (m - s) - 2 * fExp m
  let df : ℝ → ℝ := fun y => ((y / 2) * Real.cosh (y / 2) - Real.sinh (y / 2)) / (2 * Real.sinh (y / 2) ^ 3)
  have hD1_nonpos : ∀ s ∈ Set.Icc (0 : ℝ) t, D1 s ≤ 0 := by
    intro s hs
    have ha1 : AntitoneOn D1 (Set.Icc 0 t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      · intro x hx
        have hx1 : 0 < m + x := by linarith [hx.1]
        have hx2 : 0 < m - x := by linarith [hx.2]
        have hc1 : ContinuousAt (fun s => fExp (m + s)) x :=
          ((hasDerivAt_fExp Phi0 hPhi0 fExp hfExp) hx1).continuousAt.comp (continuousAt_const.add continuousAt_id)
        have hc2 : ContinuousAt (fun s => fExp (m - s)) x :=
          ((hasDerivAt_fExp Phi0 hPhi0 fExp hfExp) hx2).continuousAt.comp (continuousAt_const.sub continuousAt_id)
        exact ((hc1.add hc2).sub continuousAt_const).continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx1 : 0 < m + x := by linarith [hx.1]
        have hx2 : 0 < m - x := by linarith [hx.2]
        have hd1 : HasDerivAt (fun s => fExp (m + s)) (df (m + x) * 1) x := by
          simpa [Function.comp_def, df] using ((hasDerivAt_fExp Phi0 hPhi0 fExp hfExp) hx1).comp x ((hasDerivAt_const x m).add (hasDerivAt_id x))
        have hd2 : HasDerivAt (fun s => fExp (m - s)) (df (m - x) * (-1)) x := by
          simpa [Function.comp_def, df] using ((hasDerivAt_fExp Phi0 hPhi0 fExp hfExp) hx2).comp x ((hasDerivAt_const x m).sub (hasDerivAt_id x))
        exact ((hd1.add hd2).sub_const (2 * fExp m)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx1 : 0 < m + x := by linarith [hx.1]
        have hx2 : 0 < m - x := by linarith [hx.2]
        have hd1 : HasDerivAt (fun s => fExp (m + s)) (df (m + x) * 1) x := by
          simpa [Function.comp_def, df] using ((hasDerivAt_fExp Phi0 hPhi0 fExp hfExp) hx1).comp x ((hasDerivAt_const x m).add (hasDerivAt_id x))
        have hd2 : HasDerivAt (fun s => fExp (m - s)) (df (m - x) * (-1)) x := by
          simpa [Function.comp_def, df] using ((hasDerivAt_fExp Phi0 hPhi0 fExp hfExp) hx2).comp x ((hasDerivAt_const x m).sub (hasDerivAt_id x))
        have hd : HasDerivAt D1 (df (m + x) * 1 + df (m - x) * (-1)) x := (hd1.add hd2).sub_const (2 * fExp m)
        rw [hd.deriv]
        have hle : m - x ≤ m + x := by linarith [hx.1]
        have hanti : df (m + x) ≤ df (m - x) := fExp_deriv_antitone hx2 hx1 hle
        linarith
    have h0 : D1 s ≤ D1 0 := ha1 ⟨le_refl 0, ht⟩ hs hs.1
    have hD10 : D1 0 = 0 := by simp [D1]; ring
    linarith
  have ha0 : AntitoneOn D (Set.Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
    · intro x hx
      have hx1 : 0 < m + x := by linarith [hx.1]
      have hx2 : 0 < m - x := by linarith [hx.2]
      have hc1 : ContinuousAt (fun s => FExp (m + s)) x :=
        ((hasDerivAt_FExp hFun hhFun Phi0 hPhi0 FExp hFExp fExp hfExp) hx1).continuousAt.comp (continuousAt_const.add continuousAt_id)
      have hc2 : ContinuousAt (fun s => FExp (m - s)) x :=
        ((hasDerivAt_FExp hFun hhFun Phi0 hPhi0 FExp hFExp fExp hfExp) hx2).continuousAt.comp (continuousAt_const.sub continuousAt_id)
      exact ((hc1.sub hc2).sub ((continuousAt_const.mul continuousAt_id).mul continuousAt_const)).continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx1 : 0 < m + x := by linarith [hx.1]
      have hx2 : 0 < m - x := by linarith [hx.2]
      have hd1 : HasDerivAt (fun s => FExp (m + s)) (fExp (m + x) * 1) x := by
        simpa [Function.comp_def] using ((hasDerivAt_FExp hFun hhFun Phi0 hPhi0 FExp hFExp fExp hfExp) hx1).comp x ((hasDerivAt_const x m).add (hasDerivAt_id x))
      have hd2 : HasDerivAt (fun s => FExp (m - s)) (fExp (m - x) * (-1)) x := by
        simpa [Function.comp_def] using ((hasDerivAt_FExp hFun hhFun Phi0 hPhi0 FExp hFExp fExp hfExp) hx2).comp x ((hasDerivAt_const x m).sub (hasDerivAt_id x))
      have hd3 : HasDerivAt (fun s : ℝ => 2 * s * fExp m) (2 * fExp m) x := by
        simpa using ((hasDerivAt_id x).const_mul 2).mul_const (fExp m)
      exact ((hd1.sub hd2).sub hd3).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx1 : 0 < m + x := by linarith [hx.1]
      have hx2 : 0 < m - x := by linarith [hx.2]
      have hd1 : HasDerivAt (fun s => FExp (m + s)) (fExp (m + x) * 1) x := by
        simpa [Function.comp_def] using ((hasDerivAt_FExp hFun hhFun Phi0 hPhi0 FExp hFExp fExp hfExp) hx1).comp x ((hasDerivAt_const x m).add (hasDerivAt_id x))
      have hd2 : HasDerivAt (fun s => FExp (m - s)) (fExp (m - x) * (-1)) x := by
        simpa [Function.comp_def] using ((hasDerivAt_FExp hFun hhFun Phi0 hPhi0 FExp hFExp fExp hfExp) hx2).comp x ((hasDerivAt_const x m).sub (hasDerivAt_id x))
      have hd3 : HasDerivAt (fun s : ℝ => 2 * s * fExp m) (2 * fExp m) x := by
        simpa using ((hasDerivAt_id x).const_mul 2).mul_const (fExp m)
      have hd : HasDerivAt D (fExp (m + x) * 1 - fExp (m - x) * (-1) - 2 * fExp m) x := (hd1.sub hd2).sub hd3
      rw [hd.deriv]
      have hval := hD1_nonpos x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
      simp only [D1] at hval
      linarith
  have h0 : D t ≤ D 0 := ha0 ⟨le_refl 0, ht⟩ ⟨ht, le_refl t⟩ ht
  have hD0 : D 0 = 0 := by simp [D]
  simp only [D] at h0
  linarith


end

section
include hFun hhFun Phi0 hPhi0 FExp hFExp fExp hfExp
lemma hFun_sub_div_le_Phi0_gm {A B : ℝ} (hA : 0 < A) (hAB : A < B) (hB1 : B < 1) :
    (hFun A - hFun B) / (B - A) ≤ Phi0 (Real.sqrt (A * B)) / Real.sqrt (A * B) := by
  have hB : 0 < B := lt_trans hA hAB
  let a := -Real.log B
  let b := -Real.log A
  have ha : 0 < a := neg_pos.mpr (Real.log_neg hB hB1)
  have hab : a < b := neg_lt_neg (Real.log_lt_log hA hAB)
  let m := (a + b) / 2
  let t := (b - a) / 2
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have htm : t < m := by dsimp [m, t]; linarith
  have hmp : m + t = b := by dsimp [m, t]; ring
  have hmm : m - t = a := by dsimp [m, t]; ring
  have hmid := (FExp_sub_le_midpoint hFun hhFun Phi0 hPhi0 FExp hFExp fExp hfExp) ht htm
  rw [hmp, hmm] at hmid
  have hFb : FExp b = hFun A := by
    simp only [hFExp]; rw [show -b = Real.log A by simp [b], Real.exp_log hA]
  have hFa : FExp a = hFun B := by
    simp only [hFExp]; rw [show -a = Real.log B by simp [a], Real.exp_log hB]
  have hfm : fExp m = Phi0 (Real.sqrt (A * B)) := by
    simp only [hfExp]
    congr 1
    have h1 : -m = Real.log (Real.sqrt (A * B)) := by
      rw [Real.log_sqrt (le_of_lt (mul_pos hA hB)), Real.log_mul (ne_of_gt hA) (ne_of_gt hB)]
      dsimp [m, a, b]; ring
    rw [h1, Real.exp_log (Real.sqrt_pos.mpr (mul_pos hA hB))]
  have h2t : 2 * t = Real.log (B / A) := by
    rw [Real.log_div (ne_of_gt hB) (ne_of_gt hA)]
    dsimp [t, a, b]; ring
  rw [hFb, hFa, hfm, h2t] at hmid
  have hPhi_nn : 0 ≤ Phi0 (Real.sqrt (A * B)) := by
    have hgm0 : 0 < Real.sqrt (A * B) := Real.sqrt_pos.mpr (mul_pos hA hB)
    have hgm1 : Real.sqrt (A * B) < 1 := by
      rw [Real.sqrt_lt' one_pos]; nlinarith
    simp only [hPhi0]
    have h1g : 0 < 1 - Real.sqrt (A * B) := by linarith
    have hlog : Real.log (1 / Real.sqrt (A * B)) ≤ (1 / Real.sqrt (A * B)) - 1 :=
      Real.log_le_sub_one_of_pos (one_div_pos.mpr hgm0)
    have hmul : Real.sqrt (A * B) * Real.log (1 / Real.sqrt (A * B)) ≤ 1 - Real.sqrt (A * B) := by
      have := mul_le_mul_of_nonneg_left hlog (le_of_lt hgm0)
      have heq : Real.sqrt (A * B) * (1 / Real.sqrt (A * B) - 1) = 1 - Real.sqrt (A * B) := by
        field_simp [ne_of_gt hgm0]
      linarith
    have hdiv : Real.sqrt (A * B) * Real.log (1 / Real.sqrt (A * B)) / (1 - Real.sqrt (A * B)) ^ 2 ≤
        1 / (1 - Real.sqrt (A * B)) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos h1g) h1g]
      nlinarith
    linarith
  have hlog_le := log_div_le_sub_div_sqrt hA (le_of_lt hAB)
  have hnum : hFun A - hFun B ≤ (B - A) / Real.sqrt (A * B) * Phi0 (Real.sqrt (A * B)) :=
    le_trans hmid (mul_le_mul_of_nonneg_right hlog_le hPhi_nn)
  rw [div_le_iff₀ (sub_pos.mpr hAB)]
  calc hFun A - hFun B ≤ (B - A) / Real.sqrt (A * B) * Phi0 (Real.sqrt (A * B)) := hnum
    _ = Phi0 (Real.sqrt (A * B)) / Real.sqrt (A * B) * (B - A) := by ring


end

lemma sqrt_linear_prod_ge_secant {p0 p1 q0 q1 t : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hq0 : 0 ≤ q0) (hq1 : 0 ≤ q1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * Real.sqrt (p0 * q0) + t * Real.sqrt (p1 * q1) ≤
      Real.sqrt (((1 - t) * p0 + t * p1) * ((1 - t) * q0 + t * q1)) := by
  apply Real.le_sqrt_of_sq_le
  have h0 : 0 ≤ (Real.sqrt (p0 * q1) - Real.sqrt (p1 * q0)) ^ 2 := sq_nonneg _
  have h1 : Real.sqrt (p0 * q1) ^ 2 = p0 * q1 := Real.sq_sqrt (mul_nonneg hp0 hq1)
  have h2 : Real.sqrt (p1 * q0) ^ 2 = p1 * q0 := Real.sq_sqrt (mul_nonneg hp1 hq0)
  have h3 : Real.sqrt (p0 * q0) ^ 2 = p0 * q0 := Real.sq_sqrt (mul_nonneg hp0 hq0)
  have h4 : Real.sqrt (p1 * q1) ^ 2 = p1 * q1 := Real.sq_sqrt (mul_nonneg hp1 hq1)
  have h5 : Real.sqrt (p0 * q0) * Real.sqrt (p1 * q1) = Real.sqrt (p0 * q1) * Real.sqrt (p1 * q0) := by
    rw [← Real.sqrt_mul (mul_nonneg hp0 hq0), ← Real.sqrt_mul (mul_nonneg hp0 hq1)]
    congr 1; ring
  have h6 : 0 ≤ t * (1 - t) := mul_nonneg ht0 (sub_nonneg.mpr ht1)
  have h7 : 2 * (Real.sqrt (p0 * q0) * Real.sqrt (p1 * q1)) ≤ p0 * q1 + p1 * q0 := by
    nlinarith [h0, h1, h2, h5]
  nlinarith [h3, h4, h6, h7]



lemma mobius_le_max {N0 NR D0 DR t : ℝ} (hD0 : 0 < D0) (hDR : 0 < DR) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t) * N0 + t * NR) / ((1 - t) * D0 + t * DR) ≤ max (N0 / D0) (NR / DR) := by
  have hD : 0 < (1 - t) * D0 + t * DR := by
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · linarith
    · nlinarith [mul_pos ht0' hDR, mul_nonneg (sub_nonneg.mpr ht1) (le_of_lt hD0)]
  rw [div_le_iff₀ hD]
  have h1 : N0 ≤ max (N0 / D0) (NR / DR) * D0 := (div_le_iff₀ hD0).mp (le_max_left _ _)
  have h2 : NR ≤ max (N0 / D0) (NR / DR) * DR := (div_le_iff₀ hDR).mp (le_max_right _ _)
  nlinarith

lemma one_sub_exp_neg_le_pade {x : ℝ} (hx : 0 ≤ x) :
    1 - Real.exp (-x) ≤ x / (1 + x / 2) := by
  have h1 : 0 < 1 + x / 2 := by linarith
  rw [le_div_iff₀ h1]
  let g : ℝ → ℝ := fun t => (1 + t / 2) * Real.exp (-t) - (1 - t / 2)
  have hm : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (((continuous_const.add (continuous_id.div_const 2)).mul
        (Real.continuous_exp.comp continuous_neg)).sub
        (continuous_const.sub (continuous_id.div_const 2))).continuousOn
    · exact ((((differentiable_id.div_const 2).const_add 1).mul
        (Real.differentiable_exp.comp differentiable_neg)).sub
        ((differentiable_id.div_const 2).const_sub 1)).differentiableOn
    · intro t _
      have h1d : HasDerivAt (fun s : ℝ => 1 + s / 2) (1 / 2) t := by
        simpa [one_div] using ((hasDerivAt_id t).div_const 2).const_add 1
      have h2d : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
      have h3d : HasDerivAt (fun s : ℝ => 1 - s / 2) (-(1 / 2)) t := by
        simpa [one_div] using ((hasDerivAt_id t).div_const 2).const_sub 1
      have hd : HasDerivAt g _ t := (h1d.mul h2d).sub h3d
      rw [hd.deriv]
      have hexp : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      have hmul : (1 + t) * Real.exp (-t) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hexp (le_of_lt (Real.exp_pos (-t)))
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
        exact this
      linarith
  have h0 := hm (Set.mem_Ici.mpr (le_refl 0)) hx hx
  simp [g] at h0
  linarith



lemma inv_f0_tangent_le {wL w sR : ℝ} (hwL : 0 ≤ wL) (hw : wL ≤ w) (hw7 : w ≤ 1 / 7)
    (hs0 : 0 ≤ sR) (hs1 : sR ≤ 1) :
    (1 - wL) * (1 - sR * wL) / (1 - 3 / 2 * wL) ^ 2 +
      ((2 - sR) + (1 / 2 * sR - 3 / 2) * wL) / (1 - 3 / 2 * wL) ^ 3 * (w - wL) ≤
      (1 - w) * (1 - sR * w) / (1 - 3 / 2 * w) ^ 2 := by
  have hdL : 0 < 2 - 3 * wL := by linarith
  have hdW : 0 < 2 - 3 * w := by linarith
  have hQ0 : 0 ≤ (15 / 4 : ℝ) - 27 / 8 * wL - 9 / 2 * w + 27 / 8 * wL * w := by nlinarith
  have hQ1 : 0 ≤ (7 / 4 : ℝ) - 15 / 8 * wL - 9 / 4 * w + 9 / 4 * wL * w := by nlinarith
  have hQ : 0 ≤ (1 - sR) * ((15 / 4 : ℝ) - 27 / 8 * wL - 9 / 2 * w + 27 / 8 * wL * w) +
      sR * ((7 / 4 : ℝ) - 15 / 8 * wL - 9 / 4 * w + 9 / 4 * wL * w) := by nlinarith
  have hden : 0 < (2 - 3 * w) ^ 2 * (2 - 3 * wL) ^ 3 := by positivity
  rw [show 1 - 3 / 2 * wL = (2 - 3 * wL) / 2 by ring, show 1 - 3 / 2 * w = (2 - 3 * w) / 2 by ring]
  rw [← mul_le_mul_iff_right₀ hden]
  have h1 : (2 - 3 * w) ^ 2 * (2 - 3 * wL) ^ 3 * ((1 - wL) * (1 - sR * wL) / ((2 - 3 * wL) / 2) ^ 2) =
      4 * (2 - 3 * w) ^ 2 * (2 - 3 * wL) * (1 - wL) * (1 - sR * wL) := by
    have := ne_of_gt hdL; field_simp; ring
  have h2 : (2 - 3 * w) ^ 2 * (2 - 3 * wL) ^ 3 *
      (((2 - sR) + (1 / 2 * sR - 3 / 2) * wL) / ((2 - 3 * wL) / 2) ^ 3 * (w - wL)) =
      8 * (2 - 3 * w) ^ 2 * ((2 - sR) + (1 / 2 * sR - 3 / 2) * wL) * (w - wL) := by
    have := ne_of_gt hdL; field_simp; ring
  have h3 : (2 - 3 * w) ^ 2 * (2 - 3 * wL) ^ 3 * ((1 - w) * (1 - sR * w) / ((2 - 3 * w) / 2) ^ 2) =
      4 * (2 - 3 * wL) ^ 3 * (1 - w) * (1 - sR * w) := by
    have := ne_of_gt hdW; field_simp; ring
  rw [mul_add, h1, h2, h3]
  have hid : 4 * (2 - 3 * wL) ^ 3 * (1 - w) * (1 - sR * w) -
      (4 * (2 - 3 * w) ^ 2 * (2 - 3 * wL) * (1 - wL) * (1 - sR * wL) +
       8 * (2 - 3 * w) ^ 2 * ((2 - sR) + (1 / 2 * sR - 3 / 2) * wL) * (w - wL)) =
      32 * (w - wL) ^ 2 * ((1 - sR) * ((15 / 4 : ℝ) - 27 / 8 * wL - 9 / 2 * w + 27 / 8 * wL * w) +
        sR * ((7 / 4 : ℝ) - 15 / 8 * wL - 9 / 4 * w + 9 / 4 * wL * w)) := by ring
  have hnn : 0 ≤ 32 * (w - wL) ^ 2 * ((1 - sR) * ((15 / 4 : ℝ) - 27 / 8 * wL - 9 / 2 * w + 27 / 8 * wL * w) +
      sR * ((7 / 4 : ℝ) - 15 / 8 * wL - 9 / 4 * w + 9 / 4 * wL * w)) := by positivity
  linarith

lemma inv_f1_tangent_le {wL w sR : ℝ} (hwL : 0 ≤ wL) (hw : wL ≤ w) (hw7 : w ≤ 1 / 7)
    (hs0 : 0 ≤ sR) (hs1 : sR ≤ 1) :
    (1 - 2 * wL) * (1 - sR * wL) / (1 - 5 / 2 * wL) ^ 2 +
      ((3 - sR) + (3 / 2 * sR - 5) * wL) / (1 - 5 / 2 * wL) ^ 3 * (w - wL) ≤
      (1 - 2 * w) * (1 - sR * w) / (1 - 5 / 2 * w) ^ 2 := by
  have hdL : 0 < 2 - 5 * wL := by linarith
  have hdW : 0 < 2 - 5 * w := by linarith
  have hQ0 : 0 ≤ (35 / 4 : ℝ) - 125 / 8 * wL - 75 / 4 * w + 125 / 4 * wL * w := by nlinarith
  have hQ1 : 0 ≤ (23 / 4 : ℝ) - 85 / 8 * wL - 25 / 2 * w + 175 / 8 * wL * w := by nlinarith
  have hQ : 0 ≤ (1 - sR) * ((35 / 4 : ℝ) - 125 / 8 * wL - 75 / 4 * w + 125 / 4 * wL * w) +
      sR * ((23 / 4 : ℝ) - 85 / 8 * wL - 25 / 2 * w + 175 / 8 * wL * w) := by nlinarith
  have hden : 0 < (2 - 5 * w) ^ 2 * (2 - 5 * wL) ^ 3 := by positivity
  rw [show 1 - 5 / 2 * wL = (2 - 5 * wL) / 2 by ring, show 1 - 5 / 2 * w = (2 - 5 * w) / 2 by ring]
  rw [← mul_le_mul_iff_right₀ hden]
  have h1 : (2 - 5 * w) ^ 2 * (2 - 5 * wL) ^ 3 * ((1 - 2 * wL) * (1 - sR * wL) / ((2 - 5 * wL) / 2) ^ 2) =
      4 * (2 - 5 * w) ^ 2 * (2 - 5 * wL) * (1 - 2 * wL) * (1 - sR * wL) := by
    have := ne_of_gt hdL; field_simp; ring
  have h2 : (2 - 5 * w) ^ 2 * (2 - 5 * wL) ^ 3 *
      (((3 - sR) + (3 / 2 * sR - 5) * wL) / ((2 - 5 * wL) / 2) ^ 3 * (w - wL)) =
      8 * (2 - 5 * w) ^ 2 * ((3 - sR) + (3 / 2 * sR - 5) * wL) * (w - wL) := by
    have := ne_of_gt hdL; field_simp; ring
  have h3 : (2 - 5 * w) ^ 2 * (2 - 5 * wL) ^ 3 * ((1 - 2 * w) * (1 - sR * w) / ((2 - 5 * w) / 2) ^ 2) =
      4 * (2 - 5 * wL) ^ 3 * (1 - 2 * w) * (1 - sR * w) := by
    have := ne_of_gt hdW; field_simp; ring
  rw [mul_add, h1, h2, h3]
  have hid : 4 * (2 - 5 * wL) ^ 3 * (1 - 2 * w) * (1 - sR * w) -
      (4 * (2 - 5 * w) ^ 2 * (2 - 5 * wL) * (1 - 2 * wL) * (1 - sR * wL) +
       8 * (2 - 5 * w) ^ 2 * ((3 - sR) + (3 / 2 * sR - 5) * wL) * (w - wL)) =
      32 * (w - wL) ^ 2 * ((1 - sR) * ((35 / 4 : ℝ) - 125 / 8 * wL - 75 / 4 * w + 125 / 4 * wL * w) +
        sR * ((23 / 4 : ℝ) - 85 / 8 * wL - 25 / 2 * w + 175 / 8 * wL * w)) := by ring
  have hnn : 0 ≤ 32 * (w - wL) ^ 2 * ((1 - sR) * ((35 / 4 : ℝ) - 125 / 8 * wL - 75 / 4 * w + 125 / 4 * wL * w) +
      sR * ((23 / 4 : ℝ) - 85 / 8 * wL - 25 / 2 * w + 175 / 8 * wL * w)) := by positivity
  linarith



lemma log_pade_ge {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    6 * t / (3 - t ^ 2) ≤ Real.log ((1 + t) / (1 - t)) := by
  let f : ℝ → ℝ := fun s => Real.log ((1 + s) / (1 - s)) - 6 * s / (3 - s ^ 2)
  have hf : ∀ s ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt f (8 * s ^ 4 / ((1 - s ^ 2) * (3 - s ^ 2) ^ 2)) s := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hs1 : s < 1 := lt_of_le_of_lt hs.2 ht1
    have h1p : 0 < 1 + s := by linarith
    have h1m : 0 < 1 - s := by linarith
    have h3 : 0 < 3 - s ^ 2 := by nlinarith
    have hq : HasDerivAt (fun x : ℝ => (1 + x) / (1 - x)) (2 / (1 - s) ^ 2) s := by
      have ha : HasDerivAt (fun x : ℝ => 1 + x) 1 s :=
        ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id' s)).congr_deriv (by ring)
      have hb : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
        have h0 := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)
        have hfn : ((fun _ : ℝ => (1 : ℝ)) - fun x => x) = fun x => 1 - x := by ext x; simp
        rw [hfn, zero_sub] at h0; exact h0
      exact (ha.div hb (ne_of_gt h1m)).congr_deriv (by field_simp [ne_of_gt h1m]; ring)
    have hlg : HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x))) (2 / (1 - s ^ 2)) s := by
      refine (hq.log (ne_of_gt (div_pos h1p h1m))).congr_deriv ?_
      have h1ms : 0 < 1 - s ^ 2 := by nlinarith
      rw [div_div, show (1 - s) ^ 2 * ((1 + s) / (1 - s)) = 1 - s ^ 2 by field_simp [ne_of_gt h1m]; ring]
    have hr : HasDerivAt (fun x : ℝ => 6 * x / (3 - x ^ 2)) (6 * (3 + s ^ 2) / (3 - s ^ 2) ^ 2) s := by
      have ha : HasDerivAt (fun x : ℝ => 6 * x) 6 s := by simpa using (hasDerivAt_id' s).const_mul (6 : ℝ)
      have hb : HasDerivAt (fun x : ℝ => 3 - x ^ 2) (-2 * s) s := by
        have h0 := (hasDerivAt_const s (3 : ℝ)).sub (hasDerivAt_pow 2 s)
        have hfn : ((fun _ : ℝ => (3 : ℝ)) - fun x => x ^ 2) = fun x => 3 - x ^ 2 := by ext x; simp
        rw [hfn] at h0; exact h0.congr_deriv (by ring)
      exact (ha.div hb (ne_of_gt h3)).congr_deriv (by field_simp [ne_of_gt h3]; ring)
    have hsub := hlg.sub hr
    have hfn : ((fun x => Real.log ((1 + x) / (1 - x))) - fun x => 6 * x / (3 - x ^ 2)) = f := by ext x; simp [f]
    rw [hfn] at hsub
    refine hsub.congr_deriv ?_
    have h1ms : 0 < 1 - s ^ 2 := by nlinarith
    field_simp [ne_of_gt h1ms, ne_of_gt h3]; ring
  have hmono : MonotoneOn f (Set.Icc 0 t) := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hf s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      have hss := interior_subset hs
      rw [(hf s hss).deriv]
      have hs1 : s < 1 := lt_of_le_of_lt hss.2 ht1
      have : 0 < 1 - s ^ 2 := by nlinarith [hss.1]
      have : 0 < 3 - s ^ 2 := by nlinarith [hss.1]
      positivity)
  have h0 := hmono ⟨le_refl 0, ht0⟩ ⟨ht0, le_refl t⟩ ht0
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0; dsimp only [f] at h0; linarith



lemma log_one_add_le_pade21 {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ u * (6 + u) / (6 + 4 * u) := by
  set f : ℝ → ℝ := fun t => t * (6 + t) / (6 + 4 * t) - Real.log (1 + t)
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt f (4 * t ^ 3 / ((6 + 4 * t) ^ 2 * (1 + t))) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have h6 : 0 < 6 + 4 * t := by linarith
    have h1 : 0 < 1 + t := by linarith
    have hnum : HasDerivAt (fun s : ℝ => s * (6 + s)) (6 + 2 * t) t := by
      have := (hasDerivAt_id t).mul ((hasDerivAt_const t (6 : ℝ)).add (hasDerivAt_id t))
      exact this.congr_deriv (by simp; ring)
    have hden : HasDerivAt (fun s : ℝ => 6 + 4 * s) 4 t := by
      have := (hasDerivAt_const t (6 : ℝ)).add ((hasDerivAt_id t).const_mul (4 : ℝ))
      exact this.congr_deriv (by simp; try ring)
    have hq := hnum.div hden (ne_of_gt h6)
    have hlg : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
      have := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log (ne_of_gt h1)
      exact this.congr_deriv (by simp; try ring)
    refine (hq.sub hlg).congr_deriv ?_
    field_simp [ne_of_gt h6, ne_of_gt h1]; ring
  have hmono : MonotoneOn f (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
    · exact fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hts := interior_subset ht
      rw [(hf_deriv t hts).deriv]
      have ht0 : 0 ≤ t := hts.1
      positivity
  have h0 : f 0 ≤ f u := hmono ⟨le_refl 0, hu⟩ ⟨hu, le_refl u⟩ hu
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0; dsimp only [f] at h0; linarith

lemma sub_log_one_add_ge_pade21 {z : ℝ} (hz : 0 ≤ z) :
    3 * z ^ 2 / (6 + 4 * z) ≤ z - Real.log (1 + z) := by
  have h := log_one_add_le_pade21 hz
  have h6 : 0 < 6 + 4 * z := by linarith
  have hid : z - z * (6 + z) / (6 + 4 * z) = 3 * z ^ 2 / (6 + 4 * z) := by
    field_simp [ne_of_gt h6]; ring
  linarith



lemma secant_lam_pen1 {lam L H : ℝ} (hlamL : L ≤ lam) (hlamH : lam ≤ H) (hH : H < 8 / 3) :
    lam ^ 2 / (8 - 3 * lam) ≤
      (8 * (L + H) - 3 * L * H) / ((8 - 3 * L) * (8 - 3 * H)) * lam -
      8 * L * H / ((8 - 3 * L) * (8 - 3 * H)) := by
  have hdL : 0 < 8 - 3 * L := by linarith
  have hdH : 0 < 8 - 3 * H := by linarith
  have hdl : 0 < 8 - 3 * lam := by linarith
  set D := (8 - 3 * L) * (8 - 3 * H)
  have hD : 0 < D := mul_pos hdL hdH
  have hDne : D ≠ 0 := ne_of_gt hD
  have hdlne : 8 - 3 * lam ≠ 0 := ne_of_gt hdl
  have hmul : 0 ≤ ((8 * (L + H) - 3 * L * H) / D * lam - 8 * L * H / D - lam ^ 2 / (8 - 3 * lam)) * (D * (8 - 3 * lam)) := by
    have h1 : (8 * (L + H) - 3 * L * H) / D * lam * (D * (8 - 3 * lam)) = (8 * (L + H) - 3 * L * H) * lam * (8 - 3 * lam) := by
      have : (8 * (L + H) - 3 * L * H) / D * D = 8 * (L + H) - 3 * L * H := div_mul_cancel₀ _ hDne
      linear_combination lam * (8 - 3 * lam) * this
    have h2 : 8 * L * H / D * (D * (8 - 3 * lam)) = 8 * L * H * (8 - 3 * lam) := by
      have : 8 * L * H / D * D = 8 * L * H := div_mul_cancel₀ _ hDne
      linear_combination (8 - 3 * lam) * this
    have h3 : lam ^ 2 / (8 - 3 * lam) * (D * (8 - 3 * lam)) = lam ^ 2 * D := by
      have : lam ^ 2 / (8 - 3 * lam) * (8 - 3 * lam) = lam ^ 2 := div_mul_cancel₀ _ hdlne
      linear_combination D * this
    have h4 : ((8 * (L + H) - 3 * L * H) / D * lam - 8 * L * H / D - lam ^ 2 / (8 - 3 * lam)) * (D * (8 - 3 * lam)) =
        64 * (lam - L) * (H - lam) := by
      dsimp only [D] at h1 h2 h3 ⊢; linear_combination h1 - h2 - h3
    rw [h4]; nlinarith
  have hpos : 0 < D * (8 - 3 * lam) := mul_pos hD hdl
  nlinarith

lemma secant_lam_pen2 {lam L H : ℝ} (hlamL : L ≤ lam) (hlamH : lam ≤ H) :
    lam ^ 2 / 8 ≤ (L + H) / 8 * lam - L * H / 8 := by
  nlinarith



lemma omdA4_scale_ge {r v : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hv : 0 ≤ v) :
    r ^ 2 * (v ^ 2 * (v ^ 2 + 4 * v + 6) / (v + 1) ^ 4) ≤
      (r * v) ^ 2 * ((r * v) ^ 2 + 4 * (r * v) + 6) / (r * v + 1) ^ 4 := by
  have h1 : 0 < v + 1 := by linarith
  have h2 : 0 < r * v + 1 := by nlinarith
  rw [← mul_div_assoc, div_le_div_iff₀ (pow_pos h1 4) (pow_pos h2 4)]
  have hdiff : (r * v) ^ 2 * ((r * v) ^ 2 + 4 * (r * v) + 6) * (v + 1) ^ 4 -
      r ^ 2 * (v ^ 2 * (v ^ 2 + 4 * v + 6)) * (r * v + 1) ^ 4 =
      r ^ 2 * v ^ 3 * (1 - r) *
        (v ^ 5 * (r ^ 3 + r ^ 2) + v ^ 4 * (4 * r ^ 3 + 8 * r ^ 2 + 4 * r) +
         v ^ 3 * (6 * r ^ 3 + 22 * r ^ 2 + 22 * r + 6) +
         v ^ 2 * (24 * r ^ 2 + 44 * r + 24) + v * (35 * r + 35) + 20) := by ring
  have hnn : 0 ≤ r ^ 2 * v ^ 3 * (1 - r) *
        (v ^ 5 * (r ^ 3 + r ^ 2) + v ^ 4 * (4 * r ^ 3 + 8 * r ^ 2 + 4 * r) +
         v ^ 3 * (6 * r ^ 3 + 22 * r ^ 2 + 22 * r + 6) +
         v ^ 2 * (24 * r ^ 2 + 44 * r + 24) + v * (35 * r + 35) + 20) := by
    have h1r : 0 ≤ 1 - r := by linarith
    positivity
  linarith

lemma de4_scale_ge {r v : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hv : 0 ≤ v) :
    r ^ 3 * (v ^ 3 * (v + 4) / (v + 1) ^ 4) ≤
      (r * v) ^ 3 * (r * v + 4) / (r * v + 1) ^ 4 := by
  have h1 : 0 < v + 1 := by linarith
  have h2 : 0 < r * v + 1 := by nlinarith
  rw [← mul_div_assoc, div_le_div_iff₀ (pow_pos h1 4) (pow_pos h2 4)]
  have hdiff : (r * v) ^ 3 * (r * v + 4) * (v + 1) ^ 4 -
      r ^ 3 * (v ^ 3 * (v + 4)) * (r * v + 1) ^ 4 =
      r ^ 3 * v ^ 4 * (1 - r) *
        (v ^ 4 * (r ^ 3 + r ^ 2 + r) + v ^ 3 * (4 * r ^ 3 + 8 * r ^ 2 + 8 * r + 4) +
         v ^ 2 * (16 * r ^ 2 + 22 * r + 16) + v * (24 * r + 24) + 15) := by ring
  have hnn : 0 ≤ r ^ 3 * v ^ 4 * (1 - r) *
        (v ^ 4 * (r ^ 3 + r ^ 2 + r) + v ^ 3 * (4 * r ^ 3 + 8 * r ^ 2 + 8 * r + 4) +
         v ^ 2 * (16 * r ^ 2 + 22 * r + 16) + v * (24 * r + 24) + 15) := by
    have h1r : 0 ≤ 1 - r := by linarith
    positivity
  linarith



lemma omdA4_de4_mono {c_om c_de vL vR v : ℝ} (hcde : 0 ≤ c_de) (hvL : 0 ≤ vL) (h1 : vL ≤ v) (h2 : v ≤ vR) :
    (c_om ≤ c_de * vL →
      c_om * (v ^ 2 * (v ^ 2 + 4 * v + 6) / (v + 1) ^ 4) - c_de * (v ^ 3 * (v + 4) / (v + 1) ^ 4) ≤
      c_om * (vL ^ 2 * (vL ^ 2 + 4 * vL + 6) / (vL + 1) ^ 4) - c_de * (vL ^ 3 * (vL + 4) / (vL + 1) ^ 4)) ∧
    (c_de * vR ≤ c_om →
      c_om * (v ^ 2 * (v ^ 2 + 4 * v + 6) / (v + 1) ^ 4) - c_de * (v ^ 3 * (v + 4) / (v + 1) ^ 4) ≤
      c_om * (vR ^ 2 * (vR ^ 2 + 4 * vR + 6) / (vR + 1) ^ 4) - c_de * (vR ^ 3 * (vR + 4) / (vR + 1) ^ 4)) := by
  set f : ℝ → ℝ := fun t => c_om * (t ^ 2 * (t ^ 2 + 4 * t + 6) / (t + 1) ^ 4) - c_de * (t ^ 3 * (t + 4) / (t + 1) ^ 4)
  have hf : ∀ t : ℝ, 0 ≤ t → HasDerivAt f (12 * t * (c_om - c_de * t) / (t + 1) ^ 5) t := by
    intro t ht
    have ht1 : 0 < t + 1 := by linarith
    have hd : HasDerivAt (fun s : ℝ => (s + 1) ^ 4) (4 * (t + 1) ^ 3) t :=
      (((hasDerivAt_id t).add_const (1 : ℝ)).pow 4).congr_deriv (by simp)
    have hd1 : HasDerivAt (fun s : ℝ => s ^ 2 * (s ^ 2 + 4 * s + 6) / (s + 1) ^ 4) (12 * t / (t + 1) ^ 5) t := by
      have hn : HasDerivAt (fun s : ℝ => s ^ 4 + 4 * s ^ 3 + 6 * s ^ 2) (4 * t ^ 3 + 12 * t ^ 2 + 12 * t) t := by
        have h4 := hasDerivAt_pow 4 t
        have h3 := (hasDerivAt_pow 3 t).const_mul (4 : ℝ)
        have h2 := (hasDerivAt_pow 2 t).const_mul (6 : ℝ)
        exact ((h4.add h3).add h2).congr_deriv (by ring)
      have hq := hn.div hd (ne_of_gt (pow_pos ht1 4))
      exact (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp [Pi.div_apply]; ring)).congr_deriv (by field_simp [ne_of_gt ht1]; ring)
    have hd2 : HasDerivAt (fun s : ℝ => s ^ 3 * (s + 4) / (s + 1) ^ 4) (12 * t ^ 2 / (t + 1) ^ 5) t := by
      have hn : HasDerivAt (fun s : ℝ => s ^ 4 + 4 * s ^ 3) (4 * t ^ 3 + 12 * t ^ 2) t := by
        have h4 := hasDerivAt_pow 4 t
        have h3 := (hasDerivAt_pow 3 t).const_mul (4 : ℝ)
        exact (h4.add h3).congr_deriv (by ring)
      have hq := hn.div hd (ne_of_gt (pow_pos ht1 4))
      exact (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp [Pi.div_apply]; ring)).congr_deriv (by field_simp [ne_of_gt ht1]; ring)
    exact ((hd1.const_mul c_om).sub (hd2.const_mul c_de)).congr_deriv (by field_simp [ne_of_gt ht1])
  constructor
  · intro hle
    have hanti : AntitoneOn f (Set.Icc vL v) := antitoneOn_of_deriv_nonpos (convex_Icc vL v)
      (fun t ht => (hf t (le_trans hvL ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => (hf t (le_trans hvL (interior_subset ht).1)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have hts := interior_subset ht
        rw [(hf t (le_trans hvL hts.1)).deriv]
        have ht0 : 0 ≤ t := le_trans hvL hts.1
        have hnum : c_om - c_de * t ≤ 0 := by nlinarith [hts.1]
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
    exact hanti ⟨le_refl vL, h1⟩ ⟨h1, le_refl v⟩ h1
  · intro hge
    have hmono : MonotoneOn f (Set.Icc v vR) := monotoneOn_of_deriv_nonneg (convex_Icc v vR)
      (fun t ht => (hf t (by linarith [ht.1])).continuousAt.continuousWithinAt)
      (fun t ht => (hf t (by linarith [(interior_subset ht).1])).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have hts := interior_subset ht
        rw [(hf t (by linarith [hts.1])).deriv]
        have ht0 : 0 ≤ t := by linarith [hts.1]
        have hnum : 0 ≤ c_om - c_de * t := by nlinarith [hts.2]
        exact div_nonneg (by nlinarith) (by positivity))
    exact hmono ⟨le_refl v, h2⟩ ⟨h2, le_refl vR⟩ h2





lemma S2_err_le_inv16 {h P Q : ℝ} (hh : 0 < h) (hQ : 0 < Q) (hP : h * Q ≤ P) :
    h / (4 * P * Q) - h * (h / (P + h * Q) ^ 2) ≤ 1 / (16 * Q ^ 2) := by
  have hPpos : 0 < P := lt_of_lt_of_le (mul_pos hh hQ) hP
  have hden : 0 < P + h * Q := by positivity
  have hdiff : 1 / (16 * Q ^ 2) - (h / (4 * P * Q) - h * (h / (P + h * Q) ^ 2)) =
      ((P - h * Q) ^ 2 * P + 4 * (h * Q) ^ 2 * (2 * P - h * Q)) / (16 * P * Q ^ 2 * (P + h * Q) ^ 2) := by
    field_simp [ne_of_gt hPpos, ne_of_gt hQ, ne_of_gt hden]; ring
  have hnn : 0 ≤ ((P - h * Q) ^ 2 * P + 4 * (h * Q) ^ 2 * (2 * P - h * Q)) / (16 * P * Q ^ 2 * (P + h * Q) ^ 2) :=
    div_nonneg (by nlinarith [sq_nonneg (P - h * Q), sq_nonneg (h * Q)]) (by positivity)
  linarith



lemma ratio_XW_X1_w_anti {X0 t w1 w2 : ℝ} (hX0 : 0 < X0) (hX1 : X0 ≤ 1)
    (ht0 : 0 ≤ t) (hw1 : 0 ≤ w1) (hw12 : w1 ≤ w2) (hw2 : w2 < 1)
    (ht_le : t ≤ (1 - X0) / (1 - w1)) :
    (X0 + w2 * t) / (X0 + w2 / (1 - w2) * (1 - X0)) ≤ (X0 + w1 * t) / (X0 + w1 / (1 - w1) * (1 - X0)) := by
  have h1w1 : 0 < 1 - w1 := by linarith
  have h1w2 : 0 < 1 - w2 := by linarith
  have h1X0 : 0 ≤ 1 - X0 := by linarith
  have hw2_0 : 0 ≤ w2 := by linarith
  have hd1 : 0 < X0 + w1 / (1 - w1) * (1 - X0) := by positivity
  have hd2 : 0 < X0 + w2 / (1 - w2) * (1 - X0) := by positivity
  rw [div_le_div_iff₀ hd2 hd1]
  have heq1 : X0 + w1 / (1 - w1) * (1 - X0) = (X0 + w1 * (1 - 2 * X0)) / (1 - w1) := by
    field_simp [ne_of_gt h1w1]; ring
  have heq2 : X0 + w2 / (1 - w2) * (1 - X0) = (X0 + w2 * (1 - 2 * X0)) / (1 - w2) := by
    field_simp [ne_of_gt h1w2]; ring
  
  have hprod : 0 < (1 - w1) * (1 - w2) := mul_pos h1w1 h1w2
  have hdiff : ((X0 + w1 * t) * (X0 + w2 / (1 - w2) * (1 - X0)) - (X0 + w2 * t) * (X0 + w1 / (1 - w1) * (1 - X0))) *
      ((1 - w1) * (1 - w2)) =
      (w2 - w1) * (X0 * ((1 - X0) - t * (1 - w1) * (1 - w2)) + w1 * w2 * t * (1 - X0)) := by
    rw [heq1, heq2]; field_simp [ne_of_gt h1w1, ne_of_gt h1w2]; ring
  have ht_mul : t * (1 - w1) ≤ 1 - X0 := (le_div_iff₀ h1w1).mp ht_le
  have ht_mul2 : t * (1 - w1) * (1 - w2) ≤ 1 - X0 := by nlinarith
  have hnn : 0 ≤ (w2 - w1) * (X0 * ((1 - X0) - t * (1 - w1) * (1 - w2)) + w1 * w2 * t * (1 - X0)) := by
    have h1 : 0 ≤ (1 - X0) - t * (1 - w1) * (1 - w2) := by linarith
    have h2 : 0 ≤ w2 - w1 := by linarith
    positivity
  nlinarith




lemma S_sum_lo_integral (b1 : ℕ) (hb1 : 2 ≤ b1) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) :
    let h : ℝ := 1 / (b1 : ℝ)
    let z : ℝ := (1 - h) * Q / (P + h * Q)
    (z - Real.log (1 + z)) / Q ^ 2 ≤
      ∑ k ∈ Finset.Ico 1 b1, h * ((1 - (k : ℝ) / (b1 : ℝ)) / (P + ((k : ℝ) / (b1 : ℝ)) * Q) ^ 2) := by
  intro h z
  have hb1p : (0 : ℝ) < (b1 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh : 0 < h := div_pos zero_lt_one hb1p
  have hh1 : h ≤ 1 := by dsimp only [h]; rw [div_le_one hb1p]; exact_mod_cast (by omega : 1 ≤ b1)
  set f : ℝ → ℝ := fun u => (1 - u) / (P + u * Q) ^ 2
  have hden : ∀ u ∈ Set.Icc h 1, 0 < P + u * Q := fun u hu => by
    have : 0 ≤ u := le_trans (le_of_lt hh) hu.1; nlinarith
  
  
  
  set F : ℝ → ℝ := fun u => -(Real.log (P + u * Q) + (P + Q) / (P + u * Q)) / Q ^ 2
  have hF : ∀ u ∈ Set.uIcc h 1, HasDerivAt F (f u) u := by
    intro u hu
    rw [Set.uIcc_of_le hh1] at hu
    have hp := hden u hu
    have hlin : HasDerivAt (fun s : ℝ => P + s * Q) Q u :=
      ((hasDerivAt_const u P).add ((hasDerivAt_id u).mul_const Q)).congr_deriv (by simp)
    have hlg : HasDerivAt (fun s : ℝ => Real.log (P + s * Q)) (Q / (P + u * Q)) u := hlin.log (ne_of_gt hp)
    have hinv : HasDerivAt (fun s : ℝ => (P + Q) / (P + s * Q)) (-(P + Q) * Q / (P + u * Q) ^ 2) u := by
      refine ((hasDerivAt_const u (P + Q)).div hlin (ne_of_gt hp)).congr_deriv ?_
      field_simp [ne_of_gt hp]; ring
    refine (((hlg.add hinv).neg).div_const (Q ^ 2)).congr_deriv ?_
    dsimp only [f]; field_simp [ne_of_gt hp, ne_of_gt hQ]; ring
  have hf_cont : ContinuousOn f (Set.Icc h 1) := fun u hu =>
    (((continuousAt_const.sub continuousAt_id).div
      ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).pow 2)
      (ne_of_gt (sq_pos_of_pos (hden u hu))))).continuousWithinAt
  have hint : (∫ u in h..1, f u) = (z - Real.log (1 + z)) / Q ^ 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hf_cont.intervalIntegrable_of_Icc hh1)]
    have hph : 0 < P + h * Q := hden h ⟨le_refl h, hh1⟩
    have hp1 : 0 < P + Q := by linarith
    have h1z : 1 + z = (P + Q) / (P + h * Q) := by dsimp only [z]; field_simp [ne_of_gt hph]; ring
    have hlg : Real.log (P + 1 * Q) - Real.log (P + h * Q) = Real.log (1 + z) := by
      rw [one_mul, ← Real.log_div (ne_of_gt hp1) (ne_of_gt hph), h1z]
    have hsub : (P + Q) / (P + h * Q) - (P + Q) / (P + 1 * Q) = z := by
      rw [one_mul, div_self (ne_of_gt hp1), ← h1z]; ring
    dsimp only [F]
    have halg : -(Real.log (P + 1 * Q) + (P + Q) / (P + 1 * Q)) / Q ^ 2 -
        -(Real.log (P + h * Q) + (P + Q) / (P + h * Q)) / Q ^ 2 =
        (((P + Q) / (P + h * Q) - (P + Q) / (P + 1 * Q)) - (Real.log (P + 1 * Q) - Real.log (P + h * Q))) / Q ^ 2 := by ring
    rw [halg, hlg, hsub]
  rw [← hint]
  
  set tk : ℕ → ℝ := fun k => (k : ℝ) / (b1 : ℝ)
  have htk_step : ∀ k : ℕ, tk (k + 1) - tk k = h := fun k => by dsimp only [tk, h]; push_cast; ring
  have hsum_int : (∫ u in h..1, f u) = ∑ k ∈ Finset.Ico 1 b1, ∫ u in tk k..tk (k + 1), f u := by
    have hstart : tk 1 = h := by dsimp only [tk, h]; simp
    have hend : tk b1 = 1 := by dsimp only [tk]; exact div_self (ne_of_gt hb1p)
    rw [← hstart, ← hend]
    
    have hrec : ∀ n : ℕ, 1 ≤ n → n ≤ b1 →
        (∫ u in tk 1..tk n, f u) = ∑ k ∈ Finset.Ico 1 n, ∫ u in tk k..tk (k + 1), f u := by
      intro n hn hnb
      induction n with
      | zero => omega
      | succ m ih =>
        by_cases hm : m = 0
        · subst hm; simp
        · have hm1 : 1 ≤ m := by omega
          have hmb : m ≤ b1 := by omega
          rw [Finset.sum_Ico_succ_top hm1, ← ih hm1 hmb]
          have h1m : tk 1 ≤ tk m := by
            dsimp only [tk]; exact div_le_div_of_nonneg_right (by exact_mod_cast hm1) (le_of_lt hb1p)
          have hmn : tk m ≤ tk (m + 1) := by linarith [htk_step m]
          have hnb' : tk (m + 1) ≤ 1 := by
            dsimp only [tk]; rw [div_le_one hb1p]; exact_mod_cast hnb
          have hi1 : IntervalIntegrable f MeasureTheory.volume (tk 1) (tk m) :=
            (hf_cont.mono (by rw [hstart]; exact Set.Icc_subset_Icc (le_refl h) (le_trans hmn hnb'))).intervalIntegrable_of_Icc h1m
          have hi2 : IntervalIntegrable f MeasureTheory.volume (tk m) (tk (m + 1)) :=
            (hf_cont.mono (by rw [hstart] at h1m; exact Set.Icc_subset_Icc h1m hnb')).intervalIntegrable_of_Icc hmn
          exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
    exact hrec b1 (by omega) (le_refl b1)
  rw [hsum_int]
  refine Finset.sum_le_sum fun k hk => ?_
  simp only [Finset.mem_Ico] at hk
  have hk_le : tk k ≤ tk (k + 1) := by linarith [htk_step k]
  have hlo : h ≤ tk k := by
    dsimp only [tk, h]; exact div_le_div_of_nonneg_right (by exact_mod_cast hk.1) (le_of_lt hb1p)
  have hhi : tk (k + 1) ≤ 1 := by
    dsimp only [tk]; rw [div_le_one hb1p]; exact_mod_cast hk.2
  have hf_le : ∀ u ∈ Set.Icc (tk k) (tk (k + 1)), f u ≤ f (tk k) := fun u hu => by
    dsimp only [f]
    have hu1 : u ≤ 1 := le_trans hu.2 hhi
    have htk0 : 0 ≤ tk k := le_trans (le_of_lt hh) hlo
    have hp1 : 0 < P + tk k * Q := by nlinarith
    have hp2 : 0 < P + u * Q := by nlinarith [hu.1]
    have hnum : 1 - u ≤ 1 - tk k := by linarith [hu.1]
    have hlin : P + tk k * Q ≤ P + u * Q := by nlinarith [hu.1]
    have hsq : (P + tk k * Q) ^ 2 ≤ (P + u * Q) ^ 2 := by nlinarith
    exact div_le_div₀ (by linarith [hu1, hu.1]) hnum (sq_pos_of_pos hp1) hsq
  have hint_le : (∫ u in tk k..tk (k + 1), f u) ≤ ∫ _u in tk k..tk (k + 1), f (tk k) := by
    refine intervalIntegral.integral_mono_on hk_le ?_ intervalIntegrable_const hf_le
    exact (hf_cont.mono (Set.Icc_subset_Icc hlo hhi)).intervalIntegrable_of_Icc hk_le
  rw [intervalIntegral.integral_const, smul_eq_mul, htk_step k] at hint_le
  exact hint_le




lemma w_div_X1_le_inv {w wL wR X0 xL xR : ℝ}
    (hw : 0 < w) (hwL : wL ≤ w) (hwR : w ≤ wR) (hw1 : wR < 1)
    (hX0 : 0 < X0) (_hxL0 : 0 ≤ xL) (hxL : xL ≤ X0) (hxR : X0 ≤ xR) (hxR1 : xR ≤ 1)
    (hden : 0 < xL / wR + (1 - xR) / (1 - wL)) :
    w / (X0 + w / (1 - w) * (1 - X0)) ≤ 1 / (xL / wR + (1 - xR) / (1 - wL)) := by
  have h1w : 0 < 1 - w := by linarith
  have h1wL : 0 < 1 - wL := by linarith
  have hwRp : 0 < wR := by linarith
  have h1X0 : 0 ≤ 1 - X0 := by linarith
  have hX1p : 0 < X0 + w / (1 - w) * (1 - X0) := by positivity
  have heq : w / (X0 + w / (1 - w) * (1 - X0)) = 1 / (X0 / w + (1 - X0) / (1 - w)) := by
    field_simp [ne_of_gt hw, ne_of_gt h1w, ne_of_gt hX1p]
  rw [heq]
  refine one_div_le_one_div_of_le hden ?_
  have h1 : xL / wR ≤ X0 / w := by
    rw [div_le_div_iff₀ hwRp hw]; nlinarith
  have h2 : (1 - xR) / (1 - wL) ≤ (1 - X0) / (1 - w) := by
    rw [div_le_div_iff₀ h1wL h1w]; nlinarith
  linarith



lemma cont_M1_cancel {w p sL X1 Mc Mc_hi : ℝ}
    (_hw : 0 ≤ w) (hp : sL * w ≤ p) (hX1 : 0 < X1) (hpX1 : p ≤ X1)
    (hMc : Mc ≤ Mc_hi) (hMc_nn : 0 ≤ Mc_hi) :
    w / X1 + (1 - p / X1) * Mc ≤ Mc_hi + (w / X1) * (1 - sL * Mc_hi) := by
  have h1 : 0 ≤ 1 - p / X1 := by rw [sub_nonneg, div_le_one hX1]; exact hpX1
  have hstep1 : w / X1 + (1 - p / X1) * Mc ≤ w / X1 + (1 - p / X1) * Mc_hi := by nlinarith
  have hstep2 : (sL * w) / X1 ≤ p / X1 := div_le_div_of_nonneg_right hp (le_of_lt hX1)
  have hstep3 : (w / X1) * (sL * Mc_hi) ≤ (p / X1) * Mc_hi := by
    have : (w / X1) * (sL * Mc_hi) = (sL * w / X1) * Mc_hi := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hstep2 hMc_nn
  linarith [show Mc_hi + (w / X1) * (1 - sL * Mc_hi) = w / X1 + Mc_hi - (w / X1) * (sL * Mc_hi) by ring,
            show w / X1 + (1 - p / X1) * Mc_hi = w / X1 + Mc_hi - (p / X1) * Mc_hi by ring]




lemma T3_tangent_le {T3 T3_top St sstar t t_top : ℝ}
    (hT : T3 ≤ T3_top - St * (t_top - t)) (hs : sstar ≤ St) (ht : t ≤ t_top) :
    T3 ≤ max 0 (T3_top - sstar * t_top) + sstar * t := by
  have h1 : sstar * (t_top - t) ≤ St * (t_top - t) := mul_le_mul_of_nonneg_right hs (by linarith)
  linarith [le_max_right (0 : ℝ) (T3_top - sstar * t_top)]




lemma dual_quad_lagrange_H4 {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    (b abar M0t K : ℝ) (hb : b = (n : ℝ)) (ha_nn : ∀ r, 0 ≤ a r)
    (ha_sum : ∑ r, a r = b * abar) (_hM0t : 0 ≤ M0t) (_hK : 0 ≤ K) :
    let t := K * abar + if 2 < K then (K - 2) / K * M0t else 0
    ∑ r : Fin n, (-2 * (a r - abar) ^ 2 +
      if a r - abar ≤ 0 then 0 else a r * min M0t (K * (a r - abar))) ≤ b * (t ^ 2 / 8) := by
  intro t
  have hbp : 0 < b := by rw [hb]; exact Nat.cast_pos.mpr hn
  have habar : 0 ≤ abar := by
    have hsum_nn : 0 ≤ ∑ r, a r := Finset.sum_nonneg fun r _ => ha_nn r
    nlinarith
  have hsum_δ : ∑ r : Fin n, (a r - abar) = 0 := by
    rw [Finset.sum_sub_distrib, ha_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hb]
    ring
  have hpt : ∀ r : Fin n,
      -2 * (a r - abar) ^ 2 + (if a r - abar ≤ 0 then 0 else a r * min M0t (K * (a r - abar))) - t * (a r - abar) ≤
      t ^ 2 / 8 := by
    intro r
    set δ := a r - abar
    have har : a r = abar + δ := by dsimp only [δ]; ring
    rw [har]
    by_cases hδ : δ ≤ 0
    · rw [if_pos hδ]; nlinarith [sq_nonneg (δ + t / 4)]
    · rw [if_neg hδ]; push Not at hδ
      have hle0 : -2 * δ ^ 2 + (abar + δ) * min M0t (K * δ) - t * δ ≤ 0 := by
        dsimp only [t]
        split_ifs with hK2
        · have hKpos : 0 < K := by linarith
          by_cases hcmp : K * δ ≤ M0t
          · rw [min_eq_right hcmp]
            have h1 : (K - 2) / K * M0t * K = (K - 2) * M0t := by field_simp [ne_of_gt hKpos]
            have h2 : (-2 * δ ^ 2 + (abar + δ) * (K * δ) - (K * abar + (K - 2) / K * M0t) * δ) * K =
                (K - 2) * δ * (K * δ - M0t) := by
              have h3 : ((K - 2) / K * M0t) * δ * K = (K - 2) * M0t * δ := by linear_combination δ * h1
              linear_combination -h3
            have hprod : (K - 2) * δ * (K * δ - M0t) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (le_of_lt hδ)) (by linarith)
            nlinarith
          · push Not at hcmp; rw [min_eq_left (le_of_lt hcmp)]
            have h1 : (K - 2) / K * M0t * K = (K - 2) * M0t := by field_simp [ne_of_gt hKpos]
            have h2 : (-2 * δ ^ 2 + (abar + δ) * M0t - (K * abar + (K - 2) / K * M0t) * δ) * K =
                (K * abar + 2 * δ) * (M0t - K * δ) := by
              have h3 : ((K - 2) / K * M0t) * δ * K = (K - 2) * M0t * δ := by linear_combination δ * h1
              linear_combination -h3
            have hprod : (K * abar + 2 * δ) * (M0t - K * δ) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
            nlinarith
        · push Not at hK2
          have hmin : min M0t (K * δ) ≤ K * δ := min_le_right _ _
          nlinarith [mul_le_mul_of_nonneg_left hmin (show 0 ≤ abar + δ by linarith)]
      nlinarith [sq_nonneg t]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun r _ => hpt r
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_δ, mul_zero, sub_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hb] at hsum
  exact hsum






lemma P1_ratio_tangent {ι : Type*} (s : Finset ι) {p : ℝ} (hp : 0 < p)
    (Xk XWt XWtop : ι → ℝ)
    (hXk : ∀ i ∈ s, p < Xk i) (hXWt : ∀ i ∈ s, Xk i ≤ XWt i) (hXWtop : ∀ i ∈ s, XWt i ≤ XWtop i) :
    let P1t := ∏ i ∈ s, (XWt i * (Xk i - p)) / (Xk i * (XWt i - p))
    let P1top := ∏ i ∈ s, (XWtop i * (Xk i - p)) / (Xk i * (XWtop i - p))
    (1 - P1t) / p ≤ (1 - P1top) / p - P1top * ∑ i ∈ s, (XWtop i - XWt i) / (XWtop i * (XWtop i - p)) := by
  intro P1t P1top
  have hP1top_pos : 0 < P1top := Finset.prod_pos fun i hi => by
    have h1 := hXk i hi; have h2 := hXWt i hi; have h3 := hXWtop i hi
    have : 0 < XWtop i := by linarith
    have : 0 < Xk i - p := by linarith
    have : 0 < Xk i := by linarith
    have : 0 < XWtop i - p := by linarith
    positivity
  have hratio : P1t / P1top = ∏ i ∈ s, (1 + p * ((XWtop i - XWt i) / (XWtop i * (XWt i - p)))) := by
    dsimp only [P1t, P1top]
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have h1 := hXk i hi; have h2 := hXWt i hi; have h3 := hXWtop i hi
    have hXkp : Xk i ≠ 0 := ne_of_gt (by linarith)
    have hXkm : Xk i - p ≠ 0 := ne_of_gt (by linarith)
    have hXWtp : XWt i ≠ 0 := ne_of_gt (by linarith)
    have hXWtm : XWt i - p ≠ 0 := ne_of_gt (by linarith)
    have hXWtopp : XWtop i ≠ 0 := ne_of_gt (by linarith)
    have hXWtopm : XWtop i - p ≠ 0 := ne_of_gt (by linarith)
    field_simp [hXkp, hXkm, hXWtp, hXWtm, hXWtopp, hXWtopm]; ring
  have hge1 : 1 + p * ∑ i ∈ s, (XWtop i - XWt i) / (XWtop i * (XWtop i - p)) ≤
      ∏ i ∈ s, (1 + p * ((XWtop i - XWt i) / (XWtop i * (XWt i - p)))) := by
    have hmono : ∏ i ∈ s, (1 + p * ((XWtop i - XWt i) / (XWtop i * (XWtop i - p)))) ≤
        ∏ i ∈ s, (1 + p * ((XWtop i - XWt i) / (XWtop i * (XWt i - p)))) := by
      refine Finset.prod_le_prod (fun i hi => ?_) (fun i hi => ?_)
      · have h1 := hXk i hi; have h2 := hXWt i hi; have h3 := hXWtop i hi
        have : 0 ≤ XWtop i - XWt i := by linarith
        have : 0 < XWtop i := by linarith
        have : 0 < XWtop i - p := by linarith
        positivity
      · have h1 := hXk i hi; have h2 := hXWt i hi; have h3 := hXWtop i hi
        have hsub : 0 ≤ XWtop i - XWt i := by linarith
        have hd1 : 0 < XWtop i * (XWt i - p) := by nlinarith
        have hd2 : XWtop i * (XWt i - p) ≤ XWtop i * (XWtop i - p) := by nlinarith
        have hdiv := div_le_div_of_nonneg_left hsub hd1 hd2
        nlinarith
    refine le_trans ?_ hmono
    
    have hprod_ge : ∀ (t : Finset ι) (f : ι → ℝ), (∀ i ∈ t, 0 ≤ f i) → 1 + ∑ i ∈ t, f i ≤ ∏ i ∈ t, (1 + f i) := by
      intro t f hf; classical
      induction t using Finset.induction with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha]
        have hfa := hf a (Finset.mem_insert_self a t)
        have hsnn : 0 ≤ ∑ i ∈ t, f i := Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
        have hih := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
        nlinarith
    have hnn : ∀ i ∈ s, 0 ≤ p * ((XWtop i - XWt i) / (XWtop i * (XWtop i - p))) := fun i hi => by
      have h1 := hXk i hi; have h2 := hXWt i hi; have h3 := hXWtop i hi
      have : 0 ≤ XWtop i - XWt i := by linarith
      have : 0 < XWtop i := by linarith
      have : 0 < XWtop i - p := by linarith
      positivity
    have := hprod_ge s _ hnn
    rw [← Finset.mul_sum] at this; exact this
  rw [← hratio] at hge1
  have hmul : P1top * (1 + p * ∑ i ∈ s, (XWtop i - XWt i) / (XWtop i * (XWtop i - p))) ≤ P1t := by
    have := mul_le_mul_of_nonneg_left hge1 (le_of_lt hP1top_pos)
    rwa [mul_div_cancel₀ _ (ne_of_gt hP1top_pos)] at this
  have hstep : (1 - P1t) ≤ (1 - P1top) - p * (P1top * ∑ i ∈ s, (XWtop i - XWt i) / (XWtop i * (XWtop i - p))) := by
    linarith
  rw [le_sub_iff_add_le, le_div_iff₀ hp]
  have hlhs : ((1 - P1t) / p + P1top * ∑ i ∈ s, (XWtop i - XWt i) / (XWtop i * (XWtop i - p))) * p =
      (1 - P1t) + p * (P1top * ∑ i ∈ s, (XWtop i - XWt i) / (XWtop i * (XWtop i - p))) := by
    field_simp [ne_of_gt hp]
  linarith




lemma X1_sub_p_le {X0 X0_lo X0_hi w wR s sL : ℝ}
    (hX0L : X0_lo ≤ X0) (hX0R : X0 ≤ X0_hi) (hX1 : X0 ≤ 1)
    (hw0 : 0 ≤ w) (hwR : w ≤ wR) (hw1 : wR < 1) (hsL : sL ≤ s) :
    X0 + (w / (1 - w)) * (1 - X0) - s * w ≤
      X0_hi + wR * max 0 ((1 - X0_lo) / (1 - wR) - sL) := by
  have h1w : 0 < 1 - w := by linarith
  have h1wR : 0 < 1 - wR := by linarith
  have hfrac : (1 - X0) / (1 - w) ≤ (1 - X0_lo) / (1 - wR) := by
    rw [div_le_div_iff₀ h1w h1wR]; nlinarith
  have hrew : X0 + (w / (1 - w)) * (1 - X0) - s * w =
      X0 + w * ((1 - X0) / (1 - w) - s) := by ring
  rw [hrew]
  have h1 : (1 - X0) / (1 - w) - s ≤ max 0 ((1 - X0_lo) / (1 - wR) - sL) :=
    le_trans (by linarith) (le_max_right _ _)
  have h2 : w * ((1 - X0) / (1 - w) - s) ≤ wR * max 0 ((1 - X0_lo) / (1 - wR) - sL) :=
    le_trans (mul_le_mul_of_nonneg_left h1 hw0)
      (mul_le_mul_of_nonneg_right hwR (le_max_left _ _))
  linarith



lemma beta0_couple_le {b0 b0_lo b0_hi aD Mh aD_Mh_hi aD_Mh_lo b0_p n1_add : ℝ}
    (hb0_lo : b0_lo ≤ b0) (hb0_hi : b0 ≤ b0_hi)
    (haD : 0 ≤ aD) (hMh : 0 ≤ Mh)
    (h_hi : aD * Mh ≤ aD_Mh_hi) (h_lo : aD_Mh_lo ≤ aD * Mh)
    (hcase :
      (2 * aD_Mh_hi ≤ 1 ∧ b0_p = b0_hi ∧ n1_add ≤ Mh * (2 * (aD * (b0_hi - b0_lo)))) ∨
      (1 ≤ 2 * aD_Mh_lo ∧ b0_p = b0_lo ∧ n1_add = 0) ∨
      (b0_p = b0_hi ∧ n1_add = 0)) :
    b0 - 2 * (aD * b0) * Mh ≤ b0_p - (2 * (aD * b0_lo) * Mh + n1_add) := by
  rcases hcase with ⟨hle, hb0p, hadd⟩ | ⟨hge, hb0p, hn1⟩ | ⟨hb0p, hn1⟩
  · rw [hb0p]
    have h1 : 2 * (aD * Mh) ≤ 1 := by linarith
    have h2 : (1 - 2 * (aD * Mh)) * b0 ≤ (1 - 2 * (aD * Mh)) * b0_hi :=
      mul_le_mul_of_nonneg_left hb0_hi (by linarith)
    nlinarith
  · rw [hb0p, hn1]
    have h1 : 1 ≤ 2 * (aD * Mh) := by linarith
    have h2 : (2 * (aD * Mh) - 1) * b0_lo ≤ (2 * (aD * Mh) - 1) * b0 :=
      mul_le_mul_of_nonneg_left hb0_lo (by linarith)
    nlinarith
  · rw [hb0p, hn1]
    have h1 : 0 ≤ aD * Mh := mul_nonneg haD hMh
    nlinarith



lemma Mmax_universal_le {α M1 M2 Mmax T23 H0 w : ℝ}
    (hα : 0 ≤ α) (hT23 : 0 ≤ T23) (hw : 0 ≤ w)
    (hM1 : M1 ≤ Mmax) (hM2 : M2 / (1 + w) ≤ Mmax)
    (hmax : α * Mmax + T23 ≤ H0) :
    α * M1 + T23 ≤ H0 ∧ α * M2 + T23 ≤ (1 + w) * H0 := by
  have hw1 : 0 < 1 + w := by linarith
  have hM2' : M2 ≤ Mmax * (1 + w) := (div_le_iff₀ hw1).mp hM2
  refine ⟨by nlinarith, ?_⟩
  have h1 : α * M2 ≤ (1 + w) * (α * Mmax) := by nlinarith
  have h2 : T23 ≤ (1 + w) * T23 := by nlinarith
  nlinarith



lemma P1_neg_tel_theta (b1N : ℕ) (hb1 : 4 ≤ b1N) {p X0 XW θ : ℝ}
    (_hp : 0 < p) (hpX : p < X0) (hX0W : X0 ≤ XW) (hXW1 : XW < 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hθp : ((b1N - 2 : ℕ) : ℝ) / (b1N : ℝ) * (θ * (XW - X0)) ≤ p) :
    let Xk : ℕ → ℝ := fun k => X0 + (k : ℝ) / (b1N : ℝ) * (1 - X0)
    let XWk : ℕ → ℝ := fun k => XW + (k : ℝ) / (b1N : ℝ) * (1 - XW)
    let z1 := (1 - θ) * (Xk 1 - p) + θ * (XWk 1 - p)
    let zbm1 := (1 - θ) * (Xk (b1N - 1) - p) + θ * (XWk (b1N - 1) - p)
    0 < z1 ∧ 0 < zbm1 ∧
    ∑ k ∈ Finset.Ico 1 (b1N - 1), (1 : ℝ) / (Xk (k + 1) * (XWk k - p)) ≤
      ((b1N - 2 : ℕ) : ℝ) / (z1 * zbm1) := by
  intro Xk XWk z1 zbm1
  have hb1_pos : (0 : ℝ) < (b1N : ℝ) := Nat.cast_pos.mpr (by omega)
  set Xθ : ℝ := (1 - θ) * X0 + θ * XW
  have hXθ_ge : X0 ≤ Xθ := by dsimp only [Xθ]; nlinarith
  have hXθ_le : Xθ ≤ XW := by dsimp only [Xθ]; nlinarith
  have hpXθ : p < Xθ := lt_of_lt_of_le hpX hXθ_ge
  have hXθ1 : Xθ < 1 := lt_of_le_of_lt hXθ_le hXW1
  have hsub_eq : Xθ - X0 = θ * (XW - X0) := by dsimp only [Xθ]; ring
  
  set f : ℕ → ℝ := fun k => Xθ - p + (k : ℝ) / (b1N : ℝ) * (1 - Xθ)
  have hf_pos : ∀ k : ℕ, 0 < f k := fun k => by
    dsimp only [f]
    have h1 : 0 ≤ (k : ℝ) / (b1N : ℝ) * (1 - Xθ) := by
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg k) (le_of_lt hb1_pos)) (by linarith)
    linarith
  have hz1_eq : z1 = f 1 := by dsimp only [z1, f, Xk, XWk, Xθ]; ring
  have hzbm1_eq : zbm1 = f (b1N - 1) := by dsimp only [zbm1, f, Xk, XWk, Xθ]; ring
  refine ⟨by rw [hz1_eq]; exact hf_pos 1, by rw [hzbm1_eq]; exact hf_pos (b1N - 1), ?_⟩
  have hterm : ∀ k ∈ Finset.Ico 1 (b1N - 1),
      (1 : ℝ) / (Xk (k + 1) * (XWk k - p)) ≤ 1 / (f (k + 1) * f k) := by
    intro k hk
    simp only [Finset.mem_Ico] at hk
    have h1_le : f (k + 1) ≤ Xk (k + 1) := by
      dsimp only [f, Xk]
      have hrem_le : 1 - ((k + 1 : ℕ) : ℝ) / (b1N : ℝ) ≤ ((b1N - 2 : ℕ) : ℝ) / (b1N : ℝ) := by
        have hk2 : 2 ≤ k + 1 := by omega
        have hcast : ((b1N - 2 : ℕ) : ℝ) = (b1N : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ b1N)]; norm_num
        rw [hcast]
        have h1 : ((b1N : ℝ) - 2) / (b1N : ℝ) = 1 - 2 / (b1N : ℝ) := by
          field_simp [ne_of_gt hb1_pos]
        rw [h1]
        have hd : 2 / (b1N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (b1N : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hk2) (le_of_lt hb1_pos)
        linarith
      have hdiff : Xk (k + 1) - f (k + 1) = p - (1 - ((k + 1 : ℕ) : ℝ) / (b1N : ℝ)) * (Xθ - X0) := by
        dsimp only [Xk, f]; ring
      have hmul : (1 - ((k + 1 : ℕ) : ℝ) / (b1N : ℝ)) * (Xθ - X0) ≤
          ((b1N - 2 : ℕ) : ℝ) / (b1N : ℝ) * (θ * (XW - X0)) := by
        rw [hsub_eq]
        exact mul_le_mul_of_nonneg_right hrem_le (mul_nonneg hθ0 (sub_nonneg.mpr hX0W))
      linarith
    have h2_le : f k ≤ XWk k - p := by
      dsimp only [f, XWk]
      have hk_le : (k : ℝ) / (b1N : ℝ) ≤ 1 := (div_le_one hb1_pos).mpr (by exact_mod_cast (show k ≤ b1N by omega))
      have hdiff : (XWk k - p) - f k = (1 - (k : ℝ) / (b1N : ℝ)) * (XW - Xθ) := by ring
      have : 0 ≤ (1 - (k : ℝ) / (b1N : ℝ)) * (XW - Xθ) :=
        mul_nonneg (sub_nonneg.mpr hk_le) (sub_nonneg.mpr hXθ_le)
      linarith
    exact one_div_le_one_div_of_le (mul_pos (hf_pos (k + 1)) (hf_pos k))
      (mul_le_mul h1_le h2_le (le_of_lt (hf_pos k)) (le_trans (le_of_lt (hf_pos (k + 1))) h1_le))
  have hsum_le := Finset.sum_le_sum hterm
  
  have h1X : 0 < 1 - Xθ := by linarith
  have hstep : ∀ k : ℕ, 1 / (f (k + 1) * f k) = (b1N : ℝ) / (1 - Xθ) * (1 / f k - 1 / f (k + 1)) := by
    intro k
    have hfk : f k ≠ 0 := ne_of_gt (hf_pos k)
    have hfk1 : f (k + 1) ≠ 0 := ne_of_gt (hf_pos (k + 1))
    have hdiff : f (k + 1) - f k = (1 - Xθ) / (b1N : ℝ) := by
      dsimp only [f]; push_cast; field_simp [ne_of_gt hb1_pos]; ring
    field_simp [hfk, hfk1, ne_of_gt h1X]
    linarith [show (f (k + 1) - f k) * (b1N : ℝ) = 1 - Xθ by rw [hdiff]; field_simp [ne_of_gt hb1_pos]]
  have htel : ∑ k ∈ Finset.Ico 1 (b1N - 1), (1 / f k - 1 / f (k + 1)) = 1 / f 1 - 1 / f (b1N - 1) := by
    have h1le : 1 ≤ b1N - 1 := by omega
    have hrec : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Ico 1 n, (1 / f k - 1 / f (k + 1)) = 1 / f 1 - 1 / f n := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        by_cases hm : 1 ≤ m
        · rw [Finset.sum_Ico_succ_top hm, ih hm]; ring
        · have hm0 : m = 0 := by omega
          subst hm0; simp
    exact hrec (b1N - 1) h1le
  have hsum_eq : ∑ k ∈ Finset.Ico 1 (b1N - 1), 1 / (f (k + 1) * f k) =
      ((b1N - 2 : ℕ) : ℝ) / (f 1 * f (b1N - 1)) := by
    rw [Finset.sum_congr rfl (fun k _ => hstep k), ← Finset.mul_sum, htel]
    have hf1 : f 1 ≠ 0 := ne_of_gt (hf_pos 1)
    have hfb : f (b1N - 1) ≠ 0 := ne_of_gt (hf_pos (b1N - 1))
    have hdiff : f (b1N - 1) - f 1 = ((b1N - 2 : ℕ) : ℝ) / (b1N : ℝ) * (1 - Xθ) := by
      dsimp only [f]
      have h1 : ((b1N - 1 : ℕ) : ℝ) = (b1N : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ b1N)]; norm_num
      have h2 : ((b1N - 2 : ℕ) : ℝ) = (b1N : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ b1N)]; norm_num
      rw [h1, h2]; push_cast; field_simp [ne_of_gt hb1_pos]; ring
    field_simp [hf1, hfb, ne_of_gt h1X, ne_of_gt hb1_pos]
    linarith [show (f (b1N - 1) - f 1) * (b1N : ℝ) = ((b1N - 2 : ℕ) : ℝ) * (1 - Xθ) by
      rw [hdiff]; field_simp [ne_of_gt hb1_pos]]
  rw [hz1_eq, hzbm1_eq]
  linarith




lemma log_inv_ge_two_pade {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    2 * (1 - x) / (1 + x) ≤ Real.log (1 / x) := by
  let f : ℝ → ℝ := fun u => Real.log (1 / u) - 2 * (1 - u) / (1 + u)
  have hcont : ContinuousOn f (Set.Icc x 1) := by
    refine ContinuousOn.sub ?_ ?_
    · exact ContinuousOn.log (continuousOn_const.div continuousOn_id (fun u hu => ne_of_gt (lt_of_lt_of_le hx0 hu.1)))
        (fun u hu => ne_of_gt (div_pos one_pos (lt_of_lt_of_le hx0 hu.1)))
    · exact (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).div
        (continuousOn_const.add continuousOn_id) (fun u hu => ne_of_gt (by linarith [hu.1]))
  have hder : ∀ u ∈ Set.Ioo x 1, HasDerivAt f (-(1 - u) ^ 2 / (u * (1 + u) ^ 2)) u := by
    intro u hu
    have hu0 : 0 < u := lt_trans hx0 hu.1
    have h1u : 0 < 1 + u := by linarith
    have hd1 : HasDerivAt (fun t : ℝ => Real.log (1 / t)) (-1 / u) u := by
      have hi : HasDerivAt (fun t : ℝ => (1 : ℝ) / t) (-(u ^ 2)⁻¹) u := by
        simpa [one_div] using hasDerivAt_inv (ne_of_gt hu0)
      refine (hi.log (ne_of_gt (div_pos one_pos hu0))).congr_deriv ?_
      field_simp [ne_of_gt hu0]
    have hd2 : HasDerivAt (fun t : ℝ => 2 * (1 - t) / (1 + t)) (-4 / (1 + u) ^ 2) u := by
      have ha : HasDerivAt (fun t : ℝ => 2 * (1 - t)) (-2) u := by
        simpa using ((hasDerivAt_id u).const_sub (1 : ℝ)).const_mul (2 : ℝ)
      have hb : HasDerivAt (fun t : ℝ => 1 + t) 1 u := by
        simpa using (hasDerivAt_id u).const_add (1 : ℝ)
      refine (ha.fun_div hb (ne_of_gt h1u)).congr_deriv ?_
      field_simp [ne_of_gt h1u]; ring
    refine (hd1.fun_sub hd2).congr_deriv ?_
    field_simp [ne_of_gt hu0, ne_of_gt h1u]; ring
  have hanti : AntitoneOn f (Set.Icc x 1) := antitoneOn_of_deriv_nonpos (convex_Icc x 1) hcont
    (fun u hu => (hder u (by rwa [interior_Icc] at hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      have hu' : u ∈ Set.Ioo x 1 := by rwa [interior_Icc] at hu
      rw [(hder u hu').deriv]
      have hu0 : 0 < u := lt_trans hx0 hu'.1
      have h1u : 0 < (1 + u) ^ 2 := by positivity
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (mul_nonneg (le_of_lt hu0) (le_of_lt h1u)))
  have hle := hanti (Set.left_mem_Icc.mpr hx1) (Set.right_mem_Icc.mpr hx1) hx1
  have hf1 : f 1 = 0 := by simp [f]
  rw [hf1] at hle; dsimp only [f] at hle; linarith

lemma Phi0_le_inv_one_add {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    1 / (1 - x) - x * Real.log (1 / x) / (1 - x) ^ 2 ≤ 1 / (1 + x) := by
  have h1mx : 0 < 1 - x := sub_pos.mpr hx1
  have h1px : 0 < 1 + x := by linarith
  have hlog := log_inv_ge_two_pade hx0 (le_of_lt hx1)
  have hmul : x * (2 * (1 - x) / (1 + x)) ≤ x * Real.log (1 / x) :=
    mul_le_mul_of_nonneg_left hlog (le_of_lt hx0)
  have hdiv : x * (2 * (1 - x) / (1 + x)) / (1 - x) ^ 2 ≤ x * Real.log (1 / x) / (1 - x) ^ 2 :=
    div_le_div_of_nonneg_right hmul (by positivity)
  have hid : 1 / (1 - x) - x * (2 * (1 - x) / (1 + x)) / (1 - x) ^ 2 = 1 / (1 + x) := by
    field_simp [ne_of_gt h1mx, ne_of_gt h1px]; ring
  linarith

lemma Phi0_antitone_raw {x y : ℝ} (hx0 : 0 < x) (hxy : x ≤ y) (hy1 : y < 1) :
    1 / (1 - y) - y * Real.log (1 / y) / (1 - y) ^ 2 ≤ 1 / (1 - x) - x * Real.log (1 / x) / (1 - x) ^ 2 := by
  let f : ℝ → ℝ := fun u => 1 / (1 - u) - u * Real.log (1 / u) / (1 - u) ^ 2
  have hcont : ContinuousOn f (Set.Icc x y) := by
    refine ContinuousOn.sub
      (continuousOn_const.div (continuousOn_const.sub continuousOn_id) (fun u hu => ne_of_gt (by linarith [hu.2])))
      ((continuousOn_id.mul (ContinuousOn.log
        (continuousOn_const.div continuousOn_id (fun u hu => ne_of_gt (lt_of_lt_of_le hx0 hu.1)))
        (fun u hu => ne_of_gt (div_pos one_pos (lt_of_lt_of_le hx0 hu.1))))).div
        ((continuousOn_const.sub continuousOn_id).pow 2) (fun u hu => ne_of_gt (pow_pos (by linarith [hu.2]) 2)))
  have hder : ∀ u ∈ Set.Ioo x y, HasDerivAt f ((2 * (1 - u) - (1 + u) * Real.log (1 / u)) / (1 - u) ^ 3) u := by
    intro u hu
    have hu0 : 0 < u := lt_trans hx0 hu.1
    have h1mu : 0 < 1 - u := by linarith [hu.2]
    have hd1 : HasDerivAt (fun t : ℝ => 1 / (1 - t)) (1 / (1 - u) ^ 2) u := by
      have hs : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
      refine ((hasDerivAt_const u (1 : ℝ)).fun_div hs (ne_of_gt h1mu)).congr_deriv ?_
      field_simp [ne_of_gt h1mu]; ring
    have hlog : HasDerivAt (fun t : ℝ => Real.log (1 / t)) (-1 / u) u := by
      have hi : HasDerivAt (fun t : ℝ => (1 : ℝ) / t) (-(u ^ 2)⁻¹) u := by
        simpa [one_div] using hasDerivAt_inv (ne_of_gt hu0)
      refine (hi.log (ne_of_gt (div_pos one_pos hu0))).congr_deriv ?_
      field_simp [ne_of_gt hu0]
    have hnum : HasDerivAt (fun t : ℝ => t * Real.log (1 / t)) (Real.log (1 / u) - 1) u := by
      refine ((hasDerivAt_id u).fun_mul hlog).congr_deriv ?_
      dsimp [id]; field_simp [ne_of_gt hu0]; ring
    have hden : HasDerivAt (fun t : ℝ => (1 - t) ^ 2) (-2 * (1 - u)) u := by
      have hs : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
      refine (hs.pow 2).congr_deriv ?_; ring
    have hd2 := hnum.fun_div hden (ne_of_gt (pow_pos h1mu 2))
    refine (hd1.fun_sub hd2).congr_deriv ?_
    field_simp [ne_of_gt h1mu]; ring
  have hanti : AntitoneOn f (Set.Icc x y) := antitoneOn_of_deriv_nonpos (convex_Icc x y) hcont
    (fun u hu => (hder u (by rwa [interior_Icc] at hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      have hu' : u ∈ Set.Ioo x y := by rwa [interior_Icc] at hu
      rw [(hder u hu').deriv]
      have hu0 : 0 < u := lt_trans hx0 hu'.1
      have h1mu : 0 < 1 - u := by linarith [hu'.2]
      have h1pu : 0 < 1 + u := by linarith
      have hl := log_inv_ge_two_pade hu0 (by linarith [hu'.2])
      have hnum : 2 * (1 - u) - (1 + u) * Real.log (1 / u) ≤ 0 := by
        have hmul := (div_le_iff₀ h1pu).mp hl
        linarith
      exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity))
  exact hanti (Set.left_mem_Icc.mpr hxy) (Set.right_mem_Icc.mpr hxy) hxy



lemma B1W_int_eq_hFun_sub {p X0 XW a : ℝ} (hp : 0 ≤ p)
    (hX0 : p < X0) (hXW : X0 ≤ XW) (hXW1 : XW < 1)
    (hDW_pos : 0 < (XW - X0) + p * (1 - XW))
    (ha0 : 0 ≤ a) (ha1 : a < 1) :
    let A := (X0 - p + a * (1 - X0)) / (1 - p)
    let B := XW + a * (1 - XW)
    (∫ s in a..1, (1 - s) / ((XW + s * (1 - XW)) * (X0 - p + s * (1 - X0)))) =
    (1 - a) ^ 2 / (1 - p) * ((Real.log (1 / A) / (1 - A) - Real.log (1 / B) / (1 - B)) / (B - A)) := by
  intro A B
  have h1p : 0 < 1 - p := by linarith
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hX01 : X0 < 1 := lt_of_le_of_lt hXW hXW1
  have h1X0 : 0 < 1 - X0 := sub_pos.mpr hX01
  have h1XW : 0 < 1 - XW := sub_pos.mpr hXW1
  have hev := B1W_int_eval hp hX0 hXW hXW1 hDW_pos ha0 (le_of_lt ha1) (le_refl 1)
  dsimp only at hev
  rw [hev]
  have huWc : XW + 1 * (1 - XW) = 1 := by ring
  have hApos : 0 < A := div_pos (by nlinarith) h1p
  have hBpos : 0 < B := by dsimp only [B]; nlinarith
  have h1mA : 1 - A = (1 - a) * (1 - X0) / (1 - p) := by dsimp only [A]; field_simp [ne_of_gt h1p]; ring
  have h1mB : 1 - B = (1 - a) * (1 - XW) := by dsimp only [B]; ring
  have hBmA : B - A = (1 - a) * ((XW - X0) + p * (1 - XW)) / (1 - p) := by
    dsimp only [A, B]; field_simp [ne_of_gt h1p]; ring
  have hBmA_pos : 0 < B - A := by rw [hBmA]; positivity
  have h1mA_pos : 0 < 1 - A := by rw [h1mA]; positivity
  have h1mB_pos : 0 < 1 - B := by rw [h1mB]; positivity
  have h1pDW : 1 + ((XW - X0) + p * (1 - XW)) * ((1 - a) / ((X0 - p + a * (1 - X0)) * (XW + 1 * (1 - XW)))) = B / A := by
    rw [huWc]; dsimp only [A, B]
    have hu0 : 0 < X0 - p + a * (1 - X0) := by nlinarith
    field_simp [ne_of_gt h1p, ne_of_gt hu0]; ring
  rw [h1pDW, huWc]
  have hlogBA : Real.log (B / A) = Real.log (1 / A) - Real.log (1 / B) := by
    rw [Real.log_div (ne_of_gt hBpos) (ne_of_gt hApos),
        Real.log_div one_ne_zero (ne_of_gt hApos),
        Real.log_div one_ne_zero (ne_of_gt hBpos), Real.log_one]; ring
  rw [hlogBA]
  change (1 - p) / (1 - X0) * ((Real.log (1 / A) - Real.log (1 / B)) / ((XW - X0) + p * (1 - XW))) -
      Real.log (1 / B) / ((1 - X0) * (1 - XW)) =
    (1 - a) ^ 2 / (1 - p) * ((Real.log (1 / A) / (1 - A) - Real.log (1 / B) / (1 - B)) / (B - A))
  rw [h1mA, h1mB, hBmA]
  field_simp [ne_of_gt h1p, ne_of_gt h1a, ne_of_gt h1X0, ne_of_gt h1XW, ne_of_gt hDW_pos]
  ring



section
include srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY srHDef hsrHDef thDef hthDef cwY hcwY ValidAlpha hValidAlpha
set_option maxHeartbeats 800000 in
lemma validAlpha_of_a3_small_y_H4 (d m r1 r0 e : ℕ)
    (hd : 8 ≤ d) (hmd : m + 3 ≤ d) (hr1 : d - m < r1) (hr0 : 1 ≤ r0) (he : 1 ≤ e)
    (hr1e : r1 + e ≤ (d - 1) * (d - m))
    (hH4 : 5 * (r0 : ℝ) ≤ (5 + ((r1 : ℝ) - ↑(d - m)) / (↑(d - 2) * ↑(d - m))) * (e : ℝ))
    (cK y_thr : ℝ) (hcK2 : 2 ≤ cK) (_hy_thr_nn : 0 ≤ y_thr)
    (hy_thr_le : y_thr ≤ ((r1 : ℝ) - ↑(d - m)) / (↑(d - 2) * ↑(d - m)))
    (hcKK_lt2 :
      let b : ℝ := (d - m : ℕ); let D : ℝ := (d - 2 : ℕ)
      let y : ℝ := ((r1 : ℝ) - b) / (D * b)
      let y_lo : ℝ := max 0 ((y - 1 / b) / (1 - 1 / b))
      let A0 : ℝ := 5 * (r0 : ℝ) / (5 + y)
      let β_lo : ℝ := 16 * y_lo / (16 * y_lo + 1)
      let L_y : ℝ := A0 * (1 - β_lo * (1 - dRdA A0 (e : ℝ))) / (5 + y_lo) + 16 * (A0 - srR A0 (e : ℝ)) / ((16 * y + 1) * (16 * y_lo + 1))
      cK * (L_y / (D * (b - 1))) < 2)
    (hcw_ge :
      let b : ℝ := (d - m : ℕ); let D : ℝ := (d - 2 : ℕ)
      let y : ℝ := ((r1 : ℝ) - b) / (D * b)
      let y_lo : ℝ := max 0 ((y - 1 / b) / (1 - 1 / b))
      let y_hi : ℝ := y + (1 - y) / (b - 1)
      let A0 : ℝ := 5 * (r0 : ℝ) / (5 + y)
      let β_lo : ℝ := 16 * y_lo / (16 * y_lo + 1)
      let L_y : ℝ := A0 * (1 - β_lo * (1 - dRdA A0 (e : ℝ))) / (5 + y_lo) + 16 * (A0 - srR A0 (e : ℝ)) / ((16 * y + 1) * (16 * y_lo + 1))
      ∀ z, y_thr ≤ z → z ≤ y_hi → L_y / (D * (b - 1)) ≤ cwY z (5 * (r0 : ℝ) / (5 + z)) (e : ℝ))
    (hgy_le :
      let b : ℝ := (d - m : ℕ); let D : ℝ := (d - 2 : ℕ)
      let y : ℝ := ((r1 : ℝ) - b) / (D * b)
      let y_lo : ℝ := max 0 ((y - 1 / b) / (1 - 1 / b))
      let y_hi : ℝ := y + (1 - y) / (b - 1)
      let A0 : ℝ := 5 * (r0 : ℝ) / (5 + y)
      let β_lo : ℝ := 16 * y_lo / (16 * y_lo + 1)
      let β_hi : ℝ := 16 * y_hi / (16 * y_hi + 1)
      let L_y : ℝ := A0 * (1 - β_lo * (1 - dRdA A0 (e : ℝ))) / (5 + y_lo) + 16 * (A0 - srR A0 (e : ℝ)) / ((16 * y + 1) * (16 * y_lo + 1))
      let g_y : ℝ := A0 * (1 - β_hi * (1 - dRdA A0 (e : ℝ))) / (5 + y_hi) + 16 * (A0 - srR A0 (e : ℝ)) / ((16 * y + 1) * (16 * y_hi + 1))
      g_y * ((1 - y) / (b - 1)) ≤ (cK - 1) * L_y * (y - y_thr)) :
    let b : ℝ := (d - m : ℕ); let b1 : ℝ := b - 1; let b2 : ℝ := b - 2
    let D : ℝ := (d - 2 : ℕ)
    let y : ℝ := ((r1 : ℝ) - b) / (D * b)
    let y_lo : ℝ := max 0 ((y - 1 / b) / (1 - 1 / b))
    let y_hi : ℝ := y + (1 - y) / b1
    let A0 : ℝ := 5 * (r0 : ℝ) / (5 + y)
    let H0 : ℝ := srHY y (r0 : ℝ) (e : ℝ)
    let β_lo : ℝ := 16 * y_lo / (16 * y_lo + 1)
    let β_hi : ℝ := 16 * y_hi / (16 * y_hi + 1)
    let L_y : ℝ := A0 * (1 - β_lo * (1 - dRdA A0 (e : ℝ))) / (5 + y_lo) + 16 * (A0 - srR A0 (e : ℝ)) / ((16 * y + 1) * (16 * y_lo + 1))
    let g_y : ℝ := A0 * (1 - β_hi * (1 - dRdA A0 (e : ℝ))) / (5 + y_hi) + 16 * (A0 - srR A0 (e : ℝ)) / ((16 * y + 1) * (16 * y_hi + 1))
    let K : ℝ := L_y / (D * b1)
    let lead3 : ℝ := 2 * H0 - b * g_y * ((1 - y) / b1)
    let abar : ℝ := (r1 : ℝ) / b
    ValidAlpha d m r1 r0 e
      (max 0 ((lead3 * abar + b * ((abar * (cK * K)) ^ 2 / (4 * (2 - cK * K)))) / (b1 * b2))) := by
  intro b b1 b2 D y y_lo y_hi A0 H0 β_lo β_hi L_y g_y K lead3 abar
  set dm1 : ℝ := ((d - 1 : ℕ) : ℝ)
  have z0 : (3 : ℝ) ≤ b := by dsimp only [b]; exact_mod_cast (show 3 ≤ d - m by omega)
  have z1 : 0 < b := by linarith only [z0]
  have z2 : 0 < b1 := by dsimp only [b1]; linarith only [z0]
  have z3 : 0 < D := by dsimp only [D]; exact Nat.cast_pos.mpr (by omega)
  have z4 : (0 : ℝ) < (r0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have z5 : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr (by omega)
  have z6 : 0 < y := by
    dsimp only [y]; have hbr : b < (r1 : ℝ) := by dsimp only [b]; exact_mod_cast hr1
    exact div_pos (by linarith only [hbr]) (mul_pos z3 z1)
  have hdm1 : dm1 = D + 1 := by
    dsimp only [dm1, D]; rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_sub (by omega : 2 ≤ d)]; push_cast; ring
  have z7 : y ≤ 1 := by
    dsimp only [y]; rw [div_le_one (mul_pos z3 z1)]
    have h1 : (r1 : ℝ) ≤ dm1 * b := by dsimp only [dm1, b]; exact_mod_cast (show r1 ≤ (d - 1) * (d - m) by omega)
    rw [hdm1] at h1; linarith only [h1]
  have z8 : 0 ≤ y_lo := le_max_left _ _
  have z9 : y_lo ≤ y := by
    dsimp only [y_lo]; refine max_le (le_of_lt z6) ?_
    have h1b : 0 < 1 - 1 / b := by rw [sub_pos, div_lt_one z1]; linarith only [z0]
    rw [div_le_iff₀ h1b]
    have hny : 0 ≤ (1 - y) / b := div_nonneg (by linarith only [z7]) (le_of_lt z1)
    have hid : y * (1 - 1 / b) - (y - 1 / b) = (1 - y) / b := by field_simp [ne_of_gt z1]; ring
    linarith only [hny, hid]
  have z10 : y ≤ y_hi := by dsimp only [y_hi]; linarith only [div_nonneg (sub_nonneg.mpr z7) (le_of_lt z2)]
  have z11 : 0 < A0 := div_pos (by linarith only [z4]) (by linarith only [z6])
  set R_rem : ℝ := dm1 - abar
  have z12 : 0 ≤ R_rem := by
    dsimp only [R_rem, abar]
    have h1 : (r1 : ℝ) ≤ dm1 * b := by dsimp only [dm1, b]; exact_mod_cast (show r1 ≤ (d - 1) * (d - m) by omega)
    rw [sub_nonneg, div_le_iff₀ z1]; linarith only [h1]
  have z13 : 0 ≤ L_y := by
    dsimp only [L_y]
    have hβ0 : 0 ≤ β_lo := div_nonneg (by linarith only [z8]) (by linarith only [z8])
    have hβ1 : β_lo ≤ 1 := by dsimp only [β_lo]; rw [div_le_one (by linarith only [z8])]; linarith only [z8]
    have hdA0 : 0 ≤ dRdA A0 (e : ℝ) := by simp only [hdRdA]; positivity
    have hdA1 : dRdA A0 (e : ℝ) ≤ 1 := (dRdA_le_one dRdA hdRdA) (le_of_lt z11) (le_of_lt z5) (by linarith only [z11, z5])
    have hAR : 0 ≤ A0 - srR A0 (e : ℝ) := by
      have hmin := le_trans ((srR_le_min' srR hsrR) (le_of_lt z11) (le_of_lt z5)) (min_le_left A0 (e : ℝ)); linarith only [hmin]
    have ht1 : 0 ≤ A0 * (1 - β_lo * (1 - dRdA A0 (e : ℝ))) / (5 + y_lo) :=
      div_nonneg (mul_nonneg (le_of_lt z11) (by nlinarith only [hβ0, hβ1, hdA0, hdA1])) (by linarith only [z8])
    have ht2 : 0 ≤ 16 * (A0 - srR A0 (e : ℝ)) / ((16 * y + 1) * (16 * y_lo + 1)) :=
      div_nonneg (by linarith only [hAR]) (mul_nonneg (by linarith only [z6]) (by linarith only [z8]))
    linarith only [ht1, ht2]
  have z14 : 0 ≤ K := div_nonneg z13 (mul_nonneg (le_of_lt z3) (le_of_lt z2))
  have hcKK' : cK * K < 2 := hcKK_lt2
  have hK_lt1 : K < 1 := by nlinarith only [hcK2, hcKK', z14]
  have z15 : 0 ≤ cK * K * R_rem := mul_nonneg (mul_nonneg (by linarith only [hcK2]) z14) z12
  have hres := ((dual_sum_of_step_H4 srR srHY hsrHY srHDef hsrHDef thDef hthDef ValidAlpha hValidAlpha) d m r1 r0 e hd hmd hr1 lead3 (cK * K * R_rem) (cK * K) 0 0
    z15 (le_refl 0) (by norm_num) ?_).2 hcKK'
  · have h0 : abar * (cK * K) + 0 = abar * (cK * K) := add_zero _
    rw [h0] at hres
    convert hres using 2; simp only [zero_mul, zero_pow (by norm_num : 2 ≠ 0), zero_div, min_self, sub_zero, sub_self]; rfl
  · intro a du w ha_sum hw_sum hvec r
    have z16 : a r ≤ r1 := by rw [← ha_sum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    have z17 : w r ≤ e := by rw [← hw_sum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    have hf := dual_ys_facts_H4 d m r1 hd hmd hr1 (by omega) (a r) (du r) (w r) z16 (hvec r).1; dsimp only at hf
    rcases hf with ⟨_, _, _, _, _, hs_nn, hys_sub, hyhi_sub, hylo_le_max⟩
    set ys' := (((r1 - a r + du r : ℕ) : ℝ) - ((d - (m + 1) : ℕ) : ℝ)) / (D * ((d - (m + 1) : ℕ) : ℝ))
    set y_eff := max 0 ys'; set δ := (a r : ℝ) - abar; set s := dm1 - (a r : ℝ) - (du r : ℝ) - (w r : ℝ)
    have z18 : srHDef d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r) = srHY y_eff ((r0 : ℝ) + (w r : ℝ)) ((e : ℝ) - (w r : ℝ)) := by
      rw [(srHDef_eq_srHY srR srHY hsrHY srHDef hsrHDef) (by omega) (by omega), Nat.cast_add r0 (w r), Nat.cast_sub z17]
    have z20 := (srHY_gain_y_H4 srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY) (le_of_lt z6) z10 z4 z5 hH4; dsimp only at z20
    have z20' : srHY y_hi (r0 : ℝ) (e : ℝ) - H0 ≤ -g_y * ((1 - y) / b1) := by
      have : y_hi - y = (1 - y) / b1 := by dsimp only [y_hi]; ring
      rw [this] at z20; exact z20
    set z := min y_eff y_hi
    have z22 : y_lo ≤ z := le_min hylo_le_max (le_trans z9 z10)
    have z23 : 0 ≤ z := le_trans z8 z22
    have z24 : z ≤ y_hi := min_le_right _ _
    have z25 : z ≤ y_eff := min_le_left _ _
    have z26 : srHY y_eff ((r0 : ℝ) + (w r : ℝ)) ((e : ℝ) - (w r : ℝ)) ≤ srHY z ((r0 : ℝ) + (w r : ℝ)) ((e : ℝ) - (w r : ℝ)) :=
      (srHY_antitone srR hsrR srHY hsrHY) z23 z25 (by positivity) (sub_nonneg.mpr (Nat.cast_le.mpr z17))
    have z27 := (srHY_w_step_H4 srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY cwY hcwY) z23 (le_refl z) z4 z5 (Nat.cast_nonneg _) (Nat.cast_le.mpr z17)
    have hstep : srHDef d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r) - H0 - (w r : ℝ) - s ≤
        -g_y * ((1 - y) / b1) + (if δ ≤ 0 then 0 else cK * K * δ) := by
      rw [z18]
      by_cases hzt : y_thr ≤ z
      · have hcw := hcw_ge z hzt z24
        have z33 := (srHY_lip_to_yhi_H4 srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY) z8 z9 z10 z22 z24 z4 z5 hH4; dsimp only at z33
        have z34 : y_hi - z ≤ ((if δ ≤ 0 then 0 else 2 * δ) + (w r : ℝ) + s) / (D * b1) := by
          have hDb1 : 0 ≤ D * b1 := mul_nonneg (le_of_lt z3) (le_of_lt z2)
          rcases le_total y_hi y_eff with hge | hle
          · have : z = y_hi := min_eq_right hge
            rw [this, sub_self]; refine div_nonneg ?_ hDb1; split_ifs with hδ <;> linarith only [hδ, hs_nn, Nat.cast_nonneg (α := ℝ) (w r)]
          · have : z = y_eff := min_eq_left hle
            rw [this]
            have h1 : y_hi - y_eff ≤ y_hi - ys' := by linarith only [le_max_right (0 : ℝ) ys']
            have h2 : (2 * δ + (w r : ℝ) + s) / (D * b1) ≤ ((if δ ≤ 0 then 0 else 2 * δ) + (w r : ℝ) + s) / (D * b1) := by
              refine div_le_div_of_nonneg_right ?_ hDb1; split_ifs with hδ <;> linarith only [hδ]
            linarith only [h1, h2, hyhi_sub]
        have z36 : srHY z (r0 : ℝ) (e : ℝ) - srHY y_hi (r0 : ℝ) (e : ℝ) ≤ (if δ ≤ 0 then 0 else 2 * K * δ) + K * (w r : ℝ) + K * s := by
          have h1 := le_trans z33 (mul_le_mul_of_nonneg_left z34 z13); dsimp only [K]
          split_ifs at h1 ⊢
          · linarith only [h1, show L_y * ((0 + (w r : ℝ) + s) / (D * b1)) = L_y / (D * b1) * (w r : ℝ) + L_y / (D * b1) * s by ring]
          · linarith only [h1, show L_y * ((2 * δ + (w r : ℝ) + s) / (D * b1)) = 2 * (L_y / (D * b1)) * δ + L_y / (D * b1) * (w r : ℝ) + L_y / (D * b1) * s by ring]
        have hws : (K - cwY z (5 * (r0 : ℝ) / (5 + z)) (e : ℝ)) * (w r : ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith only [hcw]) (Nat.cast_nonneg _)
        have hks : K * s - s ≤ 0 := by nlinarith only [hK_lt1, hs_nn]
        have hckd : (if δ ≤ 0 then 0 else 2 * K * δ) ≤ (if δ ≤ 0 then 0 else cK * K * δ) := by
          split_ifs with hδ; · rfl
          · push Not at hδ; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcK2 z14) (le_of_lt hδ)
        linarith only [z20', z26, z27, z36, hws, hks, hckd]
      · push Not at hzt
        have hzy : z < y := lt_of_lt_of_le hzt hy_thr_le
        have hz_eq : z = y_eff := min_eq_left (by by_contra h; push Not at h; have : z = y_hi := min_eq_right (le_of_lt h); linarith only [this, hzy, z10])
        have hy_sub_z : y - z ≤ δ / (D * b1) := by
          have hDb1 : 0 < D * b1 := mul_pos z3 z2
          have h1 : y - z ≤ y - ys' := by rw [hz_eq]; linarith only [le_max_right (0 : ℝ) ys']
          have h2 : (δ - (du r : ℝ)) / (D * b1) ≤ δ / (D * b1) :=
            div_le_div_of_nonneg_right (by linarith only [Nat.cast_nonneg (α := ℝ) (du r)]) (le_of_lt hDb1)
          linarith only [h1, h2, hys_sub]
        have hδ_pos : 0 < δ := by
          have hDb1 : 0 < D * b1 := mul_pos z3 z2
          have : 0 < δ / (D * b1) := by linarith only [hzy, hy_sub_z]
          exact (div_pos_iff_of_pos_right hDb1).mp this
        have hδ_ge : D * b1 * (y - y_thr) ≤ δ := by
          have hDb1 : 0 < D * b1 := mul_pos z3 z2
          have : y - y_thr ≤ δ / (D * b1) := by linarith only [hzt, hy_sub_z]
          have h3 := (le_div_iff₀ hDb1).mp this
          linarith only [h3]
        have hlip := (srHY_lip_y_H4 srR hsrR dRdA hdRdA dRde hdRde srHY hsrHY) z8 z22 (le_of_lt hzy) z4 z5 hH4; dsimp only at hlip
        have hlipK : srHY z (r0 : ℝ) (e : ℝ) - H0 ≤ K * δ := by
          have h1 := le_trans hlip (mul_le_mul_of_nonneg_left hy_sub_z z13)
          have h2 : L_y * (δ / (D * b1)) = K * δ := by dsimp only [K]; ring
          linarith only [h1, h2]
        have hcw0 : 0 ≤ cwY z (5 * (r0 : ℝ) / (5 + z)) (e : ℝ) :=
          (cwY_nonneg dRdA hdRdA dRde hdRde cwY hcwY) z23 (div_pos (by linarith only [z4]) (by linarith only [z23])) z5
        have hwr0 : -cwY z (5 * (r0 : ℝ) / (5 + z)) (e : ℝ) * (w r : ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith only [hcw0]) (Nat.cast_nonneg _)
        have hgyK : g_y * ((1 - y) / b1) ≤ (cK - 1) * K * δ := by
          have h1 : (cK - 1) * L_y * (y - y_thr) = (cK - 1) * K * (D * b1 * (y - y_thr)) := by
            dsimp only [K]; field_simp [ne_of_gt z3, ne_of_gt z2]
          have h2 : (cK - 1) * K * (D * b1 * (y - y_thr)) ≤ (cK - 1) * K * δ :=
            mul_le_mul_of_nonneg_left hδ_ge (mul_nonneg (by linarith only [hcK2]) z14)
          linarith only [hgy_le, h1, h2]
        rw [if_neg (not_le.mpr hδ_pos)]
        linarith only [z26, z27, hlipK, hwr0, hgyK, hs_nn]
    have z40 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep (le_of_lt z1)) (Nat.cast_nonneg (α := ℝ) (a r))
    have hδ_le_R : δ ≤ R_rem := by
      have h1 : (a r : ℝ) ≤ dm1 := Nat.cast_le.mpr (by have := (hvec r).1; omega)
      dsimp only [δ, R_rem]; linarith only [h1]
    change (a r : ℝ) * (2 * H0 + b * (srHDef d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r) - H0 - (w r : ℝ) - s)) ≤
      (a r : ℝ) * lead3 + b * (-0 * abar * (w r : ℝ) + (if δ ≤ 0 then -0 * δ * (w r : ℝ) else (a r : ℝ) * min (cK * K * R_rem) (cK * K * δ) + 0 * δ))
    by_cases hδ : δ ≤ 0
    · rw [if_pos hδ] at z40 ⊢
      have hid : (a r : ℝ) * (2 * H0 + b * (-g_y * ((1 - y) / b1) + 0)) = (a r : ℝ) * lead3 + b * (-0 * abar * (w r : ℝ) + -0 * δ * (w r : ℝ)) := by
        dsimp only [lead3]; ring
      linarith only [z40, hid]
    · rw [if_neg hδ] at z40 ⊢
      have z42 : min (cK * K * R_rem) (cK * K * δ) = cK * K * δ :=
        min_eq_right (mul_le_mul_of_nonneg_left hδ_le_R (mul_nonneg (by linarith only [hcK2]) z14))
      rw [z42]
      have hid : (a r : ℝ) * (2 * H0 + b * (-g_y * ((1 - y) / b1) + cK * K * δ)) =
          (a r : ℝ) * lead3 + b * (-0 * abar * (w r : ℝ) + ((a r : ℝ) * (cK * K * δ) + 0 * δ)) := by
        dsimp only [lead3]; ring
      linarith only [z40, hid]
end

lemma mobius_g_deriv {a A' c X' x : ℝ} (ha : 0 < a) (hA' : 0 < A') (hc : 0 ≤ c) (hX' : 0 < X') (hx : 0 ≤ x) :
    let X := fun t => c + X' * t
    let A := fun t => a + A' * t
    let B := fun t => a + A' * (c + X' * t)
    HasDerivAt (fun t => X t ^ 2 / (A t * B t))
      (X x * ((X' * a - A' * c) * B x + a * X' * A x) / (A x * B x) ^ 2) x := by
  intro X A B
  have hAx : 0 < A x := by dsimp only [A]; positivity
  have hBx : 0 < B x := by dsimp only [B]; positivity
  have hX : HasDerivAt X X' x := by
    have h1 := ((hasDerivAt_id x).const_mul X').const_add c
    simpa [X, id, mul_one] using h1
  have hA : HasDerivAt A A' x := by
    have h1 := ((hasDerivAt_id x).const_mul A').const_add a
    simpa [A, id, mul_one] using h1
  have hB : HasDerivAt B (A' * X') x := by
    have h1 := (hX.const_mul A').const_add a
    simpa [B] using h1
  have hnum : HasDerivAt (fun t => X t ^ 2) (2 * X x * X') x := by
    have h1 := hX.fun_pow 2
    simpa [mul_assoc, mul_comm, mul_left_comm] using h1
  have hden : HasDerivAt (fun t => A t * B t) (A' * B x + A x * (A' * X')) x := hA.mul hB
  have hq := hnum.div hden (ne_of_gt (mul_pos hAx hBx))
  have heq : ((2 * X x * X') * (A x * B x) - X x ^ 2 * (A' * B x + A x * (A' * X'))) / (A x * B x) ^ 2 =
      X x * ((X' * a - A' * c) * B x + a * X' * A x) / (A x * B x) ^ 2 := by
    dsimp only [X, A, B]; ring
  rw [← heq]; exact hq

lemma mobius_g_antitone {a A' c X' gL g : ℝ}
    (ha : 0 < a) (hA' : 0 < A') (hc : 0 ≤ c) (hX'0 : 0 < X') (hX'1 : X' ≤ 1)
    (hgL : 0 ≤ gL) (hg : gL ≤ g) (hcond : X' * a - A' * c + a ≤ 0) :
    (c + X' * g) / Real.sqrt ((a + A' * g) * (a + A' * (c + X' * g))) ≤
    (c + X' * gL) / Real.sqrt ((a + A' * gL) * (a + A' * (c + X' * gL))) := by
  let q : ℝ → ℝ := fun t => (c + X' * t) ^ 2 / ((a + A' * t) * (a + A' * (c + X' * t)))
  have hanti : AntitoneOn q (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · intro x hx
      exact (mobius_g_deriv ha hA' hc hX'0 (Set.mem_Ici.mp hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (mobius_g_deriv ha hA' hc hX'0 (le_of_lt (Set.mem_Ioi.mp hx))).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx; have hx0 : 0 ≤ x := le_of_lt (Set.mem_Ioi.mp hx)
      rw [(mobius_g_deriv ha hA' hc hX'0 hx0).deriv]
      have hN : (X' * a - A' * c) * (a + A' * (c + X' * x)) + a * X' * (a + A' * x) ≤ 0 := by
        have hid : (X' * a - A' * c) * (a + A' * (c + X' * x)) + a * X' * (a + A' * x) =
            (X' * a - A' * c) * (a + A' * c) + a ^ 2 * X' + A' * X' * (X' * a - A' * c + a) * x := by ring
        rw [hid]
        have h1a : (X' * a - A' * c) * (a + A' * c) ≤ (-a) * (a + A' * c) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h1 : (X' * a - A' * c) * (a + A' * c) + a ^ 2 * X' ≤ 0 := by
          have h_aac : 0 ≤ a * A' * c := by positivity
          have h_a1x : 0 ≤ a ^ 2 * (1 - X') := mul_nonneg (sq_nonneg a) (by linarith only [hX'1])
          linarith only [h1a, h_aac, h_a1x]
        have h2 : A' * X' * (X' * a - A' * c + a) * x ≤ 0 := by
          have : A' * X' * (X' * a - A' * c + a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_of_lt hA') (le_of_lt hX'0)) hcond
          exact mul_nonpos_of_nonpos_of_nonneg this hx0
        linarith only [h1, h2]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hN) (sq_nonneg _)
  have hq : q g ≤ q gL := hanti hgL (le_trans hgL hg) hg
  have hg0 : 0 ≤ g := le_trans hgL hg
  have h1 : 0 ≤ (c + X' * g) / Real.sqrt ((a + A' * g) * (a + A' * (c + X' * g))) := by positivity
  have h2 : 0 ≤ (c + X' * gL) / Real.sqrt ((a + A' * gL) * (a + A' * (c + X' * gL))) := by positivity
  have hsq : ((c + X' * g) / Real.sqrt ((a + A' * g) * (a + A' * (c + X' * g)))) ^ 2 ≤
             ((c + X' * gL) / Real.sqrt ((a + A' * gL) * (a + A' * (c + X' * gL)))) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; exact hq
  nlinarith only [hsq, h1, h2]

lemma mobius_g_quasiconvex {a A' c X' gL g gR : ℝ}
    (ha : 0 < a) (hA' : 0 < A') (hc : 0 ≤ c) (hX'0 : 0 < X') (hX'1 : X' ≤ 1)
    (hgL : 0 ≤ gL) (h1 : gL ≤ g) (h2 : g ≤ gR) :
    (c + X' * g) / Real.sqrt ((a + A' * g) * (a + A' * (c + X' * g))) ≤
    max ((c + X' * gL) / Real.sqrt ((a + A' * gL) * (a + A' * (c + X' * gL))))
        ((c + X' * gR) / Real.sqrt ((a + A' * gR) * (a + A' * (c + X' * gR)))) := by
  by_cases hcond : X' * a - A' * c + a ≤ 0
  · exact le_trans (mobius_g_antitone ha hA' hc hX'0 hX'1 hgL h1 hcond) (le_max_left _ _)
  · push Not at hcond
    let q : ℝ → ℝ := fun t => (c + X' * t) ^ 2 / ((a + A' * t) * (a + A' * (c + X' * t)))
    let N : ℝ → ℝ := fun t => (X' * a - A' * c) * (a + A' * (c + X' * t)) + a * X' * (a + A' * t)
    have hN_mono : ∀ x y, x ≤ y → N x ≤ N y := fun x y hxy => by
      have hid : N y - N x = A' * X' * (X' * a - A' * c + a) * (y - x) := by dsimp only [N]; ring
      have : 0 ≤ A' * X' * (X' * a - A' * c + a) * (y - x) := mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hA') (le_of_lt hX'0)) (le_of_lt hcond)) (by linarith)
      linarith
    have hq_le : q g ≤ max (q gL) (q gR) := by
      rcases le_or_gt (N g) 0 with hNg | hNg
      · have hanti : AntitoneOn q (Set.Icc gL g) := by
          apply antitoneOn_of_deriv_nonpos (convex_Icc gL g)
          · intro x hx; exact (mobius_g_deriv ha hA' hc hX'0 (le_trans hgL hx.1)).continuousAt.continuousWithinAt
          · intro x hx; rw [interior_Icc] at hx; exact (mobius_g_deriv ha hA' hc hX'0 (le_trans hgL (le_of_lt hx.1))).differentiableAt.differentiableWithinAt
          · intro x hx; rw [interior_Icc] at hx; have hx0 : 0 ≤ x := le_trans hgL (le_of_lt hx.1)
            rw [(mobius_g_deriv ha hA' hc hX'0 hx0).deriv]
            have hNx : N x ≤ 0 := le_trans (hN_mono x g (le_of_lt hx.2)) hNg
            exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hNx) (sq_nonneg _)
        exact le_trans (hanti ⟨le_refl gL, h1⟩ ⟨h1, le_refl g⟩ h1) (le_max_left _ _)
      · have hmono : MonotoneOn q (Set.Icc g gR) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc g gR)
          · intro x hx; exact (mobius_g_deriv ha hA' hc hX'0 (le_trans hgL (le_trans h1 hx.1))).continuousAt.continuousWithinAt
          · intro x hx; rw [interior_Icc] at hx; exact (mobius_g_deriv ha hA' hc hX'0 (le_trans hgL (le_trans h1 (le_of_lt hx.1)))).differentiableAt.differentiableWithinAt
          · intro x hx; rw [interior_Icc] at hx; have hx0 : 0 ≤ x := le_trans hgL (le_trans h1 (le_of_lt hx.1))
            rw [(mobius_g_deriv ha hA' hc hX'0 hx0).deriv]
            have hNx : 0 ≤ N x := le_trans (le_of_lt hNg) (hN_mono g x (le_of_lt hx.1))
            exact div_nonneg (mul_nonneg (by positivity) hNx) (sq_nonneg _)
        exact le_trans (hmono ⟨le_refl g, h2⟩ ⟨h2, le_refl gR⟩ h2) (le_max_right _ _)
    have hg0 : 0 ≤ g := le_trans hgL h1
    have hgR0 : 0 ≤ gR := le_trans hg0 h2
    have hnn : ∀ t, 0 ≤ t → 0 ≤ (c + X' * t) / Real.sqrt ((a + A' * t) * (a + A' * (c + X' * t))) := fun t ht => by positivity
    rcases le_max_iff.mp hq_le with hL | hR
    · refine le_trans ?_ (le_max_left _ _)
      have hsq : ((c + X' * g) / Real.sqrt ((a + A' * g) * (a + A' * (c + X' * g)))) ^ 2 ≤
                 ((c + X' * gL) / Real.sqrt ((a + A' * gL) * (a + A' * (c + X' * gL)))) ^ 2 := by
        rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; exact hL
      nlinarith only [hsq, hnn g hg0, hnn gL hgL]
    · refine le_trans ?_ (le_max_right _ _)
      have hsq : ((c + X' * g) / Real.sqrt ((a + A' * g) * (a + A' * (c + X' * g)))) ^ 2 ≤
                 ((c + X' * gR) / Real.sqrt ((a + A' * gR) * (a + A' * (c + X' * gR)))) ^ 2 := by
        rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; exact hR
      nlinarith only [hsq, hnn g hg0, hnn gR hgR0]

lemma exact_T3_inv_step_le {p pL F_cur F_hi d d_hi : ℝ}
    (hp : 0 < p) (hpL0 : 0 ≤ pL) (hpL : pL ≤ p) (hF0 : 0 ≤ F_cur) (hF1 : p * F_cur ≤ 1)
    (hF : F_cur ≤ F_hi) (hd0 : 0 ≤ d) (hd : d ≤ d_hi) :
    (d + F_cur) / (1 + p * d) ≤ (d_hi + F_hi) / (1 + pL * d_hi) := by
  have hd_hi : 0 ≤ d_hi := le_trans hd0 hd
  have h1 : 0 < 1 + p * d := by nlinarith
  have h2 : 0 < 1 + p * d_hi := by nlinarith
  have h3 : 0 < 1 + pL * d_hi := by nlinarith
  have hs1 : (d + F_cur) / (1 + p * d) ≤ (d_hi + F_cur) / (1 + p * d_hi) := by
    rw [div_le_div_iff₀ h1 h2]
    have hid : (d_hi + F_cur) * (1 + p * d) - (d + F_cur) * (1 + p * d_hi) = (d_hi - d) * (1 - p * F_cur) := by ring
    nlinarith [mul_nonneg (by linarith : 0 ≤ d_hi - d) (by linarith : 0 ≤ 1 - p * F_cur)]
  have hs2 : (d_hi + F_cur) / (1 + p * d_hi) ≤ (d_hi + F_hi) / (1 + pL * d_hi) :=
    le_trans (div_le_div_of_nonneg_right (by linarith) (le_of_lt h2))
      (div_le_div_of_nonneg_left (by linarith) h3 (by nlinarith))
  exact le_trans hs1 hs2

end Analytic

end OMA.R_mo_264127_R1_H2_R1_H4_R1
