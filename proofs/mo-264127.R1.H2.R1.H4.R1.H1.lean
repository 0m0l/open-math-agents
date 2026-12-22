import OMAReductions.R_mo_264127_R1_H2_R1_H4_R1
import Mathlib

open scoped BigOperators

namespace OMA.H4R1H1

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

private lemma hsrR_eq : ∀ A e, srR A e = if A + e = 0 then 0 else A * e * (A ^ 2 + 3 * A * e + e ^ 2) / (A + e) ^ 3 := fun _ _ => rfl
private lemma hdRdA_eq : ∀ A e, dRdA A e = e ^ 3 * (4 * A + e) / (A + e) ^ 4 := fun _ _ => rfl
private lemma hdRde_eq : ∀ A e, dRde A e = A ^ 3 * (4 * e + A) / (A + e) ^ 4 := fun _ _ => rfl
private lemma hsrHY_eq : ∀ ys a0 ae, srHY ys a0 ae = let A := 5 * a0 / (5 + ys); let β := 16 * ys / (16 * ys + 1); (1 - β) * min A ae + β * srR A ae := fun _ _ _ => rfl
private lemma hsrHDef_eq : ∀ d k a1 a0 ae, srHDef d k a1 a0 ae = if a1 ≤ d - k then min (a0 : ℝ) ae else let ys := ((a1 : ℝ) - ↑(d - k)) / (↑(d - 2) * ↑(d - k)); let A := 5 * (a0 : ℝ) / (5 + ys); let β := 16 * ys / (16 * ys + 1); (1 - β) * min A ae + β * srR A ae := by intro d k a1 a0 ae; unfold srHDef srR; split_ifs <;> rfl
private lemma hthDef_eq : ∀ d k a1 a0 ae, thDef d k a1 a0 ae = if k ≤ d - 2 then (((a1 : ℝ) + srHDef d k a1 a0 ae) / ↑(d - k) - k) / ↑(d - 1 - k) else 0 := fun _ _ _ _ _ => rfl
private lemma hxVDef_eq : ∀ d k θ, xVDef d k θ = (k : ℝ) + θ * ((d : ℝ) - 1 - k) := fun _ _ _ => rfl
private lemma hcwY_eq : ∀ z A0 e, cwY z A0 e = let c := 5 / (5 + z); let β := 16 * z / (16 * z + 1); (1 - c) + β * (c * (1 - dRdA A0 e) + dRde A0 e) := fun _ _ _ => rfl
private lemma hValidAlpha_eq : ∀ d m r1 r0 e α, ValidAlpha d m r1 r0 e α ↔ 0 ≤ α ∧ ∀ (a du w : Fin (d - m) → ℕ), (∑ r, a r = r1) → (∑ r, w r = e) → (∀ r, a r + du r + w r ≤ d - 1 ∧ du r ≤ d - m - 1 ∧ r1 - a r + du r + (e - w r) ≤ (d - 1) * (d - m - 1)) → -α ≤ ∑ r, (a r : ℝ) * (thDef d m r1 r0 e - thDef d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r)) := fun _ _ _ _ _ _ => Iff.rfl
private lemma hom4_v_eq : ∀ v, om4_v v = v ^ 2 * (v + 2) / (v + 1) ^ 3 := fun _ => rfl
private lemma homdA4_v_eq : ∀ v, omdA4_v v = v ^ 2 * (v ^ 2 + 4 * v + 6) / (v + 1) ^ 4 := fun _ => rfl
private lemma hde4_v_eq : ∀ v, de4_v v = v ^ 3 * (v + 4) / (v + 1) ^ 4 := fun _ => rfl

private lemma dRdA_le_one {A e : ℝ} (hA : 0≤ A) (he : 0≤ e) (hpos : 0< A+e) : dRdA A e≤ 1 :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1.dRdA_le_one dRdA hdRdA_eq hA he hpos
private lemma srR_le_min' {A e : ℝ} (hA : 0≤ A) (he : 0≤ e) : srR A e≤ min A e :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1.srR_le_min' srR hsrR_eq hA he
private lemma cwY_nonneg {z A0 e : ℝ} (hz : 0≤ z) (hA0 : 0< A0) (he : 0< e) : 0≤ cwY z A0 e :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1.cwY_nonneg dRdA hdRdA_eq dRde hdRde_eq cwY hcwY_eq hz hA0 he
private lemma validAlpha_of_a1_H4 (d m r1 r0 e : ℕ)
 (hd : 8≤ d) (hmd : m+3≤ d) (hr1 : d - m< r1) (hr0 : 1≤ r0) (he : 1≤ e)
 (hr1e : r1+e≤ (d - 1)*(d - m))
 (hH4 : 5*(r0 : ℝ)≤ (5+((r1 : ℝ) - ↑(d - m)) / (↑(d - 2)*↑(d - m)))*(e : ℝ))
 (lam : ℝ) (hlam_nn : 0≤ lam) (hlam_le2 : lam≤ 2)
 (hlam_cw : lam≤ cwY (max 0 ((((r1 : ℝ) - ↑(d - m)) / (↑(d - 2)*↑(d - m)) - 1 / ↑(d - m)) / (1 - 1 / ↑(d - m))))
  (5*(r0 : ℝ) / (5+((r1 : ℝ) - ↑(d - m)) / (↑(d - 2)*↑(d - m)))) (e : ℝ)) : let b : ℝ := (d - m : ℕ)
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
   (max 0 ((2*H0*abar+b*((abar*K) ^ 2 / (4*(2 - K))) - (lam*abar - pen)*(e : ℝ)) / (b1*b2)))) :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1.validAlpha_of_a1_H4 srR hsrR_eq dRdA hdRdA_eq dRde hdRde_eq srHY hsrHY_eq srHDef hsrHDef_eq thDef hthDef_eq cwY hcwY_eq ValidAlpha hValidAlpha_eq d m r1 r0 e hd hmd hr1 hr0 he hr1e hH4 lam hlam_nn hlam_le2 hlam_cw
private lemma one_sub_prod_le_sum {ι : Type*} (s : Finset ι) (f : ι→ ℝ)
 (hf0 : ∀ i ∈ s,0≤ f i) (hf1 : ∀ i ∈ s,f i≤ 1) : 1 - ∏ i ∈ s,(1 - f i)≤ ∑ i ∈ s,f i :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1.one_sub_prod_le_sum s f hf0 hf1
private lemma B1_nonneg (d m : ℕ) (θ0 : ℝ) (hθ0_le1 : θ0≤ 1) (hx0_gt1 : 1< xVDef d m θ0) : 0≤ ∑ j ∈ Finset.Ico (m+1) (d - 1),↑(d - 1 - j) / (xVDef d j θ0*(xVDef d j θ0 - 1)) :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1.B1_nonneg xVDef hxVDef_eq d m θ0 hθ0_le1 hx0_gt1
private lemma H4_base_facts (d m r1 r0 e : ℕ)
 (hd : 8≤ d) (hm : 1≤ m) (hmd : m+3≤ d) (hr1 : d - m< r1) (hr0 : 1≤ r0) (he : 1≤ e)
 (hr1e : r1+e≤ (d - 1)*(d - m))
 (hH4 : 5*(r0 : ℝ)≤ (5+((r1 : ℝ) - ↑(d - m)) / (↑(d - 2)*↑(d - m)))*(e : ℝ)) : let b : ℝ := ↑(d - m)
 let b1 : ℝ := ↑(d - m - 1)
 let b2 : ℝ := ↑(d - m - 2)
 let D : ℝ := ↑(d - 2)
 let y : ℝ := ((r1 : ℝ) - b) / (D*b)
 let A0 : ℝ := 5*(r0 : ℝ) / (5+y)
 let H0 : ℝ := srHDef d m r1 r0 e
 let θ0 : ℝ := thDef d m r1 r0 e
 H0=srHY y (r0 : ℝ) (e : ℝ)∧b*xVDef d m θ0=(r1 : ℝ)+H0∧xVDef d m θ0=((r1 : ℝ)+H0) / b∧xVDef d (m+1) θ0=(b2*xVDef d m θ0+(D+1)) / b1∧xVDef d (m+2) θ0=((b2 - 1)*xVDef d m θ0+2*(D+1)) / b1∧0≤ H0∧H0≤ A0∧A0≤ (e : ℝ)∧H0≤ (r0 : ℝ)∧1< xVDef d m θ0∧xVDef d m θ0≤ D+1∧θ0≤ 1∧(∑ j ∈ Finset.Ico (m+1) (d - 1),↑(d - 1 - j) / (xVDef d j θ0*(xVDef d j θ0 - 1)))≤ b1*((D+1)*b2 / (D*(xVDef d m θ0+(D+1)))) / xVDef d m θ0 :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1.H4_base_facts srR hsrR_eq srHY hsrHY_eq srHDef hsrHDef_eq thDef hthDef_eq xVDef hxVDef_eq d m r1 r0 e hd hm hmd hr1 hr0 he hr1e hH4
private lemma dmu_bound_H4_le_D (d m r1 r0 e c : ℕ)
 (hd : 8≤ d) (hmd : m+3≤ d) (hr1 : d - m< r1) (hr0 : 1≤ r0) (he : 1≤ e)
 (hr1e : r1+e≤ (d - 1)*(d - m))
 (_hc_b : c≤ d - m) (hc_D : c≤ d - 2) (hc_e : c≤ e)
 (hH4 : 5*(r0 : ℝ)≤ (5+((r1 : ℝ) - ↑(d - m)) / (↑(d - 2)*↑(d - m)))*(e : ℝ)) : let b : ℝ := ↑(d - m)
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
  OMA.R_mo_264127_R1_H2_R1_H4_R1.dmu_bound_H4_le_D srR hsrR_eq dRdA hdRdA_eq dRde hdRde_eq srHY hsrHY_eq srHDef hsrHDef_eq d m r1 r0 e c hd hmd hr1 hr0 he hr1e _hc_b hc_D hc_e hH4
private lemma dmu_bound_H4_eq_Dp1 (d m r1 r0 e : ℕ)
 (hd : 8≤ d) (hm : 1≤ m) (hmd : m+3≤ d) (hr1 : d - m< r1) (hr0 : 1≤ r0) (he : 1≤ e)
 (hr1e : r1+e≤ (d - 1)*(d - m))
 (hc_b : d - 1≤ d - m) (hc_e : d - 1≤ e)
 (hH4 : 5*(r0 : ℝ)≤ (5+((r1 : ℝ) - ↑(d - m)) / (↑(d - 2)*↑(d - m)))*(e : ℝ)) : let b : ℝ := ↑(d - m)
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
  OMA.R_mo_264127_R1_H2_R1_H4_R1.dmu_bound_H4_eq_Dp1 srR hsrR_eq dRdA hdRdA_eq dRde hdRde_eq srHY hsrHY_eq srHDef hsrHDef_eq d m r1 r0 e hd hm hmd hr1 hr0 he hr1e hc_b hc_e hH4
private lemma S2_riemann_bound (b1 : ℕ) (hb1 : 3≤ b1) {P Q : ℝ} (hP : 0< P) (hQ : 0< Q) : let h : ℝ := 1 / (b1 : ℝ)
 let a : ℝ := 1 / (b1 : ℝ)
 let c : ℝ := ((b1 - 1 : ℕ) : ℝ) / (b1 : ℝ)
 let g : ℝ→ ℝ := fun t => t / (P+t*Q) ^ 2
 let I : ℝ := (Real.log ((P+c*Q) / (P+a*Q)) - P*(c - a)*Q / ((P+a*Q)*(P+c*Q))) / Q ^ 2
 let S2 : ℝ := ∑ k ∈ Finset.Ico 1 (b1 - 1),h*g ((k : ℝ) / (b1 : ℝ))
 (P≤ a*Q→ I≤ S2)∧(I+h*g a - h*(1 / (4*P*Q))≤ S2)∧(c*Q≤ P→ I+h*g a - h*g c≤ S2) :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1.S2_riemann_bound b1 hb1 hP hQ
private lemma sum_Ico_telescope (F : ℕ→ ℝ) {a b : ℕ} (hab : a≤ b) : ∑ k ∈ Finset.Ico a b,(F k - F (k+1))=F a - F b :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1.sum_Ico_telescope F hab
private lemma P1_shifted_id (d m : ℕ) (θ0 θW : ℝ)
 (hmd : m+3≤ d) (hθ0W : θ0≤ θW) (hθW1 : θW≤ 1) (hx0_gt1 : 1< xVDef d m θ0) : let D1 : ℝ := ↑(d - 1)
 let p : ℝ := 1 / D1
 let b1N : ℕ := d - 1 - m
 let X0 : ℝ := xVDef d m θ0 / D1
 let XW : ℝ := xVDef d m θW / D1
 let Xk : ℕ→ ℝ := fun k => X0+(k : ℝ) / (b1N : ℝ)*(1 - X0)
 let XWk : ℕ→ ℝ := fun k => XW+(k : ℝ) / (b1N : ℝ)*(1 - XW)
 ∏ j ∈ Finset.Ico (m+1) (d - 1),xVDef d j θW*(xVDef d j θ0 - 1) / (xVDef d j θ0*(xVDef d j θW - 1))=((Xk 1 - p) / Xk 1)*(XWk (b1N - 1) / (XWk (b1N - 1) - p))*∏ k ∈ Finset.Ico 1 (b1N - 1),(1+p*((Xk (k+1) - XWk k) / (Xk (k+1)*(XWk k - p)))) :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1.P1_shifted_id xVDef hxVDef_eq d m θ0 θW hmd hθ0W hθW1 hx0_gt1
private lemma om4_eq {A e : ℝ} (hA : 0< A) (he : 0< e) : (A - srR A e) / A=om4_v (A / e) :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1.om4_eq srR hsrR_eq om4_v hom4_v_eq hA he
private lemma omdA4_eq {A e : ℝ} (hA : 0< A) (he : 0< e) : 1 - dRdA A e=omdA4_v (A / e) :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1.omdA4_eq dRdA hdRdA_eq omdA4_v homdA4_v_eq hA he
private lemma de4_eq {A e : ℝ} (hA : 0< A) (he : 0< e) : dRde A e=de4_v (A / e) :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1.de4_eq dRde hdRde_eq de4_v hde4_v_eq hA he
private lemma om4_v_le_3_8 {v : ℝ} (hv0 : 0≤ v) (hv1 : v≤ 1) : om4_v v≤ 3 / 8 :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1.om4_v_le_3_8 om4_v hom4_v_eq hv0 hv1
private lemma om4_v_div_v_le {v : ℝ} (hv0 : 0≤ v) : om4_v v≤ (2 / 5)*v :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1.om4_v_div_v_le om4_v hom4_v_eq hv0
private lemma P1_Rprod_bound (d m : ℕ) (θ0 θW : ℝ)
 (hm : 1≤ m) (hb5 : m+5≤ d) (hθ0W : θ0≤ θW) (hθW1 : θW≤ 1) (hx0_gt1 : 1< xVDef d m θ0) (hX0_lt1 : xVDef d m θ0 / ↑(d - 1)< 1) : let D1 : ℝ := ↑(d - 1)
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
  p*T1n_sp≤ 1→ 1+p*((pos_b*K_T1+t_neg*(1 - w)*S2_val)*(1 - p*T1n_sp) - T1n_sp)≤ Rprod) :=
  OMA.R_mo_264127_R1_H2_R1_H4_R1.P1_Rprod_bound xVDef hxVDef_eq d m θ0 θW hm hb5 hθ0W hθW1 hx0_gt1 hX0_lt1

lemma dRde_le_one {A e : ℝ} (hA : 0≤ A) (he : 0≤ e) (hpos : 0< A+e) :
 dRde A e≤ 1 := by
 unfold dRde;rw [div_le_one (pow_pos hpos 4)];have hid : (A+e) ^ 4 - A ^ 3*(4*e+A)=e ^ 2*(6*A ^ 2+4*A*e+e ^ 2) := by ring
 have hnn : 0≤ e ^ 2*(6*A ^ 2+4*A*e+e ^ 2) := by positivity
 linarith

lemma one_sub_P1_le (d m : ℕ) (θ0 θW : ℝ) (hm3 : m+3≤ d)
 (hθ0_le1 : θ0≤ 1) (hx0_gt1 : 1< xVDef d m θ0) :
 let B1 := ∑ j ∈ Finset.Ico (m+1) (d - 1),↑(d - 1 - j) / (xVDef d j θ0*(xVDef d j θ0 - 1))
 let P1 := ∏ j ∈ Finset.Ico (m+1) (d - 1),xVDef d j (max θ0 θW)*(xVDef d j θ0 - 1) / (xVDef d j θ0*(xVDef d j (max θ0 θW) - 1))
 1 - P1≤ max 0 (θW - θ0)*B1 := by
 intro B1 P1;set Δ : ℝ := max 0 (θW - θ0);have hΔ_nn : 0≤ Δ := le_max_left _ _;have hmx : max θ0 θW=θ0+Δ := by
  dsimp only [Δ];rcases le_total θW θ0 with h | h
  · rw [max_eq_left h,max_eq_left (by linarith)];ring
  · rw [max_eq_right h,max_eq_right (by linarith)];ring
 have z0 : ∀ j ∈ Finset.Ico (m+1) (d - 1),1< xVDef d j θ0 := by
  intro j hj;simp only [Finset.mem_Ico] at hj;have z1 : xVDef d j θ0 - xVDef d m θ0=((j : ℝ) - (m : ℝ))*(1 - θ0) := by
   unfold xVDef;ring
  have hjm : (0 : ℝ)≤ (j : ℝ) - (m : ℝ) := by
   have : (m : ℝ)≤ (j : ℝ) := Nat.cast_le.mpr (by omega);linarith
  nlinarith
 have z2 : ∀ j ∈ Finset.Ico (m+1) (d - 1),xVDef d j (max θ0 θW)*(xVDef d j θ0 - 1) / (xVDef d j θ0*(xVDef d j (max θ0 θW) - 1))=1 - ((d - 1 - j : ℕ) : ℝ)*Δ / (xVDef d j θ0*(xVDef d j (max θ0 θW) - 1)) := by
  intro j hj;simp only [Finset.mem_Ico] at hj;have hxj0 : 1< xVDef d j θ0 := z0 j (Finset.mem_Ico.mpr hj);have hxjm : xVDef d j (max θ0 θW)=xVDef d j θ0+((d - 1 - j : ℕ) : ℝ)*Δ := by
   rw [hmx];unfold xVDef;have z3 : (d : ℝ) - 1 - (j : ℝ)=((d - 1 - j : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)];simp
   rw [z3];ring
  have z4 : 1< xVDef d j (max θ0 θW) := by
   rw [hxjm];have : 0≤ ((d - 1 - j : ℕ) : ℝ)*Δ := by positivity
   linarith
  rw [hxjm];field_simp [ne_of_gt (by linarith : 0< xVDef d j θ0),ne_of_gt (by linarith : 0< xVDef d j θ0+((d - 1 - j : ℕ) : ℝ)*Δ - 1)];ring
 have z5 : P1=∏ j ∈ Finset.Ico (m+1) (d - 1),(1 - ((d - 1 - j : ℕ) : ℝ)*Δ / (xVDef d j θ0*(xVDef d j (max θ0 θW) - 1))) := Finset.prod_congr rfl z2;rw [z5];have hf0 : ∀ j ∈ Finset.Ico (m+1) (d - 1),0≤ ((d - 1 - j : ℕ) : ℝ)*Δ / (xVDef d j θ0*(xVDef d j (max θ0 θW) - 1)) := by
  intro j hj;have hxj0 := z0 j hj;have hxjm : xVDef d j θ0≤ xVDef d j (max θ0 θW) := by
   rw [hmx];unfold xVDef;simp only [Finset.mem_Ico] at hj;have h1 : (0 : ℝ)≤ (d : ℝ) - 1 - (j : ℝ) := by
    have : (j : ℝ)+1≤ (d : ℝ) := by exact_mod_cast (by omega : j+1≤ d)
    linarith
   nlinarith
  have z6 : 0< xVDef d j θ0 := by linarith
  have z7 : 0< xVDef d j (max θ0 θW) - 1 := by linarith
  positivity
 have hf1 : ∀ j ∈ Finset.Ico (m+1) (d - 1),((d - 1 - j : ℕ) : ℝ)*Δ / (xVDef d j θ0*(xVDef d j (max θ0 θW) - 1))≤ 1 := by
  intro j hj;have hxj0 := z0 j hj;simp only [Finset.mem_Ico] at hj;have hxjm : xVDef d j (max θ0 θW)=xVDef d j θ0+((d - 1 - j : ℕ) : ℝ)*Δ := by
   rw [hmx];unfold xVDef;have z3 : (d : ℝ) - 1 - (j : ℝ)=((d - 1 - j : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)];simp
   rw [z3];ring
  have z8 : 0< xVDef d j θ0*(xVDef d j (max θ0 θW) - 1) := by
   rw [hxjm];have hnn : 0≤ ((d - 1 - j : ℕ) : ℝ)*Δ := by positivity
   have h1 : 0< xVDef d j θ0 := by linarith
   have h2 : 0< xVDef d j θ0+((d - 1 - j : ℕ) : ℝ)*Δ - 1 := by linarith
   exact mul_pos h1 h2
  rw [div_le_one z8,hxjm];nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (d - 1 - j)) hΔ_nn]
 refine le_trans (one_sub_prod_le_sum _ _ hf0 hf1) ?_
 rw [Finset.mul_sum];refine Finset.sum_le_sum fun j hj => ?_;have hxj0 := z0 j hj;simp only [Finset.mem_Ico] at hj;have hxjm : xVDef d j θ0≤ xVDef d j (max θ0 θW) := by
  rw [hmx];unfold xVDef;have h1 : (0 : ℝ)≤ (d : ℝ) - 1 - (j : ℝ) := by
   have : (j : ℝ)+1≤ (d : ℝ) := by exact_mod_cast (by omega : j+1≤ d)
   linarith
  nlinarith
 have hrew : Δ*(((d - 1 - j : ℕ) : ℝ) / (xVDef d j θ0*(xVDef d j θ0 - 1)))=((d - 1 - j : ℕ) : ℝ)*Δ / (xVDef d j θ0*(xVDef d j θ0 - 1)) := by ring
 rw [hrew];exact div_le_div_of_nonneg_left (by positivity)
  (mul_pos (by linarith) (by linarith))
  (mul_le_mul_of_nonneg_left (by linarith) (by linarith))

lemma log_series_ge {t : ℝ} (ht0 : 0≤ t) (ht1 : t< 1) :
 2*(t+t ^ 3 / 3+t ^ 5 / 5+t ^ 7 / 7)≤ Real.log ((1+t) / (1 - t)) := by
 let g : ℝ→ ℝ := fun u =>
  Real.log (1+u) - Real.log (1 - u) - 2*(u+u ^ 3 / 3+u ^ 5 / 5+u ^ 7 / 7)
 have z0 : ContinuousOn g (Set.Icc 0 t) := by
  refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_) ?_
  · exact ContinuousOn.log (continuousOn_const.add continuousOn_id) (fun u hu => by linarith [hu.1])
  · exact ContinuousOn.log (continuousOn_const.sub continuousOn_id) (fun u hu => by linarith [hu.2])
  · fun_prop
 have z1 : ∀ u ∈ Set.Ioo 0 t,0≤ deriv g u := by
  intro u hu;have hu1 : 0< 1+u := by linarith [hu.1]
  have hu2 : 0< 1 - u := by linarith [hu.2]
  have hd1 : HasDerivAt (fun x : ℝ => Real.log (1+x)) (1 / (1+u)) u := by
   simpa using (hasDerivAt_id u).const_add 1 |>.log (ne_of_gt hu1)
  have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - u)) u := by
   have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
   simpa [neg_div] using hsub.log (ne_of_gt hu2)
  have hd3 : HasDerivAt (fun x : ℝ => 2*(x+x ^ 3 / 3+x ^ 5 / 5+x ^ 7 / 7))
   (2*(1+u ^ 2+u ^ 4+u ^ 6)) u := by
   have h1 := hasDerivAt_id u;have h3 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (u ^ 2) u := by
    simpa [show ((3 : ℕ) : ℝ)*u ^ (3 - 1) / 3=u ^ 2 by norm_num] using (hasDerivAt_pow 3 u).div_const (3 : ℝ)
   have h5 : HasDerivAt (fun x : ℝ => x ^ 5 / 5) (u ^ 4) u := by
    simpa [show ((5 : ℕ) : ℝ)*u ^ (5 - 1) / 5=u ^ 4 by norm_num] using (hasDerivAt_pow 5 u).div_const (5 : ℝ)
   have h7 : HasDerivAt (fun x : ℝ => x ^ 7 / 7) (u ^ 6) u := by
    simpa [show ((7 : ℕ) : ℝ)*u ^ (7 - 1) / 7=u ^ 6 by norm_num] using (hasDerivAt_pow 7 u).div_const (7 : ℝ)
   simpa using (((h1.add h3).add h5).add h7).const_mul (2 : ℝ)
  have hdg : HasDerivAt g (1 / (1+u) - (-1 / (1 - u)) - 2*(1+u ^ 2+u ^ 4+u ^ 6)) u := (hd1.sub hd2).sub hd3;rw [hdg.deriv];have heq : 1 / (1+u) - (-1 / (1 - u)) - 2*(1+u ^ 2+u ^ 4+u ^ 6)=2*u ^ 8 / ((1+u)*(1 - u)) := by
   field_simp [ne_of_gt hu1,ne_of_gt hu2];ring
  rw [heq];positivity
 have z2 : MonotoneOn g (Set.Icc 0 t) := monotoneOn_of_deriv_nonneg (convex_Icc 0 t) z0
  (fun u hu => by
   have hu' : u ∈ Set.Ioo 0 t := by rwa [interior_Icc] at hu
   have hu1 : 0< 1+u := by linarith [hu'.1]
   have hu2 : 0< 1 - u := by linarith [hu'.2]
   have hd1 : HasDerivAt (fun x : ℝ => Real.log (1+x)) (1 / (1+u)) u := by
    simpa using (hasDerivAt_id u).const_add 1 |>.log (ne_of_gt hu1)
   have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - u)) u := by
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
     simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    simpa [neg_div] using hsub.log (ne_of_gt hu2)
   have hd3 : DifferentiableAt ℝ (fun x : ℝ => 2*(x+x ^ 3 / 3+x ^ 5 / 5+x ^ 7 / 7)) u := by
    fun_prop
   exact ((hd1.differentiableAt.sub hd2.differentiableAt).sub hd3).differentiableWithinAt)
  (fun u hu => z1 u (by rwa [interior_Icc] at hu))
 have hg0 : g 0≤ g t := z2 (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0;have z3 : g 0=0 := by simp [g]
 have hlog : Real.log ((1+t) / (1 - t))=Real.log (1+t) - Real.log (1 - t) := Real.log_div (by linarith) (by linarith);dsimp only [g] at hg0;linarith

lemma om4_sub_de4_le {v : ℝ} (hv0 : 0≤ v) : om4_v v - de4_v v≤ 1 / 12 := by
 unfold om4_v de4_v;have hp3 : 0< (v+1) ^ 3 := pow_pos (by linarith) 3;have hp4 : 0< (v+1) ^ 4 := pow_pos (by linarith) 4;have hsub : v ^ 2*(v+2) / (v+1) ^ 3 - v ^ 3*(v+4) / (v+1) ^ 4=v ^ 2*(2 - v) / (v+1) ^ 4 := by
  field_simp [ne_of_gt hp3,ne_of_gt hp4];ring
 rw [hsub,div_le_div_iff₀ hp4 (by norm_num)];have hid : (v+1) ^ 4 - 12*(v ^ 2*(2 - v))=(v ^ 2 - 1) ^ 2+16*v*(v - 1 / 2) ^ 2 := by ring
 have hnn : 0≤ (v ^ 2 - 1) ^ 2+16*v*(v - 1 / 2) ^ 2 := by positivity
 linarith

lemma de4_le_5_6_omdA4 {v : ℝ} (hv0 : 0≤ v) (hv1 : v≤ 1) :
 de4_v v≤ 5 / 6*omdA4_v v := by
 unfold de4_v omdA4_v;have hp4 : 0< (v+1) ^ 4 := pow_pos (by linarith) 4;rw [← mul_div_assoc,div_le_div_iff₀ hp4 hp4];have hid : 5 / 6*(v ^ 2*(v ^ 2+4*v+6))*(v+1) ^ 4 - v ^ 3*(v+4)*(v+1) ^ 4=v ^ 2*(30 - 4*v - v ^ 2)*(v+1) ^ 4 / 6 := by ring
 have h1 : 0≤ 30 - 4*v - v ^ 2 := by nlinarith
 have hnn : 0≤ v ^ 2*(30 - 4*v - v ^ 2)*(v+1) ^ 4 / 6 := by positivity
 linarith

lemma log_two_ge : (6931 / 10000 : ℝ)≤ Real.log 2 := by
 have h := Real.log_two_gt_d9;linarith

lemma log_three_ge : (1098 / 1000 : ℝ)≤ Real.log 3 := by
 have h := log_series_ge (t := 1 / 2) (by norm_num) (by norm_num);have h3 : ((1+1 / 2) / (1 - 1 / 2) : ℝ)=3 := by norm_num
 rw [h3] at h;linarith

lemma log_five_ge : (1609 / 1000 : ℝ)≤ Real.log 5 := by
 have h2 := log_two_ge;have h54 := log_series_ge (t := 1 / 9) (by norm_num) (by norm_num);have heq : ((1+1 / 9) / (1 - 1 / 9) : ℝ)=5 / 4 := by norm_num
 rw [heq] at h54;have h5 : Real.log 5=Real.log (5 / 4)+2*Real.log 2 := by
  rw [Real.log_div (by norm_num) (by norm_num),show (4 : ℝ)=(2 : ℝ) ^ 2 by norm_num,Real.log_pow]
  push_cast;ring
 linarith

lemma log_ge_235 {r : ℝ} (a b c : ℕ) (h : (2 : ℝ) ^ a*(3 : ℝ) ^ b*(5 : ℝ) ^ c≤ r) :
 (a : ℝ)*(6931 / 10000)+(b : ℝ)*(1098 / 1000)+(c : ℝ)*(1609 / 1000)≤ Real.log r := by
 have hpos : 0< (2 : ℝ) ^ a*(3 : ℝ) ^ b*(5 : ℝ) ^ c := by positivity
 have hle := Real.log_le_log hpos h;rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at hle;have h2 := mul_le_mul_of_nonneg_left log_two_ge (Nat.cast_nonneg a);have h3 := mul_le_mul_of_nonneg_left log_three_ge (Nat.cast_nonneg b);have h5 := mul_le_mul_of_nonneg_left log_five_ge (Nat.cast_nonneg c);linarith only [hle,h2,h3,h5]

lemma H4_small_X0_dmu (d m r1 r0 e c : ℕ)
 (hd : 8≤ d) (hm : 1≤ m) (hmd : m+3≤ d) (hr1 : d - m< r1) (hr0 : 1≤ r0) (he : 1≤ e)
 (hr1e : r1+e≤ (d - 1)*(d - m))
 (hc_b : c≤ d - m) (hc_dm1 : c≤ d - 1) (hc_e : c≤ e)
 (hH4 : 5*(r0 : ℝ)≤ (5+((r1 : ℝ) - ↑(d - m)) / (↑(d - 2)*↑(d - m)))*(e : ℝ))
 (hX0_le : xVDef d m (thDef d m r1 r0 e) / ↑(d - 1)≤ 1 / 256) :
 let b : ℝ := ↑(d - m)
 let D : ℝ := ↑(d - 2)
 let dm1 : ℝ := ↑(d - 1)
 let p : ℝ := 1 / dm1
 let w : ℝ := 1 / b
 let y : ℝ := ((r1 : ℝ) - b) / (D*b)
 let A0 : ℝ := 5*(r0 : ℝ) / (5+y)
 let v : ℝ := A0 / (e : ℝ)
 let β0 : ℝ := 16*y / (16*y+1)
 let H0 : ℝ := srHDef d m r1 r0 e
 let HW : ℝ := srHDef d m (r1+c) (r0+d - 2 - c) (e - c)
 let dmu : ℝ := max 0 ((c : ℝ)+HW - H0)
 dmu≤ (e : ℝ)∧(1 - p)*(dmu / D)≤ 1∧(1 - p)*(dmu / D)≤ 1 - β0*de4_v v+w / 10 := by
 intro b D dm1 p w y A0 v β0 H0 HW dmu;have z0 := H4_base_facts d m r1 r0 e hd hm hmd hr1 hr0 he hr1e hH4;dsimp only at z0
 rcases z0 with ⟨_,hbx0,hx0_eq,_,_,hH0_nn,_,hA0_le_e,_,hx0_gt1,_,_,_⟩
 have hb3 : (3 : ℝ)≤ b := by dsimp only [b];exact_mod_cast (show 3≤ d - m by omega)
 have z1 : 0< b := by linarith
 have z2 : 0< D := Nat.cast_pos.mpr (by omega);have z3 : dm1=D+1 := by
  dsimp only [dm1,D];rw [show d - 1=d - 2+1 by omega,Nat.cast_add,Nat.cast_one]
 have z4 : 0< dm1 := by linarith only [z2,z3]
 have z5 : (0 : ℝ)< (r0 : ℝ) := Nat.cast_pos.mpr (by omega);have z6 : (0 : ℝ)< (e : ℝ) := Nat.cast_pos.mpr (by omega);have z7 : 0< y := by
  dsimp only [y];have : b< (r1 : ℝ) := by dsimp only [b];exact_mod_cast hr1
  exact div_pos (by linarith) (mul_pos z2 z1)
 have z8 : 0< A0 := by dsimp only [A0];positivity
 have z9 : p< 1 / 256 := by
  have h1 : p< xVDef d m (thDef d m r1 r0 e) / dm1 := by
   dsimp only [p];exact div_lt_div_of_pos_right hx0_gt1 z4
  exact lt_of_lt_of_le h1 hX0_le
 have z10 : (256 : ℝ)< dm1 := by
  have h1 : 1 / dm1< 1 / 256 := z9;rw [div_lt_iff₀ z4] at h1;linarith only [h1]
 have z11 : 1 - p=D / dm1 := by
  dsimp only [p];field_simp [ne_of_gt z4];linarith only [z3]
 have z12 : 0< 1 - p := by rw [z11];positivity
 have z13 : 1 - p≤ 1 := by rw [z11,div_le_one z4];linarith only [z3]
 have z14 : 0< v := div_pos z8 z6;have z15 : v≤ 1 := (div_le_one z6).mpr hA0_le_e;have hβ0_nn : 0≤ β0 := by dsimp only [β0];positivity
 have hβ0_le1 : β0≤ 1 := by dsimp only [β0];rw [div_le_one (by linarith only [z7])];linarith only [z7]
 have z16 : 0≤ de4_v v := by unfold de4_v;positivity
 have z17 : de4_v v≤ 1 := by
  have h1 := de4_eq z8 z6;have h2 := dRde_le_one (le_of_lt z8) (le_of_lt z6) (by linarith only [z8,z6]);linarith only [h1,h2]
 have z18 : 0< w := div_pos zero_lt_one z1;have z19 : w≤ 1 / 3 := by dsimp only [w];rw [div_le_div_iff₀ z1 (by norm_num)];linarith only [hb3]
 have z20 : y< xVDef d m (thDef d m r1 r0 e) / dm1 := by
  rw [hx0_eq,div_div];dsimp only [y];rw [div_lt_div_iff₀ (mul_pos z2 z1) (mul_pos z1 z4)];have z21 : (r1 : ℝ)+1≤ dm1*b := by
   dsimp only [dm1,b];exact_mod_cast (show r1+1≤ (d - 1)*(d - m) by omega)
  have h1 : ((r1 : ℝ) - b)*dm1< ((r1 : ℝ)+srHDef d m r1 r0 e)*D := by
   nlinarith only [z21,z3,hH0_nn,z1,z2]
  nlinarith only [h1,z1]
 by_cases hc_le : c≤ d - 2
 · have hdb := dmu_bound_H4_le_D d m r1 r0 e c hd hmd hr1 hr0 he hr1e hc_b hc_le hc_e hH4
   dsimp only at hdb
   rcases hdb with ⟨hdmu_le_D,hdmu_le_e,_,hlin,_⟩
   have z22 : dmu≤ (e : ℝ) := by dsimp only [dmu,HW,H0];linarith only [hdmu_le_e,hH0_nn]
   have h1 : (1 - p)*(dmu / D)≤ 1 := by
    have hd1 : dmu / D≤ 1 := (div_le_one z2).mpr hdmu_le_D;have hd0 : 0≤ dmu / D := div_nonneg (le_max_left _ _) (le_of_lt z2);nlinarith only [z12,z13,hd1,hd0]
   refine ⟨z22,h1,?_⟩
   rcases le_or_gt ((c : ℝ)+HW - H0) 0 with hneg | hpos_diff
   · have h0 : dmu=0 := max_eq_left hneg
     rw [h0,zero_div,mul_zero];nlinarith only [hβ0_nn,hβ0_le1,z16,z17,z18]
   · have z23 : dmu=(c : ℝ)+HW - H0 := max_eq_right (le_of_lt hpos_diff)
     set τ := (c : ℝ) / D;set yW := y+τ / b;set cW := 5 / (5+yW);set βW := 16*yW / (16*yW+1);set gW := A0*(1 - βW*(1 - dRdA A0 (e : ℝ))) / (5+yW)+16*(A0 - srR A0 (e : ℝ)) / ((16*y+1)*(16*yW+1));set r := (5+y) / (5+yW);set mvtA := min ((1 - r) / 2) (12*(A0 / (e : ℝ)) ^ 2*(1 - r));set mvtE := min (5*(A0 / (e : ℝ))*(1 - r) / 12) (12*(A0 / (e : ℝ)) ^ 3*(1 - r));have hτ_nn : 0≤ τ := div_nonneg (Nat.cast_nonneg c) (le_of_lt z2);have hτ_le1 : τ≤ 1 := (div_le_one z2).mpr (by dsimp only [D];exact_mod_cast hc_le);have z24 : y≤ yW := by dsimp only [yW];linarith only [div_nonneg hτ_nn (le_of_lt z1)]
     have z25 : yW - y≤ w := by
      dsimp only [yW,w];have : τ / b≤ 1 / b := div_le_div_of_nonneg_right hτ_le1 (le_of_lt z1);linarith only [this]
     have z26 : yW≤ 1 := by linarith only [z20,hX0_le,z25,z19]
     have hβW_le1 : βW≤ 1 := by dsimp only [βW];rw [div_le_one (by linarith only [z7,z24])];linarith only [z7,z24]
     have hβ0_le_βW : β0≤ βW := by
      dsimp only [β0,βW];rw [div_le_div_iff₀ (by linarith only [z7]) (by linarith only [z7,z24])];nlinarith only [z24]
     have hβW_nn : 0≤ βW := le_trans hβ0_nn hβ0_le_βW;have z27 : cW≤ 1 := by dsimp only [cW];rw [div_le_one (by linarith only [z7,z24])];linarith only [z7,z24]
     have z28 : 5 / 6≤ cW := by dsimp only [cW];rw [div_le_div_iff₀ (by norm_num) (by linarith only [z7,z24])];linarith only [z26]
     have h1r : 1 - r≤ w / 5 := by
      dsimp only [r];have heq : 1 - (5+y) / (5+yW)=(yW - y) / (5+yW) := by field_simp [ne_of_gt (by linarith only [z7,z24] : 0< 5+yW)];ring
      rw [heq];exact le_trans (div_le_div_of_nonneg_right z25 (by linarith only [z7,z24]))
       (div_le_div_of_nonneg_left (le_of_lt z18) (by norm_num) (by linarith only [z7,z24]))
     have z29 : mvtA≤ w / 10 := by
      have := min_le_left ((1 - r) / 2) (12*(A0 / (e : ℝ)) ^ 2*(1 - r));linarith only [this,h1r]
     have z30 : 0≤ 1 - r := by dsimp only [r];rw [sub_nonneg,div_le_one (by linarith only [z7,z24])];linarith only [z24]
     have z31 : mvtE≤ w / 10 := by
      have h1' := min_le_left (5*(A0 / (e : ℝ))*(1 - r) / 12) (12*(A0 / (e : ℝ)) ^ 3*(1 - r));have hv1 : A0 / (e : ℝ)≤ 1 := z15;nlinarith only [h1',hv1,z30,h1r]
     have z32 : 0≤ gW := by
      dsimp only [gW];have hdA1 : dRdA A0 (e : ℝ)≤ 1 := dRdA_le_one (le_of_lt z8) (le_of_lt z6) (by linarith only [z8,z6]);have hdA0 : 0≤ dRdA A0 (e : ℝ) := by unfold dRdA;positivity
      have hAR : 0≤ A0 - srR A0 (e : ℝ) := by
       have := le_trans (srR_le_min' (le_of_lt z8) (le_of_lt z6)) (min_le_left _ _);linarith only [this]
      have ht1 : 0≤ A0*(1 - βW*(1 - dRdA A0 (e : ℝ))) / (5+yW) := div_nonneg (mul_nonneg (le_of_lt z8) (by nlinarith only [hβW_nn,hβW_le1,hdA0,hdA1])) (by linarith only [z7,z24]);have ht2 : 0≤ 16*(A0 - srR A0 (e : ℝ)) / ((16*y+1)*(16*yW+1)) := div_nonneg (by linarith only [hAR]) (mul_nonneg (by linarith only [z7]) (by linarith only [z7,z24]));linarith only [ht1,ht2]
     have z33 : dmu / D≤ τ*(1 - βW*(dRde A0 (e : ℝ) - mvtE))+(1 - τ)*cW*(1 - βW*(1 - dRdA A0 (e : ℝ) - mvtA)) := by
      rw [z23,div_le_iff₀ z2];have z34 : 0≤ gW*(τ / b) := mul_nonneg z32 (div_nonneg hτ_nn (le_of_lt z1));linarith only [hlin,z34]
     rw [de4_eq z8 z6,omdA4_eq z8 z6] at z33;have z35 : de4_v v≤ cW*omdA4_v v := by
      have h1' := de4_le_5_6_omdA4 (le_of_lt z14) z15;have z36 : 0≤ omdA4_v v := by unfold omdA4_v;positivity
      nlinarith only [h1',z36,z28]
     have h1m : τ*(1 - βW*(de4_v v - mvtE))+(1 - τ)*cW*(1 - βW*(omdA4_v v - mvtA))≤ 1 - β0*de4_v v+w / 10 := by
      have ht1 : τ*(1 - βW*de4_v v)≤ τ*(1 - β0*de4_v v) := mul_le_mul_of_nonneg_left (by nlinarith only [hβ0_le_βW,z16]) hτ_nn;have ht2 : (1 - τ)*cW*(1 - βW*omdA4_v v)≤ (1 - τ)*(1 - β0*de4_v v) := by
       have hsub : cW*(1 - βW*omdA4_v v)≤ 1 - β0*de4_v v := by
        nlinarith only [z27,hβ0_le_βW,hβW_nn,z35,z16]
       rw [mul_assoc];exact mul_le_mul_of_nonneg_left hsub (by linarith only [hτ_le1])
      have h0E : 0≤ mvtE := by dsimp only [mvtE];exact le_min (by positivity) (by positivity)
      have h0A : 0≤ mvtA := by dsimp only [mvtA];exact le_min (by linarith only [z30]) (by positivity)
      have z37 : τ*(βW*mvtE)+(1 - τ)*cW*(βW*mvtA)≤ w / 10 := by
       have ha : τ*(βW*mvtE)≤ τ*(w / 10) := mul_le_mul_of_nonneg_left (by nlinarith only [hβW_nn,hβW_le1,h0E,z31]) hτ_nn;have hb' : (1 - τ)*cW*(βW*mvtA)≤ (1 - τ)*(w / 10) := by
        have h1a : βW*mvtA≤ w / 10 := by nlinarith only [hβW_nn,hβW_le1,h0A,z29]
        have h1' : cW*(βW*mvtA)≤ w / 10 := by nlinarith only [z27,z28,h1a,z18]
        rw [mul_assoc];exact mul_le_mul_of_nonneg_left h1' (by linarith only [hτ_le1])
       linarith only [ha,hb']
      linarith only [ht1,ht2,z37,show τ*(1 - βW*(de4_v v - mvtE))+(1 - τ)*cW*(1 - βW*(omdA4_v v - mvtA))=τ*(1 - βW*de4_v v)+(1 - τ)*cW*(1 - βW*omdA4_v v)+(τ*(βW*mvtE)+(1 - τ)*cW*(βW*mvtA)) by ring,show τ*(1 - β0*de4_v v)+(1 - τ)*(1 - β0*de4_v v)=1 - β0*de4_v v by ring]
     have z38 : dmu / D≤ 1 - β0*de4_v v+w / 10 := le_trans z33 h1m;have z39 : 0≤ 1 - β0*de4_v v+w / 10 := by nlinarith only [hβ0_nn,hβ0_le1,z16,z17,z18]
     nlinarith only [z38,z39,z12,z13]
 · have z40 : c=d - 1 := by omega
   subst z40;have hdb := dmu_bound_H4_eq_Dp1 d m r1 r0 e hd hm hmd hr1 hr0 he hr1e hc_b hc_e hH4;dsimp only at hdb
   rcases hdb with ⟨_,hdmu_le_Dp1,hdmu_le_e,_,hlin,_⟩
   have z22 : dmu≤ (e : ℝ) := by dsimp only [dmu,HW,H0];linarith only [hdmu_le_e,hH0_nn]
   have h1 : (1 - p)*(dmu / D)≤ 1 := by
    rw [z11];have heq : D / dm1*(dmu / D)=dmu / dm1 := by field_simp [ne_of_gt z2,ne_of_gt z4]
    rw [heq,div_le_one z4];linarith only [hdmu_le_Dp1,z3]
   refine ⟨z22,h1,?_⟩
   rcases le_or_gt (((d - 1 : ℕ) : ℝ)+HW - H0) 0 with hneg | hpos_diff
   · have h0 : dmu=0 := max_eq_left hneg
     rw [h0,zero_div,mul_zero];nlinarith only [hβ0_nn,hβ0_le1,z16,z17,z18]
   · have z23 : dmu=((d - 1 : ℕ) : ℝ)+HW - H0 := max_eq_right (le_of_lt hpos_diff)
     set τ := (D+1) / D;set yW := y+τ / b;set cW := 5 / (5+yW);set βW := 16*yW / (16*yW+1);set gW := A0*(1 - βW*(1 - dRdA A0 (e : ℝ))) / (5+yW)+16*(A0 - srR A0 (e : ℝ)) / ((16*y+1)*(16*yW+1));set r := (5+y) / (5+yW);set mvtE := min (5*(A0 / (e : ℝ))*(1 - r) / 12) (12*(A0 / (e : ℝ)) ^ 3*(1 - r));have hτ_pos : 0< τ := div_pos (by linarith only [z2]) z2;have hτ_le : τ≤ 256 / 255 := by
      dsimp only [τ];rw [div_le_div_iff₀ z2 (by norm_num)];linarith only [z10,z3]
     have z24 : y≤ yW := by dsimp only [yW];linarith only [div_pos hτ_pos z1]
     have hβ0_le_βW : β0≤ βW := by
      dsimp only [β0,βW];rw [div_le_div_iff₀ (by linarith only [z7]) (by linarith only [z7,z24])];nlinarith only [z24]
     have hβW_le1 : βW≤ 1 := by dsimp only [βW];rw [div_le_one (by linarith only [z7,z24])];linarith only [z7,z24]
     have hβW_nn : 0≤ βW := le_trans hβ0_nn hβ0_le_βW;have z41 : 0≤ cW := div_nonneg (by norm_num) (by linarith only [z7,z24]);have hdA1 : dRdA A0 (e : ℝ)≤ 1 := dRdA_le_one (le_of_lt z8) (le_of_lt z6) (by linarith only [z8,z6]);have hdA0 : 0≤ dRdA A0 (e : ℝ) := by unfold dRdA;positivity
     have hAR : 0≤ A0 - srR A0 (e : ℝ) := by
      have := le_trans (srR_le_min' (le_of_lt z8) (le_of_lt z6)) (min_le_left _ _);linarith only [this]
     have z32 : 0≤ gW := by
      dsimp only [gW];have ht1 : 0≤ A0*(1 - βW*(1 - dRdA A0 (e : ℝ))) / (5+yW) := div_nonneg (mul_nonneg (le_of_lt z8) (by nlinarith only [hβW_nn,hβW_le1,hdA0,hdA1])) (by linarith only [z7,z24]);have ht2 : 0≤ 16*(A0 - srR A0 (e : ℝ)) / ((16*y+1)*(16*yW+1)) := div_nonneg (by linarith only [hAR]) (mul_nonneg (by linarith only [z7]) (by linarith only [z7,z24]));linarith only [ht1,ht2]
     have z42 : 0≤ cW*(1 - βW*(1 - dRdA A0 (e : ℝ))) := mul_nonneg z41 (by nlinarith only [hβW_nn,hβW_le1,hdA0,hdA1]);have h1r : 1 - r≤ (256 / 255)*w / 5 := by
      dsimp only [r];have heq : 1 - (5+y) / (5+yW)=(yW - y) / (5+yW) := by
       field_simp [ne_of_gt (by linarith only [z7,z24] : 0< 5+yW)];ring
      rw [heq];have hsub : yW - y≤ (256 / 255)*w := by
       dsimp only [yW,w];have : τ / b≤ (256 / 255) / b := div_le_div_of_nonneg_right hτ_le (le_of_lt z1);linarith only [this,show (256 / 255 : ℝ) / b=(256 / 255)*(1 / b) by ring]
      exact le_trans (div_le_div_of_nonneg_right hsub (by linarith only [z7,z24]))
       (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [z7,z24]))
     have z30 : 0≤ 1 - r := by dsimp only [r];rw [sub_nonneg,div_le_one (by linarith only [z7,z24])];linarith only [z24]
     have z31 : mvtE≤ w / 10 := by
      have h1' := min_le_left (5*(A0 / (e : ℝ))*(1 - r) / 12) (12*(A0 / (e : ℝ)) ^ 3*(1 - r));have hv1 : A0 / (e : ℝ)≤ 1 := z15;nlinarith only [h1',hv1,z30,h1r]
     have z33 : dmu≤ dm1*(1 - βW*(dRde A0 (e : ℝ) - mvtE)) := by
      have z34 : 0≤ gW*(τ / b) := mul_nonneg z32 (div_nonneg (le_of_lt hτ_pos) (le_of_lt z1));rw [z23,z3];dsimp only [D,A0,b,HW,H0] at hlin z34 z42 ⊢;linarith only [hlin,z42,z34]
     rw [z11];have heq : D / dm1*(dmu / D)=dmu / dm1 := by field_simp [ne_of_gt z2,ne_of_gt z4]
     rw [heq,div_le_iff₀ z4];rw [de4_eq z8 z6] at z33;have h0E : 0≤ mvtE := by dsimp only [mvtE];exact le_min (by positivity) (by positivity)
     have hbr : 1 - βW*(de4_v v - mvtE)≤ 1 - β0*de4_v v+w / 10 := by
      nlinarith only [hβ0_le_βW,hβW_le1,hβW_nn,z16,h0E,z31]
     nlinarith only [z33,hbr,z4]

lemma H4_small_X0_alpha (d m r1 r0 e : ℕ)
 (hd : 8≤ d) (hm : 1≤ m) (hmd : m+3≤ d) (hr1 : d - m< r1) (hr0 : 1≤ r0) (he : 1≤ e)
 (hr1e : r1+e≤ (d - 1)*(d - m))
 (hH4 : 5*(r0 : ℝ)≤ (5+((r1 : ℝ) - ↑(d - m)) / (↑(d - 2)*↑(d - m)))*(e : ℝ))
 (hX0_le : xVDef d m (thDef d m r1 r0 e) / ↑(d - 1)≤ 1 / 256) :
 let b : ℝ := ↑(d - m)
 let b1 : ℝ := ↑(d - m - 1)
 let b2 : ℝ := ↑(d - m - 2)
 let D : ℝ := ↑(d - 2)
 let dm1 : ℝ := ↑(d - 1)
 let p : ℝ := 1 / dm1
 let y : ℝ := ((r1 : ℝ) - b) / (D*b)
 let A0 : ℝ := 5*(r0 : ℝ) / (5+y)
 ∃ α : ℝ,ValidAlpha d m r1 r0 e α∧α*(b1*b2) / (A0*dm1)≤ (205 / 100)*(p+(1 - p)*y) := by
 intro b b1 b2 D dm1 p y A0;have z0 := H4_base_facts d m r1 r0 e hd hm hmd hr1 hr0 he hr1e hH4;dsimp only at z0
 rcases z0 with ⟨hH0_eq,hbx0,hx0_eq,_,_,hH0_nn,hH0_le_A0,hA0_le_e,_,hx0_gt1,_,_,_⟩
 have hb3 : (3 : ℝ)≤ b := by dsimp only [b];exact_mod_cast (show 3≤ d - m by omega)
 have z1 : 0< b := by linarith
 have z2 : b1=b - 1 := by dsimp only [b1,b];rw [Nat.cast_sub (by omega : 1≤ d - m)];simp
 have z3 : b2=b - 2 := by dsimp only [b2,b];rw [Nat.cast_sub (by omega : 2≤ d - m)];simp
 have z4 : 0< b1 := by linarith
 have z5 : 0< b2 := by linarith
 have z6 : 0< D := Nat.cast_pos.mpr (by omega);have z7 : dm1=D+1 := by
  dsimp only [dm1,D];rw [show d - 1=d - 2+1 by omega,Nat.cast_add,Nat.cast_one]
 have z8 : 0< dm1 := by linarith only [z6,z7]
 have z9 : (0 : ℝ)< (r0 : ℝ) := Nat.cast_pos.mpr (by omega);have z10 : (0 : ℝ)< (e : ℝ) := Nat.cast_pos.mpr (by omega);have z11 : 0< y := by
  dsimp only [y];have : b< (r1 : ℝ) := by dsimp only [b];exact_mod_cast hr1
  exact div_pos (by linarith) (mul_pos z6 z1)
 have z12 : 0< A0 := by dsimp only [A0];positivity
 have z13 : p< 1 / 256 := by
  have h1 : p< xVDef d m (thDef d m r1 r0 e) / dm1 := by
   dsimp only [p];exact div_lt_div_of_pos_right hx0_gt1 z8
  exact lt_of_lt_of_le h1 hX0_le
 have z14 : (256 : ℝ)< dm1 := by
  have h1 : 1 / dm1< 1 / 256 := z13;rw [div_lt_iff₀ z8] at h1;linarith only [h1]
 have z15 : (255 : ℝ)< D := by linarith only [z14,z7]
 have z16 : (r1 : ℝ)+1≤ dm1*b := by
  dsimp only [dm1,b];exact_mod_cast (show r1+1≤ (d - 1)*(d - m) by omega)
 have z17 : y< 1 / 256 := by
  have h1 : y< xVDef d m (thDef d m r1 r0 e) / dm1 := by
   rw [hx0_eq,div_div];dsimp only [y];rw [div_lt_div_iff₀ (mul_pos z6 z1) (mul_pos z1 z8)];have h2 : ((r1 : ℝ) - b)*dm1< ((r1 : ℝ)+srHDef d m r1 r0 e)*D := by
    nlinarith only [z16,z7,hH0_nn,z1,z6]
   nlinarith only [h2,z1]
  exact lt_of_lt_of_le h1 hX0_le
 have hβ0_le : 16*y / (16*y+1)≤ 1 / 16 := by
  rw [div_le_div_iff₀ (by linarith only [z11]) (by norm_num)];linarith only [z17]
 have z18 : 0< A0 / (e : ℝ) := div_pos z12 z10;have z19 : A0 / (e : ℝ)≤ 1 := (div_le_one z10).mpr hA0_le_e;have z20 : (A0 - srR A0 (e : ℝ)) / A0≤ 3 / 8 := by
  rw [om4_eq z12 z10];exact om4_v_le_3_8 (le_of_lt z18) z19
 have z21 : A0 - srR A0 (e : ℝ)≤ (3 / 8)*A0 := by
  rwa [div_le_iff₀ z12] at z20
 have z22 : (125 / 128)*A0≤ srHDef d m r1 r0 e := by
  rw [hH0_eq];unfold srHY;dsimp only;have hmin : min A0 (e : ℝ)=A0 := min_eq_left hA0_le_e;rw [hmin];have hβ0_nn : 0≤ 16*y / (16*y+1) := by positivity
  have z23 : 0≤ A0 - srR A0 (e : ℝ) := by
   have := le_trans (srR_le_min' (le_of_lt z12) (le_of_lt z10)) (min_le_left _ _);linarith only [this]
  nlinarith only [hβ0_nn,hβ0_le,z23,z21,z12]
 have z24 : srHDef d m r1 r0 e / (D*b)≤ 1 / 255 := by
  have h1 : (r1 : ℝ)+srHDef d m r1 r0 e≤ (1 / 256)*(dm1*b) := by
   have h2 := hX0_le;rw [hx0_eq,div_div,div_le_iff₀ (mul_pos z1 z8)] at h2;linarith only [h2]
  have h2 : srHDef d m r1 r0 e≤ (1 / 256)*(dm1*b) := by
   have z25 : (0 : ℝ)≤ (r1 : ℝ) := Nat.cast_nonneg r1;linarith only [h1,z25]
  rw [div_le_iff₀ (mul_pos z6 z1)];have h3 : dm1 / 256≤ D / 255 := by
   rw [div_le_div_iff₀ (by norm_num) (by norm_num)];linarith only [z7,z15]
  have h4 : (1 / 256)*(dm1*b)≤ (1 / 255)*(D*b) := by nlinarith only [h3,z1]
  linarith only [h2,h4]
 have z26 : A0 / (D*b)≤ 1 / 245 := by
  have h1 : (125 / 128)*(A0 / (D*b))≤ srHDef d m r1 r0 e / (D*b) := by
   rw [← mul_div_assoc];exact div_le_div_of_nonneg_right z22 (le_of_lt (mul_pos z6 z1))
  linarith
 set y_lo : ℝ := max 0 ((y - 1 / b) / (1 - 1 / b));have z27 : 0≤ y_lo := le_max_left _ _;have z28 : 0≤ cwY y_lo A0 (e : ℝ) := cwY_nonneg z27 z12 z10;have ha1 := validAlpha_of_a1_H4 d m r1 r0 e hd hmd hr1 hr0 he hr1e hH4 0 (le_refl 0) (by norm_num) z28;dsimp only at ha1;set β_lo : ℝ := 16*y_lo / (16*y_lo+1);set L_y : ℝ := A0*(1 - β_lo*(1 - dRdA A0 (e : ℝ))) / (5+y_lo)+16*(A0 - srR A0 (e : ℝ)) / ((16*y+1)*(16*y_lo+1));set K : ℝ := L_y / (D*b1);set abar : ℝ := (r1 : ℝ) / b;have hβlo_nn : 0≤ β_lo := by dsimp only [β_lo];positivity
 have hdA0 : 0≤ dRdA A0 (e : ℝ) := by unfold dRdA;positivity
 have hdA1 : dRdA A0 (e : ℝ)≤ 1 := dRdA_le_one (le_of_lt z12) (le_of_lt z10) (by linarith);have z29 : L_y≤ (31 / 5)*A0 := by
  dsimp only [L_y];have ht1 : A0*(1 - β_lo*(1 - dRdA A0 (e : ℝ))) / (5+y_lo)≤ A0 / 5 := by
   have hbr : 1 - β_lo*(1 - dRdA A0 (e : ℝ))≤ 1 := by nlinarith only [hβlo_nn,hdA1]
   have hnum : A0*(1 - β_lo*(1 - dRdA A0 (e : ℝ)))≤ A0 := by
    nlinarith only [z12,hbr]
   exact le_trans (div_le_div_of_nonneg_right hnum (by linarith only [z27]))
    (div_le_div_of_nonneg_left (le_of_lt z12) (by norm_num) (by linarith only [z27]))
  have ht2 : 16*(A0 - srR A0 (e : ℝ)) / ((16*y+1)*(16*y_lo+1))≤ 6*A0 := by
   have hden : (1 : ℝ)≤ (16*y+1)*(16*y_lo+1) := by nlinarith only [z11,z27]
   have z23 : 0≤ A0 - srR A0 (e : ℝ) := by
    have := le_trans (srR_le_min' (le_of_lt z12) (le_of_lt z10)) (min_le_left _ _);linarith only [this]
   have h1 : 16*(A0 - srR A0 (e : ℝ)) / ((16*y+1)*(16*y_lo+1))≤ 16*(A0 - srR A0 (e : ℝ)) := div_le_self (by linarith only [z23]) hden;linarith only [h1,z21]
  linarith only [ht1,ht2]
 have z30 : 0≤ L_y := by
  dsimp only [L_y];have hβ1 : β_lo≤ 1 := by dsimp only [β_lo];rw [div_le_one (by linarith only [z27])];linarith only [z27]
  have z23 : 0≤ A0 - srR A0 (e : ℝ) := by
   have := le_trans (srR_le_min' (le_of_lt z12) (le_of_lt z10)) (min_le_left _ _);linarith only [this]
  have ht1 : 0≤ A0*(1 - β_lo*(1 - dRdA A0 (e : ℝ))) / (5+y_lo) := div_nonneg (mul_nonneg (le_of_lt z12) (by nlinarith only [hβlo_nn,hβ1,hdA0,hdA1])) (by linarith only [z27]);have ht2 : 0≤ 16*(A0 - srR A0 (e : ℝ)) / ((16*y+1)*(16*y_lo+1)) := div_nonneg (by linarith only [z23]) (mul_nonneg (by linarith only [z11]) (by linarith only [z27]));linarith only [ht1,ht2]
 have z31 : b≤ (3 / 2)*b1 := by linarith only [hb3,z2]
 have z32 : K≤ 1 / 20 := by
  dsimp only [K];have h1 : L_y / (D*b1)≤ ((31 / 5)*A0) / (D*b1) := div_le_div_of_nonneg_right z29 (le_of_lt (mul_pos z6 z4));have h2 : A0 / (D*b1)≤ (3 / 2)*(A0 / (D*b)) := by
   rw [← mul_div_assoc,div_le_div_iff₀ (mul_pos z6 z4) (mul_pos z6 z1)];have hAD : 0≤ A0*D := mul_nonneg (le_of_lt z12) (le_of_lt z6);nlinarith only [z31,hAD]
  linarith only [h1,h2,z26,show ((31 / 5)*A0) / (D*b1)=(31 / 5)*(A0 / (D*b1)) by ring]
 have z33 : K< 2 := by linarith only [z32]
 have z34' : K=L_y / (↑(d - 2)*(↑(d - m) - 1)) := by dsimp only [K,D];rw [z2]
 have hval := ha1.2 (z34' ▸ z33);rw [← z34'] at hval;set α := max 0 ((2*srHY y (r0 : ℝ) (e : ℝ)*abar+b*((abar*K) ^ 2 / (4*(2 - K))) - (0*abar - min (0 ^ 2 / (8 - 3*0)*(dm1 - abar)) (0 ^ 2 / 8*dm1))*(e : ℝ)) / ((b - 1)*(b - 2)));refine ⟨α,hval,?_⟩;have z35 : (0*abar - min (0 ^ 2 / (8 - 3*0)*(dm1 - abar)) (0 ^ 2 / 8*dm1))*(e : ℝ)=0 := by norm_num
 have z36 : abar / dm1=p+(1 - p)*y := by
  dsimp only [abar,p,y];field_simp [ne_of_gt z1,ne_of_gt z6,ne_of_gt z8];rw [z7];ring
 have z37 : 0< abar := div_pos (Nat.cast_pos.mpr (by omega)) z1;have z38 : p+(1 - p)*y≤ 1 / 256 := by
  rw [← z36];have h1 : abar≤ xVDef d m (thDef d m r1 r0 e) := by
   rw [hx0_eq];dsimp only [abar];exact div_le_div_of_nonneg_right (by linarith) (le_of_lt z1)
  exact le_trans (div_le_div_of_nonneg_right h1 (le_of_lt z8)) hX0_le
 have z39 : 0≤ 2*srHY y (r0 : ℝ) (e : ℝ)*abar+b*((abar*K) ^ 2 / (4*(2 - K))) := by
  have h1 : 0≤ srHY y (r0 : ℝ) (e : ℝ) := by rw [← hH0_eq];exact hH0_nn
  have h2 : 0≤ 4*(2 - K) := by linarith
  positivity
 have hα_eq : α=(2*srHY y (r0 : ℝ) (e : ℝ)*abar+b*((abar*K) ^ 2 / (4*(2 - K)))) / (b1*b2) := by
  dsimp only [α];rw [z35,sub_zero,← z2,← z3];exact max_eq_right (div_nonneg z39 (le_of_lt (mul_pos z4 z5)))
 rw [hα_eq,div_mul_cancel₀ _ (ne_of_gt (mul_pos z4 z5))];rw [div_le_iff₀ (mul_pos z12 z8)];have z40 : srHY y (r0 : ℝ) (e : ℝ)≤ A0 := by rw [← hH0_eq];exact hH0_le_A0
 have z41 : b*((abar*K) ^ 2 / (4*(2 - K)))≤ (5 / 100)*(A0*abar) := by
  have z42 : 0≤ K := div_nonneg z30 (le_of_lt (mul_pos z6 z4));have z43 : b*K ^ 2≤ (31 / 5)*(3 / 2)*(1 / 20)*(A0 / D) := by
   have h1 : b*K=(b / b1)*(L_y / D) := by dsimp only [K];field_simp [ne_of_gt z4,ne_of_gt z6]
   have h2 : b / b1≤ 3 / 2 := (div_le_iff₀ z4).mpr z31;have h3 : L_y / D≤ (31 / 5)*(A0 / D) := by
    rw [← mul_div_assoc];exact div_le_div_of_nonneg_right z29 (le_of_lt z6)
   have h4 : b*K≤ (31 / 5)*(3 / 2)*(A0 / D) := by
    rw [h1];have hm := mul_le_mul h2 h3 (div_nonneg z30 (le_of_lt z6)) (by norm_num);linarith only [hm]
   have h5 : b*K ^ 2=(b*K)*K := by ring
   rw [h5];have hm := mul_le_mul h4 z32 z42 (mul_nonneg (by norm_num) (div_nonneg (le_of_lt z12) (le_of_lt z6)));linarith only [hm]
  have z44 : abar / D≤ 1 / 250 := by
   have h1 : abar / dm1≤ 1 / 256 := by rw [z36];exact z38
   have h2 : abar≤ (1 / 256)*dm1 := (div_le_iff₀ z8).mp h1;rw [div_le_iff₀ z6];linarith only [h2,z7,z15]
  have h42K : (4 : ℝ)≤ 4*(2 - K) := by linarith only [z32]
  have z45 : b*((abar*K) ^ 2 / (4*(2 - K)))≤ (b*K ^ 2)*abar ^ 2 / 4 := by
   have heq : b*((abar*K) ^ 2 / (4*(2 - K)))=(b*K ^ 2*abar ^ 2) / (4*(2 - K)) := by ring
   rw [heq];exact div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (le_of_lt z1) (sq_nonneg K)) (sq_nonneg abar)) (by norm_num) h42K
  have z46 : (b*K ^ 2)*abar ^ 2 / 4≤ ((31 / 5)*(3 / 2)*(1 / 20)*(A0 / D))*abar ^ 2 / 4 := by
   exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right z43 (sq_nonneg abar)) (by norm_num)
  have z47 : ((31 / 5)*(3 / 2)*(1 / 20)*(A0 / D))*abar ^ 2 / 4=(93 / 800)*(A0*abar)*(abar / D) := by ring
  rw [z47] at z46;have z48 : (93 / 800)*(A0*abar)*(abar / D)≤ (93 / 800)*(A0*abar)*(1 / 250) := mul_le_mul_of_nonneg_left z44 (mul_nonneg (by norm_num) (mul_nonneg (le_of_lt z12) (le_of_lt z37)));have hAa : 0≤ A0*abar := mul_nonneg (le_of_lt z12) (le_of_lt z37);linarith only [z45,z46,z48,hAa]
 have z49 : (p+(1 - p)*y)*(A0*dm1)=A0*abar := by
  rw [← z36];field_simp [ne_of_gt z8]
 nlinarith only [z40,z41,z49,z37]

set_option maxHeartbeats 800000 in
lemma H4_small_X0_M2 (d m r1 r0 e c : ℕ)
 (hd : 8≤ d) (hm : 1≤ m) (hmd : m+3≤ d) (hr1 : d - m< r1) (hr0 : 1≤ r0) (he : 1≤ e)
 (hr1e : r1+e≤ (d - 1)*(d - m))
 (hc_b : c≤ d - m) (hc_dm1 : c≤ d - 1) (hc_e : c≤ e)
 (hH4 : 5*(r0 : ℝ)≤ (5+((r1 : ℝ) - ↑(d - m)) / (↑(d - 2)*↑(d - m)))*(e : ℝ))
 (hX0_le : xVDef d m (thDef d m r1 r0 e) / ↑(d - 1)≤ 1 / 256) :
 let b : ℝ := ↑(d - m)
 let b1 : ℝ := ↑(d - m - 1)
 let b2 : ℝ := ↑(d - m - 2)
 let dm1 : ℝ := ↑(d - 1)
 let w : ℝ := 1 / b
 let θ0 := thDef d m r1 r0 e
 let θW := thDef d m (r1+c) (r0+d - 2 - c) (e - c)
 let X0 : ℝ := xVDef d m θ0 / dm1
 let μ0 := b*xVDef d m θ0
 let μW := b*xVDef d m θW
 let x1 := xVDef d (m+1) θ0
 let C1 := b1*b2
 let B1 := ∑ j ∈ Finset.Ico (m+1) (d - 1),↑(d - 1 - j) / (xVDef d j θ0*(xVDef d j θ0 - 1))
 let Mlin := max 0 (max μ0 μW - b1*x1 - 1)*B1+C1 / x1
 let Mc := b1*xVDef d (m+2) θ0*∑ j ∈ Finset.Ico (m+2) (d - 1),↑(d - 1 - j) / (xVDef d j θ0*(xVDef d j θ0 - 1))
 let M2_norm := (Mlin+Mc)*dm1 / (b*b1*b2)
 (d - m≤ 4→ M2_norm≤ 21 / 5)∧(5≤ d - m→ M2_norm≤ 7 / 2)∧(9≤ d - m →
  let wx1 := w / (X0+w*(1 - X0))
  M2_norm≤ (101 / 100)*(1+wx1 / (1 - w))+wx1+2 / 100) := by
 intro b b1 b2 dm1 w θ0 θW X0 μ0 μW x1 C1 B1 Mlin Mc M2_norm;have z0 := H4_base_facts d m r1 r0 e hd hm hmd hr1 hr0 he hr1e hH4;dsimp only at z0
 rcases z0 with ⟨_,hbx0,hx0_eq,hx1_eq,hx2_eq,_,_,_,_,hx0_gt1,hx0_le,hθ0_le1,_⟩
 have hb3 : (3 : ℝ)≤ b := by dsimp only [b];exact_mod_cast (show 3≤ d - m by omega)
 have z1 : 0< b := by linarith
 have z2 : b1=b - 1 := by dsimp only [b1,b];rw [Nat.cast_sub (by omega : 1≤ d - m)];simp
 have z3 : b2=b - 2 := by dsimp only [b2,b];rw [Nat.cast_sub (by omega : 2≤ d - m)];simp
 have z4 : 0< b1 := by linarith
 have z5 : 0< b2 := by linarith
 have z6 : (0 : ℝ)< ↑(d - 2) := Nat.cast_pos.mpr (by omega);have z7 : dm1=↑(d - 2)+1 := by
  dsimp only [dm1];rw [show d - 1=d - 2+1 by omega,Nat.cast_add,Nat.cast_one]
 have z8 : 0< dm1 := by linarith only [z6,z7]
 have z9 : 1 / dm1< 1 / 256 := by
  have : 1 / dm1< X0 := by dsimp only [X0];exact div_lt_div_of_pos_right hx0_gt1 z8
  exact lt_of_lt_of_le this hX0_le
 have z10 : (256 : ℝ)< dm1 := by
  have h1 := z9;rw [div_lt_iff₀ z8] at h1;linarith only [h1]
 have z11 : 0< X0 := div_pos (by linarith only [hx0_gt1]) z8;have z12 : X0< 1 := by linarith only [hX0_le]
 have z13 : 0< dm1 - 1 := by linarith only [z10]
 have z14 : 0< 1 - X0 := by linarith only [z12]
 have z15 : 0< w := div_pos zero_lt_one z1;have z16 : w≤ 1 / 3 := by dsimp only [w];rw [div_le_div_iff₀ z1 (by norm_num)];linarith
 have z17 : 1 - w=b1 / b := by dsimp only [w];rw [z2];field_simp [ne_of_gt z1]
 have z18 : 1 - 2*w=b2 / b := by dsimp only [w];rw [z3];field_simp [ne_of_gt z1]
 set Xk : ℕ→ ℝ := fun k => X0+(k : ℝ)*((1 - X0) / b1);have z19 : ∀ j : ℕ,m≤ j→ j≤ d - 1→ xVDef d j θ0 / dm1=Xk (j - m) := by
  intro j hmj hj;have z20 : xVDef d j θ0=((↑(d - 1 - j) : ℝ)*xVDef d m θ0+(↑(j - m) : ℝ)*dm1) / b1 := by
   unfold xVDef;have hdm : ((d : ℝ) - 1 - m)=b1 := by
    dsimp only [b1];rw [Nat.cast_sub (by omega : 1≤ d - m),Nat.cast_sub (by omega : m≤ d)];push_cast;ring
   have hdj : ((d : ℝ) - 1 - j)=↑(d - 1 - j) := by
    rw [Nat.cast_sub (by omega : j≤ d - 1),Nat.cast_sub (by omega : 1≤ d)];simp
   have z21 : dm1=(m : ℝ)+b1 := by
    dsimp only [dm1,b1];exact_mod_cast (show d - 1=m+(d - m - 1) by omega)
   have hsum : (↑(d - 1 - j) : ℝ)+↑(j - m)=b1 := by
    dsimp only [b1];exact_mod_cast (show d - 1 - j+(j - m)=d - m - 1 by omega)
   have z22 : (j : ℝ)=(m : ℝ)+↑(j - m) := by exact_mod_cast (show j=m+(j - m) by omega)
   rw [hdm,hdj,z21,z22];field_simp [ne_of_gt z4];have : (↑(d - 1 - j) : ℝ)=b1 - ↑(j - m) := by linarith only [hsum]
   rw [this];ring
  rw [z20,div_div,mul_comm b1 dm1,← div_div];dsimp only [Xk,X0];have hsum : (↑(d - 1 - j) : ℝ)=b1 - ↑(j - m) := by
   have : (↑(d - 1 - j) : ℝ)+↑(j - m)=b1 := by
    dsimp only [b1];exact_mod_cast (show d - 1 - j+(j - m)=d - m - 1 by omega)
   linarith
  rw [hsum];field_simp [ne_of_gt z4,ne_of_gt z8];ring
 have z23 : ∀ k : ℕ,0< Xk k := fun k => by dsimp only [Xk];positivity
 have z24 : ∀ k : ℕ,Xk (k+1) - Xk k=(1 - X0) / b1 := fun k => by
  dsimp only [Xk];push_cast;ring
 have z25 : ∀ k : ℕ,1≤ k→ k≤ d - m - 1→ (1 - 1 / dm1)*Xk (k - 1)≤ Xk k - 1 / dm1 := by
  intro k hk1 hkb;have z26 : (k : ℝ)=((k - 1 : ℕ) : ℝ)+1 := by exact_mod_cast (show k=k - 1+1 by omega)
  have h1 : Xk k - 1 / dm1 - (1 - 1 / dm1)*Xk (k - 1)=(1 - X0) / b1*(1 - (b1 - ((k - 1 : ℕ) : ℝ)) / dm1) := by
   dsimp only [Xk];rw [z26];field_simp [ne_of_gt z4,ne_of_gt z8];ring
  have h2 : b1 - ((k - 1 : ℕ) : ℝ)≤ dm1 := by
   have hbd : b1≤ dm1 := by dsimp only [b1,dm1];exact_mod_cast (show d - m - 1≤ d - 1 by omega)
   linarith only [hbd,Nat.cast_nonneg (α := ℝ) (k - 1)]
  have h3 : 0≤ 1 - (b1 - ((k - 1 : ℕ) : ℝ)) / dm1 := by
   rw [sub_nonneg,div_le_one z8];exact h2
  have h4 : 0≤ (1 - X0) / b1*(1 - (b1 - ((k - 1 : ℕ) : ℝ)) / dm1) := mul_nonneg (div_nonneg (by linarith) (le_of_lt z4)) h3;linarith
 have z27 : ∀ k0 : ℕ,1≤ k0→ k0≤ d - m - 1→ (∑ j ∈ Finset.Ico (m+k0) (d - 1),↑(d - 1 - j) / (xVDef d j θ0*(xVDef d j θ0 - 1)))≤ (b1 - (k0 : ℝ))*b1 / (dm1*(dm1 - 1)*(1 - X0)*Xk (k0 - 1)) := by
  intro k0 hk0_1 hk0_b;have z28 : ∑ j ∈ Finset.Ico (m+k0) (d - 1),↑(d - 1 - j) / (xVDef d j θ0*(xVDef d j θ0 - 1))=∑ k ∈ Finset.Ico k0 (d - m - 1),((b1 - (k : ℝ)) / (dm1 ^ 2*(Xk k*(Xk k - 1 / dm1)))) := by
   refine Finset.sum_bij (fun j _ => j - m) ?_ ?_ ?_ ?_
   · intro j hj;simp only [Finset.mem_Ico] at hj ⊢;omega
   · intro j1 hj1 j2 hj2 heq;simp only [Finset.mem_Ico] at hj1 hj2;omega
   · intro k hk;simp only [Finset.mem_Ico] at hk
     exact ⟨m+k,by simp only [Finset.mem_Ico];omega,by omega⟩
   · intro j hj;simp only [Finset.mem_Ico] at hj
     have hxj : xVDef d j θ0=dm1*Xk (j - m) := by
      have := (div_eq_iff (ne_of_gt z8)).mp (z19 j (by omega) (by omega));linarith only [this]
     have hnum : (↑(d - 1 - j) : ℝ)=b1 - ↑(j - m) := by
      have : (↑(d - 1 - j) : ℝ)+↑(j - m)=b1 := by
       dsimp only [b1];exact_mod_cast (show d - 1 - j+(j - m)=d - m - 1 by omega)
      linarith
     rw [hxj,hnum];field_simp [ne_of_gt z8]
  rw [z28];have z29 : ∀ k ∈ Finset.Ico k0 (d - m - 1),(b1 - (k : ℝ)) / (dm1 ^ 2*(Xk k*(Xk k - 1 / dm1)))≤ ((b1 - (k0 : ℝ))*b1 / (dm1*(dm1 - 1)*(1 - X0)))*(1 / Xk (k - 1) - 1 / Xk k) := by
   intro k hk;simp only [Finset.mem_Ico] at hk;have hk1 : 1≤ k := by omega
   have hkb : k≤ d - m - 1 := by omega
   have z30 : b1 - (k : ℝ)≤ b1 - (k0 : ℝ) := by
    have : (k0 : ℝ)≤ (k : ℝ) := Nat.cast_le.mpr hk.1;linarith
   have z31 : 0≤ b1 - (k : ℝ) := by
    have : (k : ℝ)≤ b1 := by dsimp only [b1];exact_mod_cast hkb
    linarith
   have z32 := z25 k hk1 hkb;have z33 : 0< 1 - 1 / dm1 := by rw [sub_pos,div_lt_one z8];linarith
   have z34 : 0< Xk (k - 1) := z23 (k - 1);have z35 : 0< Xk k := z23 k;have z36 : 0< Xk k - 1 / dm1 := lt_of_lt_of_le (mul_pos z33 z34) z32;have z37 : dm1 ^ 2*(Xk k*((1 - 1 / dm1)*Xk (k - 1)))≤ dm1 ^ 2*(Xk k*(Xk k - 1 / dm1)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left z32 (le_of_lt z35)) (sq_nonneg dm1);have z38 := le_trans
    (div_le_div_of_nonneg_right z30 (by positivity))
    (div_le_div_of_nonneg_left (by linarith) (by positivity) z37)
   have z39 : 1 / Xk (k - 1) - 1 / Xk k=((1 - X0) / b1) / (Xk k*Xk (k - 1)) := by
    have z40 : Xk k - Xk (k - 1)=(1 - X0) / b1 := by
     have := z24 (k - 1);have hn : k - 1+1=k := by omega
     rwa [hn] at this
    have h1 : 1 / Xk (k - 1) - 1 / Xk k=(Xk k - Xk (k - 1)) / (Xk k*Xk (k - 1)) := by
     field_simp [ne_of_gt z34,ne_of_gt z35]
    rw [h1,z40]
   have z41 : ((b1 - (k0 : ℝ))*b1 / (dm1*(dm1 - 1)*(1 - X0)))*(1 / Xk (k - 1) - 1 / Xk k)=(b1 - (k0 : ℝ)) / (dm1 ^ 2*(Xk k*((1 - 1 / dm1)*Xk (k - 1)))) := by
    rw [z39];have z42 : dm1 - 1 ≠ 0 := ne_of_gt (by linarith only [z10]);have h1x : 1 - X0 ≠ 0 := ne_of_gt (by linarith only [z12]);field_simp [ne_of_gt z4,ne_of_gt z8,z42,h1x,ne_of_gt z34,ne_of_gt z35]
   rw [z41];exact z38
  have z43 := Finset.sum_le_sum z29;rw [← Finset.mul_sum] at z43;have htel : ∑ k ∈ Finset.Ico k0 (d - m - 1),(1 / Xk (k - 1) - 1 / Xk k)≤ 1 / Xk (k0 - 1) := by
   rcases le_or_gt (d - m - 1) k0 with hle | hlt
   · have hem : Finset.Ico k0 (d - m - 1)=∅ := Finset.Ico_eq_empty (by omega)
     rw [hem,Finset.sum_empty];positivity
   · have hbi : ∑ k ∈ Finset.Ico k0 (d - m - 1),(1 / Xk (k - 1) - 1 / Xk k)=∑ j ∈ Finset.Ico (k0 - 1) (d - m - 2),(1 / Xk j - 1 / Xk (j+1)) := by
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk;simp only [Finset.mem_Ico] at hk ⊢;omega
      · intro k1 hk1 k2 hk2 heq;simp only [Finset.mem_Ico] at hk1 hk2;omega
      · intro j hj;simp only [Finset.mem_Ico] at hj
        exact ⟨j+1,by simp only [Finset.mem_Ico];omega,by omega⟩
      · intro k hk;simp only [Finset.mem_Ico] at hk
        have hn : k - 1+1=k := by omega
        rw [hn]
     rw [hbi];have ht := sum_Ico_telescope (fun j => 1 / Xk j) (show k0 - 1≤ d - m - 2 by omega)
     rw [ht];have : 0≤ 1 / Xk (d - m - 2) := div_nonneg zero_le_one (le_of_lt (z23 _));linarith only [this]
  have z44 : 0≤ (b1 - (k0 : ℝ))*b1 / (dm1*(dm1 - 1)*(1 - X0)) := by
   have : (k0 : ℝ)≤ b1 := by dsimp only [b1];exact_mod_cast hk0_b
   have h1 : 0≤ b1 - (k0 : ℝ) := by linarith only [this]
   have h2 : 0< dm1 - 1 := by linarith only [z10]
   have h3 : 0< 1 - X0 := by linarith only [z12]
   exact div_nonneg (mul_nonneg h1 (le_of_lt z4)) (mul_nonneg (mul_nonneg (le_of_lt z8) (le_of_lt h2)) (le_of_lt h3))
  have hfin := le_trans z43 (mul_le_mul_of_nonneg_left htel z44);rw [div_mul_div_comm,mul_one] at hfin
  exact hfin
 have z45 : x1 / dm1=Xk 1 := by
  have := z19 (m+1) (by omega) (by omega);have hn : m+1 - m=1 := by omega
  rwa [hn] at this
 have z46 : xVDef d (m+2) θ0 / dm1=Xk 2 := by
  have := z19 (m+2) (by omega) (by omega);have hn : m+2 - m=2 := by omega
  rwa [hn] at this
 have z47 : 0< x1 := by
  have := z45;rw [div_eq_iff (ne_of_gt z8)] at this;rw [this];exact mul_pos (z23 1) z8
 have hx1' : x1=dm1*Xk 1 := ((div_eq_iff (ne_of_gt z8)).mp z45).trans (mul_comm _ _);have hx2' : xVDef d (m+2) θ0=dm1*Xk 2 := ((div_eq_iff (ne_of_gt z8)).mp z46).trans (mul_comm _ _);have z48 : (C1 / x1)*dm1 / (b*b1*b2)=w / Xk 1 := by
  dsimp only [C1,w];rw [hx1'];field_simp [ne_of_gt z1,ne_of_gt z4,ne_of_gt z5,ne_of_gt z8,ne_of_gt (z23 1)]
 have z49 : Mc*dm1 / (b*b1*b2)≤ (b1 / b)*(dm1 / ((dm1 - 1)*(1 - X0)))*(Xk 2 / Xk 1) := by
  by_cases hb3_eq : d - m=3
  · have hem : Finset.Ico (m+2) (d - 1)=∅ := Finset.Ico_eq_empty (by omega)
    have hMc0 : Mc=0 := by dsimp only [Mc];rw [hem,Finset.sum_empty,mul_zero]
    rw [hMc0,zero_mul,zero_div]
    exact mul_nonneg (mul_nonneg (div_nonneg (le_of_lt z4) (le_of_lt z1))
     (div_nonneg (le_of_lt z8) (mul_nonneg (le_of_lt z13) (le_of_lt z14))))
     (div_nonneg (le_of_lt (z23 2)) (le_of_lt (z23 1)))
  · have hk2 : 2≤ d - m - 1 := by omega
    have z50 := z27 2 (by norm_num) hk2;have z51 : 0≤ b1*xVDef d (m+2) θ0*dm1 / (b*b1*b2) := by
     rw [hx2'];exact div_nonneg (mul_nonneg (mul_nonneg (le_of_lt z4) (mul_nonneg (le_of_lt z8) (le_of_lt (z23 2)))) (le_of_lt z8))
      (mul_nonneg (mul_nonneg (le_of_lt z1) (le_of_lt z4)) (le_of_lt z5))
    have hrew : Mc*dm1 / (b*b1*b2)=(b1*xVDef d (m+2) θ0*dm1 / (b*b1*b2))*∑ j ∈ Finset.Ico (m+2) (d - 1),↑(d - 1 - j) / (xVDef d j θ0*(xVDef d j θ0 - 1)) := by
     dsimp only [Mc];ring
    rw [hrew];have h1 := mul_le_mul_of_nonneg_left z50 z51;have z52 : b1 - ((2 : ℕ) : ℝ)≤ b2 := by push_cast;linarith only [z2,z3]
    have h2 : (b1*(dm1*Xk 2)*dm1 / (b*b1*b2))*((b1 - ((2 : ℕ) : ℝ))*b1 / (dm1*(dm1 - 1)*(1 - X0)*Xk 1))≤ (b1 / b)*(dm1 / ((dm1 - 1)*(1 - X0)))*(Xk 2 / Xk 1) := by
     have hfac : (b1*(dm1*Xk 2)*dm1 / (b*b1*b2))*((b1 - ((2 : ℕ) : ℝ))*b1 / (dm1*(dm1 - 1)*(1 - X0)*Xk 1))=((b1 - ((2 : ℕ) : ℝ)) / b2)*((b1 / b)*(dm1 / ((dm1 - 1)*(1 - X0)))*(Xk 2 / Xk 1)) := by
      field_simp [ne_of_gt z1,ne_of_gt z4,ne_of_gt z5,ne_of_gt z8,ne_of_gt z13,ne_of_gt z14,ne_of_gt (z23 1)]
     rw [hfac];have hrat : (b1 - ((2 : ℕ) : ℝ)) / b2≤ 1 := (div_le_one z5).mpr z52
     have z53 : 0≤ (b1 / b)*(dm1 / ((dm1 - 1)*(1 - X0)))*(Xk 2 / Xk 1) := mul_nonneg (mul_nonneg (div_nonneg (le_of_lt z4) (le_of_lt z1))
      (div_nonneg (le_of_lt z8) (mul_nonneg (le_of_lt z13) (le_of_lt z14))))
      (div_nonneg (le_of_lt (z23 2)) (le_of_lt (z23 1)))
     nlinarith only [hrat,z53]
    exact le_trans h1 (by rw [hx2'];exact h2)
 have z54 := H4_small_X0_dmu d m r1 r0 e c hd hm hmd hr1 hr0 he hr1e hc_b hc_dm1 hc_e hH4 hX0_le;dsimp only at z54;have hμW_sub : μW - μ0≤ dm1 := by
  have hμ0_eq : μ0=(r1 : ℝ)+srHDef d m r1 r0 e := hbx0;have hμW_eq : μW=(r1 : ℝ)+(c : ℝ)+srHDef d m (r1+c) (r0+d - 2 - c) (e - c) := by
   dsimp only [μW,θW,thDef,xVDef];rw [if_pos (by omega : m≤ d - 2)];have hdm : ((d : ℝ) - 1 - m)=b1 := by
    dsimp only [b1];rw [Nat.cast_sub (by omega : 1≤ d - m)];have : (d : ℝ) - 1 - m=((d - m : ℕ) : ℝ) - 1 := by
     rw [Nat.cast_sub (by omega : m≤ d)];ring
    simp only [Nat.cast_one];linarith only [this]
   rw [hdm];have hb1' : ((d - 1 - m : ℕ) : ℝ)=b1 := by dsimp only [b1];exact_mod_cast (show d - 1 - m=d - m - 1 by omega)
   have z55 : (↑(d - m) : ℝ) ≠ 0 := ne_of_gt z1;rw [hb1'];push_cast;dsimp only [b];field_simp [z55,ne_of_gt z4];ring
  have z39 : μW - μ0=(c : ℝ)+srHDef d m (r1+c) (r0+d - 2 - c) (e - c) - srHDef d m r1 r0 e := by linarith only [hμ0_eq,hμW_eq]
  have h1p : 1 - 1 / dm1=↑(d - 2) / dm1 := by field_simp [ne_of_gt z8];linarith only [z7]
  have hbd := z54.2.1;rw [h1p] at hbd;have heq : ↑(d - 2) / dm1*(max 0 ((c : ℝ)+srHDef d m (r1+c) (r0+d - 2 - c) (e - c) - srHDef d m r1 r0 e) / ↑(d - 2))=max 0 ((c : ℝ)+srHDef d m (r1+c) (r0+d - 2 - c) (e - c) - srHDef d m r1 r0 e) / dm1 := by
   field_simp [ne_of_gt z6,ne_of_gt z8]
  rw [heq,div_le_one z8] at hbd;linarith only [z39,hbd,le_max_right (0 : ℝ) ((c : ℝ)+srHDef d m (r1+c) (r0+d - 2 - c) (e - c) - srHDef d m r1 r0 e)]
 have z56 : max 0 (max μ0 μW - b1*x1 - 1)≤ 2*dm1*X0 := by
  refine max_le (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt z8)) (le_of_lt z11)) ?_
  have hμ0_x : μ0=b*dm1*X0 := by dsimp only [μ0,X0];field_simp [ne_of_gt z8]
  have z57 : b1*x1=b2*dm1*X0+dm1 := by
   rw [hx1'];dsimp only [Xk];simp only [Nat.cast_one];have h1 : b1*(dm1*(X0+1*((1 - X0) / b1)))=(b1 - 1)*dm1*X0+dm1 := by
    field_simp [ne_of_gt z4];ring
   rw [h1,show b1 - 1=b2 by linarith only [z2,z3]]
  have h1 : μ0 - b1*x1 - 1≤ 2*dm1*X0 := by
   rw [hμ0_x,z57,z3];nlinarith only [z8]
  have h2 : μW - b1*x1 - 1≤ 2*dm1*X0 := by
   rw [z57,z3];nlinarith only [hμ0_x,hμW_sub,z8]
  rcases le_total μ0 μW with hle | hle
  · rw [max_eq_right hle];exact h2
  · rw [max_eq_left hle];exact h1
 have z58 : B1≤ b1 / (dm1*(dm1 - 1)*(1 - X0)*Xk 1)*(b1+b2) := by
  have z59 : B1=(b2 / (x1*(x1 - 1)))+∑ j ∈ Finset.Ico (m+2) (d - 1),↑(d - 1 - j) / (xVDef d j θ0*(xVDef d j θ0 - 1)) := by
   dsimp only [B1,x1];have hlt : m+1< d - 1 := by omega
   rw [Finset.sum_eq_sum_Ico_succ_bot hlt];have h1 : (↑(d - 1 - (m+1)) : ℝ)=b2 := by dsimp only [b2];exact_mod_cast (show d - 1 - (m+1)=d - m - 2 by omega)
   rw [h1]
  rw [z59];have z60 : b2 / (x1*(x1 - 1))≤ b2*b1 / (dm1*(dm1 - 1)*(1 - X0)*Xk 1) := by
   have z61 : (1 - X0)*dm1 / b1≤ x1 - 1 := by
    rw [hx1'];dsimp only [Xk];push_cast;have h1' : 1< dm1*X0 := by rw [show dm1*X0=xVDef d m θ0 by dsimp only [X0];field_simp [ne_of_gt z8]];exact hx0_gt1
    have hrew : dm1*(X0+1*((1 - X0) / b1)) - 1=(dm1*X0 - 1)+(1 - X0)*dm1 / b1 := by ring
    linarith only [h1',hrew]
   have z62 : 0< (1 - X0)*dm1 / b1 := div_pos (mul_pos z14 z8) z4;have z63 : (dm1*Xk 1)*((1 - X0)*dm1 / b1)≤ x1*(x1 - 1) := by
    rw [← hx1'];exact mul_le_mul_of_nonneg_left z61 (le_of_lt z47)
   have h1 := div_le_div_of_nonneg_left (le_of_lt z5) (mul_pos (mul_pos z8 (z23 1)) z62) z63;have h2 : b2 / ((dm1*Xk 1)*((1 - X0)*dm1 / b1))≤ b2*b1 / (dm1*(dm1 - 1)*(1 - X0)*Xk 1) := by
    have heq : b2 / ((dm1*Xk 1)*((1 - X0)*dm1 / b1))=b2*b1 / (dm1*dm1*(1 - X0)*Xk 1) := by
     field_simp [ne_of_gt z4,ne_of_gt z8,ne_of_gt z14,ne_of_gt (z23 1)]
    rw [heq];have z64 : 0< dm1*(dm1 - 1)*(1 - X0)*Xk 1 := mul_pos (mul_pos (mul_pos z8 z13) z14) (z23 1);have z65 : dm1*(dm1 - 1)*(1 - X0)*Xk 1≤ dm1*dm1*(1 - X0)*Xk 1 := by
     have hpos' : 0≤ dm1*((1 - X0)*Xk 1) := mul_nonneg (le_of_lt z8) (mul_nonneg (le_of_lt z14) (le_of_lt (z23 1)));have hre : dm1*dm1*(1 - X0)*Xk 1 - dm1*(dm1 - 1)*(1 - X0)*Xk 1=dm1*((1 - X0)*Xk 1) := by ring
     linarith only [hpos',hre]
    exact div_le_div_of_nonneg_left (mul_nonneg (le_of_lt z5) (le_of_lt z4)) z64 z65
   exact le_trans h1 h2
  have z66 : ∑ j ∈ Finset.Ico (m+2) (d - 1),↑(d - 1 - j) / (xVDef d j θ0*(xVDef d j θ0 - 1))≤ b1*b1 / (dm1*(dm1 - 1)*(1 - X0)*Xk 1) := by
   have z67 : 0≤ dm1*(dm1 - 1)*(1 - X0)*Xk 1 := le_of_lt (mul_pos (mul_pos (mul_pos z8 z13) z14) (z23 1))
   by_cases hb3_eq : d - m=3
   · have hem : Finset.Ico (m+2) (d - 1)=∅ := Finset.Ico_eq_empty (by omega)
     rw [hem,Finset.sum_empty];exact div_nonneg (mul_nonneg (le_of_lt z4) (le_of_lt z4)) z67
   · have z50 := z27 2 (by norm_num) (by omega)
     refine le_trans z50 ?_
     exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by push_cast;linarith only []) (le_of_lt z4)) z67
  linarith only [z60,z66,show b1 / (dm1*(dm1 - 1)*(1 - X0)*Xk 1)*(b1+b2)=b2*b1 / (dm1*(dm1 - 1)*(1 - X0)*Xk 1)+b1*b1 / (dm1*(dm1 - 1)*(1 - X0)*Xk 1) by ring]
 have z68 : (max 0 (max μ0 μW - b1*x1 - 1)*B1)*dm1 / (b*b1*b2)≤ (2*dm1 / ((dm1 - 1)*(1 - X0)))*((b1+b2) / b2)*(X0*w / Xk 1) := by
  have z69 : 0≤ B1 := B1_nonneg d m θ0 hθ0_le1 hx0_gt1;have h1 := mul_le_mul z56 z58 z69 (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt z8)) (le_of_lt z11));have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (le_of_lt z8))
   (mul_nonneg (mul_nonneg (le_of_lt z1) (le_of_lt z4)) (le_of_lt z5))
  have heq : (2*dm1*X0*(b1 / (dm1*(dm1 - 1)*(1 - X0)*Xk 1)*(b1+b2)))*dm1 / (b*b1*b2)=(2*dm1 / ((dm1 - 1)*(1 - X0)))*((b1+b2) / b2)*(X0*w / Xk 1) := by
   dsimp only [w];field_simp [ne_of_gt z1,ne_of_gt z4,ne_of_gt z5,ne_of_gt z8,ne_of_gt z13,ne_of_gt z14,ne_of_gt (z23 1)]
  linarith only [h2,heq]
 have z70 : M2_norm=(max 0 (max μ0 μW - b1*x1 - 1)*B1)*dm1 / (b*b1*b2)+(C1 / x1)*dm1 / (b*b1*b2)+Mc*dm1 / (b*b1*b2) := by
  dsimp only [M2_norm,Mlin];ring
 have z71 : dm1 / ((dm1 - 1)*(1 - X0))≤ 101 / 100 := by
  have h1 : 0< (dm1 - 1)*(1 - X0) := mul_pos z13 z14;rw [div_le_div_iff₀ h1 (by norm_num)];nlinarith only [z10,hX0_le]
 have z72 : X0+w*(255 / 256)≤ Xk 1 := by
  dsimp only [Xk,w];push_cast;have h1 : (255 / 256 : ℝ)≤ 1 - X0 := by linarith only [hX0_le]
  have h2 : (1 / b)*(255 / 256)≤ (1 - X0) / b1 := by
   rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ z1 z4];nlinarith only [h1,z2,z1]
  linarith only [h2]
 have z73 : w / Xk 1≤ 256 / 255 := by
  have h1 : w*(255 / 256)≤ Xk 1 := by linarith only [z72,z11]
  rw [div_le_div_iff₀ (z23 1) (by norm_num)];linarith only [h1]
 have z74 : Xk 2 / Xk 1≤ 1+(w / (1 - w)) / Xk 1 := by
  have h1 : Xk 2=Xk 1+(1 - X0) / b1 := by
   have := z24 1;linarith only [this]
  rw [h1,add_div,div_self (ne_of_gt (z23 1))];have h2 : (1 - X0) / b1≤ w / (1 - w) := by
   rw [z17];dsimp only [w];have : 1 / b / (b1 / b)=1 / b1 := by field_simp [ne_of_gt z1,ne_of_gt z4]
   rw [this];exact div_le_div_of_nonneg_right (by linarith only [z11]) (le_of_lt z4)
  linarith only [div_le_div_of_nonneg_right h2 (le_of_lt (z23 1))]
 have z75 : Xk 2 / Xk 1≤ 2 := by
  have h1 : Xk 2=X0+2*((1 - X0) / b1) := by dsimp only [Xk];push_cast;ring
  have h2 : Xk 1=X0+1*((1 - X0) / b1) := by dsimp only [Xk];push_cast;ring
  rw [div_le_iff₀ (z23 1),h1,h2];linarith only [z11]
 have z76 : 0≤ dm1 / ((dm1 - 1)*(1 - X0)) := div_nonneg (le_of_lt z8) (mul_nonneg (le_of_lt z13) (le_of_lt z14));have z77 : 0≤ Xk 2 / Xk 1 := div_nonneg (le_of_lt (z23 2)) (le_of_lt (z23 1));have z78 : 0≤ X0*w / Xk 1 := div_nonneg (mul_nonneg (le_of_lt z11) (le_of_lt z15)) (le_of_lt (z23 1));have z79 : X0*w / Xk 1≤ (1 / 256)*(256 / 255) := by
  rw [mul_div_assoc];exact mul_le_mul hX0_le z73 (div_nonneg (le_of_lt z15) (le_of_lt (z23 1))) (by norm_num)
 have z80 : 2*dm1 / ((dm1 - 1)*(1 - X0))≤ 2*(101 / 100) := by
  linarith only [z71,show 2*dm1 / ((dm1 - 1)*(1 - X0))=2*(dm1 / ((dm1 - 1)*(1 - X0))) by ring]
 have z81 : b1 / b≤ 1 := by rw [div_le_one z1];linarith only [z2]
 have z82 : 0≤ (b1+b2) / b2 := div_nonneg (by linarith only [z4,z5]) (le_of_lt z5);refine ⟨?_,?_,?_⟩
 · intro hb4
   have z83 : (b1+b2) / b2≤ 3 := by rw [div_le_iff₀ z5];linarith only [hb3,z2,z3]
   have z84 : (max 0 (max μ0 μW - b1*x1 - 1)*B1)*dm1 / (b*b1*b2)≤ 1 / 10 := by
    have h1 := mul_le_mul (mul_le_mul z80 z83 z82 (by norm_num)) z79 z78 (by norm_num);linarith only [z68,h1]
   have z85 : Mc*dm1 / (b*b1*b2)≤ 202 / 100 := by
    have h2 := mul_le_mul (mul_le_mul z81 z71 z76 (by norm_num)) z75 z77 (by norm_num);linarith only [z49,h2]
   linarith only [z70,z48,z84,z73,z85]
 · intro hb5
   have hb5r : (5 : ℝ)≤ b := by dsimp only [b];exact_mod_cast hb5
   have z83 : (b1+b2) / b2≤ 7 / 3 := by rw [div_le_div_iff₀ z5 (by norm_num)];linarith only [hb5r,z2,z3]
   have z84 : (max 0 (max μ0 μW - b1*x1 - 1)*B1)*dm1 / (b*b1*b2)≤ 5 / 100 := by
    have h1 := mul_le_mul (mul_le_mul z80 z83 z82 (by norm_num)) z79 z78 (by norm_num);linarith only [z68,h1]
   have z85 : Mc*dm1 / (b*b1*b2)≤ 202 / 100 := by
    have h2 := mul_le_mul (mul_le_mul z81 z71 z76 (by norm_num)) z75 z77 (by norm_num);linarith only [z49,h2]
   linarith only [z70,z48,z84,z73,z85]
 · intro hb9
   dsimp only;have hb9r : (9 : ℝ)≤ b := by dsimp only [b];exact_mod_cast hb9
   have z83 : (b1+b2) / b2≤ 15 / 7 := by rw [div_le_div_iff₀ z5 (by norm_num)];linarith only [hb9r,z2,z3]
   have z84 : (max 0 (max μ0 μW - b1*x1 - 1)*B1)*dm1 / (b*b1*b2)≤ 2 / 100 := by
    have h1 := mul_le_mul (mul_le_mul z80 z83 z82 (by norm_num)) z79 z78 (by norm_num);linarith only [z68,h1]
   have z72' : X0+w*(1 - X0)≤ Xk 1 := by
    dsimp only [Xk,w];simp only [Nat.cast_one,one_mul];have h2 : (1 / b)*(1 - X0)≤ (1 - X0) / b1 := by
     rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ z1 z4];nlinarith only [z14,z2,z1]
    linarith only [h2]
   have z86 : w / Xk 1≤ w / (X0+w*(1 - X0)) := div_le_div_of_nonneg_left (le_of_lt z15) (add_pos z11 (mul_pos z15 z14)) z72';have z85 : Mc*dm1 / (b*b1*b2)≤ (101 / 100)*(1+(w / (X0+w*(1 - X0))) / (1 - w)) := by
    have z87 : 0< 1 - w := by rw [z17];exact div_pos z4 z1
    have z88 : Xk 2 / Xk 1≤ 1+(w / (X0+w*(1 - X0))) / (1 - w) := by
     have hrew : (w / (1 - w)) / Xk 1=(w / Xk 1) / (1 - w) := by ring
     rw [hrew] at z74;linarith only [z74,div_le_div_of_nonneg_right z86 (le_of_lt z87)]
    have h2 := mul_le_mul (mul_le_mul z81 z71 z76 (by norm_num)) z88 z77 (by norm_num);linarith only [z49,h2]
   linarith only [z70,z48,z84,z86,z85]

lemma H4_small_X0_tq1 (d m r1 r0 e c : ℕ)
 (hd : 8≤ d) (hm : 1≤ m) (hmd : m+3≤ d) (hr1 : d - m< r1) (hr0 : 1≤ r0) (he : 1≤ e)
 (hr1e : r1+e≤ (d - 1)*(d - m))
 (hc_b : c≤ d - m) (hc_dm1 : c≤ d - 1) (hc_e : c≤ e)
 (hH4 : 5*(r0 : ℝ)≤ (5+((r1 : ℝ) - ↑(d - m)) / (↑(d - 2)*↑(d - m)))*(e : ℝ))
 (hX0_le : xVDef d m (thDef d m r1 r0 e) / ↑(d - 1)≤ 1 / 256) :
 let b : ℝ := ↑(d - m)
 let D : ℝ := ↑(d - 2)
 let w : ℝ := 1 / b
 let y : ℝ := ((r1 : ℝ) - b) / (D*b)
 let A0 : ℝ := 5*(r0 : ℝ) / (5+y)
 let H0 : ℝ := srHDef d m r1 r0 e
 let θ0 := thDef d m r1 r0 e
 let θW := thDef d m (r1+c) (r0+d - 2 - c) (e - c)
 let μ0 := b*xVDef d m θ0
 let μW := b*xVDef d m θW
 let b' : ℝ := H0 / (D*b)
 ((r0 : ℝ) - H0)*max 0 (μW - μ0) / (xVDef d m θ0 - 1) / (A0*b)≤ (205 / 1000)*w+(66 / 10)*(y*b' / (y+b')) := by
 intro b D w y A0 H0 θ0 θW μ0 μW b';have z0 := H4_base_facts d m r1 r0 e hd hm hmd hr1 hr0 he hr1e hH4;dsimp only at z0
 rcases z0 with ⟨hH0_eq,hbx0,hx0_eq,_,_,hH0_nn,hH0_le_A0,hA0_le_e,_,hx0_gt1,_,_,_⟩
 have hb3 : (3 : ℝ)≤ b := by dsimp only [b];exact_mod_cast (show 3≤ d - m by omega)
 have z1 : 0< b := by linarith
 have z2 : 0< D := Nat.cast_pos.mpr (by omega);have z3 : ((d - 1 : ℕ) : ℝ)=D+1 := by
  dsimp only [D];rw [show d - 1=d - 2+1 by omega,Nat.cast_add,Nat.cast_one]
 have z4 : (0 : ℝ)< ↑(d - 1) := by linarith only [z2,z3]
 have z5 : (0 : ℝ)< (r0 : ℝ) := Nat.cast_pos.mpr (by omega);have z6 : (0 : ℝ)< (e : ℝ) := Nat.cast_pos.mpr (by omega);have z7 : 0< y := by
  dsimp only [y];have : b< (r1 : ℝ) := by dsimp only [b];exact_mod_cast hr1
  exact div_pos (by linarith) (mul_pos z2 z1)
 have z8 : 0< A0 := by dsimp only [A0];positivity
 have z9 : 0< w := div_pos zero_lt_one z1;have z10 : 1 / (↑(d - 1) : ℝ)< 1 / 256 := by
  have : 1 / (↑(d - 1) : ℝ)< xVDef d m θ0 / ↑(d - 1) := div_lt_div_of_pos_right hx0_gt1 z4;exact lt_of_lt_of_le this hX0_le
 have z11 : (256 : ℝ)< ↑(d - 1) := by
  have h1 := z10;rw [div_lt_iff₀ z4] at h1;linarith only [h1]
 have z12 : (r1 : ℝ)+1≤ ↑(d - 1)*b := by
  dsimp only [b];exact_mod_cast (show r1+1≤ (d - 1)*(d - m) by omega)
 have z13 : y< 1 / 256 := by
  have h1 : y< xVDef d m θ0 / ↑(d - 1) := by
   rw [hx0_eq,div_div];dsimp only [y];rw [div_lt_div_iff₀ (mul_pos z2 z1) (mul_pos z1 z4)];have h2 : ((r1 : ℝ) - b)*↑(d - 1)< ((r1 : ℝ)+srHDef d m r1 r0 e)*D := by
    nlinarith only [z12,z3,hH0_nn,z1,z2]
   nlinarith only [h2,z1]
  exact lt_of_lt_of_le h1 hX0_le
 set v : ℝ := A0 / (e : ℝ);set β0 : ℝ := 16*y / (16*y+1);have z14 : 0< v := div_pos z8 z6;have z15 : v≤ 1 := (div_le_one z6).mpr hA0_le_e;have hβ0_nn : 0≤ β0 := by dsimp only [β0];positivity
 have hβ0_le16y : β0≤ 16*y := by dsimp only [β0];exact div_le_self (by linarith only [z7]) (by linarith only [z7])
 have hβ0_le : β0≤ 1 / 16 := by dsimp only [β0];rw [div_le_div_iff₀ (by linarith only [z7]) (by norm_num)];linarith only [z13]
 have z16 : H0 / A0=1 - β0*om4_v v := by
  dsimp only [H0];rw [hH0_eq];unfold srHY;dsimp only;have hmin : min A0 (e : ℝ)=A0 := min_eq_left hA0_le_e;rw [hmin];have hom := om4_eq z8 z6;have hR : srR A0 (e : ℝ) / A0=1 - om4_v v := by
   have : (A0 - srR A0 (e : ℝ)) / A0=1 - srR A0 (e : ℝ) / A0 := by field_simp [ne_of_gt z8]
   linarith only [hom,this]
  have hrew : ((1 - β0)*A0+β0*srR A0 (e : ℝ)) / A0=(1 - β0)+β0*(srR A0 (e : ℝ) / A0) := by
   field_simp [ne_of_gt z8]
  change ((1 - β0)*A0+β0*srR A0 (e : ℝ)) / A0=1 - β0*om4_v v;rw [hrew,hR];ring
 have z17 : (125 / 128)*A0≤ H0 := by
  have h1 : om4_v v≤ 3 / 8 := om4_v_le_3_8 (le_of_lt z14) z15;have h2 : 125 / 128≤ H0 / A0 := by rw [z16];nlinarith only [hβ0_nn,hβ0_le,h1]
  rwa [le_div_iff₀ z8] at h2
 have z18 : 0< H0 := by nlinarith only [z17,z8]
 have z19 : 0< b' := div_pos z18 (mul_pos z2 z1);have z20 : ((r0 : ℝ) - H0) / A0=y / 5+β0*om4_v v := by
  have z21 : (r0 : ℝ) / A0=1+y / 5 := by
   dsimp only [A0];field_simp [ne_of_gt z5,ne_of_gt (by linarith only [z7] : 0< 5+y)]
  have : ((r0 : ℝ) - H0) / A0=(r0 : ℝ) / A0 - H0 / A0 := sub_div _ _ _;rw [this,z21,z16];ring
 have z22 : xVDef d m θ0 - 1=D*(y+b') := by
  rw [hx0_eq];dsimp only [y,b',H0];have z23 : (↑(d - m) : ℝ) ≠ 0 := ne_of_gt z1;have z24 : (↑(d - 2) : ℝ) ≠ 0 := ne_of_gt z2;dsimp only [b,D];field_simp [z23,z24];ring
 have z25 : max 0 (μW - μ0)=max 0 ((c : ℝ)+srHDef d m (r1+c) (r0+d - 2 - c) (e - c) - H0) := by
  have hμ0_eq : μ0=(r1 : ℝ)+H0 := hbx0;have hμW_eq : μW=(r1 : ℝ)+(c : ℝ)+srHDef d m (r1+c) (r0+d - 2 - c) (e - c) := by
   dsimp only [μW,θW,thDef,xVDef];rw [if_pos (by omega : m≤ d - 2)];have hdm : ((d : ℝ) - 1 - m)=↑(d - 1 - m) := by
    rw [Nat.cast_sub (by omega : m≤ d - 1),Nat.cast_sub (by omega : 1≤ d)];simp
   have z26 : (0 : ℝ)< ↑(d - 1 - m) := Nat.cast_pos.mpr (by omega);have z23 : (↑(d - m) : ℝ) ≠ 0 := ne_of_gt z1;rw [hdm,Nat.cast_add];dsimp only [b];field_simp [z23,ne_of_gt z26];ring
  congr 1;linarith only [hμ0_eq,hμW_eq]
 have z27 := H4_small_X0_dmu d m r1 r0 e c hd hm hmd hr1 hr0 he hr1e hc_b hc_dm1 hc_e hH4 hX0_le;dsimp only at z27;set dmu : ℝ := max 0 (μW - μ0);have z28 : 0≤ dmu := le_max_left _ _;have z29 : dmu≤ (e : ℝ) := by rw [z25];exact z27.1
 have z30 : dmu / D≤ (↑(d - 1) : ℝ) / D := by
  have h1p : 1 - 1 / (↑(d - 1) : ℝ)=D / ↑(d - 1) := by field_simp [ne_of_gt z4];linarith only [z3]
  have h2 := z27.2.1;rw [← z25,h1p] at h2;have h3 : D / ↑(d - 1)*(dmu / D)=dmu / ↑(d - 1) := by field_simp [ne_of_gt z2,ne_of_gt z4]
  change D / ↑(d - 1)*(dmu / D)≤ 1 at h2;rw [h3,div_le_one z4] at h2;exact div_le_div_of_nonneg_right h2 (le_of_lt z2)
 have z31 : ((r0 : ℝ) - H0)*dmu / (xVDef d m θ0 - 1) / (A0*b)=(y / 5)*(w*(dmu / D) / (y+b'))+(β0*om4_v v)*(w*(dmu / D) / (y+b')) := by
  rw [z22];have h1 : ((r0 : ℝ) - H0) / A0=y / 5+β0*om4_v v := z20;have h2 : ((r0 : ℝ) - H0)*dmu / (D*(y+b')) / (A0*b)=(((r0 : ℝ) - H0) / A0)*(w*(dmu / D) / (y+b')) := by
   dsimp only [w];field_simp [ne_of_gt z8,ne_of_gt z1,ne_of_gt z2,ne_of_gt (by linarith only [z7,z19] : 0< y+b')]
  rw [h2,h1];ring
 rw [z31];have ht1 : (y / 5)*(w*(dmu / D) / (y+b'))≤ (205 / 1000)*w := by
  have z32 : y / (y+b')≤ 1 := (div_le_one (by linarith only [z7,z19])).mpr (by linarith only [z19]);have z33 : (↑(d - 1) : ℝ) / D≤ 205 / 200 := by
   rw [div_le_div_iff₀ z2 (by norm_num)];linarith only [z3,z11]
  have hrew : (y / 5)*(w*(dmu / D) / (y+b'))=(1 / 5)*w*(y / (y+b'))*(dmu / D) := by ring
  rw [hrew];have h1 : (y / (y+b'))*(dmu / D)≤ 1*(205 / 200) := mul_le_mul z32 (le_trans z30 z33) (div_nonneg z28 (le_of_lt z2)) (by norm_num);nlinarith only [h1,z9]
 have ht2 : (β0*om4_v v)*(w*(dmu / D) / (y+b'))≤ (66 / 10)*(y*b' / (y+b')) := by
  have z34 : om4_v v≤ (2 / 5)*v := om4_v_div_v_le (le_of_lt z14);have z35 : 0≤ om4_v v := by unfold om4_v;positivity
  have z36 : w*(dmu / D)≤ (128 / 125)*(b' / v) := by
   have h1 : w*(dmu / D)≤ (e : ℝ) / (D*b) := by
    rw [show w*(dmu / D)=dmu / (D*b) by dsimp only [w];ring]
    exact div_le_div_of_nonneg_right z29 (le_of_lt (mul_pos z2 z1))
   have h2 : (e : ℝ) / (D*b)=(A0 / H0)*(b' / v) := by
    dsimp only [b',v];field_simp [ne_of_gt z8,ne_of_gt z18,ne_of_gt z6,ne_of_gt z2,ne_of_gt z1]
   have h3 : A0 / H0≤ 128 / 125 := by rw [div_le_div_iff₀ z18 (by norm_num)];linarith only [z17]
   rw [h2] at h1;exact le_trans h1 (mul_le_mul_of_nonneg_right h3 (div_nonneg (le_of_lt z19) (le_of_lt z14)))
  have hnum : (β0*om4_v v)*(w*(dmu / D))≤ (16*y*((2 / 5)*v))*((128 / 125)*(b' / v)) := by
   have h1 : β0*om4_v v≤ 16*y*((2 / 5)*v) := mul_le_mul hβ0_le16y z34 z35 (by linarith only [z7]);exact mul_le_mul h1 z36 (mul_nonneg (le_of_lt z9) (div_nonneg z28 (le_of_lt z2)))
    (mul_nonneg (by linarith only [z7]) (by linarith only [z14]))
  have z37 : (16*y*((2 / 5)*v))*((128 / 125)*(b' / v))=(4096 / 625)*(y*b') := by
   field_simp [ne_of_gt z14];ring
  rw [z37] at hnum;have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt (by linarith only [z7,z19] : 0< y+b'));have z38 : (β0*om4_v v)*(w*(dmu / D) / (y+b'))=(β0*om4_v v)*(w*(dmu / D)) / (y+b') := by ring
  have z39 : (4096 / 625)*(y*b') / (y+b')=(4096 / 625)*(y*b' / (y+b')) := by ring
  rw [z38];rw [z39] at hdiv;have z40 : 0≤ y*b' / (y+b') := div_nonneg (mul_nonneg (le_of_lt z7) (le_of_lt z19)) (by linarith only [z7,z19]);linarith only [hdiv,z40]
 linarith only [ht1,ht2]

lemma cand_xw_shifted_bound (d m : ℕ) (θ0 θW : ℝ)
 (hb5 : m+5≤ d) (hθ0W : θ0≤ θW) (hθW1 : θW≤ 1) (hx0_gt1 : 1< xVDef d m θ0)
 (E_lo : ℝ)
 (hR : let D1 : ℝ := ↑(d - 1)
  let p : ℝ := 1 / D1
  let b1N : ℕ := d - 1 - m
  let X0 : ℝ := xVDef d m θ0 / D1
  let XW : ℝ := xVDef d m θW / D1
  let Xk : ℕ→ ℝ := fun k => X0+(k : ℝ) / (b1N : ℝ)*(1 - X0)
  let XWk : ℕ→ ℝ := fun k => XW+(k : ℝ) / (b1N : ℝ)*(1 - XW)
  1+p*E_lo≤ ∏ k ∈ Finset.Ico 1 (b1N - 1),(1+p*((Xk (k+1) - XWk k) / (Xk (k+1)*(XWk k - p))))) :
 let D1 : ℝ := ↑(d - 1)
 let p : ℝ := 1 / D1
 let b1N : ℕ := d - 1 - m
 let X0 : ℝ := xVDef d m θ0 / D1
 let XW : ℝ := xVDef d m θW / D1
 let X1 : ℝ := X0+(1 : ℝ) / (b1N : ℝ)*(1 - X0)
 let xd2 : ℝ := XW+((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ)*(1 - XW)
 let id2 : ℝ := 1 / (xd2 - p)
 let P1 := ∏ j ∈ Finset.Ico (m+1) (d - 1),xVDef d j θW*(xVDef d j θ0 - 1) / (xVDef d j θ0*(xVDef d j θW - 1))
 XW*(1 - P1) / p≤ XW / X1 - XW*(1 - p / X1)*(id2+(1+p*id2)*E_lo) := by
 intro D1 p b1N X0 XW X1 xd2 id2 P1;have z0 : 0< D1 := Nat.cast_pos.mpr (by omega);have z1 : (0 : ℝ)< (b1N : ℝ) := Nat.cast_pos.mpr (by omega);have z2 : 0< p := div_pos zero_lt_one z0;have z3 : p< X0 := by dsimp only [p,X0];exact div_lt_div_of_pos_right hx0_gt1 z0
 have z4 : X0≤ XW := by
  dsimp only [X0,XW];refine div_le_div_of_nonneg_right ?_ (le_of_lt z0);unfold xVDef;have h1 : (m : ℝ)≤ (d : ℝ) - 1 := by
   have : (m : ℝ)≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega);rw [Nat.cast_sub (by omega : 1≤ d)] at this;simpa using this
  nlinarith
 have z5 : XW≤ 1 := by
  dsimp only [XW];rw [div_le_one z0];unfold xVDef;have z6 : (d : ℝ) - 1=D1 := by dsimp only [D1];rw [Nat.cast_sub (by omega : 1≤ d)];simp
  rw [z6];have : (m : ℝ)≤ D1 := by dsimp only [D1];exact_mod_cast (by omega : m≤ d - 1)
  nlinarith
 have z7 : X0≤ 1 := le_trans z4 z5;have z8 : p< X1 := by
  have h1 : 0≤ (1 : ℝ) / (b1N : ℝ)*(1 - X0) := mul_nonneg (div_nonneg zero_le_one (le_of_lt z1)) (by linarith only [z7]);dsimp only [X1];linarith only [z3,h1]
 have z9 : 0< X1 := lt_trans z2 z8;have z10 : p< xd2 := by
  dsimp only [xd2];have : 0≤ ((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ)*(1 - XW) := by positivity
  linarith only [z3,z4,this]
 have hpid := P1_shifted_id d m θ0 θW (by omega) hθ0W hθW1 hx0_gt1;dsimp only at hpid;have z11 : (X1 - p) / X1=1 - p / X1 := by field_simp [ne_of_gt z9]
 have z12 : xd2 / (xd2 - p)=1+p*id2 := by
  dsimp only [id2];field_simp [ne_of_gt (sub_pos.mpr z10)];ring
 have z13 : 0< 1 - p / X1 := by rw [← z11];exact div_pos (sub_pos.mpr z8) z9
 have z14 : 0< 1+p*id2 := by dsimp only [id2];have := sub_pos.mpr z10;positivity
 have z15 : (1 - p / X1)*(1+p*id2)*(1+p*E_lo)≤ P1 := by
  have z16 : P1=(1 - p / X1)*(1+p*id2)*∏ k ∈ Finset.Ico 1 (b1N - 1),(1+p*((X0+((k+1 : ℕ) : ℝ) / (b1N : ℝ)*(1 - X0) - (XW+(k : ℝ) / (b1N : ℝ)*(1 - XW))) / ((X0+((k+1 : ℕ) : ℝ) / (b1N : ℝ)*(1 - X0))*(XW+(k : ℝ) / (b1N : ℝ)*(1 - XW) - p)))) := by
   dsimp only [P1];rw [hpid];have h1 : X0+((1 : ℕ) : ℝ) / (b1N : ℝ)*(1 - X0)=X1 := by simp [X1]
   rw [h1,z11,z12]
  rw [z16];exact mul_le_mul_of_nonneg_left hR (le_of_lt (mul_pos z13 z14))
 have z17 : 0≤ XW := le_trans (le_of_lt (lt_trans z2 z3)) z4;have z18 : 1 - P1≤ 1 - (1 - p / X1)*(1+p*id2)*(1+p*E_lo) := by linarith only [z15]
 have hrew : 1 - (1 - p / X1)*(1+p*id2)*(1+p*E_lo)=p*(1 / X1 - (1 - p / X1)*(id2+(1+p*id2)*E_lo)) := by ring
 rw [hrew] at z18;have hmul := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left z18 z17) (le_of_lt z2);have z19 : XW*(p*(1 / X1 - (1 - p / X1)*(id2+(1+p*id2)*E_lo))) / p=XW / X1 - XW*(1 - p / X1)*(id2+(1+p*id2)*E_lo) := by
  field_simp [ne_of_gt z2]
 linarith only [hmul,z19]

lemma H4_small_X0_b34 (d m r1 r0 e c : ℕ)
 (hd : 8≤ d) (hm : 1≤ m) (hmd : m+3≤ d) (hb4 : d - m≤ 4)
 (hr1 : d - m< r1) (hr0 : 1≤ r0) (he : 1≤ e)
 (hr1e : r1+e≤ (d - 1)*(d - m))
 (hc_b : c≤ d - m) (hc_dm1 : c≤ d - 1) (hc_e : c≤ e)
 (hH4 : 5*(r0 : ℝ)≤ (5+((r1 : ℝ) - ↑(d - m)) / (↑(d - 2)*↑(d - m)))*(e : ℝ))
 (hX0_le : xVDef d m (thDef d m r1 r0 e) / ↑(d - 1)≤ 1 / 256)
 (hθ0W : thDef d m r1 r0 e≤ thDef d m (r1+c) (r0+d - 2 - c) (e - c)) :
 let b : ℝ := ↑(d - m)
 let θ0 := thDef d m r1 r0 e
 let θW := thDef d m (r1+c) (r0+d - 2 - c) (e - c)
 let μW := b*xVDef d m θW
 let P1 := ∏ j ∈ Finset.Ico (m+1) (d - 1),xVDef d j (max θ0 θW)*(xVDef d j θ0 - 1) / (xVDef d j θ0*(xVDef d j (max θ0 θW) - 1))
 μW*(1 - P1) / b≤ 1 / 2 := by
 intro b θ0 θW μW P1;have z0 := H4_base_facts d m r1 r0 e hd hm hmd hr1 hr0 he hr1e hH4;dsimp only at z0
 rcases z0 with ⟨_,hbx0,_,hx1_eq,hx2_eq,_,_,_,_,hx0_gt1,_,hθ0_le1,_⟩
 have hb3 : (3 : ℝ)≤ b := by dsimp only [b];exact_mod_cast (show 3≤ d - m by omega)
 have z1 : 0< b := by linarith
 have z2 : ((d - 1 : ℕ) : ℝ)=↑(d - 2)+1 := by
  rw [show d - 1=d - 2+1 by omega,Nat.cast_add,Nat.cast_one]
 have z3 : (0 : ℝ)< ↑(d - 1) := Nat.cast_pos.mpr (by omega);have z4 : (0 : ℝ)< ↑(d - 2) := Nat.cast_pos.mpr (by omega);have z5 : 1 / (↑(d - 1) : ℝ)< 1 / 256 := by
  have : 1 / (↑(d - 1) : ℝ)< xVDef d m θ0 / ↑(d - 1) := div_lt_div_of_pos_right hx0_gt1 z3;exact lt_of_lt_of_le this hX0_le
 have z6 : (256 : ℝ)< ↑(d - 1) := by
  have h1 := z5;rw [div_lt_iff₀ z3] at h1;linarith only [h1]
 have z7 := H4_small_X0_dmu d m r1 r0 e c hd hm hmd hr1 hr0 he hr1e hc_b hc_dm1 hc_e hH4 hX0_le;dsimp only at z7;have hμW_sub : μW - b*xVDef d m θ0≤ ↑(d - 1) := by
  have hμW_eq : μW=(r1 : ℝ)+(c : ℝ)+srHDef d m (r1+c) (r0+d - 2 - c) (e - c) := by
   dsimp only [μW,θW,thDef,xVDef];rw [if_pos (by omega : m≤ d - 2)];have hdm : ((d : ℝ) - 1 - m)=↑(d - 1 - m) := by
    rw [Nat.cast_sub (by omega : m≤ d - 1),Nat.cast_sub (by omega : 1≤ d)];simp
   have z8 : (0 : ℝ)< ↑(d - 1 - m) := Nat.cast_pos.mpr (by omega);have z9 : (↑(d - m) : ℝ) ≠ 0 := ne_of_gt z1;rw [hdm,Nat.cast_add];dsimp only [b];field_simp [z9,ne_of_gt z8];ring
  have h1p : 1 - 1 / (↑(d - 1) : ℝ)=↑(d - 2) / ↑(d - 1) := by field_simp [ne_of_gt z3];linarith only [z2]
  have hbd := z7.2.1;rw [h1p] at hbd;have heq : ↑(d - 2) / ↑(d - 1)*(max 0 ((c : ℝ)+srHDef d m (r1+c) (r0+d - 2 - c) (e - c) - srHDef d m r1 r0 e) / ↑(d - 2))=max 0 ((c : ℝ)+srHDef d m (r1+c) (r0+d - 2 - c) (e - c) - srHDef d m r1 r0 e) / ↑(d - 1) := by
   field_simp [ne_of_gt z4,ne_of_gt z3]
  rw [heq,div_le_one z3] at hbd;linarith only [hμW_eq,hbx0,hbd,le_max_right (0 : ℝ) ((c : ℝ)+srHDef d m (r1+c) (r0+d - 2 - c) (e - c) - srHDef d m r1 r0 e)]
 have hθ_diff : max 0 (θW - θ0)≤ (↑(d - 1) : ℝ) / (b*↑(d - m - 1)) := by
  have z8 : (0 : ℝ)< ↑(d - m - 1) := Nat.cast_pos.mpr (by omega);have z10 : b*↑(d - m - 1)*(θW - θ0)=μW - b*xVDef d m θ0 := by
   dsimp only [μW];unfold xVDef;have hdm : ((d : ℝ) - 1 - m)=↑(d - m - 1) := by
    rw [Nat.cast_sub (by omega : 1≤ d - m),Nat.cast_sub (by omega : m≤ d)];push_cast;ring
   rw [hdm];ring
  rw [max_eq_right (sub_nonneg.mpr hθ0W),le_div_iff₀ (mul_pos z1 z8)];linarith only [z10,hμW_sub]
 have hP1 := one_sub_P1_le d m θ0 θW hmd hθ0_le1 hx0_gt1;dsimp only at hP1;have z11 : xVDef d m θW≤ (↑(d - 1) : ℝ)*(1 / 256+1 / b) := by
  have hx0 : xVDef d m θ0≤ (↑(d - 1) : ℝ) / 256 := by
   have h1 := (div_le_iff₀ z3).mp hX0_le;linarith only [h1]
  have h1 : b*xVDef d m θW≤ b*((↑(d - 1) : ℝ) / 256)+↑(d - 1) := by
   dsimp only [μW] at hμW_sub;nlinarith only [hx0,hμW_sub,z1]
  have h2 : b*((↑(d - 1) : ℝ) / 256)+↑(d - 1)=b*((↑(d - 1) : ℝ)*(1 / 256+1 / b)) := by
   field_simp [ne_of_gt z1]
  nlinarith only [h1,h2,z1]
 have z12 : 0≤ xVDef d m θW := by
  have z13 : xVDef d m θ0≤ xVDef d m θW := by
   unfold xVDef;have hdm : (0 : ℝ)≤ (d : ℝ) - 1 - m := by
    have h1 : (m : ℝ)≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega);rw [Nat.cast_sub (by omega : 1≤ d)] at h1;simp only [Nat.cast_one] at h1;linarith only [h1]
   nlinarith only [hθ0W,hdm]
  linarith only [hx0_gt1,z13]
 have hrew : μW*(1 - P1) / b=xVDef d m θW*(1 - P1) := by
  dsimp only [μW];field_simp [ne_of_gt z1]
 rw [hrew];have z14 := B1_nonneg d m θ0 hθ0_le1 hx0_gt1;have z15 := mul_le_mul_of_nonneg_left hP1 z12
 rcases (show d - m=3∨d - m=4 by omega) with hb3_eq | hb4_eq
 · have z16 : b=3 := by dsimp only [b];exact_mod_cast hb3_eq
   have z17 : (↑(d - m - 1) : ℝ)=2 := by exact_mod_cast (show d - m - 1=2 by omega)
   have z18 : (↑(d - m - 2) : ℝ)=1 := by exact_mod_cast (show d - m - 2=1 by omega)
   have hico : Finset.Ico (m+1) (d - 1)={m+1} := by
    have : d - 1=m+1+1 := by omega
    rw [this];exact Nat.Ico_succ_singleton (m+1)
   have z19 : (49 / 100)*↑(d - 1)≤ xVDef d (m+1) θ0 := by
    rw [hx1_eq,z17,z18];linarith
   have z20 : (48 / 100)*↑(d - 1)≤ xVDef d (m+1) θ0 - 1 := by linarith
   have z21 : ∑ j ∈ Finset.Ico (m+1) (d - 1),↑(d - 1 - j) / (xVDef d j θ0*(xVDef d j θ0 - 1))≤ 1 / ((49 / 100*↑(d - 1))*(48 / 100*↑(d - 1))) := by
    rw [hico,Finset.sum_singleton];have hnum : (↑(d - 1 - (m+1)) : ℝ)=1 := by exact_mod_cast (show d - 1 - (m+1)=1 by omega)
    rw [hnum];exact div_le_div_of_nonneg_left zero_le_one (by positivity)
     (mul_le_mul z19 z20 (by positivity) (by linarith))
   rw [z16,z17] at hθ_diff;rw [z16] at z11;have hmul : xVDef d m θW*(max 0 (θW - θ0)*∑ j ∈ Finset.Ico (m+1) (d - 1),↑(d - 1 - j) / (xVDef d j θ0*(xVDef d j θ0 - 1)))≤ ((↑(d - 1) : ℝ)*(1 / 256+1 / 3))*(((↑(d - 1) : ℝ) / (3*2))*(1 / ((49 / 100*↑(d - 1))*(48 / 100*↑(d - 1))))) := mul_le_mul z11 (mul_le_mul hθ_diff z21 z14 (by positivity)) (mul_nonneg (le_max_left _ _) z14) (by positivity);have z22 : ((↑(d - 1) : ℝ)*(1 / 256+1 / 3))*(((↑(d - 1) : ℝ) / (3*2))*(1 / ((49 / 100*↑(d - 1))*(48 / 100*↑(d - 1)))))=(1 / 256+1 / 3) / (6*(49 / 100)*(48 / 100)) := by field_simp [ne_of_gt z3];ring
   linarith [z15,hmul,z22]
 · have z16 : b=4 := by dsimp only [b];exact_mod_cast hb4_eq
   have z17 : (↑(d - m - 1) : ℝ)=3 := by exact_mod_cast (show d - m - 1=3 by omega)
   have z18 : (↑(d - m - 2) : ℝ)=2 := by exact_mod_cast (show d - m - 2=2 by omega)
   have hico : Finset.Ico (m+1) (d - 1)={m+1,m+2} := by
    ext j;simp only [Finset.mem_Ico,Finset.mem_insert,Finset.mem_singleton];omega
   have z19 : (33 / 100)*↑(d - 1)≤ xVDef d (m+1) θ0 := by
    rw [hx1_eq,z17,z18];linarith
   have z20 : (32 / 100)*↑(d - 1)≤ xVDef d (m+1) θ0 - 1 := by linarith
   have z23 : (66 / 100)*↑(d - 1)≤ xVDef d (m+2) θ0 := by
    rw [hx2_eq,z17,z18];linarith
   have z24 : (65 / 100)*↑(d - 1)≤ xVDef d (m+2) θ0 - 1 := by linarith
   have z21 : ∑ j ∈ Finset.Ico (m+1) (d - 1),↑(d - 1 - j) / (xVDef d j θ0*(xVDef d j θ0 - 1))≤ 2 / ((33 / 100*↑(d - 1))*(32 / 100*↑(d - 1)))+1 / ((66 / 100*↑(d - 1))*(65 / 100*↑(d - 1))) := by
    rw [hico,Finset.sum_pair (by omega : m+1 ≠ m+2)];have hn1 : (↑(d - 1 - (m+1)) : ℝ)=2 := by exact_mod_cast (show d - 1 - (m+1)=2 by omega)
    have hn2 : (↑(d - 1 - (m+2)) : ℝ)=1 := by exact_mod_cast (show d - 1 - (m+2)=1 by omega)
    rw [hn1,hn2];have ht1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ)≤ 2) (by positivity)
     (mul_le_mul z19 z20 (by positivity) (by linarith))
    have ht2 := div_le_div_of_nonneg_left zero_le_one (by positivity)
     (mul_le_mul z23 z24 (by positivity) (by linarith))
    linarith
   rw [z16,z17] at hθ_diff;rw [z16] at z11;have hmul : xVDef d m θW*(max 0 (θW - θ0)*∑ j ∈ Finset.Ico (m+1) (d - 1),↑(d - 1 - j) / (xVDef d j θ0*(xVDef d j θ0 - 1)))≤ ((↑(d - 1) : ℝ)*(1 / 256+1 / 4))*(((↑(d - 1) : ℝ) / (4*3))*(2 / ((33 / 100*↑(d - 1))*(32 / 100*↑(d - 1)))+1 / ((66 / 100*↑(d - 1))*(65 / 100*↑(d - 1))))) := mul_le_mul z11 (mul_le_mul hθ_diff z21 z14 (by positivity)) (mul_nonneg (le_max_left _ _) z14) (by positivity);have z22 : ((↑(d - 1) : ℝ)*(1 / 256+1 / 4))*(((↑(d - 1) : ℝ) / (4*3))*(2 / ((33 / 100*↑(d - 1))*(32 / 100*↑(d - 1)))+1 / ((66 / 100*↑(d - 1))*(65 / 100*↑(d - 1)))))=(1 / 256+1 / 4) / 12*(2 / ((33 / 100)*(32 / 100))+1 / ((66 / 100)*(65 / 100))) := by
    field_simp [ne_of_gt z3];ring
   linarith [z15,hmul,z22]

lemma ab_quad_le {A B Q y b' : ℝ} (hA : 0≤ A) (hB : 0< B) (hy : 0< y) (hb' : 0< b')
 (hQ : (A≤ B∧(A+B) ^ 2≤ 4*B*Q)∨(B≤ A∧A≤ Q)) :
 A*y+B*(y*b' / (y+b'))≤ Q*(y+b') := by
 have hyb : 0< y+b' := by linarith only [hy,hb']
 rcases hQ with ⟨_,hQ1⟩ | ⟨hBA,hAQ⟩
 · have h1 : ((A+B) ^ 2 / (4*B))*(y+b') - (A*y+B*(y*b' / (y+b')))=((B - A)*y - (A+B)*b') ^ 2 / (4*B*(y+b')) := by
    field_simp [ne_of_gt hB,ne_of_gt hyb];ring
   have hnn : 0≤ ((B - A)*y - (A+B)*b') ^ 2 / (4*B*(y+b')) := by positivity
   have hq' : (A+B) ^ 2 / (4*B)≤ Q := (div_le_iff₀ (by linarith only [hB])).mpr (by linarith only [hQ1]);nlinarith only [h1,hnn,hq',hyb]
 · have h1 : A*(y+b') - (A*y+B*(y*b' / (y+b')))=((A - B)*y*b'+A*b' ^ 2) / (y+b') := by
    field_simp [ne_of_gt hyb];ring
   have hnn : 0≤ ((A - B)*y*b'+A*b' ^ 2) / (y+b') := div_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by linarith only [hBA]) (le_of_lt hy)) (le_of_lt hb'))
    (mul_nonneg hA (sq_nonneg b'))) (le_of_lt hyb)
   nlinarith only [h1,hnn,hAQ,hyb]

lemma lin_cone_le {rL rR c0 cw cp X0 w p : ℝ} (hX0 : 0< X0)
 (hwL : rL*X0≤ w) (hwR : w≤ rR*X0) (hp0 : 0≤ p) (hpX : p≤ X0) (hpw : p≤ w)
 (h1 : rR≤ 1∨1≤ rL)
 (hL0 : c0+cw*rL≤ 0) (hR0 : c0+cw*rR≤ 0)
 (hL1 : c0+cw*rL+cp*min 1 rL≤ 0) (hR1 : c0+cw*rR+cp*min 1 rR≤ 0) :
 c0*X0+cw*w+cp*p≤ 0 := by
 have hseg : ∀ a b : ℝ,a+b*rL≤ 0→ a+b*rR≤ 0→ a*X0+b*w≤ 0 := fun a b hL hR => by
  rcases le_or_gt b 0 with hb | hb
  · nlinarith only [hL,hwL,hX0,hb]
  · nlinarith only [hR,hwR,hX0,hb]
 rcases le_or_gt cp 0 with hcp | hcp
 · have h1' := hseg c0 cw hL0 hR0
   nlinarith only [h1',hcp,hp0]
 · rcases h1 with hr1 | hr1
   · have hmL : min 1 rL=rL := min_eq_right (by nlinarith only [hwL,hwR,hX0,hr1])
     have hmR : min 1 rR=rR := min_eq_right hr1;rw [hmL] at hL1;rw [hmR] at hR1;have h1' := hseg c0 (cw+cp) (by linarith only [hL1]) (by linarith only [hR1]);nlinarith only [h1',hcp,hpw]
   · have hmL : min 1 rL=1 := min_eq_left hr1
     have hmR : min 1 rR=1 := min_eq_left (by nlinarith only [hwL,hwR,hX0,hr1]);rw [hmL] at hL1;rw [hmR] at hR1;have h1' := hseg (c0+cp) cw (by linarith only [hL1]) (by linarith only [hR1]);nlinarith only [h1',hcp,hpX]

lemma small_X0_band_S2 (b1N : ℕ) (hb1 : 8≤ b1N)
 {X0 XW w p rL rR S2_c cK : ℝ} {a2 b3 c5 : ℕ}
 (hX0_pos : 0< X0) (hX0_le : X0≤ 1 / 1024) (hX0_XW : X0≤ XW) (hXW_le1 : XW≤ 1)
 (hw_pos : 0< w) (hp_pos : 0< p) (_hp_lt_X0 : p< X0) (hp_le_w : p≤ w)
 (hb1_eq : (1 : ℝ) / (b1N : ℝ)=w / (1 - w))
 (hbm1_eq : ((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ)=(1 - 2*w) / (1 - w))
 (hXW_le : XW≤ X0+w)
 (hrL_nn : 0≤ rL) (hrL_lt : rL< rR) (hrR_le26 : rR≤ 26) (hr1 : rR≤ 1∨1≤ rL)
 (hwL : rL*X0≤ w) (hwR : w≤ rR*X0)
 (hlog_rat : let wm := rR / 1024;let cP := 1+rR*(2 - wm) / (2*(1 - wm))
  let Qmin := 1 - 1 / 1024 - wm / 2;let cL1 := cP+rR / (1 - wm)
  let L2min := ((1 - 2*wm) / (1 - wm))*Qmin
  (2 : ℝ) ^ a2*(3 : ℝ) ^ b3*(5 : ℝ) ^ c5≤ L2min / (cL1 / 1024))
 (hS2_nn : 0≤ S2_c)
 (hS2_def : let wm := rR / 1024;let cP := 1+rR*(2 - wm) / (2*(1 - wm))
  let Qmin := 1 - 1 / 1024 - wm / 2
  let log_c := (a2 : ℝ)*(6931 / 10000)+(b3 : ℝ)*(1098 / 1000)+(c5 : ℝ)*(1609 / 1000)
  let pen1 := cP / (cP+rL*Qmin)
  let pen2 := min (1 / (4*Qmin ^ 2)) ((rR / (1 - wm)) / (4*(199 / 200)*Qmin))
  S2_c≤ log_c - pen1 - pen2)
 (hcK_def : let wm := rR / 1024;let cP := 1+rR*(2 - wm) / (2*(1 - wm))
  let cL1 := cP+rR / (1 - wm)
  cK≤ (1 - 3*wm) / cL1) :
 let X1 := X0+(1 : ℝ) / (b1N : ℝ)*(1 - X0)
 let P_top := ((X1 - p)+XW) / 2
 let Q_top := ((1 - X0)+(1 - XW)) / 2
 let L1 := P_top+(1 : ℝ) / (b1N : ℝ)*Q_top
 let L2 := P_top+((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ)*Q_top
 let K_T1 := (1 - 3*w) / (L1*L2)
 let S2_val := ∑ k ∈ Finset.Ico 1 (b1N - 1),((k : ℝ) / (b1N : ℝ))*(1 / (b1N : ℝ)) / (P_top+((k : ℝ) / (b1N : ℝ))*Q_top) ^ 2
 (99 / 100)*X0≤ X1 - p∧cK / X0≤ K_T1∧S2_c≤ S2_val := by
 intro X1 P_top Q_top L1 L2 K_T1 S2_val;set wm : ℝ := rR / 1024;set cP : ℝ := 1+rR*(2 - wm) / (2*(1 - wm));set Qmin : ℝ := 1 - 1 / 1024 - wm / 2;set cL1 : ℝ := cP+rR / (1 - wm);set L2min : ℝ := ((1 - 2*wm) / (1 - wm))*Qmin
 set log_c : ℝ := (a2 : ℝ)*(6931 / 10000)+(b3 : ℝ)*(1098 / 1000)+(c5 : ℝ)*(1609 / 1000);set pen1 : ℝ := cP / (cP+rL*Qmin);set pen2 : ℝ := min (1 / (4*Qmin ^ 2)) ((rR / (1 - wm)) / (4*(199 / 200)*Qmin));have z0 : 0< rR := by linarith only [hrL_nn,hrL_lt]
 have z1 : 0< wm := by dsimp only [wm];linarith only [z0]
 have z2 : wm< 1 / 9 := by dsimp only [wm];linarith only [hrR_le26]
 have z3 : w≤ wm := by dsimp only [wm];nlinarith only [hwR,hX0_le,z0]
 have z4 : 0< 1 - wm := by linarith only [z2]
 have z5 : 0< 1 - w := by linarith only [z3,z2]
 have z6 : 0< Qmin := by dsimp only [Qmin];linarith only [z2]
 have z7 : 0< cP := by
  dsimp only [cP];have h2w : 0< 2 - wm := by linarith only [z2]
  positivity
 have z8 : X1=X0+(w / (1 - w))*(1 - X0) := by dsimp only [X1];rw [hb1_eq]
 have z9 : (99 / 100)*X0≤ X1 - p := by
  rw [z8]
  rcases hr1 with h1 | h1
  · have hw1 : w≤ 1 / 1024 := le_trans z3 (by dsimp only [wm];linarith only [h1])
    have ha : X0+w / (1 - w)*(1 - X0) - w - (1 - w / (1 - w))*X0=w ^ 2 / (1 - w) := by
     field_simp [ne_of_gt z5];ring
    have hb : 0≤ w ^ 2 / (1 - w) := div_nonneg (sq_nonneg w) (le_of_lt z5);have hc : w / (1 - w)≤ 1 / 100 := by rw [div_le_div_iff₀ z5 (by norm_num)];linarith only [hw1]
    nlinarith only [hp_le_w,ha,hb,hc,hX0_pos]
  · have hXw : X0≤ w := by nlinarith only [hwL,h1,hX0_pos]
    have ha : w≤ w / (1 - w)*(1 - X0) := by
     rw [div_mul_eq_mul_div,le_div_iff₀ z5];nlinarith only [hXw,hw_pos]
    linarith only [hp_le_w,ha,hX0_pos]
 have z10 : (199 / 200)*X0≤ P_top := by dsimp only [P_top];linarith only [z9,hX0_XW]
 have z11 : 0< P_top := by linarith only [z10,hX0_pos]
 have z12 : P_top≤ cP*X0 := by
  dsimp only [P_top,cP];rw [z8];have ha : w / (1 - w)≤ (rR*X0) / (1 - wm) := div_le_div₀ (by positivity) hwR z4 (by linarith only [z3]);have hb : 0≤ w / (1 - w) := div_nonneg (le_of_lt hw_pos) (le_of_lt z5);have h1 : (w / (1 - w))*(1 - X0)≤ (rR*X0) / (1 - wm) := by nlinarith only [ha,hb,hX0_pos]
  have h3 : (2*X0+rR*X0 / (1 - wm)+rR*X0) / 2=(1+rR*(2 - wm) / (2*(1 - wm)))*X0 := by
   field_simp [ne_of_gt z4];ring
  linarith only [h1,hXW_le,hwR,h3,hp_pos]
 have z13 : Qmin≤ Q_top := by dsimp only [Qmin,Q_top];linarith only [hX0_le,hXW_le,z3]
 have z14 : 0< Q_top := lt_of_lt_of_le z6 z13;have z15 : Q_top≤ 1 := by dsimp only [Q_top];linarith only [hX0_pos,hX0_XW]
 have z16 : L1≤ cL1*X0 := by
  dsimp only [L1,cL1];rw [hb1_eq];have ha : w / (1 - w)≤ (rR*X0) / (1 - wm) := div_le_div₀ (by positivity) hwR z4 (by linarith only [z3]);have hb : 0≤ w / (1 - w) := div_nonneg (le_of_lt hw_pos) (le_of_lt z5);have h1 : (w / (1 - w))*Q_top≤ (rR*X0) / (1 - wm) := by nlinarith only [ha,hb,z15]
  linarith only [z12,h1,show cP*X0+rR*X0 / (1 - wm)=(cP+rR / (1 - wm))*X0 by ring]
 have z17 : 0< L1 := by dsimp only [L1];rw [hb1_eq];positivity
 have z18 : L2min≤ L2 := by
  dsimp only [L2,L2min];rw [hbm1_eq];have h1 : (1 - 2*wm) / (1 - wm)≤ (1 - 2*w) / (1 - w) := by
   rw [div_le_div_iff₀ z4 z5];nlinarith only [z3]
  have h2 := mul_le_mul h1 z13 (le_of_lt z6) (div_nonneg (by linarith only [z3,z2]) (le_of_lt z5));linarith only [z11,h2]
 have z19 : L2≤ 1 := by
  dsimp only [L2,P_top,Q_top];rw [z8,hbm1_eq];have h3 : (X0+w / (1 - w)*(1 - X0)+XW) / 2+(1 - 2*w) / (1 - w)*((1 - X0+(1 - XW)) / 2)=1 - (w / (2*(1 - w)))*(1 - XW) := by field_simp [ne_of_gt z5];ring
  have h4 : 0≤ (w / (2*(1 - w)))*(1 - XW) := mul_nonneg (div_nonneg (le_of_lt hw_pos) (by linarith only [z5])) (by linarith only [hXW_le1]);linarith only [h3,h4,hp_pos]
 have z20 : 0< L2 := lt_of_lt_of_le (mul_pos (div_pos (by linarith only [z2]) z4) z6) z18;have z21 : cK / X0≤ K_T1 := by
  dsimp only [K_T1];have h1 : (1 - 3*wm) / (cL1*X0)≤ (1 - 3*w) / (L1*L2) := div_le_div₀ (by linarith only [z3,z2]) (by linarith only [z3]) (mul_pos z17 z20) (by nlinarith only [z16,z17,z19]);have h2 : cK / X0≤ (1 - 3*wm) / (cL1*X0) := by
   rw [show (1 - 3*wm) / (cL1*X0)=((1 - 3*wm) / cL1) / X0 by ring]
   exact div_le_div_of_nonneg_right hcK_def (le_of_lt hX0_pos)
  exact le_trans h2 h1
 have z22 : S2_c≤ S2_val := by
  have hsr := S2_riemann_bound b1N (by omega) z11 z14;dsimp only at hsr;have z23 : S2_val=∑ k ∈ Finset.Ico 1 (b1N - 1),(1 / (b1N : ℝ))*(((k : ℝ) / (b1N : ℝ)) / (P_top+((k : ℝ) / (b1N : ℝ))*Q_top) ^ 2) := by
   dsimp only [S2_val];refine Finset.sum_congr rfl fun k _ => by ring
  rw [z23];have z24 : 0< cL1 := by dsimp only [cL1];positivity
  have z25 : 0< L2min := mul_pos (div_pos (by linarith only [z2]) z4) z6;have z26 : log_c≤ Real.log (L2 / L1) := by
   refine log_ge_235 a2 b3 c5 (le_trans hlog_rat ?_)
   have h1 : L2min / (cL1 / 1024)≤ L2min / (cL1*X0) := div_le_div_of_nonneg_left (le_of_lt z25) (mul_pos z24 hX0_pos) (by nlinarith only [hX0_le,z24]);exact le_trans h1 (div_le_div₀ (le_of_lt z20) z18 z17 z16)
  have z27 : P_top*(((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ) - 1 / (b1N : ℝ))*Q_top / (L1*L2)≤ pen1 := by
   have z28 : (((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ) - 1 / (b1N : ℝ))*Q_top≤ L2 := by
    dsimp only [L2];have hnn : 0≤ (1 / (b1N : ℝ))*Q_top := by positivity
    nlinarith only [z11,hnn]
   have h1 : P_top*(((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ) - 1 / (b1N : ℝ))*Q_top / (L1*L2)≤ P_top / L1 := by
    rw [div_le_div_iff₀ (mul_pos z17 z20) z17];have hPL : 0≤ P_top*L1 := by positivity
    have z29 : P_top*(((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ) - 1 / (b1N : ℝ))*Q_top*L1=(P_top*L1)*((((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ) - 1 / (b1N : ℝ))*Q_top) := by ring
    have z30 : P_top*(L1*L2)=(P_top*L1)*L2 := by ring
    rw [z29,z30];nlinarith only [z28,hPL]
   have h2 : P_top / L1≤ pen1 := by
    dsimp only [L1,pen1];rw [hb1_eq];have hw1 : rL*X0≤ w / (1 - w) := by
     have : w≤ w / (1 - w) := by rw [le_div_iff₀ z5];nlinarith only [sq_nonneg w]
     linarith only [hwL,this]
    have hwa : rL*X0*Qmin≤ (w / (1 - w))*Q_top := mul_le_mul hw1 z13 (le_of_lt z6) (div_nonneg (le_of_lt hw_pos) (le_of_lt z5));have z31 : 0≤ rL*X0*Qmin := by positivity
    have z32 : 0< P_top+rL*X0*Qmin := by linarith only [z11,z31]
    have ha := div_le_div_of_nonneg_left (le_of_lt z11) z32 (by linarith only [hwa] : P_top+rL*X0*Qmin≤ P_top+w / (1 - w)*Q_top);have hb : P_top / (P_top+rL*X0*Qmin)≤ cP / (cP+rL*Qmin) := by
     rw [div_le_div_iff₀ z32 (by positivity)];have hrQ : 0≤ rL*Qmin := by positivity
     nlinarith only [z12,hrQ]
    exact le_trans ha hb
   exact le_trans h1 h2
  have z33 : 0≤ pen2 := le_min (by positivity) (by positivity);have hS2_def' : S2_c≤ log_c - pen1 - pen2 := hS2_def;have z34 : log_c - pen1≤ (Real.log (L2 / L1) - P_top*(((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ) - 1 / (b1N : ℝ))*Q_top / (L1*L2)) / Q_top ^ 2 := by
   have z35 : Q_top ^ 2≤ 1 := by nlinarith only [z14,z15]
   have z36 : 0< Q_top ^ 2 := sq_pos_of_pos z14;have h1 : log_c - pen1≤ (log_c - pen1) / Q_top ^ 2 := (le_div_iff₀ z36).mpr (by nlinarith only [hS2_nn,hS2_def',z33,z35]);exact le_trans h1 (div_le_div_of_nonneg_right (by linarith only [z26,z27]) (le_of_lt z36))
  dsimp only [L1,L2] at z34
  rcases le_or_gt P_top ((1 / (b1N : ℝ))*Q_top) with hPQ | hPQ
  · linarith only [hsr.1 hPQ,z34,hS2_def',z33]
  · have z37 : 0≤ 1 / (b1N : ℝ)*(1 / (b1N : ℝ) / (P_top+1 / (b1N : ℝ)*Q_top) ^ 2) := by positivity
    have z38 : 1 / (b1N : ℝ)*(1 / (4*P_top*Q_top))≤ pen2 := by
     refine le_min ?_ ?_
     · have h2' : 1 / (b1N : ℝ)*(1 / (4*P_top*Q_top))≤ 1 / (4*Q_top ^ 2) := by
        rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)];nlinarith only [hPQ,z14]
       exact le_trans h2' (div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith only [z13,z6]))
     · rw [hb1_eq,mul_one_div]
       have hnum : w / (1 - w)≤ rR*X0 / (1 - wm) := div_le_div₀ (by positivity) hwR z4 (by linarith only [z3]);have z39 := div_le_div₀ (by positivity) hnum (by positivity)
        (by nlinarith only [z10,z13,z6,hX0_pos] : 4*((199 / 200)*X0)*Qmin≤ 4*P_top*Q_top)
       have z40 : (rR*X0 / (1 - wm)) / (4*((199 / 200)*X0)*Qmin)=(rR / (1 - wm)) / (4*(199 / 200)*Qmin) := by
        field_simp [ne_of_gt z4,ne_of_gt hX0_pos,ne_of_gt z6]
       linarith only [z39,z40]
    linarith only [hsr.2.1,z34,z37,z38,hS2_def']
 exact ⟨z9,z21,z22⟩

lemma small_X0_band_A {X0 XW X1 w p y b' z bom4 t_pos t_neg P1_val K_T1 S2_val id2 M2_norm tq1_val : ℝ}
 {rL rR S2_c cK M2_c wx1_lo Q_Ahi Q_Alo delta : ℝ}
 (hX0_pos : 0< X0) (hX0_le : X0≤ 1 / 1024) (hX0_XW : X0≤ XW)
 (hw_pos : 0< w) (hp_pos : 0< p) (hp_lt_X0 : p< X0) (hp_le_w : p≤ w)
 (hy_pos : 0< y) (hb'_pos : 0< b') (hyb_le : y+b'≤ (1024 / 1023)*(X0 - p))
 (hpy_X0 : p+(1 - p)*y≤ X0)
 (hz_nn : 0≤ z) (hbom_6y : bom4≤ 6*y) (hbom_sub_z : bom4 - z≤ (4 / 3)*y)
 (hXW_eq : XW=X0+w*t_neg) (hX1_eq : X1=X0+(w / (1 - w))*(1 - X0))
 (htpos_eq : t_pos=(1 - X0) / (1 - w)) (htneg_nn : 0≤ t_neg) (htneg_le : t_neg≤ t_pos)
 (htneg_z : t_neg≤ 1 - z+w / 10)
 (hX1_mp : (99 / 100)*X0≤ X1 - p) (hKT1_ge : cK / X0≤ K_T1) (hS2_ge : S2_c≤ S2_val) (hid2_ge1 : 1≤ id2)
 (hM2_nn : 0≤ M2_norm) (hM2_le : M2_norm≤ M2_c) (hM2_32 : M2_norm≤ 32 / 10)
 (htq1_le : tq1_val≤ (205 / 1000)*w+(66 / 10)*(y*b' / (y+b')))
 (hE_ok : P1_val≤ XW / X1 - XW*(1 - p / X1)*(id2+(1+p*id2)*((t_pos - t_neg)*K_T1+t_neg*(1 - w)*S2_val)))
 (hrL_nn : 0≤ rL) (hrL_lt : rL< rR) (hrR_le26 : rR≤ 26)
 (hr1 : rR≤ 1∨1≤ rL) (hr109 : rR≤ 10 / 9∨10 / 9≤ rL)
 (hwL : rL*X0≤ w) (hwR : w≤ rR*X0)
 (hS2_nn : 0≤ S2_c) (hcK_pos : 0< cK) (hM2_nn_c : 0≤ M2_c)
 (hwx1lo_nn : 0≤ wx1_lo) (hwx1lo_def : wx1_lo≤ rL / (1+rL / (1 - rR / 1024)))
 (hcz_le1 : let xwx1_cap := if rR≤ 1 then (1005 / 1000 : ℝ) else 1
  let omp_min := 1 - (xwx1_cap - 975 / 1000)*min 1 rR
  wx1_lo+omp_min*cK≤ 1)
 (hdelta_nn : 0≤ delta) (hdelta_def : rL< 10 / 9→ (rR / 1024) / (1 - rR / 1024)≤ delta)
 (hdelta_0 : 10 / 9≤ rL→ delta=0)
 (hQAhi_ok : let K_a := (205 / 100)*M2_c;let xwx1_cap := if rR≤ 1 then (1005 / 1000 : ℝ) else 1
  let c_z := wx1_lo+(1 - (xwx1_cap - 975 / 1000)*min 1 rR)*cK
  let Ahi_y := K_a+(6 - (14 / 3)*c_z)+201 / 1000
  (Ahi_y≤ 66 / 10∧(Ahi_y+66 / 10) ^ 2≤ 4*(66 / 10)*(Q_Ahi*(1023 / 1024)))∨(66 / 10≤ Ahi_y∧Ahi_y≤ Q_Ahi*(1023 / 1024)))
 (hQAlo_ok : let K_a := (205 / 100)*M2_c;let Alo_y := K_a+4 / 3+201 / 1000
  (Alo_y≤ 66 / 10∧(Alo_y+66 / 10) ^ 2≤ 4*(66 / 10)*(Q_Alo*(1023 / 1024)))∨(66 / 10≤ Alo_y∧Alo_y≤ Q_Alo*(1023 / 1024)))
 (hA0_ok : 145 / 10000+(205 / 1000)*(rR / 1024)≤ (49 / 1000)*(wx1_lo+(99 / 100)*cK / (1+rR / (1 - rR / 1024))))
 (hA1_ok : 145 / 10000+(205 / 1000)*(rR / 1024)≤ (24 / 1000)*(wx1_lo+(95 / 100)*cK))
 (hverts : ∀ r u : ℝ,(r=rL∨r=rR)→ (u=0∨u=min 1 r) →
  let wm := rR / 1024;let K_a := (205 / 100)*M2_c;let xwx1_cap := if rR≤ 1 then (1005 / 1000 : ℝ) else 1
  let c_z := wx1_lo+(1 - (xwx1_cap - 975 / 1000)*min 1 rR)*cK
  let base_E := 1+(975 / 1000)*(1 - wm)*S2_c
  (K_a*u+Q_Ahi*(1 - u)+(205 / 1000)*r≤ (1+(975 / 1000)*r - xwx1_cap*u)*base_E+c_z*((9 / 10)*r - (1+delta)))∧(rL< 10 / 9→ K_a*u+Q_Alo*(1 - u)+(1+delta - (9 / 10)*r)+(205 / 1000)*r≤ (1+(975 / 1000)*r - xwx1_cap*u)*base_E)) :
 (205 / 100)*(p+(1 - p)*y)*M2_norm+tq1_val+(1+y / 5)*P1_val≤ 1 - bom4 := by
 set wm : ℝ := rR / 1024;set K_a : ℝ := (205 / 100)*M2_c;set xwx1_cap : ℝ := if rR≤ 1 then (1005 / 1000 : ℝ) else 1;set omp_min : ℝ := 1 - (xwx1_cap - 975 / 1000)*min 1 rR;set c_z : ℝ := wx1_lo+omp_min*cK;set base_E : ℝ := 1+(975 / 1000)*(1 - wm)*S2_c;have z0 : 0< rR := by linarith only [hrL_nn,hrL_lt]
 have z1 : 0< wm := by dsimp only [wm];linarith only [z0]
 have z2 : wm< 1 / 9 := by dsimp only [wm];linarith only [hrR_le26]
 have z3 : w≤ wm := by dsimp only [wm];nlinarith only [hwR,hX0_le,z0]
 have z4 : 0< 1 - wm := by linarith only [z2]
 have z5 : 0< 1 - w := by linarith only [z3,z2]
 have z6 : 0< 1 - X0 := by linarith only [hX0_le]
 have z7 : 0< 1 - p := by linarith only [hp_lt_X0,hX0_le]
 have z8 : 0< X1 := by rw [hX1_eq];positivity
 have z9 : X0≤ X1 := by rw [hX1_eq];have hnn : 0≤ (w / (1 - w))*(1 - X0) := (by positivity);linarith only [hnn]
 have z10 : X1≤ X0*(1+rR / (1 - wm)) := by
  rw [hX1_eq];have ha : w / (1 - w)≤ (rR*X0) / (1 - wm) := div_le_div₀ (by positivity) hwR z4 (by linarith only [z3]);have hb : 0≤ w / (1 - w) := div_nonneg (le_of_lt hw_pos) (le_of_lt z5);linarith only [show (w / (1 - w))*(1 - X0)≤ (rR*X0) / (1 - wm) by nlinarith only [ha,hb,hX0_pos],show X0+rR*X0 / (1 - wm)=X0*(1+rR / (1 - wm)) by ring]
 have z11 : XW / X1=1 - (w / X1)*(t_pos - t_neg) := by
  have h1 : XW=X1 - w*(t_pos - t_neg) := by
   rw [hXW_eq,hX1_eq,htpos_eq];field_simp [ne_of_gt z5];ring
  rw [h1,sub_div,div_self (ne_of_gt z8)];ring
 have z12 : XW≤ X1 := (div_le_one z8).mp (by
  rw [z11];have hnn : 0≤ (w / X1)*(t_pos - t_neg) := mul_nonneg (div_nonneg (le_of_lt hw_pos) (le_of_lt z8)) (by linarith only [htneg_le]);linarith only [hnn])
 have z13 : 0≤ 1 - p / X1 := by rw [sub_nonneg,div_le_one z8];linarith only [hp_lt_X0,z9]
 have z14 : 0≤ XW := le_of_lt (lt_of_lt_of_le hX0_pos hX0_XW);have z15 : P1_val≤ XW / X1 - XW*(1 - p / X1)*(1+(t_pos - t_neg)*(cK / X0)+t_neg*(1 - wm)*S2_c) := by
  have z16 : 1≤ 1+p*id2 := by linarith only [mul_pos hp_pos (lt_of_lt_of_le zero_lt_one hid2_ge1)]
  have hE1 : (t_pos - t_neg)*(cK / X0)+t_neg*(1 - wm)*S2_c≤ (t_pos - t_neg)*K_T1+t_neg*(1 - w)*S2_val := by
   have ha := mul_le_mul_of_nonneg_left hKT1_ge (show 0≤ t_pos - t_neg by linarith only [htneg_le])
   have hb := mul_le_mul (mul_le_mul_of_nonneg_left (show 1 - wm≤ 1 - w by linarith only [z3]) htneg_nn) hS2_ge hS2_nn (mul_nonneg htneg_nn (le_of_lt z5))
   linarith only [ha,hb]
  have z17 : 0≤ (t_pos - t_neg)*(cK / X0)+t_neg*(1 - wm)*S2_c := add_nonneg (mul_nonneg (by linarith only [htneg_le]) (div_nonneg (le_of_lt hcK_pos) (le_of_lt hX0_pos)))
   (mul_nonneg (mul_nonneg htneg_nn (le_of_lt z4)) hS2_nn)
  have hG : 1+(t_pos - t_neg)*(cK / X0)+t_neg*(1 - wm)*S2_c≤ id2+(1+p*id2)*((t_pos - t_neg)*K_T1+t_neg*(1 - w)*S2_val) := by nlinarith only [hid2_ge1,z16,hE1,z17]
  linarith only [hE_ok,mul_le_mul_of_nonneg_left hG (mul_nonneg z14 z13)]
 have z18 : P1_val≤ 1 := by
  have h1 : 0≤ XW*(1 - p / X1)*(1+(t_pos - t_neg)*(cK / X0)+t_neg*(1 - wm)*S2_c) := mul_nonneg (mul_nonneg z14 z13) (by
   have ha : 0≤ (t_pos - t_neg)*(cK / X0) := mul_nonneg (by linarith only [htneg_le]) (div_nonneg (le_of_lt hcK_pos) (le_of_lt hX0_pos));have hb : 0≤ t_neg*(1 - wm)*S2_c := mul_nonneg (mul_nonneg htneg_nn (le_of_lt z4)) hS2_nn
   linarith only [ha,hb])
  linarith only [z15,h1,(div_le_one z8).mpr z12]
 have z19 : (1+y / 5)*P1_val≤ P1_val+y / 5 := by nlinarith only [z18,hy_pos]
 have z20 : wx1_lo≤ w / X1 := by
  have h1 : w / (X0+w / (1 - wm))≤ w / X1 := by
   refine div_le_div_of_nonneg_left (le_of_lt hw_pos) z8 ?_
   rw [hX1_eq];have ha : w / (1 - w)≤ w / (1 - wm) := div_le_div_of_nonneg_left (le_of_lt hw_pos) z4 (by linarith only [z3]);have hb : 0≤ w / (1 - w) := div_nonneg (le_of_lt hw_pos) (le_of_lt z5);nlinarith only [ha,hb,hX0_pos]
  have h2 : rL / (1+rL / (1 - wm))≤ w / (X0+w / (1 - wm)) := by
   rw [div_le_div_iff₀ (by positivity) (by positivity)];linarith only [hwL,show rL*(X0+w / (1 - wm))=rL*X0+(rL*w) / (1 - wm) by ring,show w*(1+rL / (1 - wm))=w+(rL*w) / (1 - wm) by ring]
  exact le_trans hwx1lo_def (le_trans h2 h1)
 have z21 : 1 - 1 / 1024≤ t_pos := by rw [htpos_eq,le_div_iff₀ z5];nlinarith only [hX0_le,hw_pos]
 have z22 : (205 / 100)*(p+(1 - p)*y)*M2_norm+tq1_val+bom4+y / 5≤ 145 / 10000+(205 / 1000)*wm := by
  have z23 : 0≤ p+(1 - p)*y := by positivity
  have ha : (205 / 100)*(p+(1 - p)*y)*M2_norm≤ (656 / 100)*X0 := by nlinarith only [hpy_X0,z23,hM2_32,hM2_nn]
  have htq : (66 / 10)*(y*b' / (y+b'))≤ (166 / 100)*X0 := by
   have h1 : y*b' / (y+b')≤ (y+b') / 4 := by
    rw [div_le_div_iff₀ (by linarith only [hy_pos,hb'_pos]) (by norm_num)];nlinarith only [sq_nonneg (y - b')]
   linarith only [h1,hyb_le,hp_pos,hX0_pos]
  have hbom : bom4+y / 5≤ (625 / 100)*X0 := by
   have hyX : y≤ (1024 / 1023)*X0 := by linarith only [hyb_le,hb'_pos,hp_pos]
   linarith only [hbom_6y,hyX,hX0_pos]
  linarith only [ha,htq1_le,htq,hbom,hX0_le,z3]
 rcases le_or_gt t_neg (95 / 100) with htn95 | htn95
 · have z24 : (49 / 1000 : ℝ)≤ t_pos - t_neg := by linarith only [z21,htn95]
   have hg1 : (49 / 1000)*wx1_lo≤ 1 - XW / X1 := by
    rw [z11];linarith only [mul_le_mul z20 z24 (by norm_num) (div_nonneg (le_of_lt hw_pos) (le_of_lt z8))]
   have homp : (99 / 100)*X0 / (1+rR / (1 - wm))≤ XW*(1 - p / X1) := by
    rw [show 1 - p / X1=(X1 - p) / X1 by field_simp [ne_of_gt z8]]
    have h2 := div_le_div₀ (by linarith only [hX1_mp,hX0_pos]) hX1_mp z8 z10;have h3 : (99 / 100)*X0 / (X0*(1+rR / (1 - wm)))=(99 / 100) / (1+rR / (1 - wm)) := by
     field_simp [ne_of_gt hX0_pos,ne_of_gt (by positivity : 0< 1+rR / (1 - wm))]
    rw [h3] at h2;linarith only [mul_le_mul hX0_XW h2 (by positivity) z14,show X0*((99 / 100) / (1+rR / (1 - wm)))=(99 / 100)*X0 / (1+rR / (1 - wm)) by ring]
   have hE1 : (49 / 1000)*(cK / X0)≤ 1+(t_pos - t_neg)*(cK / X0)+t_neg*(1 - wm)*S2_c := by
    have ha := mul_le_mul_of_nonneg_right z24 (div_nonneg (le_of_lt hcK_pos) (le_of_lt hX0_pos));have hb : 0≤ t_neg*(1 - wm)*S2_c := mul_nonneg (mul_nonneg htneg_nn (le_of_lt z4)) hS2_nn;linarith only [ha,hb]
   have hg2 : (49 / 1000)*((99 / 100)*cK / (1+rR / (1 - wm)))≤ XW*(1 - p / X1)*(1+(t_pos - t_neg)*(cK / X0)+t_neg*(1 - wm)*S2_c) := by
    have z25 : (99 / 100)*X0 / (1+rR / (1 - wm))*((49 / 1000)*(cK / X0))=(49 / 1000)*((99 / 100)*cK / (1+rR / (1 - wm))) := by
     field_simp [ne_of_gt hX0_pos,ne_of_gt (by positivity : 0< 1+rR / (1 - wm))]
    linarith only [mul_le_mul homp hE1 (by positivity) (mul_nonneg z14 z13),z25]
   linarith only [z15,z19,hg1,hg2,z22,hA0_ok]
 · rcases le_or_gt t_neg (975 / 1000) with htn975 | htn975
   · have z24 : (24 / 1000 : ℝ)≤ t_pos - t_neg := by linarith only [z21,htn975]
     have hg1 : (24 / 1000)*wx1_lo≤ 1 - XW / X1 := by
      rw [z11];linarith only [mul_le_mul z20 z24 (by norm_num) (div_nonneg (le_of_lt hw_pos) (le_of_lt z8))]
     have homp : (95 / 100)*X0≤ XW*(1 - p / X1) := by
      have hle1 : XW / X1≤ 1 := (div_le_one z8).mpr z12;rw [show XW*(1 - p / X1)=XW - (XW / X1)*p by ring]
      nlinarith only [hXW_eq,hle1,hp_pos,hp_lt_X0,hp_le_w,htn95,hw_pos]
     have hE1 : (24 / 1000)*(cK / X0)≤ 1+(t_pos - t_neg)*(cK / X0)+t_neg*(1 - wm)*S2_c := by
      have ha := mul_le_mul_of_nonneg_right z24 (div_nonneg (le_of_lt hcK_pos) (le_of_lt hX0_pos));have hb : 0≤ t_neg*(1 - wm)*S2_c := mul_nonneg (mul_nonneg htneg_nn (le_of_lt z4)) hS2_nn;linarith only [ha,hb]
     have hg2 : (24 / 1000)*((95 / 100)*cK)≤ XW*(1 - p / X1)*(1+(t_pos - t_neg)*(cK / X0)+t_neg*(1 - wm)*S2_c) := by
      have z25 : (95 / 100)*X0*((24 / 1000)*(cK / X0))=(24 / 1000)*((95 / 100)*cK) := by field_simp [ne_of_gt hX0_pos]
      linarith only [mul_le_mul homp hE1 (by positivity) (mul_nonneg z14 z13),z25]
     linarith only [z15,z19,hg1,hg2,z22,hA1_ok]
   · have z26 : (205 / 100)*(p+(1 - p)*y)*M2_norm≤ K_a*(p+y) := by
      have hpy : p+(1 - p)*y≤ p+y := by nlinarith only [hp_pos,hy_pos]
      have z23 : 0≤ p+(1 - p)*y := by positivity
      dsimp only [K_a];nlinarith only [hpy,z23,hM2_nn,hM2_le]
     have z27 : X0+(975 / 1000)*w - xwx1_cap*p≤ XW*(1 - p / X1) := by
      have h2 : XW / X1≤ xwx1_cap := by
       have hle1 : XW / X1≤ 1 := (div_le_one z8).mpr z12;dsimp only [xwx1_cap];split_ifs <;> linarith only [hle1]
      rw [show XW*(1 - p / X1)=XW - (XW / X1)*p by ring];nlinarith only [hXW_eq,h2,hp_pos,htn975,hw_pos]
     have z28 : omp_min*X0≤ XW*(1 - p / X1) := by
      dsimp only [omp_min];have z29 : 0≤ xwx1_cap - 975 / 1000 := by dsimp only [xwx1_cap];split_ifs <;> norm_num
      have z30 : p≤ min 1 rR*X0 := by
       rcases hr1 with h1 | h1
       · rw [min_eq_right h1];exact le_trans hp_le_w hwR
       · rw [min_eq_left (by linarith only [hrL_lt,h1]),one_mul];exact le_of_lt hp_lt_X0
      nlinarith only [z27,hp_le_w,z29,z30]
     have z31 : 0≤ base_E := by dsimp only [base_E];positivity
     have z32 : base_E≤ 1+t_neg*(1 - wm)*S2_c := by
      dsimp only [base_E];have h1 : 0≤ (1 - wm)*S2_c := mul_nonneg (le_of_lt z4) hS2_nn;nlinarith only [htn975,h1]
     rcases le_or_gt ((1+delta)*X0 - (9 / 10)*w) z with hz_hi | hz_lo
     · have z33 : z+(9 / 10)*w - (1+delta)*X0≤ t_pos - t_neg := by
        have hid : t_pos - (1 - z+w / 10)=z+(9 / 10)*w - X0+(w / (1 - w))*((9 / 10)*w - X0+w / 10) := by
         rw [htpos_eq];field_simp [ne_of_gt z5];ring
        have hrem : -(delta*X0)≤ (w / (1 - w))*((9 / 10)*w - X0+w / 10) := by
         have h3 : 0≤ w / (1 - w) := div_nonneg (le_of_lt hw_pos) (le_of_lt z5)
         rcases hr109 with h | h
         · have hdel := hdelta_def (lt_of_lt_of_le hrL_lt h)
           have h1 : w / (1 - w)≤ wm / (1 - wm) := div_le_div₀ (le_of_lt z1) z3 z4 (by linarith only [z3]);nlinarith only [hdel,h1,h3,hw_pos,hX0_pos]
         · have h1 : 0≤ (9 / 10)*w - X0+w / 10 := by nlinarith only [hwL,h,hX0_pos,hw_pos]
           nlinarith only [h1,h3,hdelta_nn,hX0_pos]
        linarith only [htneg_z,hid,hrem]
       have z34 : 0≤ z+(9 / 10)*w - (1+delta)*X0 := by linarith only [hz_hi]
       have hg1 : wx1_lo*(z+(9 / 10)*w - (1+delta)*X0)≤ 1 - XW / X1 := by
        rw [z11];linarith only [mul_le_mul z20 z33 z34 (div_nonneg (le_of_lt hw_pos) (le_of_lt z8))]
       have hg2a := mul_le_mul z27 z32 z31 (mul_nonneg z14 z13);have hg2b : (omp_min*cK)*(z+(9 / 10)*w - (1+delta)*X0)≤ XW*(1 - p / X1)*((t_pos - t_neg)*(cK / X0)) := by
        have h3 := mul_le_mul z28 (mul_le_mul_of_nonneg_right z33 (div_nonneg (le_of_lt hcK_pos) (le_of_lt hX0_pos)))
         (mul_nonneg z34 (div_nonneg (le_of_lt hcK_pos) (le_of_lt hX0_pos))) (mul_nonneg z14 z13)
        have z25 : omp_min*X0*((z+(9 / 10)*w - (1+delta)*X0)*(cK / X0))=(omp_min*cK)*(z+(9 / 10)*w - (1+delta)*X0) := by
         field_simp [ne_of_gt hX0_pos]
        linarith only [h3,z25]
       have z35 : P1_val≤ 1 - (X0+(975 / 1000)*w - xwx1_cap*p)*base_E - c_z*(z+(9 / 10)*w - (1+delta)*X0) := by
        dsimp only [c_z];linarith only [z15,hg1,hg2a,hg2b,show XW*(1 - p / X1)*(1+(t_pos - t_neg)*(cK / X0)+t_neg*(1 - wm)*S2_c)=XW*(1 - p / X1)*(1+t_neg*(1 - wm)*S2_c)+XW*(1 - p / X1)*((t_pos - t_neg)*(cK / X0)) by ring]
       have z36 : 0≤ c_z := by
        dsimp only [c_z,omp_min,xwx1_cap];have z37 : 0≤ 1 - ((if rR≤ 1 then (1005 / 1000 : ℝ) else 1) - 975 / 1000)*min 1 rR := by
         split_ifs <;> nlinarith only [min_le_left (1 : ℝ) rR,min_le_right (1 : ℝ) rR,z0]
        exact add_nonneg hwx1lo_nn (mul_nonneg z37 (le_of_lt hcK_pos))
       have hcz1 : c_z≤ 1 := hcz_le1;have z38 : bom4 - c_z*z≤ (6 - (14 / 3)*c_z)*y := by nlinarith only [hbom_6y,hbom_sub_z,z36,hcz1]
       have z39 : (K_a+(6 - (14 / 3)*c_z)+201 / 1000)*y+(66 / 10)*(y*b' / (y+b'))≤ Q_Ahi*(X0 - p) := by
        have hQA : ((K_a+(6 - (14 / 3)*c_z)+201 / 1000≤ 66 / 10∧(K_a+(6 - (14 / 3)*c_z)+201 / 1000+66 / 10) ^ 2≤ 4*(66 / 10)*(Q_Ahi*(1023 / 1024)))∨(66 / 10≤ K_a+(6 - (14 / 3)*c_z)+201 / 1000∧K_a+(6 - (14 / 3)*c_z)+201 / 1000≤ Q_Ahi*(1023 / 1024))) := hQAhi_ok;have h1 := ab_quad_le (by dsimp only [K_a];linarith only [hM2_nn_c,hcz1]) (by norm_num : (0 : ℝ)< 66 / 10) hy_pos hb'_pos hQA;have z40 : 0≤ Q_Ahi := by
         rcases hQA with ⟨_,hq⟩ | ⟨_,hq⟩
         · nlinarith only [hq]
         · dsimp only [K_a] at hq;linarith only [hq,hM2_nn_c,hcz1]
        nlinarith only [h1,hyb_le,z40]
       have z41 : ∀ r u : ℝ,(r=rL∨r=rR)→ (u=0∨u=min 1 r)→ (Q_Ahi - base_E+c_z*(1+delta))+(205 / 1000 - (975 / 1000)*base_E - (9 / 10)*c_z)*r+(K_a - Q_Ahi+xwx1_cap*base_E)*u≤ 0 := fun r u hr hu => by
        have hv : K_a*u+Q_Ahi*(1 - u)+(205 / 1000)*r≤ (1+(975 / 1000)*r - xwx1_cap*u)*base_E+c_z*((9 / 10)*r - (1+delta)) := (hverts r u hr hu).1;have hrew : (Q_Ahi - base_E+c_z*(1+delta))+(205 / 1000 - (975 / 1000)*base_E - (9 / 10)*c_z)*r+(K_a - Q_Ahi+xwx1_cap*base_E)*u=(K_a*u+Q_Ahi*(1 - u)+(205 / 1000)*r) - ((1+(975 / 1000)*r - xwx1_cap*u)*base_E+c_z*((9 / 10)*r - (1+delta))) := by ring
        linarith only [hv,hrew]
       have z42 : (Q_Ahi - base_E+c_z*(1+delta))*X0+(205 / 1000 - (975 / 1000)*base_E - (9 / 10)*c_z)*w+(K_a - Q_Ahi+xwx1_cap*base_E)*p≤ 0 := lin_cone_le hX0_pos hwL hwR (le_of_lt hp_pos) (le_of_lt hp_lt_X0) hp_le_w hr1
        (by have hv := z41 rL 0 (Or.inl rfl) (Or.inl rfl);linarith only [hv])
        (by have hv := z41 rR 0 (Or.inr rfl) (Or.inl rfl);linarith only [hv])
        (z41 rL (min 1 rL) (Or.inl rfl) (Or.inr rfl))
        (z41 rR (min 1 rR) (Or.inr rfl) (Or.inr rfl))
       linarith only [z26,htq1_le,z19,z35,z38,z39,z42,hy_pos]
     · have z43 : rL< 10 / 9 := by
        rcases hr109 with h | h
        · exact lt_of_lt_of_le hrL_lt h
        · exfalso;have hd0 := hdelta_0 h;rw [hd0] at hz_lo;nlinarith only [hz_nn,hz_lo,hwL,h,hX0_pos]
       have z44 : P1_val≤ 1 - (X0+(975 / 1000)*w - xwx1_cap*p)*base_E := by
        have h2 : base_E≤ 1+(t_pos - t_neg)*(cK / X0)+t_neg*(1 - wm)*S2_c := by
         have : 0≤ (t_pos - t_neg)*(cK / X0) := mul_nonneg (by linarith only [htneg_le]) (div_nonneg (le_of_lt hcK_pos) (le_of_lt hX0_pos));linarith only [z32,this]
        linarith only [z15,(div_le_one z8).mpr z12,mul_le_mul z27 h2 z31 (mul_nonneg z14 z13)]
       have z39 : (K_a+4 / 3+201 / 1000)*y+(66 / 10)*(y*b' / (y+b'))≤ Q_Alo*(X0 - p) := by
        have h1 := ab_quad_le (by dsimp only [K_a];linarith only [hM2_nn_c]) (by norm_num : (0 : ℝ)< 66 / 10) hy_pos hb'_pos hQAlo_ok;have z40 : 0≤ Q_Alo := by
         rcases hQAlo_ok with ⟨_,hq⟩ | ⟨_,hq⟩
         · nlinarith only [hq]
         · dsimp only [K_a] at hq;linarith only [hq,hM2_nn_c]
        nlinarith only [h1,hyb_le,z40]
       have z45 : ∀ r u : ℝ,(r=rL∨r=rR)→ (u=0∨u=min 1 r)→ (Q_Alo+1+delta - base_E)+(205 / 1000 - 9 / 10 - (975 / 1000)*base_E)*r+(K_a - Q_Alo+xwx1_cap*base_E)*u≤ 0 := fun r u hr hu => by
        have hv : K_a*u+Q_Alo*(1 - u)+(1+delta - (9 / 10)*r)+(205 / 1000)*r≤ (1+(975 / 1000)*r - xwx1_cap*u)*base_E := (hverts r u hr hu).2 z43;have hrew : (Q_Alo+1+delta - base_E)+(205 / 1000 - 9 / 10 - (975 / 1000)*base_E)*r+(K_a - Q_Alo+xwx1_cap*base_E)*u=(K_a*u+Q_Alo*(1 - u)+(1+delta - (9 / 10)*r)+(205 / 1000)*r) - (1+(975 / 1000)*r - xwx1_cap*u)*base_E := by ring
        linarith only [hv,hrew]
       have z42 : (Q_Alo+1+delta - base_E)*X0+(205 / 1000 - 9 / 10 - (975 / 1000)*base_E)*w+(K_a - Q_Alo+xwx1_cap*base_E)*p≤ 0 := lin_cone_le hX0_pos hwL hwR (le_of_lt hp_pos) (le_of_lt hp_lt_X0) hp_le_w hr1
        (by have hv := z45 rL 0 (Or.inl rfl) (Or.inl rfl);linarith only [hv])
        (by have hv := z45 rR 0 (Or.inr rfl) (Or.inl rfl);linarith only [hv])
        (z45 rL (min 1 rL) (Or.inl rfl) (Or.inr rfl))
        (z45 rR (min 1 rR) (Or.inr rfl) (Or.inr rfl))
       linarith only [z26,htq1_le,z19,z44,hbom_sub_z,hz_lo,z39,z42,hy_pos]

lemma small_X0_band_B {X0 XW X1 Xbm2 w p y b' z bom4 t_pos t_neg P1_val S2_val id2 M2_norm tq1_val : ℝ}
 {rL rR S2_c M2_c Q_Alo delta : ℝ}
 (hX0_pos : 0< X0) (hX0_le : X0≤ 1 / 1024) (hX0_XW : X0≤ XW)
 (hw_pos : 0< w) (hw_le19 : w≤ 1 / 9) (hp_pos : 0< p) (hp_lt_X0 : p< X0) (hp_le_w : p≤ w)
 (hy_pos : 0< y) (hb'_pos : 0< b') (hyb_le : y+b'≤ (1024 / 1023)*(X0 - p))
 (hbom_sub_z : bom4 - z≤ (4 / 3)*y)
 (hXW_eq : XW=X0+w*t_neg) (hX1_eq : X1=X0+(w / (1 - w))*(1 - X0))
 (hXbm2_eq : Xbm2=X0+((1 - 2*w) / (1 - w))*(1 - X0))
 (htpos_eq : t_pos=(1 - X0) / (1 - w)) (htneg_le1 : t_neg≤ 1) (htn_gt : t_pos< t_neg)
 (htneg_z : t_neg≤ 1 - z+w / 10)
 (hS2_ge : S2_c≤ S2_val) (hid2_ge1 : 1≤ id2)
 (hM2_nn : 0≤ M2_norm) (hM2_le : M2_norm≤ M2_c)
 (htq1_le : tq1_val≤ (205 / 1000)*w+(66 / 10)*(y*b' / (y+b')))
 (hE_ok : let T1n_dir := (1 - 3*w)*(t_neg - t_pos) / ((X1 - p)*(Xbm2 - p))
  p*T1n_dir≤ 1→ P1_val≤ XW / X1 - XW*(1 - p / X1)*(id2+(1+p*id2)*((t_neg*(1 - w)*S2_val)*(1 - p*T1n_dir) - T1n_dir)))
 (hrL_nn : 0≤ rL) (hrL_lt : rL< rR) (hr1 : rR≤ 1∨1≤ rL)
 (hwL : rL*X0≤ w) (hwR : w≤ rR*X0)
 (hS2_nn : 0≤ S2_c) (hM2_nn_c : 0≤ M2_c)
 (hdelta_nn : 0≤ delta) (hdelta_def : rL< 10 / 9→ (rR / 1024) / (1 - rR / 1024)≤ delta)
 (hQAlo_ok : let K_a := (205 / 100)*M2_c;let Alo_y := K_a+4 / 3+201 / 1000
  (Alo_y≤ 66 / 10∧(Alo_y+66 / 10) ^ 2≤ 4*(66 / 10)*(Q_Alo*(1023 / 1024)))∨(66 / 10≤ Alo_y∧Alo_y≤ Q_Alo*(1023 / 1024)))
 (hverts : rR≤ 1→ ∀ r u : ℝ,(r=rL∨r=rR)→ (u=0∨u=min 1 r) →
  let wm := rR / 1024;let K_a := (205 / 100)*M2_c
  let T1n_b := (102 / 100)*(1 - rL)
  let E_b2 := 1+(1023 / 1024)*(1 - wm)*S2_c*(1 - T1n_b / 1024) - T1n_b
  let xwx1_b := rR*(1 - rL) / ((1+rL*(1023 / 1024))*(1 - wm))
  K_a*u+Q_Alo*(1 - u)+(1+delta - (9 / 10)*r)+(205 / 1000)*r≤ (1+(1023 / 1024)*r - (1005 / 1000)*u)*E_b2 - xwx1_b) :
 (205 / 100)*(p+(1 - p)*y)*M2_norm+tq1_val+(1+y / 5)*P1_val≤ 1 - bom4 := by
 have z0 : rR≤ 1 := by
  rcases hr1 with h | h
  · exact h
  · exfalso;have : 1≤ t_pos := by rw [htpos_eq,le_div_iff₀ (by linarith only [hw_le19] : 0< 1 - w)];nlinarith only [hwL,h,hX0_pos]
    linarith only [this,htn_gt,htneg_le1]
 set wm : ℝ := rR / 1024;set K_a : ℝ := (205 / 100)*M2_c;have z1 : 0< rR := by linarith only [hrL_nn,hrL_lt]
 have z2 : 0< wm := by dsimp only [wm];linarith only [z1]
 have z3 : wm≤ 1 / 1024 := by dsimp only [wm];linarith only [z0]
 have z4 : w≤ wm := by dsimp only [wm];nlinarith only [hwR,hX0_le,z1]
 have hw1 : w≤ 1 / 1024 := le_trans z4 z3;have z5 : 0< 1 - wm := by linarith only [z3]
 have z6 : 0< 1 - w := by linarith only [hw1]
 have z7 : 0< 1 - X0 := by linarith only [hX0_le]
 have z8 : 0< 1 - p := by linarith only [hp_lt_X0,hX0_le]
 have z9 : 0< X1 := by rw [hX1_eq];positivity
 have z10 : X0≤ X1 := by rw [hX1_eq];have hnn : 0≤ (w / (1 - w))*(1 - X0) := (by positivity);linarith only [hnn]
 have z11 : 0≤ 1 - p / X1 := by rw [sub_nonneg,div_le_one z9];linarith only [hp_lt_X0,z10]
 have z12 : 0≤ XW := le_of_lt (lt_of_lt_of_le hX0_pos hX0_XW);have z13 : 1023 / 1024≤ t_neg := by
  have : 1023 / 1024≤ t_pos := by rw [htpos_eq,le_div_iff₀ z6];nlinarith only [hX0_le,hw_pos]
  linarith only [this,htn_gt]
 have z14 : z≤ (1+delta)*X0 - (9 / 10)*w := by
  have hid : t_pos - (1 - z+w / 10)=z+(9 / 10)*w - X0+(w / (1 - w))*((9 / 10)*w - X0+w / 10) := by
   rw [htpos_eq];field_simp [ne_of_gt z6];ring
  have hdel := hdelta_def (by linarith only [hrL_lt,z0]);have h1 : w / (1 - w)≤ wm / (1 - wm) := div_le_div₀ (le_of_lt z2) z4 z5 (by linarith only [z4]);have h3 : 0≤ w / (1 - w) := div_nonneg (le_of_lt hw_pos) (le_of_lt z6);nlinarith only [htn_gt,htneg_z,hid,hdel,h1,h3,hw_pos,hX0_pos]
 set T1n_dir : ℝ := (1 - 3*w)*(t_neg - t_pos) / ((X1 - p)*(Xbm2 - p));set T1n_b : ℝ := (102 / 100)*(1 - rL);have z15 : 0≤ 1 - rL := by linarith only [hrL_lt,z0]
 have hd1 : ((1 - 2*w) / (1 - w))*X0≤ X1 - p := by
  rw [hX1_eq];have h1 : X0+w / (1 - w)*(1 - X0) - p - (1 - 2*w) / (1 - w)*X0=(w - p)+w ^ 2 / (1 - w) := by
   field_simp [ne_of_gt z6];ring
  have h2 : 0≤ w ^ 2 / (1 - w) := by positivity
  linarith only [h1,h2,hp_le_w]
 have hd2 : ((1 - 2*w) / (1 - w))*(1 - X0)≤ Xbm2 - p := by rw [hXbm2_eq];linarith only [hp_lt_X0]
 have z16 : 0< (1 - 2*w) / (1 - w) := div_pos (by linarith only [hw1]) z6;have z17 : 0< (((1 - 2*w) / (1 - w))*X0)*(((1 - 2*w) / (1 - w))*(1 - X0)) := mul_pos (mul_pos z16 hX0_pos) (mul_pos z16 z7);have z18 : 0≤ T1n_dir := by
  dsimp only [T1n_dir];exact div_nonneg (mul_nonneg (by linarith only [hw1]) (by linarith only [htn_gt]))
   (le_of_lt (mul_pos (lt_of_lt_of_le (mul_pos z16 hX0_pos) hd1) (lt_of_lt_of_le (mul_pos z16 z7) hd2)))
 have z19 : T1n_dir≤ T1n_b := by
  have hnum : t_neg - t_pos≤ ((1 - rL)*X0) / (1 - w) := by
   have ha : 1 - t_pos=(X0 - w) / (1 - w) := by rw [htpos_eq];field_simp [ne_of_gt z6];ring
   have hb := div_le_div_of_nonneg_right (by linarith only [hwL] : X0 - w≤ (1 - rL)*X0) (le_of_lt z6);linarith only [htneg_le1,ha,hb]
  have z20 : 0≤ 1 - 3*w := by linarith only [hw1]
  have z21 : T1n_dir≤ (1 - 3*w)*(((1 - rL)*X0) / (1 - w)) / ((((1 - 2*w) / (1 - w))*X0)*(((1 - 2*w) / (1 - w))*(1 - X0))) := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum z20) z17
   (mul_le_mul hd1 hd2 (by positivity) (by linarith only [hd1,mul_pos z16 hX0_pos]))
  have z22 : (1 - 3*w)*(((1 - rL)*X0) / (1 - w)) / ((((1 - 2*w) / (1 - w))*X0)*(((1 - 2*w) / (1 - w))*(1 - X0)))=(1 - rL)*((1 - 3*w)*(1 - w) / ((1 - 2*w) ^ 2*(1 - X0))) := by
   field_simp [ne_of_gt z6,ne_of_gt hX0_pos,ne_of_gt (by linarith only [hw1] : 0< 1 - 2*w),ne_of_gt z7]
  have hrat : (1 - 3*w)*(1 - w) / ((1 - 2*w) ^ 2*(1 - X0))≤ 102 / 100 := by
   rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos (by linarith only [hw1])) z7) (by norm_num)];nlinarith only [hw_pos,hw1,hX0_le]
  rw [z22] at z21;dsimp only [T1n_b];nlinarith only [z21,hrat,z15]
 have z23 : p< 1 / 1024 := lt_of_lt_of_le hp_lt_X0 hX0_le;have z24 : p*T1n_dir≤ 1 := by
  have hTb : T1n_b≤ 102 / 100 := by dsimp only [T1n_b];linarith only [hrL_nn]
  nlinarith only [z19,hTb,hp_pos,z23]
 have hE := hE_ok z24;set E_b2 : ℝ := 1+(1023 / 1024)*(1 - wm)*S2_c*(1 - T1n_b / 1024) - T1n_b;set xwx1_b : ℝ := rR*(1 - rL) / ((1+rL*(1023 / 1024))*(1 - wm));have z25 : 2≤ Q_Alo := by
  rcases hQAlo_ok with ⟨_,hq⟩ | ⟨hge,hq⟩
  · dsimp only [K_a] at hq;nlinarith only [hq,hM2_nn_c]
  · linarith only [hge,hq]
 have z26 : 1≤ E_b2 := by
  have hv0 : K_a*0+Q_Alo*(1 - 0)+(1+delta - (9 / 10)*rL)+(205 / 1000)*rL≤ (1+(1023 / 1024)*rL - (1005 / 1000)*0)*E_b2 - xwx1_b := hverts z0 rL 0 (Or.inl rfl) (Or.inl rfl);have z27 : 0≤ xwx1_b := by dsimp only [xwx1_b];positivity
  have h1r : 0< 1+(1023 / 1024)*rL := by linarith only [hrL_nn]
  nlinarith only [hv0,z25,z27,hrL_nn,hrL_lt,hdelta_nn,z0,h1r]
 have z28 : E_b2≤ id2+(1+p*id2)*((t_neg*(1 - w)*S2_val)*(1 - p*T1n_dir) - T1n_dir) := by
  have h1T : 1 - T1n_b / 1024≤ 1 - p*T1n_dir := by nlinarith only [z19,z18,z23,hp_pos]
  have z29 : (1023 / 1024)*(1 - wm)≤ t_neg*(1 - w) := mul_le_mul z13 (by linarith only [z4]) (le_of_lt z5) (by linarith only [z13]);have z30 : (1023 / 1024)*(1 - wm)*S2_c≤ t_neg*(1 - w)*S2_val := mul_le_mul z29 hS2_ge hS2_nn (by linarith only [z29,mul_nonneg (by norm_num : (0 : ℝ)≤ 1023 / 1024) (le_of_lt z5)]);have z31 : (1023 / 1024)*(1 - wm)*S2_c*(1 - T1n_b / 1024)≤ t_neg*(1 - w)*S2_val*(1 - p*T1n_dir) := mul_le_mul z30 h1T (by dsimp only [T1n_b];linarith only [hrL_nn])
   (mul_nonneg (mul_nonneg (by linarith only [z13]) (le_of_lt z6)) (le_trans hS2_nn hS2_ge))
  have z32 : 1≤ 1+p*id2 := by linarith only [mul_pos hp_pos (lt_of_lt_of_le zero_lt_one hid2_ge1)]
  dsimp only [E_b2] at z26 ⊢;nlinarith only [hid2_ge1,z32,z31,z19,z26]
 have z33 : XW / X1≤ 1+xwx1_b*X0 := by
  have hid : XW / X1=1+(w / X1)*(t_neg - t_pos) := by
   have h1 : XW=X1+w*(t_neg - t_pos) := by
    rw [hXW_eq,hX1_eq,htpos_eq];field_simp [ne_of_gt z6];ring
   rw [h1,add_div,div_self (ne_of_gt z9)];ring
  rw [hid];have h1 : t_neg - t_pos≤ ((1 - rL)*X0) / (1 - wm) := by
   have ha : 1 - t_pos=(X0 - w) / (1 - w) := by rw [htpos_eq];field_simp [ne_of_gt z6];ring
   have hb : (X0 - w) / (1 - w)≤ ((1 - rL)*X0) / (1 - wm) := div_le_div₀ (by positivity) (by linarith only [hwL]) z5 (by linarith only [z4]);linarith only [htneg_le1,ha,hb]
  have h2 : w / X1≤ rR / (1+rL*(1023 / 1024)) := by
   have z34 : (1+rL*(1023 / 1024))*X0≤ X1 := by
    rw [hX1_eq];have ha : w≤ w / (1 - w) := by rw [le_div_iff₀ z6];nlinarith only [sq_nonneg w]
    nlinarith only [ha,hX0_le,hwL,hw_pos]
   have ha := div_le_div₀ (by positivity) hwR (by positivity : 0< (1+rL*(1023 / 1024))*X0) z34;have z22 : rR*X0 / ((1+rL*(1023 / 1024))*X0)=rR / (1+rL*(1023 / 1024)) := by
    field_simp [ne_of_gt hX0_pos,ne_of_gt (by positivity : 0< 1+rL*(1023 / 1024))]
   linarith only [ha,z22]
  have h3 := mul_le_mul h2 h1 (by linarith only [htn_gt]) (by positivity);have z35 : rR / (1+rL*(1023 / 1024))*(((1 - rL)*X0) / (1 - wm))=xwx1_b*X0 := by
   dsimp only [xwx1_b];field_simp [ne_of_gt (by positivity : 0< 1+rL*(1023 / 1024)),ne_of_gt z5]
  linarith only [h3,z35]
 have z36 : XW / X1≤ 1005 / 1000 := by
  have hxb : xwx1_b≤ 2 := by
   dsimp only [xwx1_b];rw [div_le_iff₀ (mul_pos (by positivity) z5)];have h1w : (1 / 2 : ℝ)≤ 1 - wm := by linarith only [z3]
   have h2r : (1 : ℝ)≤ 1+rL*(1023 / 1024) := by linarith only [hrL_nn]
   have z31 : (1 / 2 : ℝ)≤ (1+rL*(1023 / 1024))*(1 - wm) := by nlinarith only [h1w,h2r]
   nlinarith only [z0,hrL_nn,z1,z31]
  nlinarith only [z33,hxb,hX0_le,hX0_pos]
 have z37 : (1+y / 5)*P1_val≤ P1_val+(201 / 1000)*y := by
  have h1 : P1_val≤ 1005 / 1000 := by
   have hnn := mul_nonneg (mul_nonneg z12 z11) (le_trans (by linarith only [z26]) z28);linarith only [hE,hnn,z36]
  nlinarith only [h1,hy_pos]
 have z38 : P1_val≤ 1+xwx1_b*X0 - (X0+(1023 / 1024)*w - (1005 / 1000)*p)*E_b2 := by
  have homp : X0+(1023 / 1024)*w - (1005 / 1000)*p≤ XW*(1 - p / X1) := by
   rw [show XW*(1 - p / X1)=XW - (XW / X1)*p by ring];nlinarith only [hXW_eq,z36,hp_pos,z13,hw_pos]
  linarith only [hE,z33,mul_le_mul homp z28 (by linarith only [z26]) (mul_nonneg z12 z11)]
 have z39 : (205 / 100)*(p+(1 - p)*y)*M2_norm≤ K_a*(p+y) := by
  have hpy : p+(1 - p)*y≤ p+y := by nlinarith only [hp_pos,hy_pos]
  have z40 : 0≤ p+(1 - p)*y := by positivity
  dsimp only [K_a];nlinarith only [hpy,z40,hM2_nn,hM2_le]
 have z41 : (K_a+4 / 3+201 / 1000)*y+(66 / 10)*(y*b' / (y+b'))≤ Q_Alo*(X0 - p) := by
  have h1 := ab_quad_le (by dsimp only [K_a];linarith only [hM2_nn_c]) (by norm_num : (0 : ℝ)< 66 / 10) hy_pos hb'_pos hQAlo_ok;have z42 : 0≤ Q_Alo := by linarith only [z25]
  nlinarith only [h1,hyb_le,z42]
 have z43 : ∀ r u : ℝ,(r=rL∨r=rR)→ (u=0∨u=min 1 r)→ (Q_Alo+1+delta - E_b2+xwx1_b)+(205 / 1000 - 9 / 10 - (1023 / 1024)*E_b2)*r+(K_a - Q_Alo+(1005 / 1000)*E_b2)*u≤ 0 := fun r u hr hu => by
  have hv : K_a*u+Q_Alo*(1 - u)+(1+delta - (9 / 10)*r)+(205 / 1000)*r≤ (1+(1023 / 1024)*r - (1005 / 1000)*u)*E_b2 - xwx1_b := hverts z0 r u hr hu;have hrew : (Q_Alo+1+delta - E_b2+xwx1_b)+(205 / 1000 - 9 / 10 - (1023 / 1024)*E_b2)*r+(K_a - Q_Alo+(1005 / 1000)*E_b2)*u=(K_a*u+Q_Alo*(1 - u)+(1+delta - (9 / 10)*r)+(205 / 1000)*r) - ((1+(1023 / 1024)*r - (1005 / 1000)*u)*E_b2 - xwx1_b) := by ring
  linarith only [hv,hrew]
 have z44 : (Q_Alo+1+delta - E_b2+xwx1_b)*X0+(205 / 1000 - 9 / 10 - (1023 / 1024)*E_b2)*w+(K_a - Q_Alo+(1005 / 1000)*E_b2)*p≤ 0 := lin_cone_le hX0_pos hwL hwR (le_of_lt hp_pos) (le_of_lt hp_lt_X0) hp_le_w hr1
  (by have hv := z43 rL 0 (Or.inl rfl) (Or.inl rfl);linarith only [hv])
  (by have hv := z43 rR 0 (Or.inr rfl) (Or.inl rfl);linarith only [hv])
  (z43 rL (min 1 rL) (Or.inl rfl) (Or.inr rfl))
  (z43 rR (min 1 rR) (Or.inr rfl) (Or.inr rfl))
 linarith only [z39,htq1_le,z37,z38,hbom_sub_z,z14,z41,z44]

set_option maxHeartbeats 800000 in
lemma H4_small_X0_b5 (d m r1 r0 e c : ℕ)
 (hd : 8≤ d) (hm : 1≤ m) (hb5 : m+5≤ d) (hr1 : d - m< r1) (hr0 : 1≤ r0) (he : 1≤ e)
 (hr1e : r1+e≤ (d - 1)*(d - m))
 (hc_b : c≤ d - m) (hc_dm1 : c≤ d - 1) (hc_e : c≤ e)
 (hH4 : 5*(r0 : ℝ)≤ (5+((r1 : ℝ) - ↑(d - m)) / (↑(d - 2)*↑(d - m)))*(e : ℝ))
 (hX0_le : xVDef d m (thDef d m r1 r0 e) / ↑(d - 1)≤ 1 / 1024)
 (hθ0W : thDef d m r1 r0 e≤ thDef d m (r1+c) (r0+d - 2 - c) (e - c)) :
 let b : ℝ := ↑(d - m)
 let b1 : ℝ := ↑(d - m - 1)
 let b2 : ℝ := ↑(d - m - 2)
 let D : ℝ := ↑(d - 2)
 let dm1 : ℝ := ↑(d - 1)
 let p : ℝ := 1 / dm1
 let y : ℝ := ((r1 : ℝ) - b) / (D*b)
 let A0 : ℝ := 5*(r0 : ℝ) / (5+y)
 let H0 : ℝ := srHDef d m r1 r0 e
 let θ0 := thDef d m r1 r0 e
 let θW := thDef d m (r1+c) (r0+d - 2 - c) (e - c)
 let μ0 := b*xVDef d m θ0
 let μW := b*xVDef d m θW
 let x1 := xVDef d (m+1) θ0
 let B1 := ∑ j ∈ Finset.Ico (m+1) (d - 1),↑(d - 1 - j) / (xVDef d j θ0*(xVDef d j θ0 - 1))
 let P1 := ∏ j ∈ Finset.Ico (m+1) (d - 1),xVDef d j (max θ0 θW)*(xVDef d j θ0 - 1) / (xVDef d j θ0*(xVDef d j (max θ0 θW) - 1))
 let Mlin := max 0 (max μ0 μW - b1*x1 - 1)*B1+(b1*b2) / x1
 let Mc := b1*xVDef d (m+2) θ0*∑ j ∈ Finset.Ico (m+2) (d - 1),↑(d - 1 - j) / (xVDef d j θ0*(xVDef d j θ0 - 1))
 (205 / 100)*(p+(1 - p)*y)*((Mlin+Mc)*dm1 / (b*b1*b2))+((r0 : ℝ) - H0)*max 0 (μW - μ0) / (xVDef d m θ0 - 1) / (A0*b)+(r0 : ℝ) / A0*(max μ0 μW*(1 - P1) / b)≤ H0 / A0 := by
 intro b b1 b2 D dm1 p y A0 H0 θ0 θW μ0 μW x1 B1 P1 Mlin Mc;have z0 : xVDef d m θ0 / dm1≤ 1 / 256 := le_trans hX0_le (by norm_num);have hmd : m+3≤ d := by omega
 have z1 := H4_base_facts d m r1 r0 e hd hm hmd hr1 hr0 he hr1e hH4;dsimp only at z1
 rcases z1 with ⟨hH0_eq,hbx0,hx0_eq,_,_,hH0_nn,_,hA0_le_e,_,hx0_gt1,_,hθ0_le1,_⟩
 have hb5r : (5 : ℝ)≤ b := by dsimp only [b];exact_mod_cast (show 5≤ d - m by omega)
 have z2 : 0< b := by linarith only [hb5r]
 have z3 : b1=b - 1 := by dsimp only [b1,b];rw [Nat.cast_sub (by omega : 1≤ d - m)];simp
 have z4 : b2=b - 2 := by dsimp only [b2,b];rw [Nat.cast_sub (by omega : 2≤ d - m)];simp
 have z5 : 0< b1 := by linarith only [hb5r,z3]
 have z6 : 0< b2 := by linarith only [hb5r,z4]
 have z7 : 0< D := Nat.cast_pos.mpr (by omega);have z8 : dm1=D+1 := by dsimp only [dm1,D];rw [show d - 1=d - 2+1 by omega,Nat.cast_add,Nat.cast_one]
 have z9 : 0< dm1 := by linarith only [z7,z8]
 have z10 : (0 : ℝ)< (r0 : ℝ) := Nat.cast_pos.mpr (by omega);have z11 : (0 : ℝ)< (e : ℝ) := Nat.cast_pos.mpr (by omega);have z12 : 0< y := by
  dsimp only [y];have : b< (r1 : ℝ) := by dsimp only [b];exact_mod_cast hr1
  exact div_pos (by linarith only [this]) (mul_pos z7 z2)
 have z13 : 0< A0 := by dsimp only [A0];positivity
 set w : ℝ := 1 / b;set X0 : ℝ := xVDef d m θ0 / dm1;set XW : ℝ := xVDef d m θW / dm1;set b1N : ℕ := d - 1 - m;have z14 : (b1N : ℝ)=b1 := by dsimp only [b1N,b1];exact_mod_cast (show d - 1 - m=d - m - 1 by omega)
 have z15 : 0< w := div_pos zero_lt_one z2;have z16 : w≤ 1 / 5 := by dsimp only [w];rw [div_le_div_iff₀ z2 (by norm_num)];linarith only [hb5r]
 have z17 : 0< p := div_pos zero_lt_one z9;have z18 : p< X0 := by dsimp only [p,X0];exact div_lt_div_of_pos_right hx0_gt1 z9
 have z19 : 0< X0 := lt_trans z17 z18;have z20 : p≤ w := by dsimp only [p,w];exact div_le_div_of_nonneg_left zero_le_one z2 (by dsimp only [b,dm1];exact_mod_cast (show d - m≤ d - 1 by omega))
 have z21 : p< 1 / 1024 := lt_of_lt_of_le z18 hX0_le;have z22 : 1 - p=D / dm1 := by dsimp only [p];field_simp [ne_of_gt z9];linarith only [z8]
 have z23 : 0< 1 - p := by rw [z22];positivity
 have z24 : 1 - w=b1 / b := by dsimp only [w];rw [z3];field_simp [ne_of_gt z2]
 have z25 : 0< 1 - w := by rw [z24];positivity
 have z26 : 1 - 2*w=b2 / b := by dsimp only [w];rw [z4];field_simp [ne_of_gt z2]
 set v : ℝ := A0 / (e : ℝ);set β0 : ℝ := 16*y / (16*y+1);set b' : ℝ := H0 / (D*b);set z : ℝ := β0*de4_v v;set bom4 : ℝ := β0*om4_v v;have z27 : 0< v := div_pos z13 z11;have z28 : v≤ 1 := (div_le_one z11).mpr hA0_le_e;have hβ0_nn : 0≤ β0 := by dsimp only [β0];positivity
 have hβ0_le16y : β0≤ 16*y := by dsimp only [β0];exact div_le_self (by linarith only [z12]) (by linarith only [z12])
 have z29 : H0 / A0=1 - bom4 := by
  dsimp only [H0,bom4];rw [hH0_eq];unfold srHY;dsimp only;rw [min_eq_left hA0_le_e];have hom := om4_eq z13 z11;have hR : srR A0 (e : ℝ) / A0=1 - om4_v v := by
   have : (A0 - srR A0 (e : ℝ)) / A0=1 - srR A0 (e : ℝ) / A0 := by field_simp [ne_of_gt z13]
   linarith only [hom,this]
  have hrew : ((1 - β0)*A0+β0*srR A0 (e : ℝ)) / A0=(1 - β0)+β0*(srR A0 (e : ℝ) / A0) := by field_simp [ne_of_gt z13]
  change ((1 - β0)*A0+β0*srR A0 (e : ℝ)) / A0=1 - β0*om4_v v;rw [hrew,hR];ring
 have z30 : 0< H0 := by
  have h1 : om4_v v≤ 3 / 8 := om4_v_le_3_8 (le_of_lt z27) z28;have z31 : y< 1 / 1024 := by
   have h1' : y< X0 := by
    dsimp only [X0,y];rw [hx0_eq,div_div,div_lt_div_iff₀ (mul_pos z7 z2) (mul_pos z2 z9)];have z32 : (r1 : ℝ)+1≤ dm1*b := by dsimp only [dm1,b];exact_mod_cast (show r1+1≤ (d - 1)*(d - m) by omega)
    have h2 : ((r1 : ℝ) - b)*dm1< ((r1 : ℝ)+srHDef d m r1 r0 e)*D := by nlinarith only [z32,z8,hH0_nn,z2,z7]
    nlinarith only [h2,z2]
   exact lt_of_lt_of_le h1' hX0_le
  have hβ_le : β0≤ 1 / 16 := by dsimp only [β0];rw [div_le_div_iff₀ (by linarith only [z12]) (by norm_num)];linarith only [z31]
  exact (div_pos_iff_of_pos_right z13).mp (by rw [z29];dsimp only [bom4];nlinarith only [hβ0_nn,hβ_le,h1])
 have z33 : 0< b' := div_pos z30 (mul_pos z7 z2);have z34 : y+b'=(X0 - p) / (1 - p) := by
  have z35 : xVDef d m θ0 - 1=D*(y+b') := by
   rw [hx0_eq];have z36 : (↑(d - m) : ℝ) ≠ 0 := ne_of_gt z2;have z37 : (↑(d - 2) : ℝ) ≠ 0 := ne_of_gt z7;dsimp only [y,b',H0,b,D];field_simp [z36,z37];ring
  rw [show X0 - p=(xVDef d m θ0 - 1) / dm1 by dsimp only [X0,p];ring,z35,z22]
  field_simp [ne_of_gt z7,ne_of_gt z9]
 have z38 : y+b'≤ (1024 / 1023)*(X0 - p) := by
  rw [z34,div_le_iff₀ z23];nlinarith only [z18,z21]
 have z39 : p+(1 - p)*y≤ X0 := by
  have : (1 - p)*(y+b')=X0 - p := by rw [z34,mul_div_cancel₀ _ (ne_of_gt z23)]
  nlinarith only [this,z23,z33]
 have z40 : bom4≤ 6*y := by have := om4_v_le_3_8 (le_of_lt z27) z28;dsimp only [bom4];nlinarith only [hβ0_nn,hβ0_le16y,this]
 have z41 : bom4 - z≤ (4 / 3)*y := by have := om4_sub_de4_le (le_of_lt z27);dsimp only [bom4,z];nlinarith only [hβ0_nn,hβ0_le16y,this]
 have z42 : 0≤ z := by dsimp only [z,de4_v];positivity
 have z43 := H4_small_X0_dmu d m r1 r0 e c hd hm hmd hr1 hr0 he hr1e hc_b hc_dm1 hc_e hH4 z0;dsimp only at z43;have z44 := H4_small_X0_M2 d m r1 r0 e c hd hm hmd hr1 hr0 he hr1e hc_b hc_dm1 hc_e hH4 z0;dsimp only at z44;have z45 := H4_small_X0_tq1 d m r1 r0 e c hd hm hmd hr1 hr0 he hr1e hc_b hc_dm1 hc_e hH4 z0;dsimp only at z45;have hμW_eq : μW=(r1 : ℝ)+(c : ℝ)+srHDef d m (r1+c) (r0+d - 2 - c) (e - c) := by
  dsimp only [μW,θW,thDef,xVDef];rw [if_pos (by omega : m≤ d - 2)];have hdm : ((d : ℝ) - 1 - m)=↑(d - 1 - m) := by rw [Nat.cast_sub (by omega : m≤ d - 1),Nat.cast_sub (by omega : 1≤ d)];simp
  have hb1p : (0 : ℝ)< ↑(d - 1 - m) := Nat.cast_pos.mpr (by omega);have z36 : (↑(d - m) : ℝ) ≠ 0 := ne_of_gt z2;rw [hdm,Nat.cast_add];dsimp only [b];field_simp [z36,ne_of_gt hb1p];ring
 have hθW_le1 : θW≤ 1 := by
  have z46 : srHDef d m (r1+c) (r0+d - 2 - c) (e - c)≤ ((e - c : ℕ) : ℝ) := by
   unfold srHDef;split_ifs
   · exact min_le_right _ _
   · set ys := (((r1+c : ℕ) : ℝ) - ↑(d - m)) / (↑(d - 2)*↑(d - m))
     set A := 5*((r0+d - 2 - c : ℕ) : ℝ) / (5+ys);set β := 16*ys / (16*ys+1);have hys : 0≤ ys := div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega))) (by positivity);have hβ1 : β≤ 1 := by dsimp only [β];rw [div_le_one (by linarith only [hys])];linarith only [hys]
     have z47 : 0≤ A := div_nonneg (by positivity) (by linarith only [hys]);have hR : srR A ((e - c : ℕ) : ℝ)≤ ((e - c : ℕ) : ℝ) := le_trans (srR_le_min' z47 (Nat.cast_nonneg _)) (min_le_right _ _);change (1 - β)*min A ((e - c : ℕ) : ℝ)+β*srR A ((e - c : ℕ) : ℝ)≤ ((e - c : ℕ) : ℝ);nlinarith only [show 0≤ β by dsimp only [β];positivity,hβ1,hR,min_le_right A ((e - c : ℕ) : ℝ)]
  have hμW_le : μW≤ dm1*b := by
   have h1 : (r1 : ℝ)+(c : ℝ)+((e - c : ℕ) : ℝ)=(r1 : ℝ)+(e : ℝ) := by rw [Nat.cast_sub hc_e];ring
   have h2 : (r1 : ℝ)+(e : ℝ)≤ dm1*b := by dsimp only [dm1,b];exact_mod_cast hr1e
   linarith only [hμW_eq,z46,h1,h2]
  dsimp only [θW,thDef];rw [if_pos (by omega : m≤ d - 2)];have hb1p : (0 : ℝ)< ↑(d - 1 - m) := Nat.cast_pos.mpr (by omega);rw [div_le_one hb1p,sub_le_iff_le_add];have hsum : ↑(d - 1 - m)+(m : ℝ)=dm1 := by dsimp only [dm1];exact_mod_cast (show d - 1 - m+m=d - 1 by omega)
  rw [hsum,div_le_iff₀ z2];rw [hμW_eq] at hμW_le;rw [Nat.cast_add];linarith only [hμW_le]
 have z48 : X0≤ XW := by
  dsimp only [X0,XW];refine div_le_div_of_nonneg_right ?_ (le_of_lt z9);unfold xVDef;have hdm : (0 : ℝ)≤ (d : ℝ) - 1 - m := by
   have h1 : (m : ℝ)≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega);rw [Nat.cast_sub (by omega : 1≤ d)] at h1;simp only [Nat.cast_one] at h1;linarith only [h1]
  nlinarith only [hθ0W,hdm]
 have z49 : XW≤ 1 := by
  dsimp only [XW];rw [div_le_one z9];unfold xVDef;rw [show (d : ℝ) - 1=dm1 by dsimp only [dm1];rw [Nat.cast_sub (by omega : 1≤ d)];simp]
  have z50 : (m : ℝ)≤ dm1 := by dsimp only [dm1];exact_mod_cast (by omega : m≤ d - 1)
  nlinarith only [hθW_le1,z50]
 have hmax_θ : max θ0 θW=θW := max_eq_right hθ0W;have hmax_μ : max μ0 μW=μW := max_eq_right (by dsimp only [μ0,μW];have := (div_le_div_iff_of_pos_right z9).mp z48;nlinarith only [this,z2]);set t_pos : ℝ := (1 - X0) / (1 - w);set t_neg : ℝ := (XW - X0) / w;have z51 : t_neg=(1 - p)*(max 0 ((c : ℝ)+srHDef d m (r1+c) (r0+d - 2 - c) (e - c) - H0) / D) := by
  have hdn : 0≤ (c : ℝ)+srHDef d m (r1+c) (r0+d - 2 - c) (e - c) - H0 := by
   have h1 : μ0≤ μW := by dsimp only [μ0,μW];have := (div_le_div_iff_of_pos_right z9).mp z48;nlinarith only [this,z2]
   linarith only [h1,hbx0,hμW_eq]
  rw [max_eq_right hdn,z22];dsimp only [t_neg,XW,X0,w];have hsub : xVDef d m θW - xVDef d m θ0=((c : ℝ)+srHDef d m (r1+c) (r0+d - 2 - c) (e - c) - H0) / b := by
   rw [eq_div_iff (ne_of_gt z2)];linarith only [show xVDef d m θW*b=μW by dsimp only [μW];ring,show xVDef d m θ0*b=μ0 by dsimp only [μ0];ring,hbx0,hμW_eq]
  rw [← sub_div,hsub];field_simp [ne_of_gt z2,ne_of_gt z7,ne_of_gt z9]
 have z52 : 0≤ t_neg := div_nonneg (sub_nonneg.mpr z48) (le_of_lt z15);have z53 : t_neg≤ 1 := by rw [z51];exact z43.2.1
 have z54 : t_neg≤ 1 - z+w / 10 := by rw [z51];exact z43.2.2
 have z55 : (1 : ℝ) / (b1N : ℝ)=w / (1 - w) := by rw [z14,z24];dsimp only [w];field_simp [ne_of_gt z2,ne_of_gt z5]
 have z56 : ((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ)=(1 - 2*w) / (1 - w) := by
  have h1 : ((b1N - 1 : ℕ) : ℝ)=b2 := by dsimp only [b1N,b2];exact_mod_cast (show d - 1 - m - 1=d - m - 2 by omega)
  rw [h1,z14,z26,z24];field_simp [ne_of_gt z2,ne_of_gt z5]
 have z57 : XW=X0+w*t_neg := by dsimp only [t_neg];field_simp [ne_of_gt z15];ring
 set X1 : ℝ := X0+(1 : ℝ) / (b1N : ℝ)*(1 - X0);have z58 : X1=X0+(w / (1 - w))*(1 - X0) := by dsimp only [X1];rw [z55]
 have z59 : 0< 1 - X0 := by linarith only [hX0_le]
 have z60 : 0< X1 := by rw [z58];positivity
 have z61 : (r0 : ℝ) / A0=1+y / 5 := by dsimp only [A0];field_simp [ne_of_gt z10,ne_of_gt (by linarith only [z12] : 0< 5+y)]
 have z62 : max μ0 μW*(1 - P1) / b=XW*(1 - P1) / p := by rw [hmax_μ];dsimp only [μW,XW,p];field_simp [ne_of_gt z2,ne_of_gt z9]
 have z63 : P1=∏ j ∈ Finset.Ico (m+1) (d - 1),xVDef d j θW*(xVDef d j θ0 - 1) / (xVDef d j θ0*(xVDef d j θW - 1)) := by dsimp only [P1];rw [hmax_θ]
 have z64 := P1_Rprod_bound d m θ0 θW hm hb5 hθ0W hθW_le1 hx0_gt1 (by linarith only [hX0_le]);dsimp only at z64;have z65 : ∀ j,m≤ j→ j≤ d - 1→ xVDef d m θ0≤ xVDef d j θ0 := fun j hmj _ => by
  unfold xVDef;have h1 : (m : ℝ)≤ (j : ℝ) := Nat.cast_le.mpr hmj;nlinarith only [h1,hθ0_le1]
 have z66 : 0≤ (Mlin+Mc)*dm1 / (b*b1*b2) := by
  have z67 := B1_nonneg d m θ0 hθ0_le1 hx0_gt1;have z68 : 1< x1 := lt_of_lt_of_le hx0_gt1 (z65 (m+1) (by omega) (by omega));have z69 : 1< xVDef d (m+2) θ0 := lt_of_lt_of_le hx0_gt1 (z65 (m+2) (by omega) (by omega));have z70 : 0≤ Mc := mul_nonneg (mul_nonneg (le_of_lt z5) (by linarith only [z69]))
   (Finset.sum_nonneg fun j hj => by
    simp only [Finset.mem_Ico] at hj
    have hxj := lt_of_lt_of_le hx0_gt1 (z65 j (by omega) (by omega))
    exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith only [hxj]) (by linarith only [hxj])))
  exact div_nonneg (mul_nonneg (add_nonneg (add_nonneg (mul_nonneg (le_max_left _ _) z67) (div_nonneg (mul_nonneg (le_of_lt z5) (le_of_lt z6)) (by linarith only [z68]))) z70) (le_of_lt z9)) (by positivity)
 rw [z29,z62,z61]
 by_cases hbig : d - m≤ 8∨26*X0≤ w
 · have hw26 : 26*X0≤ w := by
    rcases hbig with hb8 | h26
    · have hb8r : b≤ 8 := by dsimp only [b];exact_mod_cast hb8
      have hw18 : 1 / 8≤ w := by dsimp only [w];rw [div_le_div_iff₀ (by norm_num) z2];linarith only [hb8r]
      linarith only [hw18,hX0_le]
    · exact h26
   have z71 : t_neg≤ t_pos := by
    have : 1≤ t_pos := by dsimp only [t_pos];rw [le_div_iff₀ z25];linarith only [hw26,z19]
    linarith only [z53,this]
   have z72 := cand_xw_shifted_bound d m θ0 θW hb5 hθ0W hθW_le1 hx0_gt1 _ (z64.1 z71);dsimp only at z72;rw [← z63] at z72;have z73 : 0< 1 / (XW+((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ)*(1 - XW) - p) := by
    rw [z56];have : 0≤ (1 - 2*w) / (1 - w)*(1 - XW) := mul_nonneg (div_nonneg (by linarith only [z16]) (le_of_lt z25)) (by linarith only [z49]);exact div_pos zero_lt_one (by linarith only [z18,z48,this])
   have z74 : XW*(1 - P1) / p≤ XW / X1 := by
    have z72' : XW*(1 - P1) / p≤ XW / X1 - XW*(1 - p / X1)*(1 / (XW+((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ)*(1 - XW) - p)+(1+p*(1 / (XW+((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ)*(1 - XW) - p)))*((t_pos - t_neg)*((1 - 3*w) / (((X1 - p+XW) / 2+1 / ↑b1N*((1 - X0+(1 - XW)) / 2))*((X1 - p+XW) / 2+↑(b1N - 1) / ↑b1N*((1 - X0+(1 - XW)) / 2))))+t_neg*(1 - w)*∑ k ∈ Finset.Ico 1 (b1N - 1),↑k / ↑b1N*(1 / ↑b1N) / ((X1 - p+XW) / 2+↑k / ↑b1N*((1 - X0+(1 - XW)) / 2)) ^ 2)) := by
     dsimp only [X1,X0,XW,p,w,t_pos,t_neg,b1N,dm1,b];rw [show ((1 : ℕ) : ℝ)=1 from Nat.cast_one] at z72;exact z72
    have h1mp : 0≤ 1 - p / X1 := by
     rw [sub_nonneg,div_le_one z60,z58];have hnn : 0≤ w / (1 - w)*(1 - X0) := by positivity
     linarith only [z18,hnn]
    have z75 : 0< (X1 - p+XW) / 2 := by
     rw [z58];have hnn : 0≤ w / (1 - w)*(1 - X0) := by positivity
     linarith only [z18,z19,z48,hnn]
    have z76 : 0≤ (1 - X0+(1 - XW)) / 2 := by linarith only [hX0_le,z49]
    have z77 : 0≤ (1 - 3*w) / (((X1 - p+XW) / 2+1 / ↑b1N*((1 - X0+(1 - XW)) / 2))*((X1 - p+XW) / 2+↑(b1N - 1) / ↑b1N*((1 - X0+(1 - XW)) / 2))) := div_nonneg (by linarith only [z16]) (le_of_lt (mul_pos (by
     have hnn : 0≤ 1 / (b1N : ℝ)*((1 - X0+(1 - XW)) / 2) := mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) z76
     linarith only [z75,hnn])
     (by
     have hnn : 0≤ ((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ)*((1 - X0+(1 - XW)) / 2) := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) z76
     linarith only [z75,hnn])))
    have z78 : 0≤ ∑ k ∈ Finset.Ico 1 (b1N - 1),↑k / ↑b1N*(1 / ↑b1N) / ((X1 - p+XW) / 2+↑k / ↑b1N*((1 - X0+(1 - XW)) / 2)) ^ 2 := Finset.sum_nonneg fun k _ => div_nonneg (by positivity) (sq_nonneg _);have z79 : 0≤ (t_pos - t_neg)*((1 - 3*w) / (((X1 - p+XW) / 2+1 / ↑b1N*((1 - X0+(1 - XW)) / 2))*((X1 - p+XW) / 2+↑(b1N - 1) / ↑b1N*((1 - X0+(1 - XW)) / 2))))+t_neg*(1 - w)*∑ k ∈ Finset.Ico 1 (b1N - 1),↑k / ↑b1N*(1 / ↑b1N) / ((X1 - p+XW) / 2+↑k / ↑b1N*((1 - X0+(1 - XW)) / 2)) ^ 2 := add_nonneg (mul_nonneg (by linarith only [z71]) z77) (mul_nonneg (mul_nonneg z52 (le_of_lt z25)) z78);have z80 : 0≤ 1+p*(1 / (XW+((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ)*(1 - XW) - p)) := by linarith only [mul_pos z17 z73]
    have hsub := mul_nonneg (mul_nonneg (le_of_lt (lt_of_lt_of_le z19 z48)) h1mp) (add_nonneg (le_of_lt z73) (mul_nonneg z80 z79));linarith only [z72',hsub]
   have z81 : 1 - XW / X1=(w / X1)*(t_pos - t_neg) := by
    have h1 : XW=X1 - w*(t_pos - t_neg) := by
     rw [z57,z58];dsimp only [t_pos];field_simp [ne_of_gt z25];ring
    rw [h1,sub_div,div_self (ne_of_gt z60)];ring
   have z49' : XW / X1≤ 1 := by
    have hnn : 0≤ (w / X1)*(t_pos - t_neg) := mul_nonneg (div_nonneg (le_of_lt z15) (le_of_lt z60)) (by linarith only [z71]);linarith only [z81,hnn]
   have z82 : (1+y / 5)*(XW*(1 - P1) / p)≤ XW / X1+y / 5 := by nlinarith only [z74,z49',z12]
   have ha_u : (205 / 100)*(p+(1 - p)*y)*((Mlin+Mc)*dm1 / (b*b1*b2))≤ (718 / 100)*X0 := by
    have z83 : 0≤ p+(1 - p)*y := by positivity
    nlinarith only [z39,z83,z44.2.1 (by omega),z66]
   have z84 : (66 / 10)*(y*b' / (y+b'))≤ (166 / 100)*X0 := by
    have h1 : y*b' / (y+b')≤ (y+b') / 4 := by rw [div_le_div_iff₀ (by linarith only [z12,z33]) (by norm_num)];nlinarith only [sq_nonneg (y - b')]
    linarith only [h1,z38,z17,z19]
   have z85 : bom4+y / 5≤ (625 / 100)*X0 := by
    linarith only [z40,show y≤ (1024 / 1023)*X0 by linarith only [z38,z33,z17],z19]
   have htd : (w - X0) / (1 - w)≤ t_pos - t_neg := by
    have ha : (w - X0) / (1 - w)=t_pos - 1 := by dsimp only [t_pos];field_simp [ne_of_gt z25];ring
    linarith only [ha,z53]
   have z86 : X1≤ (27 / 26)*(w / (1 - w)) := by
    rw [z58];have h1' : w≤ w / (1 - w) := by rw [le_div_iff₀ z25];nlinarith only [sq_nonneg w]
    have h2' : 0≤ w / (1 - w) := div_nonneg (le_of_lt z15) (le_of_lt z25);nlinarith only [hw26,h1',h2',z19]
   have z87 : 26 / 27≤ (w / (1 - w)) / X1 := by
    rw [div_le_div_iff₀ (by norm_num) z60];linarith only [z86]
   have hmul : (26 / 27)*(w - X0)≤ (w / X1)*(t_pos - t_neg) := by
    have h1 := mul_le_mul_of_nonneg_left htd (div_nonneg (le_of_lt z15) (le_of_lt z60));have hrew : (w / X1)*((w - X0) / (1 - w))=((w / (1 - w)) / X1)*(w - X0) := by ring
    have h2 := mul_le_mul_of_nonneg_right z87 (show 0≤ w - X0 by linarith only [hw26,z19])
    linarith only [h1,hrew,h2]
   linarith only [z82,ha_u,z45,z84,z85,z81,hmul,hw26,z19]
 have hb9 : 9≤ d - m := by omega
 have z88 : w< 26*X0 := lt_of_not_ge (fun h => hbig (Or.inr h));have hb9r : (9 : ℝ)≤ b := by dsimp only [b];exact_mod_cast hb9
 have z89 : w≤ 1 / 9 := by dsimp only [w];rw [div_le_div_iff₀ z2 (by norm_num)];linarith only [hb9r]
 have z90 := z44.2.2 hb9;have z91 : (Mlin+Mc)*dm1 / (b*b1*b2)≤ 32 / 10 := by
  have z92 : w / (X0+w*(1 - X0))≤ 1024 / 1023 := by
   rw [div_le_div_iff₀ (add_pos z19 (mul_pos z15 z59)) (by norm_num)];nlinarith only [z19,hX0_le,z15]
  have h1 := div_le_div₀ (by norm_num) z92 (by norm_num) (show (8 / 9 : ℝ)≤ 1 - w by linarith only [z89])
  linarith only [z90,z92,h1]
 have z93 : 1≤ 1 / (XW+((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ)*(1 - XW) - p) := by
  rw [z56];have hpos : 0< XW+(1 - 2*w) / (1 - w)*(1 - XW) - p := by
   have : 0≤ (1 - 2*w) / (1 - w)*(1 - XW) := mul_nonneg (div_nonneg (by linarith only [z89]) (le_of_lt z25)) (by linarith only [z49]);linarith only [z18,z48,this]
  rw [le_div_iff₀ hpos];have h1 : (1 - 2*w) / (1 - w)≤ 1 := (div_le_one z25).mpr (by linarith only [z15]);nlinarith only [h1,z49,z17]
 have run : ∀ (rL rR : ℝ) (a2 b3 c5 : ℕ) (S2_c cK M2_c wx1_lo Q_Ahi Q_Alo delta : ℝ),(0≤ rL∧rL< rR∧rR≤ 26∧(rR≤ 1∨1≤ rL)∧(rR≤ 10 / 9∨10 / 9≤ rL))→ (rL*X0≤ w∧w≤ rR*X0)→ (let wm := rR / 1024;let cP := 1+rR*(2 - wm) / (2*(1 - wm));let Qmin := 1 - 1 / 1024 - wm / 2
  let cL1 := cP+rR / (1 - wm);let L2min := ((1 - 2*wm) / (1 - wm))*Qmin
  let log_c := (a2 : ℝ)*(6931 / 10000)+(b3 : ℝ)*(1098 / 1000)+(c5 : ℝ)*(1609 / 1000)
  let pen1 := cP / (cP+rL*Qmin);let pen2 := min (1 / (4*Qmin ^ 2)) ((rR / (1 - wm)) / (4*(199 / 200)*Qmin))
  let wx1_u := rR / (1+(1023 / 1024)*rR);let K_a := (205 / 100)*M2_c
  let xwx1_cap := if rR≤ 1 then (1005 / 1000 : ℝ) else 1
  let c_z := wx1_lo+(1 - (xwx1_cap - 975 / 1000)*min 1 rR)*cK
  let Ahi_y := K_a+(6 - (14 / 3)*c_z)+201 / 1000;let Alo_y := K_a+4 / 3+201 / 1000
  (2 : ℝ) ^ a2*(3 : ℝ) ^ b3*(5 : ℝ) ^ c5≤ L2min / (cL1 / 1024)∧0≤ S2_c∧S2_c≤ log_c - pen1 - pen2∧0< cK∧cK≤ (1 - 3*wm) / cL1∧0≤ M2_c∧2 / 100+wx1_u+(101 / 100)*(1+wx1_u / (1 - wm))≤ M2_c∧0≤ wx1_lo∧wx1_lo≤ rL / (1+rL / (1 - wm))∧c_z≤ 1∧0≤ delta∧(rL< 10 / 9→ wm / (1 - wm)≤ delta)∧(10 / 9≤ rL→ delta=0)∧((Ahi_y≤ 66 / 10∧(Ahi_y+66 / 10) ^ 2≤ 4*(66 / 10)*(Q_Ahi*(1023 / 1024)))∨(66 / 10≤ Ahi_y∧Ahi_y≤ Q_Ahi*(1023 / 1024)))∧((Alo_y≤ 66 / 10∧(Alo_y+66 / 10) ^ 2≤ 4*(66 / 10)*(Q_Alo*(1023 / 1024)))∨(66 / 10≤ Alo_y∧Alo_y≤ Q_Alo*(1023 / 1024)))∧145 / 10000+(205 / 1000)*wm≤ (49 / 1000)*(wx1_lo+(99 / 100)*cK / (1+rR / (1 - wm)))∧145 / 10000+(205 / 1000)*wm≤ (24 / 1000)*(wx1_lo+(95 / 100)*cK))→ (∀ r u : ℝ,(r=rL∨r=rR)→ (u=0∨u=min 1 r) →
   let wm := rR / 1024;let K_a := (205 / 100)*M2_c;let xwx1_cap := if rR≤ 1 then (1005 / 1000 : ℝ) else 1
   let c_z := wx1_lo+(1 - (xwx1_cap - 975 / 1000)*min 1 rR)*cK
   let base_E := 1+(975 / 1000)*(1 - wm)*S2_c
   let T1n_b := (102 / 100)*(1 - rL)
   let E_b2 := 1+(1023 / 1024)*(1 - wm)*S2_c*(1 - T1n_b / 1024) - T1n_b
   let xwx1_b := rR*(1 - rL) / ((1+rL*(1023 / 1024))*(1 - wm))
   (K_a*u+Q_Ahi*(1 - u)+(205 / 1000)*r≤ (1+(975 / 1000)*r - xwx1_cap*u)*base_E+c_z*((9 / 10)*r - (1+delta)))∧(rL< 10 / 9→ K_a*u+Q_Alo*(1 - u)+(1+delta - (9 / 10)*r)+(205 / 1000)*r≤ (1+(975 / 1000)*r - xwx1_cap*u)*base_E)∧(rR≤ 1→ K_a*u+Q_Alo*(1 - u)+(1+delta - (9 / 10)*r)+(205 / 1000)*r≤ (1+(1023 / 1024)*r - (1005 / 1000)*u)*E_b2 - xwx1_b))→ (205 / 100)*(p+(1 - p)*y)*((Mlin+Mc)*dm1 / (b*b1*b2))+((r0 : ℝ) - H0)*max 0 (μW - μ0) / (xVDef d m θ0 - 1) / (A0*b)+(1+y / 5)*(XW*(1 - P1) / p)≤ 1 - bom4 := by
  intro rL rR a2 b3 c5 S2_c cK M2_c wx1_lo Q_Ahi Q_Alo delta ⟨hrL_nn,hrL_lt,hrR_le26,hr1,hr109⟩ ⟨hwL,hwR⟩ hc hv
  rcases hc with ⟨hlog_rat,z78,hS2_def,hcK_pos,hcK_def,hM2_nn_c,hM2_def,hwx1lo_nn,hwx1lo_def,hcz_le1,hdelta_nn,hdelta_def,hdelta_0,hQAhi_ok,hQAlo_ok,hA0_ok,hA1_ok⟩
  have z94 := small_X0_band_S2 b1N (by dsimp only [b1N];omega) z19 hX0_le z48 z49 z15 z17 z18 z20
   z55 z56 (by nlinarith only [z57,z53,z15]) hrL_nn hrL_lt hrR_le26 hr1 hwL hwR hlog_rat z78 hS2_def hcK_def
  dsimp only at z94;have z95 : (Mlin+Mc)*dm1 / (b*b1*b2)≤ M2_c := by
   have z96 : w / (X0+w*(1 - X0))≤ rR / (1+(1023 / 1024)*rR) := by
    rw [div_le_div_iff₀ (add_pos z19 (mul_pos z15 z59)) (by linarith only [hrL_nn,hrL_lt])];have hrw : (1023 / 1024 : ℝ)*(rR*w)≤ rR*w*(1 - X0) := by
     have := mul_le_mul_of_nonneg_left (show (1023 / 1024 : ℝ)≤ 1 - X0 by linarith only [hX0_le])
      (mul_nonneg (show (0 : ℝ)≤ rR by linarith only [hrL_nn,hrL_lt]) (le_of_lt z15))
     linarith only [this,show rR*w*(1023 / 1024)=(1023 / 1024)*(rR*w) by ring]
    linarith only [hwR,hrw,show rR*(X0+w*(1 - X0))=rR*X0+rR*w*(1 - X0) by ring,show w*(1+(1023 / 1024)*rR)=w+(1023 / 1024)*(rR*w) by ring]
   have h1wm : 0< 1 - rR / 1024 := by linarith only [hrR_le26]
   have hwm : w≤ rR / 1024 := by nlinarith only [hwR,hX0_le,hrL_nn,hrL_lt]
   have h1 := div_le_div₀ (div_nonneg (by linarith only [hrL_nn,hrL_lt]) (by linarith only [hrL_nn,hrL_lt])) z96 h1wm (show 1 - rR / 1024≤ 1 - w by linarith only [hwm])
   linarith only [z90,z96,h1,hM2_def]
  rcases le_or_gt t_neg t_pos with z71 | htn_gt
  · have hE := cand_xw_shifted_bound d m θ0 θW hb5 hθ0W hθW_le1 hx0_gt1 _ (z64.1 z71)
    dsimp only at hE;rw [← z63] at hE;have hE' : XW*(1 - P1) / p≤ XW / X1 - XW*(1 - p / X1)*(1 / (XW+((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ)*(1 - XW) - p)+(1+p*(1 / (XW+((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ)*(1 - XW) - p)))*((t_pos - t_neg)*((1 - 3*w) / (((X1 - p+XW) / 2+1 / ↑b1N*((1 - X0+(1 - XW)) / 2))*((X1 - p+XW) / 2+↑(b1N - 1) / ↑b1N*((1 - X0+(1 - XW)) / 2))))+t_neg*(1 - w)*∑ k ∈ Finset.Ico 1 (b1N - 1),↑k / ↑b1N*(1 / ↑b1N) / ((X1 - p+XW) / 2+↑k / ↑b1N*((1 - X0+(1 - XW)) / 2)) ^ 2)) := by
     dsimp only [X1,X0,XW,p,w,t_pos,t_neg,b1N,dm1,b];rw [show ((1 : ℕ) : ℝ)=1 from Nat.cast_one] at hE;exact hE
    exact small_X0_band_A z19 hX0_le z48 z15 z17 z18 z20 z12 z33 z38 z39
     z42 z40 z41 z57 z58 rfl z52 z71 z54 z94.1 z94.2.1 z94.2.2 z93
     z66 z95 z91 z45 hE' hrL_nn hrL_lt hrR_le26 hr1 hr109 hwL hwR z78 hcK_pos hM2_nn_c
     hwx1lo_nn hwx1lo_def hcz_le1 hdelta_nn hdelta_def hdelta_0 hQAhi_ok hQAlo_ok hA0_ok hA1_ok
     (fun r u hr hu => ⟨(hv r u hr hu).1,(hv r u hr hu).2.1⟩)
  · have z97 : ∀ hpT : p*((1 - 3*w)*(t_neg - t_pos) / ((X1 - p)*(X0+((1 - 2*w) / (1 - w))*(1 - X0) - p)))≤ 1,XW*(1 - P1) / p≤ XW / X1 - XW*(1 - p / X1)*(1 / (XW+((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ)*(1 - XW) - p)+(1+p*(1 / (XW+((b1N - 1 : ℕ) : ℝ) / (b1N : ℝ)*(1 - XW) - p)))*((t_neg*(1 - w)*∑ k ∈ Finset.Ico 1 (b1N - 1),↑k / ↑b1N*(1 / ↑b1N) / ((X1 - p+XW) / 2+↑k / ↑b1N*((1 - X0+(1 - XW)) / 2)) ^ 2)*(1 - p*((1 - 3*w)*(t_neg - t_pos) / ((X1 - p)*(X0+((1 - 2*w) / (1 - w))*(1 - X0) - p)))) - (1 - 3*w)*(t_neg - t_pos) / ((X1 - p)*(X0+((1 - 2*w) / (1 - w))*(1 - X0) - p)))) := by
     intro hpT;have hpT' : p*((1 - 3*w)*(t_neg - t_pos) / ((X0+((1 : ℕ) : ℝ) / ↑b1N*(1 - X0) - p)*(X0+↑(b1N - 1) / ↑b1N*(1 - X0) - p)))≤ 1 := by
      rw [← z56] at hpT;dsimp only [X1] at hpT;rwa [show ((1 : ℕ) : ℝ)=1 from Nat.cast_one]
     have hE := cand_xw_shifted_bound d m θ0 θW hb5 hθ0W hθW_le1 hx0_gt1 _ (z64.2.1 htn_gt hpT');dsimp only at hE;rw [← z63] at hE;rw [← z56];dsimp only [X1,X0,XW,p,w,t_pos,t_neg,b1N,dm1,b];rw [show ((1 : ℕ) : ℝ)=1 from Nat.cast_one] at hE;exact hE
    exact small_X0_band_B z19 hX0_le z48 z15 z89 z17 z18 z20 z12 z33 z38
     z41 z57 z58 rfl rfl z53 htn_gt z54 z94.2.2 z93
     z66 z95 z45 z97 hrL_nn hrL_lt hr1 hwL hwR z78 hM2_nn_c hdelta_nn hdelta_def hQAlo_ok
     (fun hr1' r u hr hu => (hv r u hr hu).2.2 hr1')
 by_cases h1 : w≤ (3 / 25)*X0
 · exact run 0 (3/25) 1 4 1 (5663/1000) (403/500) (623/500) 0 (5109/1000) (1083/250) (1/1000) (by norm_num) ⟨by linarith only [z15],h1⟩ (by norm_num) (by intro r u hr hu;rcases hr with rfl | rfl <;> rcases hu with rfl | rfl <;> norm_num)
 by_cases h2 : w≤ (1 / 4)*X0
 · exact run (3/25) (1/4) 0 3 2 (692/125) (333/500) (1433/1000) (107/1000) (2801/500) (4649/1000) (1/1000) (by norm_num) ⟨le_of_not_ge h1,h2⟩ (by norm_num) (by intro r u hr hu;rcases hr with rfl | rfl <;> rcases hu with rfl | rfl <;> norm_num)
 by_cases h3 : w≤ (7 / 20)*X0
 · exact run (1/4) (7/20) 3 1 2 (5463/1000) (587/1000) (194/125) (199/1000) (5777/1000) (607/125) (1/1000) (by norm_num) ⟨le_of_not_ge h2,h3⟩ (by norm_num) (by intro r u hr hu;rcases hr with rfl | rfl <;> rcases hu with rfl | rfl <;> norm_num)
 by_cases h4 : w≤ (9 / 20)*X0
 · exact run (7/20) (9/20) 9 0 0 (2659/500) (21/40) (331/200) (259/1000) (599/100) (5039/1000) (1/1000) (by norm_num) ⟨le_of_not_ge h3,h4⟩ (by norm_num) (by intro r u hr hu;rcases hr with rfl | rfl <;> rcases hu with rfl | rfl <;> norm_num)
 by_cases h5 : w≤ (11 / 20)*X0
 · exact run (9/20) (11/20) 1 5 0 (5269/1000) (19/40) (218/125) (31/100) (1541/250) (5199/1000) (1/1000) (by norm_num) ⟨le_of_not_ge h4,h5⟩ (by norm_num) (by intro r u hr hu;rcases hr with rfl | rfl <;> rcases hu with rfl | rfl <;> norm_num)
 by_cases h6 : w≤ (13 / 20)*X0
 · exact run (11/20) (13/20) 4 3 0 (644/125) (433/1000) (1823/1000) (177/500) (1263/200) (668/125) (1/1000) (by norm_num) ⟨le_of_not_ge h5,h6⟩ (by norm_num) (by intro r u hr hu;rcases hr with rfl | rfl <;> rcases hu with rfl | rfl <;> norm_num)
 by_cases h7 : w≤ (17 / 20)*X0
 · exact run (13/20) (17/20) 0 1 3 (497/100) (369/1000) (391/200) (393/1000) (838/125) (559/100) (1/1000) (by norm_num) ⟨le_of_not_ge h6,h7⟩ (by norm_num) (by intro r u hr hu;rcases hr with rfl | rfl <;> rcases hu with rfl | rfl <;> norm_num)
 by_cases h8 : w≤ 1*X0
 · exact run (17/20) 1 2 4 0 (193/40) (83/250) (509/250) (459/1000) (6737/1000) (718/125) (1/1000) (by norm_num) ⟨le_of_not_ge h7,h8⟩ (by norm_num) (by intro r u hr hu;rcases hr with rfl | rfl <;> rcases hu with rfl | rfl <;> norm_num)
 by_cases h9 : w≤ (10 / 9)*X0
 · exact run 1 (10/9) 2 1 2 (1193/250) (309/1000) (209/100) (499/1000) (3379/500) (731/125) (2/1000) (by norm_num) ⟨le_of_not_ge h8,h9⟩ (by norm_num) (by intro r u hr hu;rcases hr with rfl | rfl <;> rcases hu with rfl | rfl <;> norm_num)
 by_cases h10 : w≤ (3 / 2)*X0
 · exact run (10/9) (3/2) 1 0 3 (572/125) (31/125) (1119/500) (21/40) (3609/500) (6137/1000) 0 (by norm_num) ⟨le_of_not_ge h9,h10⟩ (by norm_num) (by intro r u hr hu;rcases hr with rfl | rfl <;> rcases hu with rfl | rfl <;> norm_num)
 by_cases h11 : w≤ (5 / 2)*X0
 · exact run (3/2) (5/2) 1 4 0 (4133/1000) (33/200) (2469/1000) (599/1000) (1931/250) (6603/1000) 0 (by norm_num) ⟨le_of_not_ge h10,h11⟩ (by norm_num) (by intro r u hr hu;rcases hr with rfl | rfl <;> rcases hu with rfl | rfl <;> norm_num)
 by_cases h12 : w≤ 5*X0
 · exact run (5/2) 5 1 2 1 (3539/1000) (89/1000) (2711/1000) (711/1000) (2011/250) (7099/1000) 0 (by norm_num) ⟨le_of_not_ge h11,h12⟩ (by norm_num) (by intro r u hr hu;rcases hr with rfl | rfl <;> rcases hu with rfl | rfl <;> norm_num)
 by_cases h13 : w≤ 12*X0
 · exact run 5 12 2 2 0 (651/250) (19/500) (2899/1000) (33/40) (8129/1000) (1497/200) 0 (by norm_num) ⟨le_of_not_ge h12,h13⟩ (by norm_num) (by intro r u hr hu;rcases hr with rfl | rfl <;> rcases hu with rfl | rfl <;> norm_num)
 · exact run 12 26 1 2 0 (967/500) (17/1000) (2993/1000) (901/1000) (8063/1000) (3839/500) 0 (by norm_num) ⟨le_of_not_ge h13,le_of_lt z88⟩ (by norm_num) (by intro r u hr hu;rcases hr with rfl | rfl <;> rcases hu with rfl | rfl <;> norm_num)

lemma H4_small_X0 (d m r1 r0 e : ℕ)
 (hd : 8≤ d) (hm : 1≤ m) (hmd : m+3≤ d) (hr1 : d - m< r1) (hr0 : 1≤ r0) (he : 1≤ e)
 (hr1e : r1+e≤ (d - 1)*(d - m))
 (hH4 : 5*(r0 : ℝ)≤ (5+((r1 : ℝ) - ↑(d - m)) / (↑(d - 2)*↑(d - m)))*(e : ℝ))
 (hX0_le : xVDef d m (thDef d m r1 r0 e) / ↑(d - 1)≤ 1 / 1024) :
 ∃ α : ℝ,ValidAlpha d m r1 r0 e α∧H4Primal d m r1 r0 e α := by
 have z0 : xVDef d m (thDef d m r1 r0 e) / ↑(d - 1)≤ 1 / 256 := le_trans hX0_le (by norm_num);obtain ⟨α,hval,hα_le⟩ := H4_small_X0_alpha d m r1 r0 e hd hm hmd hr1 hr0 he hr1e hH4 z0;refine ⟨α,hval,?_⟩;unfold H4Primal;intro c ⟨hc_b,hc_dm1,hc_e⟩;set b : ℝ := ↑(d - m);set b1 : ℝ := ↑(d - m - 1);set b2 : ℝ := ↑(d - m - 2);set D : ℝ := ↑(d - 2);set dm1 : ℝ := ↑(d - 1);set p : ℝ := 1 / dm1;set y : ℝ := ((r1 : ℝ) - b) / (D*b);set A0 : ℝ := 5*(r0 : ℝ) / (5+y);set H0 : ℝ := srHDef d m r1 r0 e;set θ0 := thDef d m r1 r0 e;set θW := thDef d m (r1+c) (r0+d - 2 - c) (e - c);set μ0 := b*xVDef d m θ0;set μW := b*xVDef d m θW;set x1 := xVDef d (m+1) θ0;set B1 := ∑ j ∈ Finset.Ico (m+1) (d - 1),↑(d - 1 - j) / (xVDef d j θ0*(xVDef d j θ0 - 1));set P1 := ∏ j ∈ Finset.Ico (m+1) (d - 1),xVDef d j (max θ0 θW)*(xVDef d j θ0 - 1) / (xVDef d j θ0*(xVDef d j (max θ0 θW) - 1));set Mlin := max 0 (max μ0 μW - ↑(d - (m+1))*x1 - 1)*B1+(↑(d - (m+1)) : ℝ)*↑(d - 1 - (m+1)) / x1;set Mc := ↑(d - (m+1))*xVDef d (m+2) θ0*∑ j ∈ Finset.Ico (m+2) (d - 1),↑(d - 1 - j) / (xVDef d j θ0*(xVDef d j θ0 - 1));have z1 := H4_base_facts d m r1 r0 e hd hm hmd hr1 hr0 he hr1e hH4;dsimp only at z1
 rcases z1 with ⟨hH0_eq,_,hx0_eq,_,_,hH0_nn,_,hA0_le_e,_,hx0_gt1,_,hθ0_le1,_⟩
 have hb3 : (3 : ℝ)≤ b := by dsimp only [b];exact_mod_cast (show 3≤ d - m by omega)
 have z2 : 0< b := by linarith only [hb3]
 have z3' : (↑(d - (m+1)) : ℝ)=b1 := by dsimp only [b1];exact_mod_cast (show d - (m+1)=d - m - 1 by omega)
 have z4' : (↑(d - 1 - (m+1)) : ℝ)=b2 := by dsimp only [b2];exact_mod_cast (show d - 1 - (m+1)=d - m - 2 by omega)
 have z5 : 0< b1 := by dsimp only [b1];exact Nat.cast_pos.mpr (by omega)
 have z6 : 0< b2 := by dsimp only [b2];exact Nat.cast_pos.mpr (by omega)
 have z7 : 0< D := Nat.cast_pos.mpr (by omega);have z8 : dm1=D+1 := by dsimp only [dm1,D];rw [show d - 1=d - 2+1 by omega,Nat.cast_add,Nat.cast_one]
 have z9 : 0< dm1 := by linarith only [z7,z8]
 have z10 : (0 : ℝ)< (r0 : ℝ) := Nat.cast_pos.mpr (by omega);have z11 : (0 : ℝ)< (e : ℝ) := Nat.cast_pos.mpr (by omega);have z12 : 0< y := by
  dsimp only [y];have : b< (r1 : ℝ) := by dsimp only [b];exact_mod_cast hr1
  exact div_pos (by linarith only [this]) (mul_pos z7 z2)
 have z13 : 0< A0 := by dsimp only [A0];positivity
 have z14 : Mlin=max 0 (max μ0 μW - b1*x1 - 1)*B1+(b1*b2) / x1 := by dsimp only [Mlin];rw [z3',z4']
 have z15 : Mc=b1*xVDef d (m+2) θ0*∑ j ∈ Finset.Ico (m+2) (d - 1),↑(d - 1 - j) / (xVDef d j θ0*(xVDef d j θ0 - 1)) := by
  dsimp only [Mc];rw [z3']
 have z16 : ∀ j,m≤ j→ j≤ d - 1→ xVDef d m θ0≤ xVDef d j θ0 := fun j hmj _ => by
  unfold xVDef;have h1 : (m : ℝ)≤ (j : ℝ) := Nat.cast_le.mpr hmj;nlinarith only [h1,hθ0_le1]
 have z17 : 1< x1 := lt_of_lt_of_le hx0_gt1 (z16 (m+1) (by omega) (by omega));have z18 : 0≤ Mc := by
  rw [z15];have z19 : 1< xVDef d (m+2) θ0 := lt_of_lt_of_le hx0_gt1 (z16 (m+2) (by omega) (by omega));exact mul_nonneg (mul_nonneg (le_of_lt z5) (by linarith only [z19]))
   (Finset.sum_nonneg fun j hj => by
    simp only [Finset.mem_Ico] at hj
    have hxj := lt_of_lt_of_le hx0_gt1 (z16 j (by omega) (by omega))
    exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith only [hxj]) (by linarith only [hxj])))
 have z20 : Mlin+(1 - 1 / x1)*Mc≤ Mlin+Mc := by
  have : 0≤ (1 / x1)*Mc := by positivity
  linarith only [this,show (1 - 1 / x1)*Mc=Mc - (1 / x1)*Mc by ring]
 suffices hmain : α*(Mlin+Mc)≤ H0*b - ((r0 : ℝ) - H0)*max 0 (μW - μ0) / (xVDef d m θ0 - 1) - (r0 : ℝ)*max μ0 μW*(1 - P1) by
  exact ⟨le_trans (mul_le_mul_of_nonneg_left z20 hval.1) hmain,by linarith only [hmain,hH0_nn]⟩
 have z21 : 0< A0*b := mul_pos z13 z2;have z22 : 0≤ (Mlin+Mc)*dm1 / (b*b1*b2) := by
  rw [z14];have z23 := B1_nonneg d m θ0 hθ0_le1 hx0_gt1;positivity
 have hα_mul : α*(Mlin+Mc) / (A0*b)≤ (205 / 100)*(p+(1 - p)*y)*((Mlin+Mc)*dm1 / (b*b1*b2)) := by
  have heq : α*(Mlin+Mc) / (A0*b)=(α*(b1*b2) / (A0*dm1))*((Mlin+Mc)*dm1 / (b*b1*b2)) := by
   field_simp [ne_of_gt z13,ne_of_gt z2,ne_of_gt z5,ne_of_gt z6,ne_of_gt z9]
  rw [heq];exact mul_le_mul_of_nonneg_right hα_le z22
 suffices hnorm : (205 / 100)*(p+(1 - p)*y)*((Mlin+Mc)*dm1 / (b*b1*b2))+((r0 : ℝ) - H0)*max 0 (μW - μ0) / (xVDef d m θ0 - 1) / (A0*b)+(r0 : ℝ) / A0*(max μ0 μW*(1 - P1) / b)≤ H0 / A0 by
  have htot : α*(Mlin+Mc) / (A0*b)+((r0 : ℝ) - H0)*max 0 (μW - μ0) / (xVDef d m θ0 - 1) / (A0*b)+(r0 : ℝ) / A0*(max μ0 μW*(1 - P1) / b)≤ H0 / A0 := by linarith only [hα_mul,hnorm]
  have hmul := mul_le_mul_of_nonneg_right htot (le_of_lt z21);have hlhs : (α*(Mlin+Mc) / (A0*b)+((r0 : ℝ) - H0)*max 0 (μW - μ0) / (xVDef d m θ0 - 1) / (A0*b)+(r0 : ℝ) / A0*(max μ0 μW*(1 - P1) / b))*(A0*b)=α*(Mlin+Mc)+((r0 : ℝ) - H0)*max 0 (μW - μ0) / (xVDef d m θ0 - 1)+(r0 : ℝ)*max μ0 μW*(1 - P1) := by
   field_simp [ne_of_gt z13,ne_of_gt z2]
  have hrhs : (H0 / A0)*(A0*b)=H0*b := by field_simp [ne_of_gt z13]
  linarith only [hmul,hlhs,hrhs]
 have z24 : y< 1 / 256 := by
  have h1 : y< xVDef d m θ0 / dm1 := by
   rw [hx0_eq,div_div];dsimp only [y];rw [div_lt_div_iff₀ (mul_pos z7 z2) (mul_pos z2 z9)];have z25 : (r1 : ℝ)+1≤ dm1*b := by dsimp only [dm1,b];exact_mod_cast (show r1+1≤ (d - 1)*(d - m) by omega)
   have h2 : ((r1 : ℝ) - b)*dm1< ((r1 : ℝ)+srHDef d m r1 r0 e)*D := by nlinarith only [z25,z8,hH0_nn,z2,z7]
   nlinarith only [h2,z2]
  exact lt_of_lt_of_le h1 z0
 have z26 : p+(1 - p)*y≤ 1 / 256 := by
  have z27 : xVDef d m θ0 - 1=D*(y+H0 / (D*b)) := by
   have z28 : (↑(d - m) : ℝ) ≠ 0 := ne_of_gt z2;have z29 : (↑(d - 2) : ℝ) ≠ 0 := ne_of_gt z7;rw [hx0_eq];dsimp only [y,H0,b,D];field_simp [z28,z29];ring
  have h1p : 1 - p=D / dm1 := by dsimp only [p];field_simp [ne_of_gt z9];linarith only [z8]
  have heq : xVDef d m θ0 / dm1 - (p+(1 - p)*y)=(H0 / (D*b))*(D / dm1) := by
   rw [h1p,show xVDef d m θ0=1+D*(y+H0 / (D*b)) by linarith only [z27]];dsimp only [p]
   field_simp [ne_of_gt z7,ne_of_gt z2,ne_of_gt z9];ring
  have hnn : 0≤ (H0 / (D*b))*(D / dm1) := by positivity
  linarith only [heq,hnn,z0]
 have z30 : 0≤ p+(1 - p)*y := by
  have h1p : 0< 1 - p := by dsimp only [p];rw [sub_pos,div_lt_one z9];linarith only [z8,z7]
  positivity
 have z31 : 125 / 128≤ H0 / A0 := by
  dsimp only [H0];rw [hH0_eq];unfold srHY;dsimp only;rw [min_eq_left hA0_le_e];set v := A0 / (e : ℝ);set β0 := 16*y / (16*y+1);have hom := om4_eq z13 z11;have hR : srR A0 (e : ℝ) / A0=1 - om4_v v := by
   have : (A0 - srR A0 (e : ℝ)) / A0=1 - srR A0 (e : ℝ) / A0 := by field_simp [ne_of_gt z13]
   linarith only [hom,this]
  have hrew : ((1 - β0)*A0+β0*srR A0 (e : ℝ)) / A0=1 - β0*om4_v v := by
   have : srR A0 (e : ℝ)=A0*(1 - om4_v v) := by linarith only [(div_eq_iff (ne_of_gt z13)).mp hR]
   rw [this];field_simp [ne_of_gt z13];ring
  change ((1 - β0)*A0+β0*srR A0 (e : ℝ)) / A0 ≥ 125 / 128;rw [hrew];have z32 := om4_v_le_3_8 (div_nonneg (le_of_lt z13) (le_of_lt z11)) ((div_le_one z11).mpr hA0_le_e);have hβ_le : β0≤ 1 / 16 := by dsimp only [β0];rw [div_le_div_iff₀ (by linarith only [z12]) (by norm_num)];linarith only [z24]
  nlinarith only [show 0≤ β0 by dsimp only [β0];positivity,hβ_le,z32]
 rcases le_or_gt θW θ0 with hθW0 | hθ0W
 · have z33 : P1=1 := by
    dsimp only [P1];rw [max_eq_left hθW0];refine Finset.prod_eq_one fun j hj => by
     simp only [Finset.mem_Ico] at hj
     have hxj := lt_of_lt_of_le hx0_gt1 (z16 j (by omega) (by omega));field_simp [ne_of_gt (by linarith only [hxj] : 0< xVDef d j θ0),ne_of_gt (by linarith only [hxj] : 0< xVDef d j θ0 - 1)]
   have hμW_le : μW≤ μ0 := by
    dsimp only [μW,μ0];have hx : xVDef d m θW≤ xVDef d m θ0 := by
     unfold xVDef;have : (0 : ℝ)≤ (d : ℝ) - 1 - m := by
      have h1 : (m : ℝ)≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega);rw [Nat.cast_sub (by omega : 1≤ d)] at h1;simp only [Nat.cast_one] at h1;linarith only [h1]
     nlinarith only [hθW0,this]
    nlinarith only [hx,z2]
   rw [z33,sub_self,mul_zero,zero_div,mul_zero,max_eq_left (sub_nonpos.mpr hμW_le),mul_zero,zero_div,zero_div,add_zero,add_zero];have z34 : (Mlin+Mc)*dm1 / (b*b1*b2)≤ 21 / 5 := by
    rw [z14,z15];have z35 := H4_small_X0_M2 d m r1 r0 e c hd hm hmd hr1 hr0 he hr1e hc_b hc_dm1 hc_e hH4 z0;dsimp only at z35
    rcases le_or_gt (d - m) 4 with hb4 | hb5
    · exact z35.1 hb4
    · exact le_trans (z35.2.1 (by omega)) (by norm_num)
   nlinarith only [z26,z30,z34,z22,z31]
 · rcases le_or_gt (d - m) 4 with hb4 | hb5
   · have hb34 := H4_small_X0_b34 d m r1 r0 e c hd hm hmd hb4 hr1 hr0 he hr1e hc_b hc_dm1 hc_e hH4 z0 (le_of_lt hθ0W)
     dsimp only at hb34
     have hmax_μ : max μ0 μW=μW := max_eq_right (by
      dsimp only [μ0,μW];have hx : xVDef d m θ0≤ xVDef d m θW := by
       unfold xVDef;have : (0 : ℝ)≤ (d : ℝ) - 1 - m := by
        have h1 : (m : ℝ)≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega);rw [Nat.cast_sub (by omega : 1≤ d)] at h1;simp only [Nat.cast_one] at h1;linarith only [h1]
       nlinarith only [hθ0W,this]
      nlinarith only [hx,z2])
     rw [hmax_μ];have z36 : (Mlin+Mc)*dm1 / (b*b1*b2)≤ 21 / 5 := by
      rw [z14,z15];exact (H4_small_X0_M2 d m r1 r0 e c hd hm hmd hr1 hr0 he hr1e hc_b hc_dm1 hc_e hH4 z0).1 hb4
     have z37 := H4_small_X0_tq1 d m r1 r0 e c hd hm hmd hr1 hr0 he hr1e hc_b hc_dm1 hc_e hH4 z0;dsimp only at z37;have z38 : (r0 : ℝ) / A0=1+y / 5 := by dsimp only [A0];field_simp [ne_of_gt z10,ne_of_gt (by linarith only [z12] : 0< 5+y)]
     have z39 : 1 / b≤ 1 / 3 := by rw [div_le_div_iff₀ z2 (by norm_num)];linarith only [hb3]
     have z40 : y*(H0 / (D*b)) / (y+H0 / (D*b))≤ 1 / 256 := by
      have z41 : 0≤ H0 / (D*b) := by positivity
      have h2 : y*(H0 / (D*b)) / (y+H0 / (D*b))≤ y := (div_le_iff₀ (by linarith only [z12,z41])).mpr (by nlinarith only [z12,z41]);linarith only [h2,z24]
     rw [z38];nlinarith only [z26,z30,z36,z22,z37,z39,z40,hb34,z12,z24,z31]
   · rw [z14,z15]
     exact H4_small_X0_b5 d m r1 r0 e c hd hm (by omega) hr1 hr0 he hr1e hc_b hc_dm1 hc_e hH4 hX0_le (le_of_lt hθ0W)

end OMA.H4R1H1

theorem OMA.solution : OMA.R_mo_264127_R1_H2_R1_H4_R1.H1 := by
  intro d m r1 r0 e hd hm hmd hr1 hr0 he hr1e srH th xV y hH4 hX0
  obtain ⟨α, hval, hP⟩ := OMA.H4R1H1.H4_small_X0 d m r1 r0 e hd hm hmd hr1 hr0 he hr1e hH4 hX0
  exact ⟨α, hval.1, hval.2, hP⟩
