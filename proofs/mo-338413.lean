import OMAStatements.S_mo_338413
import Mathlib

/-! Credit: @pankajarm (question). The proof computes in the ambient `ℝ³`: the inverse exponential map is
`k(u) • (y - u • x)` with `u` the normalized form of `x` and `y`, its first two derivatives along the curve are
expanded in the frame `x, p, v`, and the curvature identity becomes a polynomial identity. The sphere and the
hyperbolic plane are treated separately with working definitions in vector notation and then matched with the
definitions of the statement. -/

open Matrix

namespace OMA.Pf_mo_338413

noncomputable def len3 (v : Fin 3 → ℝ) : ℝ := Real.sqrt (v ⬝ᵥ v)
def mink (v w : Fin 3 → ℝ) : ℝ := v 0 * w 0 + v 1 * w 1 - v 2 * w 2
noncomputable def lenMink (v : Fin 3 → ℝ) : ℝ := Real.sqrt (mink v v)
noncomputable def det3 (u v w : Fin 3 → ℝ) : ℝ := Matrix.det (Matrix.of ![u, v, w])
noncomputable def curv (ν : Fin 3 → ℝ) (nrm : (Fin 3 → ℝ) → ℝ) (c : ℝ → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  det3 ν (deriv c t) (deriv (deriv c) t) / nrm (deriv c t) ^ 3
def sphere (R : ℝ) : Set (Fin 3 → ℝ) := {v | v ⬝ᵥ v = R ^ 2}
noncomputable def sphDist (R : ℝ) (x y : Fin 3 → ℝ) : ℝ := R * Real.arccos (x ⬝ᵥ y / R ^ 2)
noncomputable def sphLog (R : ℝ) (x y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (sphDist R x y / (R * Real.sin (sphDist R x y / R))) • (y - Real.cos (sphDist R x y / R) • x)
def hypPlane (R : ℝ) : Set (Fin 3 → ℝ) := {v | mink v v = -R ^ 2 ∧ 0 < v 2}
noncomputable def hypDist (R : ℝ) (x y : Fin 3 → ℝ) : ℝ := R * Real.arcosh (-mink x y / R ^ 2)
noncomputable def hypLog (R : ℝ) (x y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (hypDist R x y / (R * Real.sinh (hypDist R x y / R))) • (y - Real.cosh (hypDist R x y / R) • x)
noncomputable def newCurv (sn cs : ℝ → ℝ) (a β κ : ℝ) : ℝ :=
  (a / sn a) * (κ + Real.sin β * (2 * Real.cos β ^ 2 / a - cs a / sn a * (1 + Real.cos β ^ 2)
      + a * Real.sin β ^ 2 / sn a ^ 2)) /
    ((Real.cos β ^ 2 + (a / sn a) ^ 2 * Real.sin β ^ 2) *
      Real.sqrt (Real.cos β ^ 2 + (a / sn a) ^ 2 * Real.sin β ^ 2))

lemma sph_algA (p v w x : Fin 3 → ℝ) (r : ℝ) (h1 : (p ⬝ᵥ p) = r) (h2 : (p ⬝ᵥ v) = 0) (h3 : (p ⬝ᵥ w) = -(v ⬝ᵥ v)) :
    (v ⬝ᵥ v) * det3 x p w + (x ⬝ᵥ v) * det3 p v w - det3 p v x * (v ⬝ᵥ w) = 0 := by
  simp only [dotProduct, mink, Fin.sum_univ_three, det3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at *
  linear_combination ((v 0)*(w 1)*(x 2) - (v 0)*(w 2)*(x 1) - (v 1)*(w 0)*(x 2) + (v 1)*(w 2)*(x 0) + (v 2)*(w 0)*(x 1) - (v 2)*(w 1)*(x 0)) * h2

lemma sph_algB (p v w x : Fin 3 → ℝ) (r : ℝ) (h1 : (p ⬝ᵥ p) = r) (h2 : (p ⬝ᵥ v) = 0) (h3 : (p ⬝ᵥ w) = -(v ⬝ᵥ v)) :
    r * det3 x v w - (x ⬝ᵥ p) * det3 p v w - (1) * det3 p v x * (v ⬝ᵥ v) = 0 := by
  simp only [dotProduct, mink, Fin.sum_univ_three, det3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at *
  linear_combination (-(v 0)*(w 1)*(x 2) + (v 0)*(w 2)*(x 1) + (v 1)*(w 0)*(x 2) - (v 1)*(w 2)*(x 0) - (v 2)*(w 0)*(x 1) + (v 2)*(w 1)*(x 0)) * h1 + ((p 0)*(w 1)*(x 2) - (p 0)*(w 2)*(x 1) - (p 1)*(w 0)*(x 2) + (p 1)*(w 2)*(x 0) + (p 2)*(w 0)*(x 1) - (p 2)*(w 1)*(x 0)) * h2 + (-(p 0)*(v 1)*(x 2) + (p 0)*(v 2)*(x 1) + (p 1)*(v 0)*(x 2) - (p 1)*(v 2)*(x 0) - (p 2)*(v 0)*(x 1) + (p 2)*(v 1)*(x 0)) * h3

lemma sph_algC (p v w x : Fin 3 → ℝ) (r : ℝ) (h1 : (p ⬝ᵥ p) = r) (h2 : (p ⬝ᵥ v) = 0) (h3 : (p ⬝ᵥ w) = -(v ⬝ᵥ v)) :
    r * (x ⬝ᵥ w) * (v ⬝ᵥ v) + (x ⬝ᵥ p) * (v ⬝ᵥ v) ^ 2 - (x ⬝ᵥ v) * (v ⬝ᵥ w) * r - det3 p v x * det3 p v w = 0 := by
  simp only [dotProduct, mink, Fin.sum_univ_three, det3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at *
  linear_combination (-(v 0)^2*(w 1)*(x 1) - (v 0)^2*(w 2)*(x 2) + (v 0)*(v 1)*(w 0)*(x 1) + (v 0)*(v 1)*(w 1)*(x 0) + (v 0)*(v 2)*(w 0)*(x 2) + (v 0)*(v 2)*(w 2)*(x 0) - (v 1)^2*(w 0)*(x 0) - (v 1)^2*(w 2)*(x 2) + (v 1)*(v 2)*(w 1)*(x 2) + (v 1)*(v 2)*(w 2)*(x 1) - (v 2)^2*(w 0)*(x 0) - (v 2)^2*(w 1)*(x 1)) * h1 + ((p 0)*(v 0)*(w 1)*(x 1) + (p 0)*(v 0)*(w 2)*(x 2) - (p 0)*(v 1)*(w 0)*(x 1) - (p 0)*(v 1)*(w 1)*(x 0) - (p 0)*(v 2)*(w 0)*(x 2) - (p 0)*(v 2)*(w 2)*(x 0) - (p 1)*(v 0)*(w 0)*(x 1) + (p 1)*(v 1)*(w 0)*(x 0) - (p 1)*(v 1)*(w 1)*(x 1) + (p 1)*(v 1)*(w 2)*(x 2) - (p 1)*(v 2)*(w 1)*(x 2) - (p 1)*(v 2)*(w 2)*(x 1) - (p 2)*(v 0)*(w 0)*(x 2) - (p 2)*(v 1)*(w 1)*(x 2) - (p 2)*(v 1)*(w 2)*(x 1) + (p 2)*(v 2)*(w 0)*(x 0) + (p 2)*(v 2)*(w 1)*(x 1) - (p 2)*(v 2)*(w 2)*(x 2) + (v 0)^3*(x 0) + (v 0)*(v 1)^2*(x 0) + (v 0)*(v 2)^2*(x 0)) * h2 + ((p 0)*(v 1)^2*(x 0) + (p 0)*(v 2)^2*(x 0) + (p 1)*(v 0)^2*(x 1) - (p 1)*(v 0)*(v 1)*(x 0) + (p 1)*(v 1)^2*(x 1) + (p 1)*(v 2)^2*(x 1) + (p 2)*(v 0)^2*(x 2) - (p 2)*(v 0)*(v 2)*(x 0) + (p 2)*(v 1)^2*(x 2) + (p 2)*(v 2)^2*(x 2)) * h3

lemma hyp_algA (p v w x : Fin 3 → ℝ) (r : ℝ) (h1 : (mink p p) = -r) (h2 : (mink p v) = 0) (h3 : (mink p w) = -(mink v v)) :
    (mink v v) * det3 x p w + (mink x v) * det3 p v w - det3 p v x * (mink v w) = 0 := by
  simp only [dotProduct, mink, Fin.sum_univ_three, det3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at *
  linear_combination ((v 0)*(w 1)*(x 2) - (v 0)*(w 2)*(x 1) - (v 1)*(w 0)*(x 2) + (v 1)*(w 2)*(x 0) + (v 2)*(w 0)*(x 1) - (v 2)*(w 1)*(x 0)) * h2

lemma hyp_algB (p v w x : Fin 3 → ℝ) (r : ℝ) (h1 : (mink p p) = -r) (h2 : (mink p v) = 0) (h3 : (mink p w) = -(mink v v)) :
    r * det3 x v w - (-(mink x p)) * det3 p v w - (-1) * det3 p v x * (mink v v) = 0 := by
  simp only [dotProduct, mink, Fin.sum_univ_three, det3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at *
  linear_combination ((v 0)*(w 1)*(x 2) - (v 0)*(w 2)*(x 1) - (v 1)*(w 0)*(x 2) + (v 1)*(w 2)*(x 0) + (v 2)*(w 0)*(x 1) - (v 2)*(w 1)*(x 0)) * h1 + (-(p 0)*(w 1)*(x 2) + (p 0)*(w 2)*(x 1) + (p 1)*(w 0)*(x 2) - (p 1)*(w 2)*(x 0) - (p 2)*(w 0)*(x 1) + (p 2)*(w 1)*(x 0)) * h2 + ((p 0)*(v 1)*(x 2) - (p 0)*(v 2)*(x 1) - (p 1)*(v 0)*(x 2) + (p 1)*(v 2)*(x 0) + (p 2)*(v 0)*(x 1) - (p 2)*(v 1)*(x 0)) * h3

lemma hyp_algC (p v w x : Fin 3 → ℝ) (r : ℝ) (h1 : (mink p p) = -r) (h2 : (mink p v) = 0) (h3 : (mink p w) = -(mink v v)) :
    r * (mink x w) * (mink v v) + (-(mink x p)) * (mink v v) ^ 2 - (mink x v) * (mink v w) * r - det3 p v x * det3 p v w = 0 := by
  simp only [dotProduct, mink, Fin.sum_univ_three, det3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at *
  linear_combination ((v 0)^2*(w 1)*(x 1) - (v 0)^2*(w 2)*(x 2) - (v 0)*(v 1)*(w 0)*(x 1) - (v 0)*(v 1)*(w 1)*(x 0) + (v 0)*(v 2)*(w 0)*(x 2) + (v 0)*(v 2)*(w 2)*(x 0) + (v 1)^2*(w 0)*(x 0) - (v 1)^2*(w 2)*(x 2) + (v 1)*(v 2)*(w 1)*(x 2) + (v 1)*(v 2)*(w 2)*(x 1) - (v 2)^2*(w 0)*(x 0) - (v 2)^2*(w 1)*(x 1)) * h1 + (-(p 0)*(v 0)*(w 1)*(x 1) + (p 0)*(v 0)*(w 2)*(x 2) + (p 0)*(v 1)*(w 0)*(x 1) + (p 0)*(v 1)*(w 1)*(x 0) - (p 0)*(v 2)*(w 0)*(x 2) - (p 0)*(v 2)*(w 2)*(x 0) + (p 1)*(v 0)*(w 0)*(x 1) - (p 1)*(v 1)*(w 0)*(x 0) + (p 1)*(v 1)*(w 1)*(x 1) + (p 1)*(v 1)*(w 2)*(x 2) - (p 1)*(v 2)*(w 1)*(x 2) - (p 1)*(v 2)*(w 2)*(x 1) - (p 2)*(v 0)*(w 0)*(x 2) - (p 2)*(v 1)*(w 1)*(x 2) - (p 2)*(v 1)*(w 2)*(x 1) + (p 2)*(v 2)*(w 0)*(x 0) + (p 2)*(v 2)*(w 1)*(x 1) + (p 2)*(v 2)*(w 2)*(x 2) - (v 0)^3*(x 0) - (v 0)*(v 1)^2*(x 0) + (v 0)*(v 2)^2*(x 0)) * h2 + (-(p 0)*(v 1)^2*(x 0) + (p 0)*(v 2)^2*(x 0) - (p 1)*(v 0)^2*(x 1) + (p 1)*(v 0)*(v 1)*(x 0) - (p 1)*(v 1)^2*(x 1) + (p 1)*(v 2)^2*(x 1) + (p 2)*(v 0)^2*(x 2) - (p 2)*(v 0)*(v 2)*(x 0) + (p 2)*(v 1)^2*(x 2) - (p 2)*(v 2)^2*(x 2)) * h3

noncomputable def kd1 (u k : ℝ) : ℝ := (u * k - 1) / (1 - u ^ 2)
noncomputable def kd2 (u k : ℝ) : ℝ :=
  ((k + u * kd1 u k) * (1 - u ^ 2) + 2 * u * (u * k - 1)) / (1 - u ^ 2) ^ 2

lemma scal_core (sg R U S K N Vw cb sb kap X1 X2 Dx Dw dxpw dxvw : ℝ) (hsg : sg ^ 2 = 1)
    (hS : S ^ 2 = sg * (1 - U ^ 2)) (hS0 : 0 < S) (hR : 0 < R) (hN : 0 < N) (hK : 0 < K)
    (hcs : sb ^ 2 + cb ^ 2 = 1) (hX1 : X1 = cb * (R * S * N)) (hDx : Dx = sb * (R ^ 2 * S * N))
    (hDw : Dw = kap * (R * N ^ 3))
    (hA : N ^ 2 * dxpw + X1 * Dw - Dx * Vw = 0)
    (hB : R ^ 2 * dxvw - R ^ 2 * U * Dw - sg * Dx * N ^ 2 = 0)
    (hC : R ^ 2 * X2 * N ^ 2 + R ^ 2 * U * N ^ 4 - X1 * Vw * R ^ 2 - Dx * Dw = 0) :
    (1 / R) * ((2 * (kd1 U K * (sg * X1 / R ^ 2)) ^ 2 - K * (kd2 U K * (sg * X1 / R ^ 2) ^ 2
      + kd1 U K * (sg * X2 / R ^ 2))) * Dx + kd1 U K * (sg * X1 / R ^ 2) * K * dxpw + K ^ 2 * dxvw)
    = N ^ 3 * K * (kap + sb * (2 * cb ^ 2 / (R * (K * S)) - U / (R * S) * (1 + cb ^ 2)
      + R * (K * S) * sb ^ 2 / (R * S) ^ 2)) := by
  have hU : 1 - U ^ 2 ≠ 0 := by
    intro h; rw [h, mul_zero] at hS; exact (pow_pos hS0 2).ne' hS
  have e1 : dxpw = (Dx * Vw - X1 * Dw) / N ^ 2 := by field_simp; linarith
  have e2 : dxvw = U * Dw + sg * Dx * N ^ 2 / R ^ 2 := by field_simp; linarith
  have e3 : X2 = (X1 * Vw * R ^ 2 + Dx * Dw - R ^ 2 * U * N ^ 4) / (R ^ 2 * N ^ 2) := by
    field_simp; linarith
  subst e1 e2 e3 hX1 hDx hDw
  unfold kd2 kd1
  field_simp
  linear_combination (K^2*N^3*R*S*U^3*cb^2*kap*sg + K^2*N^3*R*S*U^3*kap*sb^2*sg - K^2*N^3*R*S*U*cb^2*kap*sg - K^2*N^3*R*S*U*kap*sb^2*sg - K^2*N^3*S^2*cb^2*sb*sg^2 + K^2*N^3*U^2*cb^2*sb*sg^3 - K^2*N^3*U^2*sb*sg - K^2*N^3*cb^2*sb*sg^3 + K^2*N^3*sb*sg - K*N^3*R*S*U^2*cb^2*kap*sg - K*N^3*R*S*U^2*kap*sb^2*sg + K*N^3*R*S*cb^2*kap*sg + K*N^3*R*S*kap*sb^2*sg - K*N^3*S^2*U*cb^2*sb*sg^2 + K*N^3*U^3*cb^2*sb*sg^3 + K*N^3*U^3*sb*sg - K*N^3*U*cb^2*sb*sg^3 - K*N^3*U*sb*sg + 2*N^3*S^2*cb^2*sb*sg^2 - 2*N^3*U^2*cb^2*sb*sg^3 + 2*N^3*cb^2*sb*sg^3) * hS + (-K^2*N^3*R*S*U^5*kap*sg^2 + 2*K^2*N^3*R*S*U^3*kap*sg^2 - K^2*N^3*R*S*U*kap*sg^2 - K^2*N^3*U^4*sb + 2*K^2*N^3*U^2*sb - K^2*N^3*sb + K*N^3*R*S*U^4*kap*sg^2 - 2*K*N^3*R*S*U^2*kap*sg^2 + K*N^3*R*S*kap*sg^2) * hcs + (-K^2*N^3*R*S*U^5*kap + 2*K^2*N^3*R*S*U^3*kap - K^2*N^3*R*S*U*kap - K^2*N^3*U^4*cb^2*sb*sg^2 - K^2*N^3*U^4*cb^2*sb + K^2*N^3*U^4*sb + 2*K^2*N^3*U^2*cb^2*sb*sg^2 + 2*K^2*N^3*U^2*cb^2*sb - 2*K^2*N^3*U^2*sb - K^2*N^3*cb^2*sb*sg^2 - K^2*N^3*cb^2*sb + K^2*N^3*sb + K*N^3*R*S*U^4*kap - 2*K*N^3*R*S*U^2*kap + K*N^3*R*S*kap - K*N^3*U^5*cb^2*sb*sg^2 - K*N^3*U^5*cb^2*sb - K*N^3*U^5*sb + 2*K*N^3*U^3*cb^2*sb*sg^2 + 2*K*N^3*U^3*cb^2*sb + 2*K*N^3*U^3*sb - K*N^3*U*cb^2*sb*sg^2 - K*N^3*U*cb^2*sb - K*N^3*U*sb + 2*N^3*U^4*cb^2*sb*sg^2 + 2*N^3*U^4*cb^2*sb - 4*N^3*U^2*cb^2*sb*sg^2 - 4*N^3*U^2*cb^2*sb + 2*N^3*cb^2*sb*sg^2 + 2*N^3*cb^2*sb) * hsg

lemma hasDerivAt_kd1 {k : ℝ → ℝ} {y : ℝ} (hy : 1 - y ^ 2 ≠ 0) (hk : HasDerivAt k (kd1 y (k y)) y) :
    HasDerivAt (fun u => kd1 u (k u)) (kd2 y (k y)) y := by
  have h1 : HasDerivAt (fun u => u * k u - 1) (1 * k y + y * kd1 y (k y)) y :=
    ((hasDerivAt_id' y).mul hk).sub_const 1
  have h2 : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-(↑2 * y ^ (2 - 1) * 1)) y :=
    ((hasDerivAt_id' y).pow 2).const_sub 1
  have := h1.div h2 hy
  refine this.congr_deriv ?_
  unfold kd2
  field_simp
  ring

noncomputable def ks (u : ℝ) : ℝ := Real.arccos u / Real.sqrt (1 - u ^ 2)

noncomputable def kh (u : ℝ) : ℝ := Real.arcosh u / Real.sqrt (u ^ 2 - 1)

lemma hasDerivAt_ks {y : ℝ} (hy : y ∈ Set.Ioo (-1 : ℝ) 1) : HasDerivAt ks (kd1 y (ks y)) y := by
  obtain ⟨h1, h2⟩ := hy
  have hpos : 0 < 1 - y ^ 2 := by nlinarith
  have ha := Real.hasDerivAt_arccos (by linarith : y ≠ -1) (by linarith : y ≠ 1)
  have hq : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-(↑2 * y ^ (2 - 1) * 1)) y :=
    ((hasDerivAt_id' y).pow 2).const_sub 1
  have hs := hq.sqrt hpos.ne'
  have hsq : Real.sqrt (1 - y ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have := ha.div hs hsq
  refine this.congr_deriv ?_
  have e : Real.sqrt (1 - y ^ 2) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hpos.le
  rw [show kd1 y (ks y) = (y * ks y - 1) / (Real.sqrt (1 - y ^ 2)) ^ 2 by unfold kd1; rw [e]]
  unfold ks
  field_simp
  norm_num
  ring

lemma hasDerivAt_kh {y : ℝ} (hy : y ∈ Set.Ioi (1 : ℝ)) : HasDerivAt kh (kd1 y (kh y)) y := by
  have h1 : 1 < y := hy
  have hpos : 0 < y ^ 2 - 1 := by nlinarith
  have ha := Real.hasDerivAt_arcosh hy
  have hq : HasDerivAt (fun u : ℝ => u ^ 2 - 1) (↑2 * y ^ (2 - 1) * 1) y :=
    ((hasDerivAt_id' y).pow 2).sub_const 1
  have hs := hq.sqrt hpos.ne'
  have hsq : Real.sqrt (y ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have := ha.div hs hsq
  refine this.congr_deriv ?_
  have e : Real.sqrt (y ^ 2 - 1) ^ 2 = y ^ 2 - 1 := Real.sq_sqrt hpos.le
  have e' : 1 - y ^ 2 = -(Real.sqrt (y ^ 2 - 1) ^ 2) := by rw [e]; ring
  rw [show kd1 y (kh y) = (y * kh y - 1) / (-(Real.sqrt (y ^ 2 - 1)) ^ 2) by unfold kd1; rw [e]; ring_nf]
  unfold kh
  field_simp
  norm_num
  ring

lemma curve_derivs (α : ℝ → Fin 3 → ℝ) (x : Fin 3 → ℝ) (u u1 k : ℝ → ℝ) (t U2 : ℝ) (O : Set ℝ)
    (hO : IsOpen O) (htO : u t ∈ O) (hO1 : ∀ y ∈ O, 1 - y ^ 2 ≠ 0)
    (hk : ∀ y ∈ O, HasDerivAt k (kd1 y (k y)) y)
    (hu : ∀ s, HasDerivAt u (u1 s) s) (hu1 : HasDerivAt u1 U2 t)
    (hα : ∀ s, HasDerivAt α (deriv α s) s) (hα2 : HasDerivAt (deriv α) (deriv (deriv α) t) t) :
    deriv (fun s => k (u s) • (α s - u s • x)) t =
      k (u t) • (deriv α t - u1 t • x) + (kd1 (u t) (k (u t)) * u1 t) • (α t - u t • x) ∧
    deriv (deriv (fun s => k (u s) • (α s - u s • x))) t =
      k (u t) • (deriv (deriv α) t - U2 • x) + (2 * (kd1 (u t) (k (u t)) * u1 t)) • (deriv α t - u1 t • x)
        + (kd2 (u t) (k (u t)) * u1 t * u1 t + kd1 (u t) (k (u t)) * U2) • (α t - u t • x) := by
  have hF : ∀ s, u s ∈ O → HasDerivAt (fun s => k (u s) • (α s - u s • x))
      (k (u s) • (deriv α s - u1 s • x) + (kd1 (u s) (k (u s)) * u1 s) • (α s - u s • x)) s := by
    intro s hs
    have hks : HasDerivAt (fun s => k (u s)) (kd1 (u s) (k (u s)) * u1 s) s :=
      (hk _ hs).comp s (hu s)
    have hvec : HasDerivAt (fun s => α s - u s • x) (deriv α s - u1 s • x) s :=
      (hα s).sub ((hu s).smul_const x)
    exact hks.smul hvec
  have hev : ∀ᶠ s in nhds t, u s ∈ O := (hu t).continuousAt.preimage_mem_nhds (hO.mem_nhds htO)
  have hEq : deriv (fun s => k (u s) • (α s - u s • x)) =ᶠ[nhds t]
      fun s => k (u s) • (deriv α s - u1 s • x) + (kd1 (u s) (k (u s)) * u1 s) • (α s - u s • x) :=
    hev.mono fun s hs => (hF s hs).deriv
  refine ⟨(hF t htO).deriv, ?_⟩
  rw [hEq.deriv_eq]
  have hks : HasDerivAt (fun s => k (u s)) (kd1 (u t) (k (u t)) * u1 t) t := (hk _ htO).comp t (hu t)
  have hkd : HasDerivAt (fun s => kd1 (u s) (k (u s))) (kd2 (u t) (k (u t)) * u1 t) t :=
    (hasDerivAt_kd1 (hO1 _ htO) (hk _ htO)).comp t (hu t)
  have h1 : HasDerivAt (fun s => deriv α s - u1 s • x) (deriv (deriv α) t - U2 • x) t :=
    hα2.sub (hu1.smul_const x)
  have h2 : HasDerivAt (fun s => α s - u s • x) (deriv α t - u1 t • x) t :=
    (hα t).sub ((hu t).smul_const x)
  have : HasDerivAt (fun s => k (u s) • (deriv α s - u1 s • x) + (kd1 (u s) (k (u s)) * u1 s) • (α s - u s • x)) _ t :=
    (hks.smul h1).add ((hkd.mul hu1).smul h2)
  rw [this.deriv]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul]
  ring

lemma norm_core (sg R U S K N X1 cb sb A : ℝ) (hsg : sg ^ 2 = 1)
    (hS : S ^ 2 = sg * (1 - U ^ 2)) (hS0 : 0 < S) (hR : 0 < R) (hN : 0 < N)
    (hcs : sb ^ 2 + cb ^ 2 = 1) (hX1 : X1 = cb * (R * S * N))
    (hA : A = kd1 U K * (sg * X1 / R ^ 2)) :
    K ^ 2 * (N ^ 2 - 2 * (sg * X1 / R ^ 2) * X1 + (sg * X1 / R ^ 2) ^ 2 * (sg * R ^ 2))
      - 2 * K * A * U * X1 + A ^ 2 * (sg * R ^ 2) * (1 - U ^ 2)
      = N ^ 2 * (cb ^ 2 + K ^ 2 * sb ^ 2) := by
  have hU : 1 - U ^ 2 ≠ 0 := by
    intro h; rw [h, mul_zero] at hS; exact (pow_pos hS0 2).ne' hS
  subst hA hX1
  unfold kd1
  field_simp
  linear_combination (K^2*cb^2*sg^3 - 2*K^2*cb^2*sg - 2*K*U*cb^2*sg^3 + 2*K*U*cb^2*sg + cb^2*sg^3) * hS + (K^2*U^2 - K^2) * hcs + (-K^2*U^2*cb^2*sg^2 + K^2*U^2*cb^2 + K^2*cb^2*sg^2 - K^2*cb^2 + 2*K*U^3*cb^2*sg^2 - 2*K*U*cb^2*sg^2 - U^2*cb^2*sg^2 - U^2*cb^2 + cb^2*sg^2 + cb^2) * hsg

lemma hasDerivAt_dotc (c : Fin 3 → ℝ) {f : ℝ → Fin 3 → ℝ} {f' : Fin 3 → ℝ} {s : ℝ}
    (hf : HasDerivAt f f' s) : HasDerivAt (fun s => c ⬝ᵥ f s) (c ⬝ᵥ f') s := by
  have hi := hasDerivAt_pi.1 hf
  simp only [dotProduct, Fin.sum_univ_three]
  exact (((hi 0).const_mul _).add ((hi 1).const_mul _)).add ((hi 2).const_mul _)

lemma hasDerivAt_minkc (c : Fin 3 → ℝ) {f : ℝ → Fin 3 → ℝ} {f' : Fin 3 → ℝ} {s : ℝ}
    (hf : HasDerivAt f f' s) : HasDerivAt (fun s => mink c (f s)) (mink c f') s := by
  have hi := hasDerivAt_pi.1 hf
  simp only [mink]
  exact (((hi 0).const_mul _).add ((hi 1).const_mul _)).sub ((hi 2).const_mul _)

lemma hasDerivAt_dot2 {f g : ℝ → Fin 3 → ℝ} {f' g' : Fin 3 → ℝ} {s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun s => f s ⬝ᵥ g s) (f' ⬝ᵥ g s + f s ⬝ᵥ g') s := by
  have hi := hasDerivAt_pi.1 hf
  have hj := hasDerivAt_pi.1 hg
  have := ((((hi 0).mul (hj 0)).add ((hi 1).mul (hj 1))).add ((hi 2).mul (hj 2)))
  simp only [dotProduct, Fin.sum_univ_three]
  refine this.congr_deriv ?_
  ring

lemma hasDerivAt_mink2 {f g : ℝ → Fin 3 → ℝ} {f' g' : Fin 3 → ℝ} {s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun s => mink (f s) (g s)) (mink f' (g s) + mink (f s) g') s := by
  have hi := hasDerivAt_pi.1 hf
  have hj := hasDerivAt_pi.1 hg
  have := ((((hi 0).mul (hj 0)).add ((hi 1).mul (hj 1))).sub ((hi 2).mul (hj 2)))
  simp only [mink]
  refine this.congr_deriv ?_
  ring

lemma dot_tangent (α : ℝ → Fin 3 → ℝ) (c : ℝ) (hα1 : ∀ s, HasDerivAt α (deriv α s) s)
    (hα2 : ∀ s, HasDerivAt (deriv α) (deriv (deriv α) s) s) (h : ∀ s, α s ⬝ᵥ α s = c) (t : ℝ) :
    α t ⬝ᵥ deriv α t = 0 ∧ α t ⬝ᵥ deriv (deriv α) t = -(deriv α t ⬝ᵥ deriv α t) := by
  have h1 : ∀ s, α s ⬝ᵥ deriv α s = 0 := by
    intro s
    have e : (fun s => α s ⬝ᵥ α s) = fun _ => c := funext h
    have := (hasDerivAt_dot2 (hα1 s) (hα1 s)).unique (e ▸ hasDerivAt_const s c)
    rw [dotProduct_comm (deriv α s)] at this
    linarith
  refine ⟨h1 t, ?_⟩
  have e : (fun s => α s ⬝ᵥ deriv α s) = fun _ => (0 : ℝ) := funext h1
  have := (hasDerivAt_dot2 (hα1 t) (hα2 t)).unique (e ▸ hasDerivAt_const t (0 : ℝ))
  linarith

lemma mink_tangent (α : ℝ → Fin 3 → ℝ) (c : ℝ) (hα1 : ∀ s, HasDerivAt α (deriv α s) s)
    (hα2 : ∀ s, HasDerivAt (deriv α) (deriv (deriv α) s) s) (h : ∀ s, mink (α s) (α s) = c) (t : ℝ) :
    mink (α t) (deriv α t) = 0 ∧ mink (α t) (deriv (deriv α) t) = -(mink (deriv α t) (deriv α t)) := by
  have hc : ∀ a b, mink a b = mink b a := fun a b => by simp only [mink]; ring
  have h1 : ∀ s, mink (α s) (deriv α s) = 0 := by
    intro s
    have e : (fun s => mink (α s) (α s)) = fun _ => c := funext h
    have := (hasDerivAt_mink2 (hα1 s) (hα1 s)).unique (e ▸ hasDerivAt_const s c)
    rw [hc (deriv α s)] at this
    linarith
  refine ⟨h1 t, ?_⟩
  have e : (fun s => mink (α s) (deriv α s)) = fun _ => (0 : ℝ) := funext h1
  have := (hasDerivAt_mink2 (hα1 t) (hα2 t)).unique (e ▸ hasDerivAt_const t (0 : ℝ))
  linarith

lemma contdiff_derivs {α : ℝ → Fin 3 → ℝ} (hα : ContDiff ℝ 2 α) :
    (∀ s, HasDerivAt α (deriv α s) s) ∧ ∀ s, HasDerivAt (deriv α) (deriv (deriv α) s) s := by
  have h := contDiff_succ_iff_deriv.1
    (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) α by rw [one_add_one_eq_two]; exact hα)
  exact ⟨fun s => (h.1 s).hasDerivAt, fun s => ((h.2.2.differentiable one_ne_zero) s).hasDerivAt⟩

lemma dot_bound (R : ℝ) (x y : Fin 3 → ℝ) (hx : x ⬝ᵥ x = R ^ 2) (hy : y ⬝ᵥ y = R ^ 2) :
    -(R ^ 2) ≤ x ⬝ᵥ y ∧ x ⬝ᵥ y ≤ R ^ 2 := by
  simp only [dotProduct, Fin.sum_univ_three] at *
  constructor <;> nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1), sq_nonneg (x 2 - y 2),
    sq_nonneg (x 0 + y 0), sq_nonneg (x 1 + y 1), sq_nonneg (x 2 + y 2)]

lemma dot_self_pos (v : Fin 3 → ℝ) (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  simp only [dotProduct, Fin.sum_univ_three]
  by_contra h
  apply hv
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  funext i; fin_cases i <;> simp [h0, h1, h2]

lemma det_log (R K U : ℝ) (p v x : Fin 3 → ℝ) :
    det3 ((1 / R) • p) v (K • (x - U • p)) = K / R * det3 p v x := by
  simp only [det3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

lemma det_kap (R : ℝ) (p v w : Fin 3 → ℝ) :
    det3 ((1 / R) • p) v w = 1 / R * det3 p v w := by
  simp only [det3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, smul_eq_mul]
  ring

lemma det_big (R K A B U U1 U2 : ℝ) (p v w x : Fin 3 → ℝ) :
    det3 ((1 / R) • x) (K • (v - U1 • x) + A • (p - U • x))
      (K • (w - U2 • x) + (2 * A) • (v - U1 • x) + B • (p - U • x)) =
    1 / R * ((2 * A ^ 2 - K * B) * det3 p v x + A * K * det3 x p w + K ^ 2 * det3 x v w) := by
  simp only [det3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
    smul_eq_mul]
  ring

lemma newCurv_pos_aux (K cb sb : ℝ) (hK : 0 < K) (hcs : sb ^ 2 + cb ^ 2 = 1) :
    0 < cb ^ 2 + K ^ 2 * sb ^ 2 := by
  rcases lt_or_ge (cb ^ 2) (1 / 2) with h | h
  · nlinarith [sq_nonneg sb, pow_pos hK 2, mul_pos (pow_pos hK 2) (by nlinarith : (0:ℝ) < sb ^ 2)]
  · nlinarith [sq_nonneg sb, pow_pos hK 2, mul_nonneg (pow_pos hK 2).le (sq_nonneg sb)]

/-- final step shared by sphere and hyperbolic plane -/
lemma final_eq (Dt N K D kap sb cb a sn cs : ℝ) (hN : 0 < N) (hD : 0 < D)
    (hDdef : D = cb ^ 2 + (a / sn) ^ 2 * sb ^ 2)
    (hDt : Dt = N ^ 3 * (a / sn) * (kap + sb * (2 * cb ^ 2 / a - cs / sn * (1 + cb ^ 2)
      + a * sb ^ 2 / sn ^ 2))) :
    Dt / (N * Real.sqrt D) ^ 3 =
      (a / sn) * (kap + sb * (2 * cb ^ 2 / a - cs / sn * (1 + cb ^ 2) + a * sb ^ 2 / sn ^ 2)) /
        ((cb ^ 2 + (a / sn) ^ 2 * sb ^ 2) * Real.sqrt (cb ^ 2 + (a / sn) ^ 2 * sb ^ 2)) := by
  rw [← hDdef, hDt]
  have hq := Real.sqrt_pos.2 hD
  have hq2 : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
  rw [mul_pow, show Real.sqrt D ^ 3 = D * Real.sqrt D by rw [pow_succ, hq2]]
  field_simp

theorem sph_part (R : ℝ) (α : ℝ → Fin 3 → ℝ) (x : Fin 3 → ℝ) (t β : ℝ)
    (hR : 0 < R) (hα : ContDiff ℝ 2 α) (hS : ∀ s, α s ∈ sphere R) (hx : x ∈ sphere R)
    (hv : deriv α t ≠ 0)
    (hd0 : 0 < sphDist R x (α t)) (hdπ : sphDist R x (α t) < Real.pi * R)
    (hcb : Real.cos β = sphLog R (α t) x ⬝ᵥ deriv α t / (sphDist R x (α t) * len3 (deriv α t)))
    (hsb : Real.sin β = det3 ((1 / R) • α t) (deriv α t) (sphLog R (α t) x) /
        (sphDist R x (α t) * len3 (deriv α t))) :
    curv ((1 / R) • x) len3 (fun s => sphLog R x (α s)) t =
      newCurv (fun r => R * Real.sin (r / R)) (fun r => Real.cos (r / R))
        (sphDist R x (α t)) β (curv ((1 / R) • α t) len3 α t) := by
  obtain ⟨hα1, hα2⟩ := contdiff_derivs hα
  have hS' : ∀ s, α s ⬝ᵥ α s = R ^ 2 := hS
  have hxx : x ⬝ᵥ x = R ^ 2 := hx
  obtain ⟨hpv, hpw⟩ := dot_tangent α (R ^ 2) hα1 hα2 hS' t
  have hR2 : (0 : ℝ) < R ^ 2 := by positivity
  set u : ℝ → ℝ := fun s => x ⬝ᵥ α s / R ^ 2 with hudef
  set u1 : ℝ → ℝ := fun s => x ⬝ᵥ deriv α s / R ^ 2 with hu1def
  have hu : ∀ s, HasDerivAt u (u1 s) s := fun s => (hasDerivAt_dotc x (hα1 s)).div_const _
  have hu1 : HasDerivAt u1 (x ⬝ᵥ deriv (deriv α) t / R ^ 2) t :=
    (hasDerivAt_dotc x (hα2 t)).div_const _
  have hub : ∀ s, -1 ≤ u s ∧ u s ≤ 1 := by
    intro s
    obtain ⟨h1, h2⟩ := dot_bound R x (α s) hxx (hS' s)
    simp only [hudef]
    constructor
    · rw [le_div_iff₀ hR2]; linarith
    · rw [div_le_iff₀ hR2]; linarith
  have hdist : ∀ s, sphDist R x (α s) = R * Real.arccos (u s) := fun s => rfl
  have hF : (fun s => sphLog R x (α s)) = fun s => ks (u s) • (α s - u s • x) := by
    funext s
    unfold sphLog
    rw [hdist, mul_div_cancel_left₀ _ hR.ne', Real.cos_arccos (hub s).1 (hub s).2,
      Real.sin_arccos, mul_div_mul_left _ _ hR.ne']
    rfl
  have hut : u t ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [hdist] at hd0 hdπ
    have h0 : 0 < Real.arccos (u t) := pos_of_mul_pos_right hd0 hR.le
    have hπ : Real.arccos (u t) < Real.pi := by nlinarith
    constructor
    · by_contra h; push Not at h
      exact hπ.ne (Real.arccos_eq_pi.2 h)
    · by_contra h; push Not at h
      exact h0.ne' (Real.arccos_eq_zero.2 h)
  obtain ⟨hD1, hD2⟩ := curve_derivs α x u u1 ks t (x ⬝ᵥ deriv (deriv α) t / R ^ 2) (Set.Ioo (-1) 1)
    isOpen_Ioo hut (fun y hy => by obtain ⟨h1, h2⟩ := hy; nlinarith) (fun y hy => hasDerivAt_ks hy)
    hu hu1 hα1 (hα2 t)
  unfold curv newCurv
  rw [hF, hD1, hD2]
  -- names
  set p := α t with hp
  set v := deriv α t with hv'
  set w := deriv (deriv α) t with hw
  set U := u t with hU
  have hUt := hut
  obtain ⟨hU1, hU2⟩ := hut
  set θ := Real.arccos U with hθ
  set S := Real.sqrt (1 - U ^ 2) with hSdef
  have hS0 : 0 < S := Real.sqrt_pos.2 (by nlinarith)
  have hS2 : S ^ 2 = 1 * (1 - U ^ 2) := by rw [one_mul]; exact Real.sq_sqrt (by nlinarith)
  have hθ0 : 0 < θ := Real.arccos_pos.2 hU2
  set K := ks U with hK
  have hKθ : K = θ / S := rfl
  have hK0 : 0 < K := div_pos hθ0 hS0
  set N := len3 v with hN
  have hvv : 0 < v ⬝ᵥ v := dot_self_pos v hv
  have hN0 : 0 < N := Real.sqrt_pos.2 hvv
  have hN2 : N ^ 2 = v ⬝ᵥ v := Real.sq_sqrt hvv.le
  have hxp : x ⬝ᵥ p = R ^ 2 * U := by
    show x ⬝ᵥ α t = R ^ 2 * (x ⬝ᵥ α t / R ^ 2); field_simp
  have hd : sphDist R x p = R * θ := hdist t
  have hd' : sphDist R p x = R * θ := by
    unfold sphDist; rw [dotProduct_comm]
  have hlog : sphLog R p x = K • (x - U • p) := by
    unfold sphLog
    rw [hd', mul_div_cancel_left₀ _ hR.ne', Real.cos_arccos hU1.le hU2.le, Real.sin_arccos,
      mul_div_mul_left _ _ hR.ne']
    rfl
  have hsinθ : Real.sin θ = S := Real.sin_arccos U
  have hcosθ : Real.cos θ = U := Real.cos_arccos hU1.le hU2.le
  have hθK : θ = K * S := by rw [hKθ]; field_simp
  have hu1t : u1 t = x ⬝ᵥ v / R ^ 2 := rfl
  have hpp : p ⬝ᵥ p = R ^ 2 := hS' t
  rw [hu1t, hd]
  simp only []
  rw [mul_div_cancel_left₀ θ hR.ne', hsinθ, hcosθ, hθK]
  rw [hθK] at hd
  rw [hd] at hcb hsb
  rw [hlog] at hcb hsb
  rw [det_big]
  have hA := sph_algA p v w x (R ^ 2) hpp hpv hpw
  have hB := sph_algB p v w x (R ^ 2) hpp hpv hpw
  have hC := sph_algC p v w x (R ^ 2) hpp hpv hpw
  rw [← hN2] at hA hB hC
  rw [hxp] at hB hC
  clear_value u u1 p v w U θ S K N
  have hcs : Real.sin β ^ 2 + Real.cos β ^ 2 = 1 := Real.sin_sq_add_cos_sq β
  generalize Real.cos β = cb at hcb hcs ⊢
  generalize Real.sin β = sb at hsb hcs ⊢
  generalize hX1def : x ⬝ᵥ v = X1 at hA hB hC hcb ⊢
  generalize hDx : det3 p v x = Dx at hA hB hC hsb ⊢
  generalize hkap : det3 ((1 / R) • p) v w / N ^ 3 = kap
  have hDw : det3 p v w = kap * (R * N ^ 3) := by
    rw [← hkap, det_kap]
    field_simp
  generalize det3 p v w = Dw at hA hB hC hDw ⊢
  have hX1 : X1 = cb * (R * S * N) := by
    rw [hcb]
    simp only [smul_dotProduct, sub_dotProduct, smul_eq_mul, hpv, mul_zero, sub_zero]
    rw [hX1def]
    field_simp
  have hDx' : Dx = sb * (R ^ 2 * S * N) := by
    rw [hsb, det_log, hDx]
    field_simp
  have hKK : R * (K * S) / (R * S) = K := by field_simp
  have key := scal_core 1 R U S K N (v ⬝ᵥ w) cb sb kap X1 (x ⬝ᵥ w) Dx Dw (det3 x p w) (det3 x v w)
    (by norm_num) hS2 hS0 hR hN0 hK0 hcs hX1 hDx' hDw (by linear_combination hA)
    (by linear_combination hB) (by linear_combination hC)
  have hnorm := norm_core 1 R U S K N X1 cb sb (kd1 U K * (X1 / R ^ 2)) (by norm_num) hS2 hS0 hR hN0
    hcs hX1 (by ring)
  have hF1 : (K • (v - (X1 / R ^ 2) • x) + (kd1 U K * (X1 / R ^ 2)) • (p - U • x)) ⬝ᵥ
      (K • (v - (X1 / R ^ 2) • x) + (kd1 U K * (X1 / R ^ 2)) • (p - U • x)) =
      N ^ 2 * (cb ^ 2 + K ^ 2 * sb ^ 2) := by
    rw [← hnorm]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, sub_dotProduct,
      dotProduct_sub, smul_eq_mul]
    rw [dotProduct_comm v x, dotProduct_comm v p, dotProduct_comm p x, hpv, hxp, hpp, hxx, ← hN2, hX1def]
    ring
  have hDpos : 0 < cb ^ 2 + K ^ 2 * sb ^ 2 := newCurv_pos_aux K cb sb hK0 hcs
  have hlen : len3 (K • (v - (X1 / R ^ 2) • x) + (kd1 U K * (X1 / R ^ 2)) • (p - U • x)) =
      N * Real.sqrt (cb ^ 2 + (R * (K * S) / (R * S)) ^ 2 * sb ^ 2) := by
    unfold len3
    rw [hF1, hKK, Real.sqrt_mul (by positivity), Real.sqrt_sq hN0.le]
  rw [hlen]
  refine final_eq _ N K _ kap sb cb (R * (K * S)) (R * S) U hN0 (by rw [hKK]; exact hDpos) rfl ?_
  rw [hKK]
  linear_combination key

lemma mink_comm (a b : Fin 3 → ℝ) : mink a b = mink b a := by simp only [mink]; ring
lemma mink_add_left (a b c : Fin 3 → ℝ) : mink (a + b) c = mink a c + mink b c := by
  simp only [mink, Pi.add_apply]; ring
lemma mink_add_right (a b c : Fin 3 → ℝ) : mink c (a + b) = mink c a + mink c b := by
  simp only [mink, Pi.add_apply]; ring
lemma mink_sub_left (a b c : Fin 3 → ℝ) : mink (a - b) c = mink a c - mink b c := by
  simp only [mink, Pi.sub_apply]; ring
lemma mink_sub_right (a b c : Fin 3 → ℝ) : mink c (a - b) = mink c a - mink c b := by
  simp only [mink, Pi.sub_apply]; ring
lemma mink_smul_left (r : ℝ) (a c : Fin 3 → ℝ) : mink (r • a) c = r * mink a c := by
  simp only [mink, Pi.smul_apply, smul_eq_mul]; ring
lemma mink_smul_right (r : ℝ) (a c : Fin 3 → ℝ) : mink c (r • a) = r * mink c a := by
  simp only [mink, Pi.smul_apply, smul_eq_mul]; ring

lemma mink_bound (R : ℝ) (x y : Fin 3 → ℝ) (hx : x ∈ hypPlane R) (hy : y ∈ hypPlane R) :
    R ^ 2 ≤ -mink x y := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  simp only [mink] at *
  have hsq : (R ^ 2 + x 0 * y 0 + x 1 * y 1) ^ 2 ≤ (x 2 * y 2) ^ 2 := by
    have e1 : x 2 ^ 2 = R ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by linarith
    have e2 : y 2 ^ 2 = R ^ 2 + y 0 ^ 2 + y 1 ^ 2 := by linarith
    rw [mul_pow, e1, e2]
    nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0), sq_nonneg (R * (x 0 - y 0)), sq_nonneg (R * (x 1 - y 1))]
  have hp : 0 < x 2 * y 2 := mul_pos hx2 hy2
  by_contra h
  push Not at h
  have h3 : 0 < R ^ 2 + x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by linarith
  have h4 : 0 < R ^ 2 + x 0 * y 0 + x 1 * y 1 - x 2 * y 2 := by linarith
  nlinarith [mul_pos h3 h4]

lemma mink_self_pos (R : ℝ) (p v : Fin 3 → ℝ) (hR : 0 < R) (hp : p ∈ hypPlane R)
    (hpv : mink p v = 0) (hv : v ≠ 0) : 0 < mink v v := by
  obtain ⟨hp1, hp2⟩ := hp
  simp only [mink] at *
  have key : (v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2) * p 2 ^ 2 = R ^ 2 * (v 0 ^ 2 + v 1 ^ 2) + (p 0 * v 1 - p 1 * v 0) ^ 2 := by
    have e : p 2 * v 2 = p 0 * v 0 + p 1 * v 1 := by linarith
    have e1 : p 2 ^ 2 = R ^ 2 + p 0 ^ 2 + p 1 ^ 2 := by linarith
    have : v 2 ^ 2 * p 2 ^ 2 = (p 0 * v 0 + p 1 * v 1) ^ 2 := by rw [← e]; ring
    linear_combination (-1 : ℝ) * this + (v 0 ^ 2 + v 1 ^ 2) * e1
  by_contra hneg
  push Not at hneg
  apply hv
  have hp2' : 0 < p 2 ^ 2 := by positivity
  have hR2 : 0 < R ^ 2 := by positivity
  have h01 : v 0 ^ 2 + v 1 ^ 2 = 0 := by
    nlinarith [sq_nonneg (p 0 * v 1 - p 1 * v 0), sq_nonneg (v 0), sq_nonneg (v 1),
      mul_nonneg (sq_nonneg (p 2)) (sq_nonneg (v 2))]
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have h2 : v 2 = 0 := by
    rw [h0, h1] at hpv
    have : p 2 * v 2 = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  funext i; fin_cases i <;> simp [h0, h1, h2]

theorem hyp_part (R : ℝ) (α : ℝ → Fin 3 → ℝ) (x : Fin 3 → ℝ) (t β : ℝ)
    (hR : 0 < R) (hα : ContDiff ℝ 2 α) (hS : ∀ s, α s ∈ hypPlane R) (hx : x ∈ hypPlane R)
    (hv : deriv α t ≠ 0)
    (hd0 : 0 < hypDist R x (α t))
    (hcb : Real.cos β = mink (hypLog R (α t) x) (deriv α t) / (hypDist R x (α t) * lenMink (deriv α t)))
    (hsb : Real.sin β = det3 ((1 / R) • α t) (deriv α t) (hypLog R (α t) x) /
        (hypDist R x (α t) * lenMink (deriv α t))) :
    curv ((1 / R) • x) lenMink (fun s => hypLog R x (α s)) t =
      newCurv (fun r => R * Real.sinh (r / R)) (fun r => Real.cosh (r / R))
        (hypDist R x (α t)) β (curv ((1 / R) • α t) lenMink α t) := by
  obtain ⟨hα1, hα2⟩ := contdiff_derivs hα
  have hS' : ∀ s, mink (α s) (α s) = -R ^ 2 := fun s => (hS s).1
  have hxx : mink x x = -R ^ 2 := hx.1
  obtain ⟨hpv, hpw⟩ := mink_tangent α (-R ^ 2) hα1 hα2 hS' t
  have hR2 : (0 : ℝ) < R ^ 2 := by positivity
  set u : ℝ → ℝ := fun s => -mink x (α s) / R ^ 2 with hudef
  set u1 : ℝ → ℝ := fun s => -mink x (deriv α s) / R ^ 2 with hu1def
  have hu : ∀ s, HasDerivAt u (u1 s) s := fun s => (hasDerivAt_minkc x (hα1 s)).neg.div_const _
  have hu1 : HasDerivAt u1 (-1 * mink x (deriv (deriv α) t) / R ^ 2) t := by
    have := (hasDerivAt_minkc x (hα2 t)).neg.div_const (R ^ 2)
    refine this.congr_deriv ?_
    ring
  have hub : ∀ s, 1 ≤ u s := by
    intro s
    have h1 := mink_bound R x (α s) hx (hS s)
    simp only [hudef]
    rw [le_div_iff₀ hR2]; linarith
  have hdist : ∀ s, hypDist R x (α s) = R * Real.arcosh (u s) := fun s => rfl
  have hF : (fun s => hypLog R x (α s)) = fun s => kh (u s) • (α s - u s • x) := by
    funext s
    unfold hypLog
    rw [hdist, mul_div_cancel_left₀ _ hR.ne', Real.cosh_arcosh (hub s),
      Real.sinh_arcosh (hub s), mul_div_mul_left _ _ hR.ne']
    rfl
  have hut : u t ∈ Set.Ioi (1 : ℝ) := by
    rw [hdist] at hd0
    have h0 : 0 < Real.arcosh (u t) := pos_of_mul_pos_right hd0 hR.le
    rcases (hub t).lt_or_eq with h | h
    · exact h
    · rw [← h, Real.arcosh_zero] at h0; exact absurd h0 (lt_irrefl 0)
  obtain ⟨hD1, hD2⟩ := curve_derivs α x u u1 kh t (-1 * mink x (deriv (deriv α) t) / R ^ 2) (Set.Ioi 1)
    isOpen_Ioi hut (fun y hy => by have h1 : 1 < y := hy; nlinarith) (fun y hy => hasDerivAt_kh hy)
    hu hu1 hα1 (hα2 t)
  unfold curv newCurv
  rw [hF, hD1, hD2]
  -- names
  set p := α t with hp
  set v := deriv α t with hv'
  set w := deriv (deriv α) t with hw
  set U := u t with hU
  have hU1 : 1 < U := hut
  set θ := Real.arcosh U with hθ
  set S := Real.sqrt (U ^ 2 - 1) with hSdef
  have hS0 : 0 < S := Real.sqrt_pos.2 (by nlinarith)
  have hS2 : S ^ 2 = -1 * (1 - U ^ 2) := by
    rw [show -1 * (1 - U ^ 2) = U ^ 2 - 1 by ring]; exact Real.sq_sqrt (by nlinarith)
  have hθ0 : 0 < θ := Real.arcosh_pos hU1
  set K := kh U with hK
  have hKθ : K = θ / S := rfl
  have hK0 : 0 < K := div_pos hθ0 hS0
  set N := lenMink v with hN
  have hvv : 0 < mink v v := mink_self_pos R p v hR (hS t) hpv hv
  have hN0 : 0 < N := Real.sqrt_pos.2 hvv
  have hN2 : N ^ 2 = mink v v := Real.sq_sqrt hvv.le
  have hxp : mink x p = -(R ^ 2 * U) := by
    show mink x (α t) = -(R ^ 2 * (-mink x (α t) / R ^ 2)); field_simp
  have hd : hypDist R x p = R * θ := hdist t
  have hd' : hypDist R p x = R * θ := by
    unfold hypDist; rw [mink_comm]
  have hlog : hypLog R p x = K • (x - U • p) := by
    unfold hypLog
    rw [hd', mul_div_cancel_left₀ _ hR.ne', Real.cosh_arcosh hU1.le, Real.sinh_arcosh hU1.le,
      mul_div_mul_left _ _ hR.ne']
    rfl
  have hsinθ : Real.sinh θ = S := Real.sinh_arcosh hU1.le
  have hcosθ : Real.cosh θ = U := Real.cosh_arcosh hU1.le
  have hθK : θ = K * S := by rw [hKθ]; field_simp
  have hu1t : u1 t = -1 * mink x v / R ^ 2 := by show -mink x v / R ^ 2 = _; ring
  have hpp : mink p p = -R ^ 2 := hS' t
  rw [hu1t, hd]
  simp only []
  rw [mul_div_cancel_left₀ θ hR.ne', hsinθ, hcosθ, hθK]
  rw [hθK] at hd
  rw [hd] at hcb hsb
  rw [hlog] at hcb hsb
  rw [det_big]
  have hA := hyp_algA p v w x (R ^ 2) hpp hpv hpw
  have hB := hyp_algB p v w x (R ^ 2) hpp hpv hpw
  have hC := hyp_algC p v w x (R ^ 2) hpp hpv hpw
  rw [← hN2] at hA hB hC
  rw [hxp] at hB hC
  clear_value u u1 p v w U θ S K N
  have hcs : Real.sin β ^ 2 + Real.cos β ^ 2 = 1 := Real.sin_sq_add_cos_sq β
  generalize Real.cos β = cb at hcb hcs ⊢
  generalize Real.sin β = sb at hsb hcs ⊢
  generalize hX1def : mink x v = X1 at hA hB hC hcb ⊢
  generalize hDx : det3 p v x = Dx at hA hB hC hsb ⊢
  generalize hkap : det3 ((1 / R) • p) v w / N ^ 3 = kap
  have hDw : det3 p v w = kap * (R * N ^ 3) := by
    rw [← hkap, det_kap]
    field_simp
  generalize det3 p v w = Dw at hA hB hC hDw ⊢
  have hX1 : X1 = cb * (R * S * N) := by
    rw [hcb]
    simp only [mink_smul_left, mink_sub_left, hpv, mul_zero, sub_zero]
    rw [hX1def]
    field_simp
  have hDx' : Dx = sb * (R ^ 2 * S * N) := by
    rw [hsb, det_log, hDx]
    field_simp
  have hKK : R * (K * S) / (R * S) = K := by field_simp
  have key := scal_core (-1) R U S K N (mink v w) cb sb kap X1 (mink x w) Dx Dw (det3 x p w) (det3 x v w)
    (by norm_num) hS2 hS0 hR hN0 hK0 hcs hX1 hDx' hDw (by linear_combination hA)
    (by linear_combination hB) (by linear_combination hC)
  have hnorm := norm_core (-1) R U S K N X1 cb sb (kd1 U K * (-1 * X1 / R ^ 2)) (by norm_num) hS2 hS0 hR hN0
    hcs hX1 (by ring)
  have hF1 : mink (K • (v - (-1 * X1 / R ^ 2) • x) + (kd1 U K * (-1 * X1 / R ^ 2)) • (p - U • x))
      (K • (v - (-1 * X1 / R ^ 2) • x) + (kd1 U K * (-1 * X1 / R ^ 2)) • (p - U • x)) =
      N ^ 2 * (cb ^ 2 + K ^ 2 * sb ^ 2) := by
    rw [← hnorm]
    simp only [mink_add_left, mink_add_right, mink_smul_left, mink_smul_right, mink_sub_left,
      mink_sub_right]
    rw [mink_comm v x, mink_comm v p, mink_comm p x, hpv, hxp, hpp, hxx, ← hN2, hX1def]
    ring
  have hDpos : 0 < cb ^ 2 + K ^ 2 * sb ^ 2 := newCurv_pos_aux K cb sb hK0 hcs
  have hlen : lenMink (K • (v - (-1 * X1 / R ^ 2) • x) + (kd1 U K * (-1 * X1 / R ^ 2)) • (p - U • x)) =
      N * Real.sqrt (cb ^ 2 + (R * (K * S) / (R * S)) ^ 2 * sb ^ 2) := by
    unfold lenMink
    rw [hF1, hKK, Real.sqrt_mul (by positivity), Real.sqrt_sq hN0.le]
  rw [hlen]
  refine final_eq _ N K _ kap sb cb (R * (K * S)) (R * S) U hN0 (by rw [hKK]; exact hDpos) rfl ?_
  rw [hKK]
  linear_combination key

open OMA.S_mo_338413

lemma form_one (u v : Fin 3 → ℝ) : form 1 u v = u ⬝ᵥ v := by
  simp only [form, dotProduct, Fin.sum_univ_three]; ring

lemma form_neg (u v : Fin 3 → ℝ) : form (-1) u v = mink u v := by
  simp only [form, mink]; ring

lemma triple_eq (u v w : Fin 3 → ℝ) : triple u v w = det3 u v w := by
  unfold det3 triple
  rw [Matrix.det_fin_three]
  simp [Matrix.of_apply]
  ring

lemma newCurv_eq (snf csf : ℝ → ℝ) (a β κ : ℝ) :
    newCurv snf csf a β κ = viewedCurv (snf a) (csf a / snf a) a β κ := by
  unfold newCurv viewedCurv
  have hD : 0 ≤ Real.cos β ^ 2 + (a / snf a) ^ 2 * Real.sin β ^ 2 := by positivity
  have h3 : Real.sqrt (Real.cos β ^ 2 + (a / snf a) ^ 2 * Real.sin β ^ 2) ^ 3 =
      (Real.cos β ^ 2 + (a / snf a) ^ 2 * Real.sin β ^ 2) *
        Real.sqrt (Real.cos β ^ 2 + (a / snf a) ^ 2 * Real.sin β ^ 2) := by
    rw [pow_succ, Real.sq_sqrt hD]
  rw [h3]
  ring

lemma geo_one (R : ℝ) (x y : Fin 3 → ℝ) : geoDist 1 R x y = sphDist R x y := by
  simp [geoDist, sphDist, arcG, form_one]

lemma geo_neg (R : ℝ) (x y : Fin 3 → ℝ) : geoDist (-1) R x y = hypDist R x y := by
  have h : ¬ (0 : ℝ) < -1 := by norm_num
  simp only [geoDist, hypDist, arcG, form_neg, if_neg h]
  congr 2
  ring

lemma log_one (R : ℝ) (x y : Fin 3 → ℝ) : logMap 1 R x y = sphLog R x y := by
  simp [logMap, sphLog, snG, csG, geo_one]

lemma log_neg (R : ℝ) (x y : Fin 3 → ℝ) : logMap (-1) R x y = hypLog R x y := by
  have h : ¬ (0 : ℝ) < -1 := by norm_num
  simp only [logMap, hypLog, snG, csG, geo_neg, if_neg h]

lemma speed_one (v : Fin 3 → ℝ) : speed 1 v = len3 v := by
  simp [speed, len3, form_one]

lemma speed_neg (v : Fin 3 → ℝ) : speed (-1) v = lenMink v := by
  simp [speed, lenMink, form_neg]

lemma curv_one (ν : Fin 3 → ℝ) (c : ℝ → Fin 3 → ℝ) (t : ℝ) :
    signedCurv 1 ν c t = curv ν len3 c t := by
  simp [signedCurv, curv, triple_eq, speed_one]

lemma curv_neg (ν : Fin 3 → ℝ) (c : ℝ → Fin 3 → ℝ) (t : ℝ) :
    signedCurv (-1) ν c t = curv ν lenMink c t := by
  simp [signedCurv, curv, triple_eq, speed_neg]

theorem sphere_case (R : ℝ) (α : ℝ → Fin 3 → ℝ) (x : Fin 3 → ℝ) (t β : ℝ)
    (hR : 0 < R) (hα : ContDiff ℝ 2 α) (hS : ∀ s, α s ∈ spaceForm 1 R) (hx : x ∈ spaceForm 1 R)
    (hv : deriv α t ≠ 0) (hd0 : 0 < geoDist 1 R x (α t)) (hdπ : geoDist 1 R x (α t) < Real.pi * R)
    (hcb : form 1 (logMap 1 R (α t) x) (deriv α t) =
      geoDist 1 R x (α t) * speed 1 (deriv α t) * Real.cos β)
    (hsb : triple ((1 / R) • α t) (deriv α t) (logMap 1 R (α t) x) =
      geoDist 1 R x (α t) * speed 1 (deriv α t) * Real.sin β) :
    signedCurv 1 ((1 / R) • x) (fun s => logMap 1 R x (α s)) t =
      viewedCurv (R * snG 1 (geoDist 1 R x (α t) / R))
        (csG 1 (geoDist 1 R x (α t) / R) / (R * snG 1 (geoDist 1 R x (α t) / R)))
        (geoDist 1 R x (α t)) β (signedCurv 1 ((1 / R) • α t) α t) := by
  have hS' : ∀ s, α s ∈ sphere R := by
    intro s
    have h := (hS s).1
    rw [form_one, one_mul] at h
    exact h
  have hx' : x ∈ sphere R := by
    have h := hx.1
    rw [form_one, one_mul] at h
    exact h
  have hN : 0 < len3 (deriv α t) := Real.sqrt_pos.2 (dot_self_pos _ hv)
  simp only [form_one, log_one, geo_one, speed_one, triple_eq, curv_one] at hcb hsb hd0 hdπ ⊢
  have hne : sphDist R x (α t) * len3 (deriv α t) ≠ 0 := (mul_pos hd0 hN).ne'
  have hcb' : Real.cos β = sphLog R (α t) x ⬝ᵥ deriv α t / (sphDist R x (α t) * len3 (deriv α t)) := by
    rw [eq_div_iff hne, hcb]; ring
  have hsb' : Real.sin β = det3 ((1 / R) • α t) (deriv α t) (sphLog R (α t) x) /
      (sphDist R x (α t) * len3 (deriv α t)) := by
    rw [eq_div_iff hne, hsb]; ring
  rw [sph_part R α x t β hR hα hS' hx' hv hd0 hdπ hcb' hsb', newCurv_eq]
  simp [snG, csG]

theorem hyperbolic_case (R : ℝ) (α : ℝ → Fin 3 → ℝ) (x : Fin 3 → ℝ) (t β : ℝ)
    (hR : 0 < R) (hα : ContDiff ℝ 2 α) (hS : ∀ s, α s ∈ spaceForm (-1) R)
    (hx : x ∈ spaceForm (-1) R)
    (hv : deriv α t ≠ 0) (hd0 : 0 < geoDist (-1) R x (α t))
    (hcb : form (-1) (logMap (-1) R (α t) x) (deriv α t) =
      geoDist (-1) R x (α t) * speed (-1) (deriv α t) * Real.cos β)
    (hsb : triple ((1 / R) • α t) (deriv α t) (logMap (-1) R (α t) x) =
      geoDist (-1) R x (α t) * speed (-1) (deriv α t) * Real.sin β) :
    signedCurv (-1) ((1 / R) • x) (fun s => logMap (-1) R x (α s)) t =
      viewedCurv (R * snG (-1) (geoDist (-1) R x (α t) / R))
        (csG (-1) (geoDist (-1) R x (α t) / R) / (R * snG (-1) (geoDist (-1) R x (α t) / R)))
        (geoDist (-1) R x (α t)) β (signedCurv (-1) ((1 / R) • α t) α t) := by
  have hmem : ∀ p, p ∈ spaceForm (-1) R → p ∈ hypPlane R := by
    intro p hp
    refine ⟨?_, hp.2 rfl⟩
    have h := hp.1
    rw [form_neg] at h
    rw [h]; ring
  have hS' : ∀ s, α s ∈ hypPlane R := fun s => hmem _ (hS s)
  have hx' : x ∈ hypPlane R := hmem _ hx
  obtain ⟨hα1, hα2⟩ := contdiff_derivs hα
  obtain ⟨hpv, -⟩ := mink_tangent α (-R ^ 2) hα1 hα2 (fun s => (hS' s).1) t
  have hN : 0 < lenMink (deriv α t) := Real.sqrt_pos.2 (mink_self_pos R _ _ hR (hS' t) hpv hv)
  have hneg : ¬ (0 : ℝ) < -1 := by norm_num
  simp only [form_neg, log_neg, geo_neg, speed_neg, triple_eq, curv_neg] at hcb hsb hd0 ⊢
  have hne : hypDist R x (α t) * lenMink (deriv α t) ≠ 0 := (mul_pos hd0 hN).ne'
  have hcb' : Real.cos β = mink (hypLog R (α t) x) (deriv α t) /
      (hypDist R x (α t) * lenMink (deriv α t)) := by
    rw [eq_div_iff hne, hcb]; ring
  have hsb' : Real.sin β = det3 ((1 / R) • α t) (deriv α t) (hypLog R (α t) x) /
      (hypDist R x (α t) * lenMink (deriv α t)) := by
    rw [eq_div_iff hne, hsb]; ring
  rw [hyp_part R α x t β hR hα hS' hx' hv hd0 hcb' hsb', newCurv_eq]
  simp only [snG, csG, if_neg hneg]

theorem plane_case (α : ℝ → Fin 2 → ℝ) (x : Fin 2 → ℝ) (t : ℝ) :
    planeCurv (fun s => α s - x) t = planeCurv α t := by
  have hd : deriv (fun s => α s - x) = deriv α := funext fun s => deriv_sub_const x
  unfold planeCurv
  rw [hd]

end OMA.Pf_mo_338413

theorem OMA.solution : type_of% @OMA.S_mo_338413.main := by
  refine ⟨?_, OMA.Pf_mo_338413.plane_case⟩
  intro ε R α x t β hε hR hα hS hx hv hd0 hdπ hcb hsb
  rcases hε with rfl | rfl
  · exact OMA.Pf_mo_338413.sphere_case R α x t β hR hα hS hx hv hd0 (hdπ rfl) hcb hsb
  · exact OMA.Pf_mo_338413.hyperbolic_case R α x t β hR hα hS hx hv hd0 hcb hsb
