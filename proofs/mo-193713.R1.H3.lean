import OMAReductions.R_mo_193713_R1

/-!
# Trace-moment bound for uniform regular bipartite tables via matrix Stein pairs

This file proves `OMA.R_mo_193713_R1.H3` using the exchangeable checkerboard switch on
`tables n d`, the self-adjoint dilation `dil X = fromBlocks 0 X Xᵀ 0`, spectral trace
exponentials via `Matrix.IsHermitian.eigenvectorBasis`, the matrix Stein-pair inequality
(Mackey et al., Lemma 4.3), the regression identity `H1`, the weighted Laplacian bound `H2`,
and Grönwall integration of the trace exponential moment generating function.
-/

namespace OMA.P_mo_193713_R1_H3

open OMA.S_mo_193713
open scoped Matrix.Norms.L2Operator Matrix

section ScalarStein

private lemma sinh_le_mul_cosh {u : ℝ} (hu : 0 ≤ u) :
    Real.exp u - Real.exp (-u) ≤ u * (Real.exp u + Real.exp (-u)) := by
  let f : ℝ → ℝ := fun x => x * (Real.exp x + Real.exp (-x)) - (Real.exp x - Real.exp (-x))
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (x * (Real.exp x - Real.exp (-x))) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => Real.exp y) (Real.exp x) x := Real.hasDerivAt_exp x
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
      (hasDerivAt_neg x).exp
    have h3 : HasDerivAt (fun y : ℝ => y * (Real.exp y + Real.exp (-y)))
        (1 * (Real.exp x + Real.exp (-x)) + x * (Real.exp x + Real.exp (-x) * (-1))) x :=
      (hasDerivAt_id x).mul (h1.add h2)
    have h4 : HasDerivAt (fun y : ℝ => Real.exp y - Real.exp (-y))
        (Real.exp x - Real.exp (-x) * (-1)) x := h1.sub h2
    exact (h3.sub h4).congr_deriv (by ring)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (Differentiable.continuous fun x => (hf_deriv x).differentiableAt).continuousOn
    · exact fun x _ => (hf_deriv x).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
      rw [(hf_deriv x).deriv]
      have hexp : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
      exact mul_nonneg hx0 (sub_nonneg.mpr hexp)
  have h0 : f 0 ≤ f u := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  simp only [f, zero_mul, neg_zero, sub_self] at h0
  linarith

private lemma mul_sinh_le_sq_cosh (u : ℝ) :
    u * (Real.exp u - Real.exp (-u)) ≤ u ^ 2 * (Real.exp u + Real.exp (-u)) := by
  rcases le_total 0 u with hu | hu
  · have h := mul_le_mul_of_nonneg_left (sinh_le_mul_cosh hu) hu
    linarith [sq u]
  · have hneg : 0 ≤ -u := neg_nonneg.mpr hu
    have h := mul_le_mul_of_nonneg_left (sinh_le_mul_cosh hneg) hneg
    rw [neg_neg] at h
    nlinarith [sq u]

private lemma scalar_stein_ineq (a b t : ℝ) (ht : 0 ≤ t) :
    (a - b) * (Real.exp (t * a) - Real.exp (t * b)) ≤
      (t / 2) * (a - b) ^ 2 * (Real.exp (t * a) + Real.exp (t * b)) := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp
  · set u : ℝ := t * (a - b) / 2
    set s : ℝ := t * (a + b) / 2
    have hta : t * a = s + u := by simp only [u, s]; ring
    have htb : t * b = s + (-u) := by simp only [u, s]; ring
    rw [hta, htb, Real.exp_add, Real.exp_add]
    have hbase := mul_sinh_le_sq_cosh u
    have hpos : 0 < (2 / t) * Real.exp s := mul_pos (div_pos two_pos htpos) (Real.exp_pos s)
    have hmul := mul_le_mul_of_nonneg_left hbase hpos.le
    have hne : t ≠ 0 := htpos.ne'
    have hL : (2 / t) * Real.exp s * (u * (Real.exp u - Real.exp (-u))) =
        (a - b) * (Real.exp s * Real.exp u - Real.exp s * Real.exp (-u)) := by
      simp only [u]; field_simp [hne]
    have hR : (2 / t) * Real.exp s * (u ^ 2 * (Real.exp u + Real.exp (-u))) =
        (t / 2) * (a - b) ^ 2 * (Real.exp s * Real.exp u + Real.exp s * Real.exp (-u)) := by
      simp only [u]; field_simp [hne]
    linarith

end ScalarStein

section SpectralExp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def trExp (Y : Matrix ι ι ℝ) (hY : Y.IsHermitian) (t : ℝ) : ℝ :=
  ∑ r : ι, Real.exp (t * hY.eigenvalues r)

private noncomputable def matExp (Y : Matrix ι ι ℝ) (hY : Y.IsHermitian) (t : ℝ) :
    Matrix ι ι ℝ :=
  fun u v => ∑ r : ι, Real.exp (t * hY.eigenvalues r) *
    (hY.eigenvectorBasis r).ofLp u * (hY.eigenvectorBasis r).ofLp v

private lemma sum_eigenvector_mul_eq (Y : Matrix ι ι ℝ) (hY : Y.IsHermitian) (r s : ι) :
    ∑ u : ι, (hY.eigenvectorBasis r).ofLp u * (hY.eigenvectorBasis s).ofLp u =
      if r = s then 1 else 0 := by
  have hU := congr_fun (congr_fun (Unitary.coe_star_mul_self hY.eigenvectorUnitary) r) s
  simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply,
    Matrix.IsHermitian.eigenvectorUnitary_apply] using hU

private lemma sum_eigenvector_sq_eq_one (Y : Matrix ι ι ℝ) (hY : Y.IsHermitian) (r : ι) :
    ∑ u : ι, ((hY.eigenvectorBasis r).ofLp u) ^ 2 = 1 := by
  simpa [sq] using sum_eigenvector_mul_eq Y hY r r

private lemma sum_eigenvector_complete (Y : Matrix ι ι ℝ) (hY : Y.IsHermitian) (u v : ι) :
    ∑ r : ι, (hY.eigenvectorBasis r).ofLp u * (hY.eigenvectorBasis r).ofLp v =
      if u = v then 1 else 0 := by
  have hU := congr_fun (congr_fun (Unitary.coe_mul_star_self hY.eigenvectorUnitary) u) v
  simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply,
    Matrix.IsHermitian.eigenvectorUnitary_apply] using hU

private lemma mulVec_eigenvector_apply (Y : Matrix ι ι ℝ) (hY : Y.IsHermitian) (r u : ι) :
    ∑ v : ι, Y u v * (hY.eigenvectorBasis r).ofLp v =
      hY.eigenvalues r * (hY.eigenvectorBasis r).ofLp u := by
  have h := congr_fun (hY.mulVec_eigenvectorBasis r) u
  simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using h

private lemma hermitian_entry_eq (Y : Matrix ι ι ℝ) (hY : Y.IsHermitian) (u v : ι) :
    Y u v = ∑ r : ι, hY.eigenvalues r *
      (hY.eigenvectorBasis r).ofLp u * (hY.eigenvectorBasis r).ofLp v := by
  have h := congr_fun (congr_fun hY.spectral_theorem u) v
  simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.star_apply, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq,
    Matrix.IsHermitian.eigenvectorUnitary_apply, star_trivial,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  convert h using 1
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

omit [Fintype ι] [DecidableEq ι] in
private lemma hermitian_symm_entry (Y : Matrix ι ι ℝ) (hY : Y.IsHermitian) (u v : ι) :
    Y u v = Y v u := by
  have h := congr_fun (congr_fun hY.eq v) u
  simpa [Matrix.conjTranspose_apply] using h

private lemma parseval_vec (Y : Matrix ι ι ℝ) (hY : Y.IsHermitian) (w : ι → ℝ) :
    ∑ r : ι, (∑ u : ι, w u * (hY.eigenvectorBasis r).ofLp u) ^ 2 = ∑ u : ι, (w u) ^ 2 := by
  calc
    ∑ r : ι, (∑ u : ι, w u * (hY.eigenvectorBasis r).ofLp u) ^ 2
      = ∑ r : ι, ∑ u : ι, ∑ v : ι,
          w u * w v * ((hY.eigenvectorBasis r).ofLp u * (hY.eigenvectorBasis r).ofLp v) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by ring
    _ = ∑ u : ι, ∑ r : ι, ∑ v : ι,
          w u * w v * ((hY.eigenvectorBasis r).ofLp u * (hY.eigenvectorBasis r).ofLp v) :=
        Finset.sum_comm
    _ = ∑ u : ι, ∑ v : ι, ∑ r : ι,
          w u * w v * ((hY.eigenvectorBasis r).ofLp u * (hY.eigenvectorBasis r).ofLp v) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ u : ι, ∑ v : ι, w u * w v * (if u = v then 1 else 0) := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.mul_sum, sum_eigenvector_complete Y hY u v]
    _ = ∑ u : ι, (w u) ^ 2 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        simp [sq]

private lemma quad_form_hermitian (Y : Matrix ι ι ℝ) (hY : Y.IsHermitian) (w : ι → ℝ) :
    ∑ u : ι, ∑ v : ι, w u * Y u v * w v =
      ∑ r : ι, hY.eigenvalues r * (∑ u : ι, w u * (hY.eigenvectorBasis r).ofLp u) ^ 2 := by
  calc
    ∑ u : ι, ∑ v : ι, w u * Y u v * w v
      = ∑ u : ι, ∑ v : ι, ∑ r : ι,
          hY.eigenvalues r *
            ((w u * (hY.eigenvectorBasis r).ofLp u) * (w v * (hY.eigenvectorBasis r).ofLp v)) := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        rw [hermitian_entry_eq Y hY u v, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by ring
    _ = ∑ u : ι, ∑ r : ι, ∑ v : ι,
          hY.eigenvalues r *
            ((w u * (hY.eigenvectorBasis r).ofLp u) * (w v * (hY.eigenvectorBasis r).ofLp v)) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ r : ι, ∑ u : ι, ∑ v : ι,
          hY.eigenvalues r *
            ((w u * (hY.eigenvectorBasis r).ofLp u) * (w v * (hY.eigenvectorBasis r).ofLp v)) :=
        Finset.sum_comm
    _ = ∑ r : ι, hY.eigenvalues r * (∑ u : ι, w u * (hY.eigenvectorBasis r).ofLp u) ^ 2 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]

private lemma trace_mul_matExp (X Y : Matrix ι ι ℝ) (hY : Y.IsHermitian) (t : ℝ) :
    (X * matExp Y hY t).trace =
      ∑ r : ι, Real.exp (t * hY.eigenvalues r) *
        (∑ u : ι, ∑ v : ι, (hY.eigenvectorBasis r).ofLp u * X u v *
          (hY.eigenvectorBasis r).ofLp v) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matExp]
  calc
    ∑ u : ι, ∑ v : ι, X u v *
        ∑ r : ι, Real.exp (t * hY.eigenvalues r) *
          (hY.eigenvectorBasis r).ofLp v * (hY.eigenvectorBasis r).ofLp u
      = ∑ u : ι, ∑ v : ι, ∑ r : ι,
          Real.exp (t * hY.eigenvalues r) *
            ((hY.eigenvectorBasis r).ofLp u * X u v * (hY.eigenvectorBasis r).ofLp v) := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
    _ = ∑ u : ι, ∑ r : ι, ∑ v : ι,
          Real.exp (t * hY.eigenvalues r) *
            ((hY.eigenvectorBasis r).ofLp u * X u v * (hY.eigenvectorBasis r).ofLp v) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ r : ι, ∑ u : ι, ∑ v : ι,
          Real.exp (t * hY.eigenvalues r) *
            ((hY.eigenvectorBasis r).ofLp u * X u v * (hY.eigenvectorBasis r).ofLp v) :=
        Finset.sum_comm
    _ = ∑ r : ι, Real.exp (t * hY.eigenvalues r) *
          (∑ u : ι, ∑ v : ι, (hY.eigenvectorBasis r).ofLp u * X u v *
            (hY.eigenvectorBasis r).ofLp v) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm

private lemma quad_form_eigenvector (Y : Matrix ι ι ℝ) (hY : Y.IsHermitian) (r : ι) :
    ∑ u : ι, ∑ v : ι, (hY.eigenvectorBasis r).ofLp u * Y u v * (hY.eigenvectorBasis r).ofLp v =
      hY.eigenvalues r := by
  calc
    ∑ u : ι, ∑ v : ι, (hY.eigenvectorBasis r).ofLp u * Y u v * (hY.eigenvectorBasis r).ofLp v
      = ∑ u : ι, (hY.eigenvectorBasis r).ofLp u *
          (∑ v : ι, Y u v * (hY.eigenvectorBasis r).ofLp v) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by ring
    _ = ∑ u : ι, hY.eigenvalues r * ((hY.eigenvectorBasis r).ofLp u) ^ 2 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [mulVec_eigenvector_apply Y hY r u]
        ring
    _ = hY.eigenvalues r := by
        rw [← Finset.mul_sum, sum_eigenvector_sq_eq_one Y hY r, mul_one]

private lemma hasDerivAt_trExp (Y : Matrix ι ι ℝ) (hY : Y.IsHermitian) (t : ℝ) :
    HasDerivAt (fun s => trExp Y hY s) ((Y * matExp Y hY t).trace) t := by
  unfold trExp
  have hsum : HasDerivAt (fun s => ∑ r : ι, Real.exp (s * hY.eigenvalues r))
      (∑ r : ι, Real.exp (t * hY.eigenvalues r) * hY.eigenvalues r) t := by
    refine HasDerivAt.fun_sum fun r _ => ?_
    have hlin : HasDerivAt (fun s : ℝ => s * hY.eigenvalues r) (hY.eigenvalues r) t := by
      simpa using (hasDerivAt_id t).mul_const (hY.eigenvalues r)
    exact hlin.exp
  convert hsum using 1
  rw [trace_mul_matExp Y Y hY t]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [quad_form_eigenvector Y hY r]

private lemma quad_form_diff (U V : Matrix ι ι ℝ) (hU : U.IsHermitian) (hV : V.IsHermitian)
    (r : ι) :
    ∑ u : ι, ∑ v : ι, (hU.eigenvectorBasis r).ofLp u * (U - V) u v *
        (hU.eigenvectorBasis r).ofLp v =
      ∑ s : ι, (hU.eigenvalues r - hV.eigenvalues s) *
        (∑ u : ι, (hU.eigenvectorBasis r).ofLp u * (hV.eigenvectorBasis s).ofLp u) ^ 2 := by
  have hsplit :
      ∑ u : ι, ∑ v : ι, (hU.eigenvectorBasis r).ofLp u * (U - V) u v *
          (hU.eigenvectorBasis r).ofLp v =
        (∑ u : ι, ∑ v : ι, (hU.eigenvectorBasis r).ofLp u * U u v *
          (hU.eigenvectorBasis r).ofLp v) -
        (∑ u : ι, ∑ v : ι, (hU.eigenvectorBasis r).ofLp u * V u v *
          (hU.eigenvectorBasis r).ofLp v) := by
    simp only [Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [hsplit, quad_form_eigenvector U hU r,
    quad_form_hermitian V hV (fun u => (hU.eigenvectorBasis r).ofLp u)]
  have hpar := parseval_vec V hV (fun u => (hU.eigenvectorBasis r).ofLp u)
  rw [sum_eigenvector_sq_eq_one U hU r] at hpar
  calc
    hU.eigenvalues r -
        ∑ s : ι, hV.eigenvalues s *
          (∑ u : ι, (hU.eigenvectorBasis r).ofLp u * (hV.eigenvectorBasis s).ofLp u) ^ 2
      = hU.eigenvalues r *
          (∑ s : ι, (∑ u : ι, (hU.eigenvectorBasis r).ofLp u *
            (hV.eigenvectorBasis s).ofLp u) ^ 2) -
        ∑ s : ι, hV.eigenvalues s *
          (∑ u : ι, (hU.eigenvectorBasis r).ofLp u * (hV.eigenvectorBasis s).ofLp u) ^ 2 := by
        rw [hpar, mul_one]
    _ = ∑ s : ι, (hU.eigenvalues r - hV.eigenvalues s) *
          (∑ u : ι, (hU.eigenvectorBasis r).ofLp u * (hV.eigenvectorBasis s).ofLp u) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => by ring

private lemma diff_mulVec_expand (U V : Matrix ι ι ℝ) (hU : U.IsHermitian) (hV : V.IsHermitian)
    (r w : ι) :
    ∑ u : ι, (U - V) w u * (hU.eigenvectorBasis r).ofLp u =
      ∑ s : ι, (hU.eigenvalues r - hV.eigenvalues s) *
        (∑ u : ι, (hU.eigenvectorBasis r).ofLp u * (hV.eigenvectorBasis s).ofLp u) *
        (hV.eigenvectorBasis s).ofLp w := by
  have h1 : ∑ u : ι, (U - V) w u * (hU.eigenvectorBasis r).ofLp u =
      hU.eigenvalues r * (hU.eigenvectorBasis r).ofLp w -
        ∑ u : ι, V w u * (hU.eigenvectorBasis r).ofLp u := by
    simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [mulVec_eigenvector_apply U hU r w]
  have h2 : (hU.eigenvectorBasis r).ofLp w =
      ∑ s : ι, (∑ u : ι, (hU.eigenvectorBasis r).ofLp u * (hV.eigenvectorBasis s).ofLp u) *
        (hV.eigenvectorBasis s).ofLp w := by
    calc
      (hU.eigenvectorBasis r).ofLp w
        = ∑ u : ι, (hU.eigenvectorBasis r).ofLp u * (if u = w then 1 else 0) := by simp
      _ = ∑ u : ι, (hU.eigenvectorBasis r).ofLp u *
            ∑ s : ι, (hV.eigenvectorBasis s).ofLp u * (hV.eigenvectorBasis s).ofLp w := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [sum_eigenvector_complete V hV u w]
      _ = ∑ u : ι, ∑ s : ι,
            ((hU.eigenvectorBasis r).ofLp u * (hV.eigenvectorBasis s).ofLp u) *
              (hV.eigenvectorBasis s).ofLp w := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ s : ι, (∑ u : ι, (hU.eigenvectorBasis r).ofLp u * (hV.eigenvectorBasis s).ofLp u) *
            (hV.eigenvectorBasis s).ofLp w := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => (Finset.sum_mul _ _ _).symm
  have h3 : ∑ u : ι, V w u * (hU.eigenvectorBasis r).ofLp u =
      ∑ s : ι, hV.eigenvalues s *
        (∑ u : ι, (hU.eigenvectorBasis r).ofLp u * (hV.eigenvectorBasis s).ofLp u) *
        (hV.eigenvectorBasis s).ofLp w := by
    calc
      ∑ u : ι, V w u * (hU.eigenvectorBasis r).ofLp u
        = ∑ u : ι, ∑ s : ι, hV.eigenvalues s *
            ((hU.eigenvectorBasis r).ofLp u * (hV.eigenvectorBasis s).ofLp u) *
            (hV.eigenvectorBasis s).ofLp w := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [hermitian_entry_eq V hV w u, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ s : ι, ∑ u : ι, hV.eigenvalues s *
            ((hU.eigenvectorBasis r).ofLp u * (hV.eigenvectorBasis s).ofLp u) *
            (hV.eigenvectorBasis s).ofLp w := Finset.sum_comm
      _ = ∑ s : ι, hV.eigenvalues s *
            (∑ u : ι, (hU.eigenvectorBasis r).ofLp u * (hV.eigenvectorBasis s).ofLp u) *
            (hV.eigenvectorBasis s).ofLp w := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
  rw [h1, h3]
  conv_lhs => rw [h2]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => by ring

private lemma quad_form_diff_sq (U V : Matrix ι ι ℝ) (hU : U.IsHermitian) (hV : V.IsHermitian)
    (r : ι) :
    ∑ u : ι, ∑ v : ι, (hU.eigenvectorBasis r).ofLp u * ((U - V) * (U - V)) u v *
        (hU.eigenvectorBasis r).ofLp v =
      ∑ s : ι, (hU.eigenvalues r - hV.eigenvalues s) ^ 2 *
        (∑ u : ι, (hU.eigenvectorBasis r).ofLp u * (hV.eigenvectorBasis s).ofLp u) ^ 2 := by
  have hsym : ∀ a b : ι, (U - V) a b = (U - V) b a := fun a b => by
    simp only [Matrix.sub_apply]
    rw [hermitian_symm_entry U hU a b, hermitian_symm_entry V hV a b]
  have hsq :
      ∑ u : ι, ∑ v : ι, (hU.eigenvectorBasis r).ofLp u * ((U - V) * (U - V)) u v *
          (hU.eigenvectorBasis r).ofLp v =
        ∑ w : ι, (∑ u : ι, (U - V) w u * (hU.eigenvectorBasis r).ofLp u) ^ 2 := by
    calc
      ∑ u : ι, ∑ v : ι, (hU.eigenvectorBasis r).ofLp u * ((U - V) * (U - V)) u v *
          (hU.eigenvectorBasis r).ofLp v
        = ∑ u : ι, ∑ v : ι, ∑ w : ι,
            ((U - V) w u * (hU.eigenvectorBasis r).ofLp u) *
              ((U - V) w v * (hU.eigenvectorBasis r).ofLp v) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [hsym u w]; ring
      _ = ∑ u : ι, ∑ w : ι, ∑ v : ι,
            ((U - V) w u * (hU.eigenvectorBasis r).ofLp u) *
              ((U - V) w v * (hU.eigenvectorBasis r).ofLp v) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ w : ι, ∑ u : ι, ∑ v : ι,
            ((U - V) w u * (hU.eigenvectorBasis r).ofLp u) *
              ((U - V) w v * (hU.eigenvectorBasis r).ofLp v) := Finset.sum_comm
      _ = ∑ w : ι, (∑ u : ι, (U - V) w u * (hU.eigenvectorBasis r).ofLp u) ^ 2 := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
  rw [hsq]
  let a : ι → ℝ := fun s =>
    (hU.eigenvalues r - hV.eigenvalues s) *
      ∑ u : ι, (hU.eigenvectorBasis r).ofLp u * (hV.eigenvectorBasis s).ofLp u
  have hexp : ∀ w : ι, (∑ u : ι, (U - V) w u * (hU.eigenvectorBasis r).ofLp u) =
      ∑ s : ι, a s * (hV.eigenvectorBasis s).ofLp w :=
    fun w => diff_mulVec_expand U V hU hV r w
  calc
    ∑ w : ι, (∑ u : ι, (U - V) w u * (hU.eigenvectorBasis r).ofLp u) ^ 2
      = ∑ w : ι, ∑ s : ι, ∑ s' : ι,
          a s * a s' * ((hV.eigenvectorBasis s).ofLp w * (hV.eigenvectorBasis s').ofLp w) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [hexp w, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ => by ring
    _ = ∑ s : ι, ∑ w : ι, ∑ s' : ι,
          a s * a s' * ((hV.eigenvectorBasis s).ofLp w * (hV.eigenvectorBasis s').ofLp w) :=
        Finset.sum_comm
    _ = ∑ s : ι, ∑ s' : ι, ∑ w : ι,
          a s * a s' * ((hV.eigenvectorBasis s).ofLp w * (hV.eigenvectorBasis s').ofLp w) :=
        Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = ∑ s : ι, ∑ s' : ι, a s * a s' * (if s = s' then 1 else 0) := by
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
        rw [← Finset.mul_sum, sum_eigenvector_mul_eq V hV s s']
    _ = ∑ s : ι, (a s) ^ 2 := by
        refine Finset.sum_congr rfl fun s _ => by simp [sq]
    _ = ∑ s : ι, (hU.eigenvalues r - hV.eigenvalues s) ^ 2 *
          (∑ u : ι, (hU.eigenvectorBasis r).ofLp u * (hV.eigenvectorBasis s).ofLp u) ^ 2 := by
        refine Finset.sum_congr rfl fun s _ => by simp only [a, mul_pow]

private lemma stein_pair_trace_le (U V : Matrix ι ι ℝ) (hU : U.IsHermitian) (hV : V.IsHermitian)
    (t : ℝ) (ht : 0 ≤ t) :
    ((U - V) * (matExp U hU t - matExp V hV t)).trace ≤
      (t / 2) * (((U - V) * (U - V)) * (matExp U hU t + matExp V hV t)).trace := by
  let c : ι → ι → ℝ := fun r s =>
    ∑ u : ι, (hU.eigenvectorBasis r).ofLp u * (hV.eigenvectorBasis s).ofLp u
  have hc_sym : ∀ r s : ι,
      ∑ u : ι, (hV.eigenvectorBasis s).ofLp u * (hU.eigenvectorBasis r).ofLp u = c r s := by
    intro r s
    refine Finset.sum_congr rfl fun u _ => mul_comm _ _
  have hL :
      ((U - V) * (matExp U hU t - matExp V hV t)).trace =
        ∑ r : ι, ∑ s : ι,
          (hU.eigenvalues r - hV.eigenvalues s) *
            (Real.exp (t * hU.eigenvalues r) - Real.exp (t * hV.eigenvalues s)) *
            (c r s) ^ 2 := by
    rw [Matrix.mul_sub, Matrix.trace_sub, trace_mul_matExp (U - V) U hU t]
    have hVpart : ((U - V) * matExp V hV t).trace = - ((V - U) * matExp V hV t).trace := by
      have : U - V = -(V - U) := by abel
      rw [this, Matrix.neg_mul, Matrix.trace_neg]
    rw [hVpart, sub_neg_eq_add, trace_mul_matExp (V - U) V hV t]
    have h1 :
        ∑ r : ι, Real.exp (t * hU.eigenvalues r) *
            (∑ u : ι, ∑ v : ι, (hU.eigenvectorBasis r).ofLp u * (U - V) u v *
              (hU.eigenvectorBasis r).ofLp v) =
          ∑ r : ι, ∑ s : ι,
            Real.exp (t * hU.eigenvalues r) * (hU.eigenvalues r - hV.eigenvalues s) *
              (c r s) ^ 2 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [quad_form_diff U V hU hV r, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by simp only [c]; ring
    have h2 :
        ∑ s : ι, Real.exp (t * hV.eigenvalues s) *
            (∑ u : ι, ∑ v : ι, (hV.eigenvectorBasis s).ofLp u * (V - U) u v *
              (hV.eigenvectorBasis s).ofLp v) =
          ∑ r : ι, ∑ s : ι,
            (- Real.exp (t * hV.eigenvalues s) * (hU.eigenvalues r - hV.eigenvalues s)) *
              (c r s) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [quad_form_diff V U hV hU s, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hc_sym r s]; ring
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => by ring
  have hR :
      (((U - V) * (U - V)) * (matExp U hU t + matExp V hV t)).trace =
        ∑ r : ι, ∑ s : ι,
          (hU.eigenvalues r - hV.eigenvalues s) ^ 2 *
            (Real.exp (t * hU.eigenvalues r) + Real.exp (t * hV.eigenvalues s)) *
            (c r s) ^ 2 := by
    rw [Matrix.mul_add, Matrix.trace_add,
      trace_mul_matExp ((U - V) * (U - V)) U hU t]
    have hVsq :
        (((U - V) * (U - V)) * matExp V hV t).trace =
          ∑ s : ι, Real.exp (t * hV.eigenvalues s) *
            (∑ u : ι, ∑ v : ι, (hV.eigenvectorBasis s).ofLp u * ((V - U) * (V - U)) u v *
              (hV.eigenvectorBasis s).ofLp v) := by
      have hsq_eq : (U - V) * (U - V) = (V - U) * (V - U) := by
        have : U - V = -(V - U) := by abel
        rw [this, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      rw [hsq_eq, trace_mul_matExp ((V - U) * (V - U)) V hV t]
    rw [hVsq]
    have h1 :
        ∑ r : ι, Real.exp (t * hU.eigenvalues r) *
            (∑ u : ι, ∑ v : ι, (hU.eigenvectorBasis r).ofLp u * ((U - V) * (U - V)) u v *
              (hU.eigenvectorBasis r).ofLp v) =
          ∑ r : ι, ∑ s : ι,
            Real.exp (t * hU.eigenvalues r) * (hU.eigenvalues r - hV.eigenvalues s) ^ 2 *
              (c r s) ^ 2 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [quad_form_diff_sq U V hU hV r, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by simp only [c]; ring
    have h2 :
        ∑ s : ι, Real.exp (t * hV.eigenvalues s) *
            (∑ u : ι, ∑ v : ι, (hV.eigenvectorBasis s).ofLp u * ((V - U) * (V - U)) u v *
              (hV.eigenvectorBasis s).ofLp v) =
          ∑ r : ι, ∑ s : ι,
            Real.exp (t * hV.eigenvalues s) * (hU.eigenvalues r - hV.eigenvalues s) ^ 2 *
              (c r s) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [quad_form_diff_sq V U hV hU s, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hc_sym r s]; ring
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => by ring
  rw [hL, hR, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  have hsc := scalar_stein_ineq (hU.eigenvalues r) (hV.eigenvalues s) t ht
  have hmul := mul_le_mul_of_nonneg_right hsc (sq_nonneg (c r s))
  linarith

end SpectralExp

section Dilation

private def dil {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 X Xᵀ 0

private lemma dil_isHermitian {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    (dil X).IsHermitian := by
  ext (i | i) (j | j) <;> simp [dil, Matrix.conjTranspose_apply]

private lemma dil_sub {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) :
    dil (X - Y) = dil X - dil Y := by
  ext (i | i) (j | j) <;> simp [dil]

private lemma dil_smul {n : ℕ} (c : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    dil (c • X) = c • dil X := by
  ext (i | i) (j | j) <;> simp [dil]

private lemma dil_sum {n : ℕ} {α : Type*} (s : Finset α)
    (f : α → Matrix (Fin n) (Fin n) ℝ) :
    dil (∑ a ∈ s, f a) = ∑ a ∈ s, dil (f a) := by
  ext (i | i) (j | j) <;> simp [dil, Matrix.sum_apply]

private lemma dil_mul_dil {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    dil X * dil X = Matrix.fromBlocks (X * Xᵀ) 0 0 (Xᵀ * X) := by
  simp [dil, Matrix.fromBlocks_multiply]

private lemma norm_le_norm_dil {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    ‖X‖ ≤ ‖dil X‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM X, ← Matrix.l2_opNorm_toEuclideanCLM (dil X)]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
  let w : EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
    WithLp.toLp 2 (Sum.elim (fun _ => (0 : ℝ)) u.ofLp)
  have hw_norm : ‖w‖ = ‖u‖ := by
    have hsq : ‖w‖ ^ 2 = ‖u‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, w]
    nlinarith [norm_nonneg w, norm_nonneg u]
  have hXu_norm :
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) X u‖ =
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (dil X) w‖ := by
    have hsq :
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) X u‖ ^ 2 =
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (dil X) w‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM, Fintype.sum_sum_type]
      have hL : ∀ i : Fin n, ((dil X) *ᵥ w.ofLp) (Sum.inl i) = (X *ᵥ u.ofLp) i := by
        intro i
        simp [Matrix.mulVec, dotProduct, dil, w, Fintype.sum_sum_type]
      have hR : ∀ j : Fin n, ((dil X) *ᵥ w.ofLp) (Sum.inr j) = 0 := by
        intro j
        simp [Matrix.mulVec, dotProduct, dil, w, Fintype.sum_sum_type]
      simp [hL, hR]
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) X u),
      norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) (dil X) w)]
  rw [hXu_norm, ← hw_norm]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (dil X)).le_opNorm w

private lemma norm_hermitian_eq_norm_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y : Matrix ι ι ℝ) (hY : Y.IsHermitian) :
    ‖Y‖ = ‖hY.eigenvalues‖ := by
  conv_lhs => rw [hY.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq]

private lemma exists_eigenvalue_ge_norm {n : ℕ} (hn : 0 < n) (X : Matrix (Fin n) (Fin n) ℝ) :
    ∃ r : Fin n ⊕ Fin n, ‖X‖ ≤ (dil_isHermitian X).eigenvalues r := by
  set Y := dil X
  set hY := dil_isHermitian X
  have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, hn⟩⟩
  have hnorm : ‖X‖ ≤ ‖hY.eigenvalues‖ := by
    rw [← norm_hermitian_eq_norm_eigenvalues Y hY]
    exact norm_le_norm_dil X
  obtain ⟨r, _, hr⟩ :=
    Finset.exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ : Finset (Fin n ⊕ Fin n)).Nonempty)
      (fun i => ‖hY.eigenvalues i‖₊)
  have hsup : ‖hY.eigenvalues‖ = |hY.eigenvalues r| := by
    rw [Pi.norm_def]
    have hcast :
        ((Finset.univ.sup fun i => ‖hY.eigenvalues i‖₊ : NNReal) : ℝ) =
          (‖hY.eigenvalues r‖₊ : ℝ) := by
      congr 1
      rw [← Finset.sup'_eq_sup Finset.univ_nonempty]
      exact hr
    simpa [Real.norm_eq_abs] using hcast
  rw [hsup] at hnorm
  rcases le_total 0 (hY.eigenvalues r) with hpos | hneg
  · exact ⟨r, by rwa [abs_of_nonneg hpos] at hnorm⟩
  · let w : Fin n ⊕ Fin n → ℝ := fun x =>
      match x with
      | Sum.inl i => (hY.eigenvectorBasis r).ofLp (Sum.inl i)
      | Sum.inr j => - (hY.eigenvectorBasis r).ofLp (Sum.inr j)
    have hw_sq : ∑ x : Fin n ⊕ Fin n, (w x) ^ 2 = 1 := by
      have : ∀ x : Fin n ⊕ Fin n, (w x) ^ 2 = ((hY.eigenvectorBasis r).ofLp x) ^ 2 := by
        rintro (i | j) <;> simp [w]
      simp_rw [this]
      exact sum_eigenvector_sq_eq_one Y hY r
    have hw_quad : ∑ x : Fin n ⊕ Fin n, ∑ y : Fin n ⊕ Fin n, w x * Y x y * w y =
        - hY.eigenvalues r := by
      have hterm : ∀ x y : Fin n ⊕ Fin n,
          w x * Y x y * w y =
            - ((hY.eigenvectorBasis r).ofLp x * Y x y * (hY.eigenvectorBasis r).ofLp y) := by
        rintro (i | i) (j | j) <;> simp [w, Y, dil]
      simp_rw [hterm, Finset.sum_neg_distrib]
      rw [quad_form_eigenvector Y hY r]
    have hpar := parseval_vec Y hY w
    rw [hw_sq] at hpar
    have hq := quad_form_hermitian Y hY w
    rw [hw_quad] at hq
    by_contra hall
    push Not at hall
    have hstrict : ∀ s : Fin n ⊕ Fin n, hY.eigenvalues s < - hY.eigenvalues r := by
      intro s
      have h1 := hall s
      have h2 : - hY.eigenvalues r = |hY.eigenvalues r| := (abs_of_nonpos hneg).symm
      linarith
    have hle :
        ∑ s : Fin n ⊕ Fin n, hY.eigenvalues s *
            (∑ u : Fin n ⊕ Fin n, w u * (hY.eigenvectorBasis s).ofLp u) ^ 2 <
          ∑ s : Fin n ⊕ Fin n, (- hY.eigenvalues r) *
            (∑ u : Fin n ⊕ Fin n, w u * (hY.eigenvectorBasis s).ofLp u) ^ 2 := by
      have hex : ∃ s₀ : Fin n ⊕ Fin n,
          0 < (∑ u : Fin n ⊕ Fin n, w u * (hY.eigenvectorBasis s₀).ofLp u) ^ 2 := by
        by_contra hnone
        push Not at hnone
        have hzero :
            ∑ s : Fin n ⊕ Fin n,
              (∑ u : Fin n ⊕ Fin n, w u * (hY.eigenvectorBasis s).ofLp u) ^ 2 = 0 :=
          Finset.sum_eq_zero fun s _ =>
            le_antisymm (hnone s) (sq_nonneg _)
        linarith
      obtain ⟨s₀, hs₀⟩ := hex
      refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s₀, Finset.mem_univ s₀, ?_⟩
      · exact mul_le_mul_of_nonneg_right (hstrict s).le (sq_nonneg _)
      · exact mul_lt_mul_of_pos_right (hstrict s₀) hs₀
    rw [← Finset.mul_sum, hpar, mul_one] at hle
    linarith

private lemma exp_mul_norm_le_trExp_dil {n : ℕ} (hn : 0 < n) (X : Matrix (Fin n) (Fin n) ℝ)
    (θ : ℝ) (hθ : 0 < θ) :
    Real.exp (θ * ‖X‖) ≤ trExp (dil X) (dil_isHermitian X) θ := by
  obtain ⟨r, hr⟩ := exists_eigenvalue_ge_norm hn X
  calc
    Real.exp (θ * ‖X‖) ≤ Real.exp (θ * (dil_isHermitian X).eigenvalues r) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr hθ.le)
    _ ≤ ∑ s : Fin n ⊕ Fin n, Real.exp (θ * (dil_isHermitian X).eigenvalues s) :=
      Finset.single_le_sum (f := fun s => Real.exp (θ * (dil_isHermitian X).eigenvalues s))
        (fun s _ => (Real.exp_pos _).le) (Finset.mem_univ r)

end Dilation

section SwitchCombinatorics

private def swapRow {n : ℕ} (S : Finset (Fin n)) (a b : Fin n) : Finset (Fin n) :=
  insert b (S.erase a)

private def swapTable {n : ℕ} (A : Table n) (i k a b : Fin n) : Table n :=
  fun r => if r = i then swapRow (A i) a b else if r = k then swapRow (A k) b a else A r

private lemma card_sdiff_eq {n d : ℕ} {A : Table n} (hA : A ∈ tables n d) (i k : Fin n) :
    (A i \ A k).card = (A k \ A i).card := by
  have hcard : ∀ r, (A r).card = d := (Finset.mem_filter.mp hA).2.1
  have h1 := Finset.card_sdiff_add_card_inter (A i) (A k)
  have h2 := Finset.card_sdiff_add_card_inter (A k) (A i)
  rw [Finset.inter_comm] at h2
  rw [hcard i] at h1
  rw [hcard k] at h2
  omega

private lemma swapTable_mem {n d : ℕ} {A : Table n} (hA : A ∈ tables n d)
    {i k a b : Fin n} (ha : a ∈ A i \ A k) (hb : b ∈ A k \ A i) :
    swapTable A i k a b ∈ tables n d := by
  obtain ⟨hai, hak⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hbk, hbi⟩ := Finset.mem_sdiff.mp hb
  have hik : i ≠ k := fun h => hak (h ▸ hai)
  have hab : a ≠ b := fun h => hbi (h ▸ hai)
  have hrow : ∀ r, (A r).card = d := (Finset.mem_filter.mp hA).2.1
  have hcol : ∀ j, (Finset.univ.filter (fun r => j ∈ A r)).card = d :=
    (Finset.mem_filter.mp hA).2.2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
  · intro r
    by_cases hri : r = i
    · subst hri
      have hnb : b ∉ (A r).erase a := fun h => hbi (Finset.mem_of_mem_erase h)
      simp only [swapTable, ↓reduceIte, swapRow, Finset.card_insert_of_notMem hnb,
        Finset.card_erase_of_mem hai]
      have hpos : 0 < (A r).card := Finset.card_pos.mpr ⟨a, hai⟩
      have hr := hrow r
      omega
    · by_cases hrk : r = k
      · subst hrk
        have hna : a ∉ (A r).erase b := fun h => hak (Finset.mem_of_mem_erase h)
        simp only [swapTable, hri, ↓reduceIte, swapRow, Finset.card_insert_of_notMem hna,
          Finset.card_erase_of_mem hbk]
        have hpos : 0 < (A r).card := Finset.card_pos.mpr ⟨b, hbk⟩
        have hr := hrow r
        omega
      · simp [swapTable, hri, hrk, hrow r]
  · intro j
    by_cases hja : j = a
    · subst hja
      have hfilt :
          Finset.univ.filter (fun r => j ∈ swapTable A i k j b r) =
            insert k ((Finset.univ.filter (fun r => j ∈ A r)).erase i) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase]
        by_cases hri : r = i
        · subst hri
          simp [swapTable, swapRow, hab, hik]
        · by_cases hrk : r = k
          · subst hrk
            simp [swapTable, swapRow, hri]
          · simp [swapTable, hri, hrk]
      rw [hfilt]
      have hki : k ∉ (Finset.univ.filter (fun r => j ∈ A r)).erase i := by
        simp [hak]
      have hi_mem : i ∈ Finset.univ.filter (fun r => j ∈ A r) := by simp [hai]
      rw [Finset.card_insert_of_notMem hki, Finset.card_erase_of_mem hi_mem]
      have hpos : 0 < (Finset.univ.filter (fun r => j ∈ A r)).card :=
        Finset.card_pos.mpr ⟨i, hi_mem⟩
      have hj := hcol j
      omega
    · by_cases hjb : j = b
      · subst hjb
        have hfilt :
            Finset.univ.filter (fun r => j ∈ swapTable A i k a j r) =
              insert i ((Finset.univ.filter (fun r => j ∈ A r)).erase k) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_erase]
          by_cases hri : r = i
          · subst hri
            simp [swapTable, swapRow]
          · by_cases hrk : r = k
            · subst hrk
              simp [swapTable, swapRow, hri, hja]
            · simp [swapTable, hri, hrk]
        rw [hfilt]
        have hik_n : i ∉ (Finset.univ.filter (fun r => j ∈ A r)).erase k := by
          simp [hbi]
        have hk_mem : k ∈ Finset.univ.filter (fun r => j ∈ A r) := by simp [hbk]
        rw [Finset.card_insert_of_notMem hik_n, Finset.card_erase_of_mem hk_mem]
        have hpos : 0 < (Finset.univ.filter (fun r => j ∈ A r)).card :=
          Finset.card_pos.mpr ⟨k, hk_mem⟩
        have hj := hcol j
        omega
      · have hfilt :
            Finset.univ.filter (fun r => j ∈ swapTable A i k a b r) =
              Finset.univ.filter (fun r => j ∈ A r) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hri : r = i
          · subst hri
            simp [swapTable, swapRow, hja, hjb]
          · by_cases hrk : r = k
            · subst hrk
              simp [swapTable, swapRow, hri, hja, hjb]
            · simp [swapTable, hri, hrk]
        rw [hfilt, hcol j]

private lemma swapTable_sdiff_eq {n : ℕ} {A : Table n} {i k a b : Fin n}
    (ha : a ∈ A i \ A k) (hb : b ∈ A k \ A i) :
    swapTable A i k a b i \ swapTable A i k a b k = insert b ((A i \ A k).erase a) := by
  obtain ⟨hai, hak⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hbk, hbi⟩ := Finset.mem_sdiff.mp hb
  have hik : i ≠ k := fun h => hak (h ▸ hai)
  have hab : a ≠ b := fun h => hbi (h ▸ hai)
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, swapTable, ↓reduceIte,
    hik.symm, swapRow]
  by_cases hxb : x = b
  · subst hxb; simp [hab.symm]
  · by_cases hxa : x = a
    · subst hxa; simp [hab]
    · simp [hxa, hxb]

private lemma swapTable_sdiff_symm_eq {n : ℕ} {A : Table n} {i k a b : Fin n}
    (ha : a ∈ A i \ A k) (hb : b ∈ A k \ A i) :
    swapTable A i k a b k \ swapTable A i k a b i = insert a ((A k \ A i).erase b) := by
  obtain ⟨hai, hak⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hbk, hbi⟩ := Finset.mem_sdiff.mp hb
  have hik : i ≠ k := fun h => hak (h ▸ hai)
  have hab : a ≠ b := fun h => hbi (h ▸ hai)
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, swapTable, ↓reduceIte,
    hik.symm, swapRow]
  by_cases hxa : x = a
  · subst hxa; simp [hab]
  · by_cases hxb : x = b
    · subst hxb; simp [hab.symm]
    · simp [hxa, hxb]

private lemma swapTable_card_sdiff {n : ℕ} {A : Table n} {i k a b : Fin n}
    (ha : a ∈ A i \ A k) (hb : b ∈ A k \ A i) :
    (swapTable A i k a b i \ swapTable A i k a b k).card = (A i \ A k).card := by
  rw [swapTable_sdiff_eq ha hb]
  obtain ⟨_, hbi⟩ := Finset.mem_sdiff.mp hb
  have hnb : b ∉ (A i \ A k).erase a := fun h =>
    hbi (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase h)).1
  rw [Finset.card_insert_of_notMem hnb, Finset.card_erase_of_mem ha]
  have hpos : 0 < (A i \ A k).card := Finset.card_pos.mpr ⟨a, ha⟩
  omega

private lemma swapTable_involutive {n : ℕ} {A : Table n} {i k a b : Fin n}
    (ha : a ∈ A i \ A k) (hb : b ∈ A k \ A i) :
    swapTable (swapTable A i k a b) i k b a = A := by
  obtain ⟨hai, hak⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hbk, hbi⟩ := Finset.mem_sdiff.mp hb
  have hik : i ≠ k := fun h => hak (h ▸ hai)
  funext r
  by_cases hri : r = i
  · subst hri
    have hnb : b ∉ (A r).erase a := fun h => hbi (Finset.mem_of_mem_erase h)
    simp only [swapTable, ↓reduceIte, swapRow, Finset.erase_insert hnb,
      Finset.insert_erase hai]
  · by_cases hrk : r = k
    · subst hrk
      have hna : a ∉ (A r).erase b := fun h => hak (Finset.mem_of_mem_erase h)
      simp only [swapTable, hri, ↓reduceIte, swapRow, Finset.erase_insert hna,
        Finset.insert_erase hbk]
    · simp [swapTable, hri, hrk]

private def deltaVec {n : ℕ} (p q : Fin n) : Fin n → ℝ :=
  fun r => (if r = p then (1 : ℝ) else 0) - (if r = q then (1 : ℝ) else 0)

private lemma centered_sub_swapTable {n : ℕ} (d : ℕ) {A : Table n} {i k a b : Fin n}
    (ha : a ∈ A i \ A k) (hb : b ∈ A k \ A i) (r j : Fin n) :
    (centered d A - centered d (swapTable A i k a b)) r j = deltaVec i k r * deltaVec a b j := by
  obtain ⟨hai, hak⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hbk, hbi⟩ := Finset.mem_sdiff.mp hb
  have hik : i ≠ k := fun h => hak (h ▸ hai)
  have hab : a ≠ b := fun h => hbi (h ▸ hai)
  simp only [Matrix.sub_apply, centered, sub_sub_sub_cancel_right, deltaVec, swapTable, swapRow]
  by_cases hri : r = i
  · subst hri
    simp only [↓reduceIte, hik, sub_zero, one_mul, Finset.mem_insert, Finset.mem_erase]
    by_cases hja : j = a
    · subst hja; simp [hai, hab]
    · by_cases hjb : j = b
      · subst hjb; simp [hbi, hja]
      · simp [hja, hjb]
  · by_cases hrk : r = k
    · subst hrk
      simp only [hri, ↓reduceIte, zero_sub, neg_mul, one_mul, Finset.mem_insert, Finset.mem_erase]
      by_cases hja : j = a
      · subst hja; simp [hak, hab]
      · by_cases hjb : j = b
        · subst hjb; simp [hbk, hja]
        · simp [hja, hjb]
    · simp [hri, hrk]

private lemma sum_deltaVec_sq {n : ℕ} {p q : Fin n} (hpq : p ≠ q) :
    ∑ r : Fin n, (deltaVec p q r) ^ 2 = 2 := by
  have h1 : ∀ r : Fin n, (deltaVec p q r) ^ 2 =
      (if r = p then (1 : ℝ) else 0) + (if r = q then (1 : ℝ) else 0) := by
    intro r
    by_cases hrp : r = p
    · subst hrp; simp [deltaVec, hpq]
    · by_cases hrq : r = q
      · subst hrq; simp [deltaVec, hrp]
      · simp [deltaVec, hrp, hrq]
  simp_rw [h1, Finset.sum_add_distrib]
  simp
  norm_num

private lemma quad_form_dil_diff_sq {n : ℕ} (d : ℕ) {A : Table n} {i k a b : Fin n}
    (ha : a ∈ A i \ A k) (hb : b ∈ A k \ A i) (w : Fin n ⊕ Fin n → ℝ) :
    ∑ u : Fin n ⊕ Fin n, ∑ v : Fin n ⊕ Fin n,
        w u * ((dil (centered d A) - dil (centered d (swapTable A i k a b))) *
          (dil (centered d A) - dil (centered d (swapTable A i k a b)))) u v * w v =
      2 * (w (Sum.inl i) - w (Sum.inl k)) ^ 2 + 2 * (w (Sum.inr a) - w (Sum.inr b)) ^ 2 := by
  obtain ⟨hai, hak⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hbk, hbi⟩ := Finset.mem_sdiff.mp hb
  have hik : i ≠ k := fun h => hak (h ▸ hai)
  have hab : a ≠ b := fun h => hbi (h ▸ hai)
  set Δ := centered d A - centered d (swapTable A i k a b)
  rw [← dil_sub, dil_mul_dil]
  have hΔ : ∀ r j, Δ r j = deltaVec i k r * deltaVec a b j :=
    centered_sub_swapTable d ha hb
  have htop : ∀ r s : Fin n, (Δ * Δᵀ) r s = 2 * deltaVec i k r * deltaVec i k s := by
    intro r s
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hΔ]
    calc
      ∑ j : Fin n, deltaVec i k r * deltaVec a b j * (deltaVec i k s * deltaVec a b j)
        = deltaVec i k r * deltaVec i k s * ∑ j : Fin n, (deltaVec a b j) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = 2 * deltaVec i k r * deltaVec i k s := by
          rw [sum_deltaVec_sq hab]; ring
  have hbot : ∀ c e : Fin n, (Δᵀ * Δ) c e = 2 * deltaVec a b c * deltaVec a b e := by
    intro c e
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hΔ]
    calc
      ∑ r : Fin n, deltaVec i k r * deltaVec a b c * (deltaVec i k r * deltaVec a b e)
        = deltaVec a b c * deltaVec a b e * ∑ r : Fin n, (deltaVec i k r) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ = 2 * deltaVec a b c * deltaVec a b e := by
          rw [sum_deltaVec_sq hik]; ring
  simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
    mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  have hsum_lin : ∀ (f : Fin n → ℝ) (p q : Fin n),
      ∑ r : Fin n, f r * deltaVec p q r = f p - f q := by
    intro f p q
    simp [deltaVec, mul_sub, Finset.sum_sub_distrib]
  have h1 :
      ∑ r : Fin n, ∑ s : Fin n, w (Sum.inl r) * (Δ * Δᵀ) r s * w (Sum.inl s) =
        2 * (w (Sum.inl i) - w (Sum.inl k)) ^ 2 := by
    calc
      ∑ r : Fin n, ∑ s : Fin n, w (Sum.inl r) * (Δ * Δᵀ) r s * w (Sum.inl s)
        = 2 * ((∑ r : Fin n, w (Sum.inl r) * deltaVec i k r) *
            (∑ s : Fin n, w (Sum.inl s) * deltaVec i k s)) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [htop r s]; ring
      _ = 2 * (w (Sum.inl i) - w (Sum.inl k)) ^ 2 := by
          rw [hsum_lin (fun r => w (Sum.inl r)) i k]; ring
  have h2 :
      ∑ c : Fin n, ∑ e : Fin n, w (Sum.inr c) * (Δᵀ * Δ) c e * w (Sum.inr e) =
        2 * (w (Sum.inr a) - w (Sum.inr b)) ^ 2 := by
    calc
      ∑ c : Fin n, ∑ e : Fin n, w (Sum.inr c) * (Δᵀ * Δ) c e * w (Sum.inr e)
        = 2 * ((∑ c : Fin n, w (Sum.inr c) * deltaVec a b c) *
            (∑ e : Fin n, w (Sum.inr e) * deltaVec a b e)) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [hbot c e]; ring
      _ = 2 * (w (Sum.inr a) - w (Sum.inr b)) ^ 2 := by
          rw [hsum_lin (fun c => w (Sum.inr c)) a b]; ring
  rw [h1, h2]

private lemma sum_weighted_diff_eq_drift {n d : ℕ} {A : Table n}
    (x j : Fin n) :
    ∑ i : Fin n, ∑ k : Fin n,
        (1 / ((A i \ A k).card : ℝ)) *
          ∑ a ∈ A i \ A k, ∑ b ∈ A k \ A i,
            (centered d A - centered d (swapTable A i k a b)) x j =
      scaledDrift A x j := by
  unfold scaledDrift switchObs
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have hinner :
      ∑ a ∈ A i \ A k, ∑ b ∈ A k \ A i,
          (centered d A - centered d (swapTable A i k a b)) x j =
        deltaVec i k x *
          ∑ a ∈ A i \ A k, ∑ b ∈ A k \ A i,
            ((if a = j then (1 : ℝ) else 0) - (if b = j then (1 : ℝ) else 0)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [centered_sub_swapTable d ha hb x j]
    simp only [deltaVec]
    have h1 : (j = a) ↔ (a = j) := eq_comm
    have h2 : (j = b) ↔ (b = j) := eq_comm
    simp [h1, h2]
  rw [hinner]
  have hd_eq : deltaVec i k x = (if i = x then (1 : ℝ) else 0) - (if k = x then (1 : ℝ) else 0) := by
    simp only [deltaVec]
    have h1 : (x = i) ↔ (i = x) := eq_comm
    have h2 : (x = k) ↔ (k = x) := eq_comm
    simp [h1, h2]
  rw [hd_eq]
  split_ifs <;> ring

private lemma row_sdiff_sum {n d : ℕ} (hd : d ≤ n) {A : Table n} (hA : A ∈ tables n d)
    (i : Fin n) :
    ∑ k : Fin n, ((A i \ A k).card : ℝ) = (d : ℝ) * ((n : ℝ) - d) := by
  have hrow : (A i).card = d := (Finset.mem_filter.mp hA).2.1 i
  have hcol : ∀ a : Fin n, (Finset.univ.filter (fun k => a ∈ A k)).card = d :=
    (Finset.mem_filter.mp hA).2.2
  have hnat : ∑ k : Fin n, (A i \ A k).card = d * (n - d) := by
    calc
      ∑ k : Fin n, (A i \ A k).card
        = ∑ k : Fin n, ∑ a ∈ A i, if a ∉ A k then 1 else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1
          ext a
          simp [Finset.mem_sdiff]
      _ = ∑ a ∈ A i, ∑ k : Fin n, if a ∉ A k then 1 else 0 := Finset.sum_comm
      _ = ∑ a ∈ A i, (n - d) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
          have hcompl := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := fun k => a ∈ A k)
          rw [Finset.card_univ, Fintype.card_fin, hcol a] at hcompl
          omega
      _ = d * (n - d) := by rw [Finset.sum_const, smul_eq_mul, hrow]
  rw [← Nat.cast_sum, hnat, Nat.cast_mul, Nat.cast_sub hd]

private lemma variance_block_bound {n d : ℕ} (hd : d ≤ n) {A : Table n} (hA : A ∈ tables n d)
    (hH2 : ∀ (L : Fin n → Fin n → ℝ) (D : ℝ) (v : Fin n → ℝ),
      (∀ i j, 0 ≤ L i j) → (∀ i j, L i j = L j i) → (∀ i, ∑ j, L i j ≤ D) →
      (∑ i, ∑ j, L i j * (v i - v j) ^ 2) ≤ 4 * D * ∑ i, (v i) ^ 2)
    (w : Fin n ⊕ Fin n → ℝ) :
    ∑ i : Fin n, ∑ k : Fin n,
        (1 / ((A i \ A k).card : ℝ)) *
          ∑ a ∈ A i \ A k, ∑ b ∈ A k \ A i,
            (∑ u : Fin n ⊕ Fin n, ∑ v : Fin n ⊕ Fin n,
              w u * ((dil (centered d A) - dil (centered d (swapTable A i k a b))) *
                (dil (centered d A) - dil (centered d (swapTable A i k a b)))) u v * w v) ≤
      8 * ((d : ℝ) * ((n : ℝ) - d)) * ∑ u : Fin n ⊕ Fin n, (w u) ^ 2 := by
  have hrewrite :
      ∑ i : Fin n, ∑ k : Fin n,
          (1 / ((A i \ A k).card : ℝ)) *
            ∑ a ∈ A i \ A k, ∑ b ∈ A k \ A i,
              (∑ u : Fin n ⊕ Fin n, ∑ v : Fin n ⊕ Fin n,
                w u * ((dil (centered d A) - dil (centered d (swapTable A i k a b))) *
                  (dil (centered d A) - dil (centered d (swapTable A i k a b)))) u v * w v) =
        2 * (∑ i : Fin n, ∑ k : Fin n,
              ((A i \ A k).card : ℝ) * (w (Sum.inl i) - w (Sum.inl k)) ^ 2) +
        2 * (∑ a : Fin n, ∑ b : Fin n,
              (∑ i : Fin n, ∑ k : Fin n,
                if a ∈ A i \ A k ∧ b ∈ A k \ A i then 1 / ((A i \ A k).card : ℝ) else 0) *
              (w (Sum.inr a) - w (Sum.inr b)) ^ 2) := by
    have hstep1 :
        ∑ i : Fin n, ∑ k : Fin n,
            (1 / ((A i \ A k).card : ℝ)) *
              ∑ a ∈ A i \ A k, ∑ b ∈ A k \ A i,
                (∑ u : Fin n ⊕ Fin n, ∑ v : Fin n ⊕ Fin n,
                  w u * ((dil (centered d A) - dil (centered d (swapTable A i k a b))) *
                    (dil (centered d A) - dil (centered d (swapTable A i k a b)))) u v * w v) =
          2 * (∑ i : Fin n, ∑ k : Fin n,
                (1 / ((A i \ A k).card : ℝ)) *
                  ∑ a ∈ A i \ A k, ∑ b ∈ A k \ A i, (w (Sum.inl i) - w (Sum.inl k)) ^ 2) +
          2 * (∑ i : Fin n, ∑ k : Fin n,
                (1 / ((A i \ A k).card : ℝ)) *
                  ∑ a ∈ A i \ A k, ∑ b ∈ A k \ A i, (w (Sum.inr a) - w (Sum.inr b)) ^ 2) := by
      have hterm : ∀ i k : Fin n,
          (1 / ((A i \ A k).card : ℝ)) *
            ∑ a ∈ A i \ A k, ∑ b ∈ A k \ A i,
              (∑ u : Fin n ⊕ Fin n, ∑ v : Fin n ⊕ Fin n,
                w u * ((dil (centered d A) - dil (centered d (swapTable A i k a b))) *
                  (dil (centered d A) - dil (centered d (swapTable A i k a b)))) u v * w v) =
          2 * ((1 / ((A i \ A k).card : ℝ)) *
                ∑ a ∈ A i \ A k, ∑ b ∈ A k \ A i, (w (Sum.inl i) - w (Sum.inl k)) ^ 2) +
          2 * ((1 / ((A i \ A k).card : ℝ)) *
                ∑ a ∈ A i \ A k, ∑ b ∈ A k \ A i, (w (Sum.inr a) - w (Sum.inr b)) ^ 2) := by
        intro i k
        have hsum :
            ∑ a ∈ A i \ A k, ∑ b ∈ A k \ A i,
              (∑ u : Fin n ⊕ Fin n, ∑ v : Fin n ⊕ Fin n,
                w u * ((dil (centered d A) - dil (centered d (swapTable A i k a b))) *
                  (dil (centered d A) - dil (centered d (swapTable A i k a b)))) u v * w v) =
            2 * (∑ a ∈ A i \ A k, ∑ b ∈ A k \ A i, (w (Sum.inl i) - w (Sum.inl k)) ^ 2) +
            2 * (∑ a ∈ A i \ A k, ∑ b ∈ A k \ A i, (w (Sum.inr a) - w (Sum.inr b)) ^ 2) := by
          have :
              ∑ a ∈ A i \ A k, ∑ b ∈ A k \ A i,
                (∑ u : Fin n ⊕ Fin n, ∑ v : Fin n ⊕ Fin n,
                  w u * ((dil (centered d A) - dil (centered d (swapTable A i k a b))) *
                    (dil (centered d A) - dil (centered d (swapTable A i k a b)))) u v * w v) =
              ∑ a ∈ A i \ A k, ∑ b ∈ A k \ A i,
                (2 * (w (Sum.inl i) - w (Sum.inl k)) ^ 2 +
                  2 * (w (Sum.inr a) - w (Sum.inr b)) ^ 2) :=
            Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb =>
              quad_form_dil_diff_sq d ha hb w
          rw [this]
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hsum]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hstep1]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [card_sdiff_eq hA i k]
      by_cases hc : (A k \ A i).card = 0
      · simp [hc]
      · have hne : ((A k \ A i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
        field_simp [hne]
    · congr 1
      calc
        ∑ i : Fin n, ∑ k : Fin n,
            (1 / ((A i \ A k).card : ℝ)) *
              ∑ a ∈ A i \ A k, ∑ b ∈ A k \ A i, (w (Sum.inr a) - w (Sum.inr b)) ^ 2
          = ∑ i : Fin n, ∑ k : Fin n, ∑ a : Fin n, ∑ b : Fin n,
              (if a ∈ A i \ A k ∧ b ∈ A k \ A i then 1 / ((A i \ A k).card : ℝ) else 0) *
                (w (Sum.inr a) - w (Sum.inr b)) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
            have hfa : Finset.univ.filter (fun a => a ∈ A i \ A k) = A i \ A k := by
              ext a; simp
            conv_lhs => rw [Finset.mul_sum, ← hfa, Finset.sum_filter]
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases ha : a ∈ A i \ A k
            · rw [if_pos ha]
              have hfb : Finset.univ.filter (fun b => b ∈ A k \ A i) = A k \ A i := by
                ext b; simp
              conv_lhs => rw [Finset.mul_sum, ← hfb, Finset.sum_filter]
              refine Finset.sum_congr rfl fun b _ => ?_
              by_cases hb : b ∈ A k \ A i
              · rw [if_pos hb, if_pos ⟨ha, hb⟩, hfa]
              · rw [if_neg hb, if_neg (fun h => hb h.2), zero_mul]
            · rw [if_neg ha]
              symm
              refine Finset.sum_eq_zero fun b _ => ?_
              rw [if_neg (fun h => ha h.1), zero_mul]
        _ = ∑ a : Fin n, ∑ b : Fin n,
              (∑ i : Fin n, ∑ k : Fin n,
                if a ∈ A i \ A k ∧ b ∈ A k \ A i then 1 / ((A i \ A k).card : ℝ) else 0) *
              (w (Sum.inr a) - w (Sum.inr b)) ^ 2 := by
            have hswap :
                ∀ f : Fin n → Fin n → Fin n → Fin n → ℝ,
                  ∑ i, ∑ k, ∑ a, ∑ b, f i k a b = ∑ a, ∑ b, ∑ i, ∑ k, f i k a b := by
              intro f
              calc
                ∑ i, ∑ k, ∑ a, ∑ b, f i k a b
                  = ∑ i, ∑ a, ∑ k, ∑ b, f i k a b :=
                    Finset.sum_congr rfl fun i _ => Finset.sum_comm
                _ = ∑ a, ∑ i, ∑ k, ∑ b, f i k a b := Finset.sum_comm
                _ = ∑ a, ∑ i, ∑ b, ∑ k, f i k a b :=
                    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
                _ = ∑ a, ∑ b, ∑ i, ∑ k, f i k a b :=
                    Finset.sum_congr rfl fun a _ => Finset.sum_comm
            rw [hswap]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
  rw [hrewrite]
  set D : ℝ := (d : ℝ) * ((n : ℝ) - d)
  let L₁ : Fin n → Fin n → ℝ := fun i k => ((A i \ A k).card : ℝ)
  have hB1 : ∑ i : Fin n, ∑ k : Fin n, L₁ i k * (w (Sum.inl i) - w (Sum.inl k)) ^ 2 ≤
      4 * D * ∑ i : Fin n, (w (Sum.inl i)) ^ 2 := by
    refine hH2 L₁ D (fun i => w (Sum.inl i)) ?_ ?_ ?_
    · intro i k; exact Nat.cast_nonneg _
    · intro i k; simp only [L₁, card_sdiff_eq hA i k]
    · intro i; exact le_of_eq (row_sdiff_sum hd hA i)
  let L₂ : Fin n → Fin n → ℝ := fun a b =>
    ∑ i : Fin n, ∑ k : Fin n,
      if a ∈ A i \ A k ∧ b ∈ A k \ A i then 1 / ((A i \ A k).card : ℝ) else 0
  have hB2 : ∑ a : Fin n, ∑ b : Fin n, L₂ a b * (w (Sum.inr a) - w (Sum.inr b)) ^ 2 ≤
      4 * D * ∑ a : Fin n, (w (Sum.inr a)) ^ 2 := by
    refine hH2 L₂ D (fun a => w (Sum.inr a)) ?_ ?_ ?_
    · intro a b
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => ?_
      split_ifs <;> positivity
    · intro a b
      simp only [L₂]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      by_cases h1 : a ∈ A i \ A k
      · by_cases h2 : b ∈ A k \ A i
        · rw [if_pos ⟨h1, h2⟩, if_pos ⟨h2, h1⟩, card_sdiff_eq hA i k]
        · rw [if_neg (fun h => h2 h.2), if_neg (fun h => h2 h.1)]
      · rw [if_neg (fun h => h1 h.1), if_neg (fun h => h1 h.2)]
    · intro a
      have hcol : (Finset.univ.filter (fun i => a ∈ A i)).card = d :=
        (Finset.mem_filter.mp hA).2.2 a
      have hcompl : (Finset.univ.filter (fun k => a ∉ A k)).card = n - d := by
        have hc := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin n))) (p := fun k => a ∈ A k)
        rw [Finset.card_univ, Fintype.card_fin, hcol] at hc
        omega
      have hsumL2 : ∑ b : Fin n, L₂ a b = D := by
        simp only [L₂]
        rw [Finset.sum_comm]
        have hstep :
            ∑ i : Fin n, ∑ b : Fin n, ∑ k : Fin n,
                (if a ∈ A i \ A k ∧ b ∈ A k \ A i then 1 / ((A i \ A k).card : ℝ) else 0) =
              ∑ i : Fin n, ∑ k : Fin n, if a ∈ A i \ A k then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases ha : a ∈ A i \ A k
          · simp only [ha, true_and, ↓reduceIte]
            rw [← Finset.sum_filter]
            have hfb : Finset.univ.filter (fun b => b ∈ A k \ A i) = A k \ A i := by
              ext b; simp
            rw [hfb, Finset.sum_const, nsmul_eq_mul, card_sdiff_eq hA i k]
            have hpos : 0 < (A i \ A k).card := Finset.card_pos.mpr ⟨a, ha⟩
            rw [card_sdiff_eq hA i k] at hpos
            have hne : ((A k \ A i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
            field_simp [hne]
          · simp [ha]
        rw [hstep]
        have hnat :
            ∑ i : Fin n, ∑ k : Fin n, (if a ∈ A i \ A k then (1 : ℝ) else 0) =
              ((Finset.univ.filter (fun i => a ∈ A i)).card : ℝ) *
                ((Finset.univ.filter (fun k => a ∉ A k)).card : ℝ) := by
          calc
            ∑ i : Fin n, ∑ k : Fin n, (if a ∈ A i \ A k then (1 : ℝ) else 0)
              = ∑ i : Fin n, (if a ∈ A i then (1 : ℝ) else 0) *
                  ∑ k : Fin n, (if a ∉ A k then (1 : ℝ) else 0) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => ?_
                simp only [Finset.mem_sdiff]
                by_cases hi : a ∈ A i <;> by_cases hk : a ∈ A k <;> simp [hi, hk]
            _ = (∑ i : Fin n, if a ∈ A i then (1 : ℝ) else 0) *
                  (∑ k : Fin n, if a ∉ A k then (1 : ℝ) else 0) :=
                (Finset.sum_mul _ _ _).symm
            _ = ((Finset.univ.filter (fun i => a ∈ A i)).card : ℝ) *
                  ((Finset.univ.filter (fun k => a ∉ A k)).card : ℝ) := by
                simp_rw [Finset.sum_boole]
        rw [hnat, hcol, hcompl, Nat.cast_sub hd]
      exact le_of_eq hsumL2
  have hsum_w : ∑ u : Fin n ⊕ Fin n, (w u) ^ 2 =
      (∑ i : Fin n, (w (Sum.inl i)) ^ 2) + (∑ a : Fin n, (w (Sum.inr a)) ^ 2) :=
    Fintype.sum_sum_type _
  rw [hsum_w]
  linarith

private abbrev Trans (n : ℕ) := Table n × Fin n × Fin n × Fin n × Fin n

private def validTrans (n d : ℕ) : Finset (Trans n) :=
  ((tables n d) ×ˢ (Finset.univ : Finset (Fin n × Fin n × Fin n × Fin n))).filter
    fun t => t.2.2.2.1 ∈ t.1 t.2.1 \ t.1 t.2.2.1 ∧ t.2.2.2.2 ∈ t.1 t.2.2.1 \ t.1 t.2.1

private def invTrans {n : ℕ} (t : Trans n) : Trans n :=
  (swapTable t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2, t.2.1, t.2.2.1, t.2.2.2.2, t.2.2.2.1)

private lemma invTrans_mem {n d : ℕ} {t : Trans n} (ht : t ∈ validTrans n d) :
    invTrans t ∈ validTrans n d := by
  rcases t with ⟨A, i, k, a, b⟩
  simp only [validTrans, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at ht ⊢
  obtain ⟨hA, ha, hb⟩ := ht
  refine ⟨swapTable_mem hA ha hb, ?_, ?_⟩
  · simp only [invTrans]
    rw [swapTable_sdiff_eq ha hb]
    exact Finset.mem_insert_self b _
  · simp only [invTrans]
    rw [swapTable_sdiff_symm_eq ha hb]
    exact Finset.mem_insert_self a _

private lemma invTrans_involutive {n d : ℕ} {t : Trans n} (ht : t ∈ validTrans n d) :
    invTrans (invTrans t) = t := by
  rcases t with ⟨A, i, k, a, b⟩
  simp only [validTrans, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at ht
  obtain ⟨_, ha, hb⟩ := ht
  simp only [invTrans, swapTable_involutive ha hb]

private lemma sum_validTrans_eq {n d : ℕ} (F : Trans n → ℝ) :
    ∑ t ∈ validTrans n d, F t =
      ∑ A ∈ tables n d, ∑ i : Fin n, ∑ k : Fin n,
        ∑ a ∈ A i \ A k, ∑ b ∈ A k \ A i, F (A, i, k, a, b) := by
  classical
  simp only [validTrans, Finset.sum_filter, Finset.sum_product,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun k _ => ?_
  have hfa : Finset.univ.filter (fun a => a ∈ A i \ A k) = A i \ A k := by ext a; simp
  have hfb : Finset.univ.filter (fun b => b ∈ A k \ A i) = A k \ A i := by ext b; simp
  conv_rhs => rw [← hfa, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ A i \ A k
  · rw [if_pos ha]
    conv_rhs => rw [← hfb, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b ∈ A k \ A i
    · rw [if_pos ⟨ha, hb⟩, if_pos hb]
    · rw [if_neg (fun h => hb h.2), if_neg hb]
  · rw [if_neg ha]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg (fun h => ha h.1)]

private lemma sum_validTrans_inv {n d : ℕ} (F : Trans n → ℝ) :
    ∑ t ∈ validTrans n d, F (invTrans t) = ∑ t ∈ validTrans n d, F t := by
  refine Finset.sum_bij' (fun t _ => invTrans t) (fun t _ => invTrans t)
    (fun t ht => invTrans_mem ht) (fun t ht => invTrans_mem ht)
    (fun t ht => invTrans_involutive ht) (fun t ht => invTrans_involutive ht)
    (fun _ _ => rfl)

end SwitchCombinatorics

section MainProof

private lemma trace_moment_bound (n d : ℕ) (hn : 0 < n) (hd : d ≤ n)
    (hH1 : ∀ A ∈ tables n d, ∀ x j, scaledDrift A x j = 2 * n * centered d A x j)
    (hH2 : ∀ (L : Fin n → Fin n → ℝ) (D : ℝ) (v : Fin n → ℝ),
      (∀ i j, 0 ≤ L i j) → (∀ i j, L i j = L j i) → (∀ i, ∑ j, L i j ≤ D) →
      (∑ i, ∑ j, L i j * (v i - v j) ^ 2) ≤ 4 * D * ∑ i, (v i) ^ 2)
    (θ : ℝ) (hθ : 0 < θ) :
    (∑ A ∈ tables n d, Real.exp (θ * ‖centered d A‖)) ≤
      ((tables n d).card : ℝ) * (2 * n) * Real.exp (θ ^ 2 * (d * (1 - (d : ℝ) / n))) := by
  let Y : Table n → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fun A => dil (centered d A)
  let hY : ∀ A : Table n, (Y A).IsHermitian := fun A => dil_isHermitian (centered d A)
  let m : ℝ → ℝ := fun t => ∑ A ∈ tables n d, trExp (Y A) (hY A) t
  let c : ℝ := (d : ℝ) * (1 - (d : ℝ) / n)
  have hm_deriv : ∀ t : ℝ, HasDerivAt m
      (∑ A ∈ tables n d, (Y A * matExp (Y A) (hY A) t).trace) t := by
    intro t
    exact HasDerivAt.fun_sum fun A _ => hasDerivAt_trExp (Y A) (hY A) t
  have hm_ineq : ∀ t : ℝ, 0 ≤ t →
      (∑ A ∈ tables n d, (Y A * matExp (Y A) (hY A) t).trace) ≤ 2 * t * c * m t := by
    intro t ht
    have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
    suffices h2n :
        (2 * (n : ℝ)) * (∑ A ∈ tables n d, (Y A * matExp (Y A) (hY A) t).trace) ≤
          (2 * (n : ℝ)) * (2 * t * c * m t) by
      exact le_of_mul_le_mul_left h2n h2n_pos
    -- Step 1: Express 2n * m'(t) as a sum over validTrans using H1
    let weight : Trans n → ℝ := fun tr => 1 / ((tr.1 tr.2.1 \ tr.1 tr.2.2.1).card : ℝ)
    let target : Trans n → Table n := fun tr =>
      swapTable tr.1 tr.2.1 tr.2.2.1 tr.2.2.2.1 tr.2.2.2.2
    have hstep1 :
        (2 * (n : ℝ)) * (∑ A ∈ tables n d, (Y A * matExp (Y A) (hY A) t).trace) =
          ∑ tr ∈ validTrans n d,
            weight tr * ((Y tr.1 - Y (target tr)) * matExp (Y tr.1) (hY tr.1) t).trace := by
      rw [Finset.mul_sum, sum_validTrans_eq]
      refine Finset.sum_congr rfl fun A hA => ?_
      have hmat :
          (2 * (n : ℝ)) • Y A =
            ∑ i : Fin n, ∑ k : Fin n,
              (1 / ((A i \ A k).card : ℝ)) •
                ∑ a ∈ A i \ A k, ∑ b ∈ A k \ A i,
                  (Y A - Y (swapTable A i k a b)) := by
        have hcen :
            (2 * (n : ℝ)) • centered d A =
              ∑ i : Fin n, ∑ k : Fin n,
                (1 / ((A i \ A k).card : ℝ)) •
                  ∑ a ∈ A i \ A k, ∑ b ∈ A k \ A i,
                    (centered d A - centered d (swapTable A i k a b)) := by
          ext x j
          simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
          rw [← hH1 A hA x j, ← sum_weighted_diff_eq_drift x j]
        calc
          (2 * (n : ℝ)) • Y A = dil ((2 * (n : ℝ)) • centered d A) := (dil_smul _ _).symm
          _ = dil (∑ i : Fin n, ∑ k : Fin n,
                (1 / ((A i \ A k).card : ℝ)) •
                  ∑ a ∈ A i \ A k, ∑ b ∈ A k \ A i,
                    (centered d A - centered d (swapTable A i k a b))) := by rw [hcen]
          _ = ∑ i : Fin n, ∑ k : Fin n,
                (1 / ((A i \ A k).card : ℝ)) •
                  ∑ a ∈ A i \ A k, ∑ b ∈ A k \ A i,
                    (Y A - Y (swapTable A i k a b)) := by
              simp_rw [dil_sum, dil_smul, dil_sum, dil_sub]; rfl
      calc
        (2 * (n : ℝ)) * (Y A * matExp (Y A) (hY A) t).trace
          = (((2 * (n : ℝ)) • Y A) * matExp (Y A) (hY A) t).trace := by
            rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        _ = ((∑ i : Fin n, ∑ k : Fin n,
              (1 / ((A i \ A k).card : ℝ)) •
                ∑ a ∈ A i \ A k, ∑ b ∈ A k \ A i,
                  (Y A - Y (swapTable A i k a b))) * matExp (Y A) (hY A) t).trace := by
            rw [hmat]
        _ = ∑ i : Fin n, ∑ k : Fin n, ∑ a ∈ A i \ A k, ∑ b ∈ A k \ A i,
              weight (A, i, k, a, b) *
                ((Y A - Y (swapTable A i k a b)) * matExp (Y A) (hY A) t).trace := by
            simp only [Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
              smul_eq_mul, Finset.mul_sum, weight]
    -- Step 2: Symmetrize via the involution invTrans
    have hweight_inv : ∀ tr ∈ validTrans n d, weight (invTrans tr) = weight tr := by
      intro tr htr
      rcases tr with ⟨A, i, k, a, b⟩
      simp only [validTrans, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true] at htr
      simp only [weight, invTrans, swapTable_card_sdiff htr.2.1 htr.2.2]
    have htarget_inv : ∀ tr ∈ validTrans n d, target (invTrans tr) = tr.1 := by
      intro tr htr
      rcases tr with ⟨A, i, k, a, b⟩
      simp only [validTrans, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true] at htr
      simp only [target, invTrans, swapTable_involutive htr.2.1 htr.2.2]
    have hsym_copy :
        ∑ tr ∈ validTrans n d,
            weight tr * ((Y tr.1 - Y (target tr)) * matExp (Y tr.1) (hY tr.1) t).trace =
          - ∑ tr ∈ validTrans n d,
              weight tr * ((Y tr.1 - Y (target tr)) * matExp (Y (target tr)) (hY (target tr)) t).trace := by
      rw [← sum_validTrans_inv (fun tr =>
        weight tr * ((Y tr.1 - Y (target tr)) * matExp (Y tr.1) (hY tr.1) t).trace)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun tr htr => ?_
      rw [hweight_inv tr htr, htarget_inv tr htr]
      have hsrc : (invTrans tr).1 = target tr := rfl
      rw [hsrc]
      have hneg : Y (target tr) - Y tr.1 = - (Y tr.1 - Y (target tr)) := by abel
      rw [hneg, Matrix.neg_mul, Matrix.trace_neg, mul_neg]
    have hstep2 :
        ∑ tr ∈ validTrans n d,
            weight tr * ((Y tr.1 - Y (target tr)) * matExp (Y tr.1) (hY tr.1) t).trace =
          (1 / 2) * ∑ tr ∈ validTrans n d,
            weight tr *
              ((Y tr.1 - Y (target tr)) *
                (matExp (Y tr.1) (hY tr.1) t - matExp (Y (target tr)) (hY (target tr)) t)).trace := by
      have hcomb :
          ∑ tr ∈ validTrans n d,
              weight tr *
                ((Y tr.1 - Y (target tr)) *
                  (matExp (Y tr.1) (hY tr.1) t - matExp (Y (target tr)) (hY (target tr)) t)).trace =
            (∑ tr ∈ validTrans n d,
              weight tr * ((Y tr.1 - Y (target tr)) * matExp (Y tr.1) (hY tr.1) t).trace) -
            (∑ tr ∈ validTrans n d,
              weight tr * ((Y tr.1 - Y (target tr)) *
                matExp (Y (target tr)) (hY (target tr)) t).trace) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun tr _ => ?_
        rw [Matrix.mul_sub, Matrix.trace_sub, mul_sub]
      linarith
    -- Step 3: Apply the matrix Stein-pair inequality
    have hstep3 :
        (1 / 2) * ∑ tr ∈ validTrans n d,
            weight tr *
              ((Y tr.1 - Y (target tr)) *
                (matExp (Y tr.1) (hY tr.1) t - matExp (Y (target tr)) (hY (target tr)) t)).trace ≤
          (t / 4) * ∑ tr ∈ validTrans n d,
            weight tr *
              (((Y tr.1 - Y (target tr)) * (Y tr.1 - Y (target tr))) *
                (matExp (Y tr.1) (hY tr.1) t + matExp (Y (target tr)) (hY (target tr)) t)).trace := by
      have hsum_le :
          ∑ tr ∈ validTrans n d,
              weight tr *
                ((Y tr.1 - Y (target tr)) *
                  (matExp (Y tr.1) (hY tr.1) t - matExp (Y (target tr)) (hY (target tr)) t)).trace ≤
            ∑ tr ∈ validTrans n d,
              weight tr * ((t / 2) *
                (((Y tr.1 - Y (target tr)) * (Y tr.1 - Y (target tr))) *
                  (matExp (Y tr.1) (hY tr.1) t + matExp (Y (target tr)) (hY (target tr)) t)).trace) := by
        refine Finset.sum_le_sum fun tr _ => ?_
        have hw0 : 0 ≤ weight tr := by simp only [weight]; positivity
        exact mul_le_mul_of_nonneg_left
          (stein_pair_trace_le (Y tr.1) (Y (target tr)) (hY tr.1) (hY (target tr)) t ht) hw0
      have hfactor :
          ∑ tr ∈ validTrans n d,
              weight tr * ((t / 2) *
                (((Y tr.1 - Y (target tr)) * (Y tr.1 - Y (target tr))) *
                  (matExp (Y tr.1) (hY tr.1) t + matExp (Y (target tr)) (hY (target tr)) t)).trace) =
            (t / 2) * ∑ tr ∈ validTrans n d,
              weight tr *
                (((Y tr.1 - Y (target tr)) * (Y tr.1 - Y (target tr))) *
                  (matExp (Y tr.1) (hY tr.1) t + matExp (Y (target tr)) (hY (target tr)) t)).trace := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun tr _ => by ring
      linarith
    -- Step 4: Collapse the two matExp terms via invTrans
    have hstep4 :
        (t / 4) * ∑ tr ∈ validTrans n d,
            weight tr *
              (((Y tr.1 - Y (target tr)) * (Y tr.1 - Y (target tr))) *
                (matExp (Y tr.1) (hY tr.1) t + matExp (Y (target tr)) (hY (target tr)) t)).trace =
          (t / 2) * ∑ tr ∈ validTrans n d,
            weight tr *
              (((Y tr.1 - Y (target tr)) * (Y tr.1 - Y (target tr))) *
                matExp (Y tr.1) (hY tr.1) t).trace := by
      have hsplit :
          ∑ tr ∈ validTrans n d,
              weight tr *
                (((Y tr.1 - Y (target tr)) * (Y tr.1 - Y (target tr))) *
                  (matExp (Y tr.1) (hY tr.1) t + matExp (Y (target tr)) (hY (target tr)) t)).trace =
            (∑ tr ∈ validTrans n d,
              weight tr * (((Y tr.1 - Y (target tr)) * (Y tr.1 - Y (target tr))) *
                matExp (Y tr.1) (hY tr.1) t).trace) +
            (∑ tr ∈ validTrans n d,
              weight tr * (((Y tr.1 - Y (target tr)) * (Y tr.1 - Y (target tr))) *
                matExp (Y (target tr)) (hY (target tr)) t).trace) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun tr _ => ?_
        rw [Matrix.mul_add, Matrix.trace_add, mul_add]
      have hsame :
          ∑ tr ∈ validTrans n d,
              weight tr * (((Y tr.1 - Y (target tr)) * (Y tr.1 - Y (target tr))) *
                matExp (Y (target tr)) (hY (target tr)) t).trace =
            ∑ tr ∈ validTrans n d,
              weight tr * (((Y tr.1 - Y (target tr)) * (Y tr.1 - Y (target tr))) *
                matExp (Y tr.1) (hY tr.1) t).trace := by
        rw [← sum_validTrans_inv (fun tr =>
          weight tr * (((Y tr.1 - Y (target tr)) * (Y tr.1 - Y (target tr))) *
            matExp (Y tr.1) (hY tr.1) t).trace)]
        refine Finset.sum_congr rfl fun tr htr => ?_
        rw [hweight_inv tr htr, htarget_inv tr htr]
        have hsrc : (invTrans tr).1 = target tr := rfl
        rw [hsrc]
        have hsq :
            (Y (target tr) - Y tr.1) * (Y (target tr) - Y tr.1) =
              (Y tr.1 - Y (target tr)) * (Y tr.1 - Y (target tr)) := by
          have : Y (target tr) - Y tr.1 = - (Y tr.1 - Y (target tr)) := by abel
          rw [this, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
        rw [hsq]
      rw [hsplit, hsame]
      ring
    -- Step 5: Bound each A's variance trace using variance_block_bound (H2)
    have hstep5 :
        ∑ tr ∈ validTrans n d,
            weight tr *
              (((Y tr.1 - Y (target tr)) * (Y tr.1 - Y (target tr))) *
                matExp (Y tr.1) (hY tr.1) t).trace ≤
          8 * ((d : ℝ) * ((n : ℝ) - d)) * m t := by
      rw [sum_validTrans_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun A hA => ?_
      have htrace_A :
          ∑ i : Fin n, ∑ k : Fin n, ∑ a ∈ A i \ A k, ∑ b ∈ A k \ A i,
              weight (A, i, k, a, b) *
                (((Y A - Y (swapTable A i k a b)) * (Y A - Y (swapTable A i k a b))) *
                  matExp (Y A) (hY A) t).trace =
            ∑ r : Fin n ⊕ Fin n, Real.exp (t * (hY A).eigenvalues r) *
              (∑ i : Fin n, ∑ k : Fin n, (1 / ((A i \ A k).card : ℝ)) *
                ∑ a ∈ A i \ A k, ∑ b ∈ A k \ A i,
                  (∑ u : Fin n ⊕ Fin n, ∑ v : Fin n ⊕ Fin n,
                    ((hY A).eigenvectorBasis r).ofLp u *
                      ((Y A - Y (swapTable A i k a b)) * (Y A - Y (swapTable A i k a b))) u v *
                    ((hY A).eigenvectorBasis r).ofLp v)) := by
        let Q : Fin n → Fin n → Fin n → Fin n → (Fin n ⊕ Fin n) → ℝ := fun i k a b r =>
          ∑ u : Fin n ⊕ Fin n, ∑ v : Fin n ⊕ Fin n,
            ((hY A).eigenvectorBasis r).ofLp u *
              ((Y A - Y (swapTable A i k a b)) * (Y A - Y (swapTable A i k a b))) u v *
            ((hY A).eigenvectorBasis r).ofLp v
        have htr : ∀ i k a b : Fin n,
            weight (A, i, k, a, b) *
              (((Y A - Y (swapTable A i k a b)) * (Y A - Y (swapTable A i k a b))) *
                matExp (Y A) (hY A) t).trace =
            ∑ r : Fin n ⊕ Fin n,
              Real.exp (t * (hY A).eigenvalues r) * (weight (A, i, k, a, b) * Q i k a b r) := by
          intro i k a b
          rw [trace_mul_matExp _ (Y A) (hY A) t, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by simp only [Q]; ring
        simp_rw [htr]
        have hpush : ∀ (f : Fin n → Fin n → Fin n → Fin n → (Fin n ⊕ Fin n) → ℝ),
            ∑ i : Fin n, ∑ k : Fin n, ∑ a ∈ A i \ A k, ∑ b ∈ A k \ A i, ∑ r : Fin n ⊕ Fin n, f i k a b r =
              ∑ r : Fin n ⊕ Fin n, ∑ i : Fin n, ∑ k : Fin n, ∑ a ∈ A i \ A k, ∑ b ∈ A k \ A i, f i k a b r := by
          intro f
          calc
            ∑ i, ∑ k, ∑ a ∈ A i \ A k, ∑ b ∈ A k \ A i, ∑ r, f i k a b r
              = ∑ i, ∑ k, ∑ a ∈ A i \ A k, ∑ r, ∑ b ∈ A k \ A i, f i k a b r :=
                Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
                  Finset.sum_congr rfl fun a _ => Finset.sum_comm
            _ = ∑ i, ∑ k, ∑ r, ∑ a ∈ A i \ A k, ∑ b ∈ A k \ A i, f i k a b r :=
                Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
            _ = ∑ i, ∑ r, ∑ k, ∑ a ∈ A i \ A k, ∑ b ∈ A k \ A i, f i k a b r :=
                Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ r, ∑ i, ∑ k, ∑ a ∈ A i \ A k, ∑ b ∈ A k \ A i, f i k a b r :=
                Finset.sum_comm
        rw [hpush]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      rw [htrace_A, trExp, Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      have hvb := variance_block_bound hd hA hH2 (fun u => ((hY A).eigenvectorBasis r).ofLp u)
      rw [sum_eigenvector_sq_eq_one (Y A) (hY A) r, mul_one] at hvb
      have hmul := mul_le_mul_of_nonneg_left hvb (Real.exp_pos (t * (hY A).eigenvalues r)).le
      linarith
    have hcoeff : (t / 2) * (8 * ((d : ℝ) * ((n : ℝ) - d)) * m t) =
        (2 * (n : ℝ)) * (2 * t * c * m t) := by
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      simp only [c]
      field_simp [hn_ne]
      ring
    have h5mul := mul_le_mul_of_nonneg_left hstep5 (by linarith : 0 ≤ t / 2)
    linarith
  -- Step 6: Grönwall integration via antitoneOn_of_deriv_nonpos
  let g : ℝ → ℝ := fun t => m t * Real.exp (- (t ^ 2 * c))
  have hg_deriv : ∀ t : ℝ, HasDerivAt g
      (((∑ A ∈ tables n d, (Y A * matExp (Y A) (hY A) t).trace) - 2 * t * c * m t) *
        Real.exp (- (t ^ 2 * c))) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => - (s ^ 2 * c)) (- (2 * t * c)) t := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact (hsq.mul_const c).neg
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (- (s ^ 2 * c)))
        (Real.exp (- (t ^ 2 * c)) * (- (2 * t * c))) t :=
      h1.exp
    exact ((hm_deriv t).mul h2).congr_deriv (by ring)
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact (Differentiable.continuous fun t => (hg_deriv t).differentiableAt).continuousOn
    · exact fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      rw [(hg_deriv t).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm_ineq t ht0)) (Real.exp_pos _).le
  have hg_le : g θ ≤ g 0 := hg_anti (Set.mem_Ici.mpr le_rfl) hθ.le hθ.le
  have hg0 : g 0 = ((tables n d).card : ℝ) * (2 * n) := by
    simp only [g, m, trExp, zero_mul, Real.exp_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul, mul_one, zero_pow two_ne_zero, neg_zero]
    push_cast
    ring
  rw [hg0] at hg_le
  have hm_le : m θ ≤ ((tables n d).card : ℝ) * (2 * n) * Real.exp (θ ^ 2 * c) := by
    have hmul := mul_le_mul_of_nonneg_right hg_le (Real.exp_pos (θ ^ 2 * c)).le
    have hcancel : g θ * Real.exp (θ ^ 2 * c) = m θ := by
      simp only [g, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    linarith
  calc
    ∑ A ∈ tables n d, Real.exp (θ * ‖centered d A‖)
      ≤ m θ := Finset.sum_le_sum fun A _ => exp_mul_norm_le_trExp_dil hn (centered d A) θ hθ
    _ ≤ ((tables n d).card : ℝ) * (2 * n) * Real.exp (θ ^ 2 * c) := hm_le

end MainProof

end OMA.P_mo_193713_R1_H3

theorem OMA.solution : OMA.R_mo_193713_R1.H3 :=
  OMA.P_mo_193713_R1_H3.trace_moment_bound
