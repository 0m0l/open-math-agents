import OMAStatements.S_mo_428881
/- Carlo Beenakker's comment of 2022-08-21 points to an existing expression.
The finite Hermite coefficient formula below is derived by differentiating the
Gaussian moment-generating function. -/

open Complex ProbabilityTheory MeasureTheory OMA.S_mo_428881
open scoped Topology NNReal

namespace FourierHermiteProof

noncomputable abbrev G := gaussianReal 0 (1/2 : ℝ≥0)

theorem moment (j : ℕ) (z : ℂ) :
    (∫ x : ℝ, (x : ℂ)^j * exp (z*x) ∂G) =
    (I/2)^j * (H j).eval (-I*z/2) * exp (z^2/4) := by
  have hmem : z.re ∈ interior (integrableExpSet id G) := by
    simp [G, integrableExpSet_id_gaussianReal]
  refine (iteratedDeriv_complexMGF (X := id) hmem j).symm.trans ?_
  have hg : complexMGF id G = fun w : ℂ => exp (w^2/4) := by
    funext w
    rw [complexMGF_id_gaussianReal]
    congr 1
    push_cast
    ring
  rw [hg]
  suffices hh : ∀ w : ℂ, iteratedDeriv j (fun v : ℂ => exp (v^2/4)) w =
      (I/2)^j * (H j).eval (-I*w/2) * exp (w^2/4) from hh z
  induction j with
  | zero => intro w; simp [H]
  | succ j ih =>
    intro w
    rw [iteratedDeriv_succ, funext ih]
    have ha : HasDerivAt (fun v : ℂ => -I*v/2) (-I/2) w := by
      exact (((hasDerivAt_id w).const_mul (-I)).div_const 2).congr_deriv (by ring)
    have hb : HasDerivAt (fun v : ℂ => v^2/4) (w/2) w := by
      exact ((hasDerivAt_pow 2 w).div_const 4).congr_deriv (by ring)
    have hd := ((((H j).hasDerivAt _).comp w ha).const_mul ((I/2)^j)).mul hb.cexp
    refine hd.deriv.trans ?_
    simp only [Function.comp_apply, H, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, pow_succ]
    ring_nf
    simp [I_sq]
    ring

theorem polyMoment (P : Polynomial ℂ) (z : ℂ) :
    (∫ x : ℝ, P.eval (x : ℂ) * exp (z*x) ∂G) =
    P.sum (fun j a => a * ((I/2)^j * (H j).eval (-I*z/2) * exp (z^2/4))) := by
  classical
  have hm : z.re ∈ interior (integrableExpSet id G) := by simp [G, integrableExpSet_id_gaussianReal]
  have h (j : ℕ) : Integrable (fun x : ℝ => (x : ℂ)^j * exp (z*x)) G :=
    integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet (X := id) hm j
  simp_rw [Polynomial.eval_eq_sum, Polynomial.sum, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul, moment, Polynomial.eval_eq_sum]
    simp only [Polynomial.sum, mul_assoc]
  · exact fun j _ => (h j).const_mul _

end FourierHermiteProof

open FourierHermiteProof

theorem OMA.solution : type_of% @OMA.S_mo_428881.main := by
  intro n m k
  let P := H n * H m
  let z := -(I * (k : ℂ))
  let C := (Real.sqrt Real.pi : ℂ) / (D n * D m)
  have h := polyMoment P z
  have harg : -I*z/2 = -(k : ℂ)/2 := by dsimp [z]; ring_nf; simp [I_sq]; ring
  have hpow : z^2/4 = -((k : ℂ)^2)/4 := by dsimp [z]; ring_nf; simp [I_sq]; ring
  rw [harg, hpow] at h
  rw [← h]
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1/2:ℝ≥0) ≠ 0), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have hd : gaussianPDFReal 0 (1/2:ℝ≥0) x = (Real.sqrt Real.pi)⁻¹ * Real.exp (-x^2) := by
    unfold gaussianPDFReal
    norm_num
    ring_nf
    field_simp
  have hpos : (Real.sqrt Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have he : Real.exp (-x^2/2) * Real.exp (-x^2/2) = Real.exp (-x^2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hDn : D n ≠ 0 := by unfold D; exact ofReal_ne_zero.mpr (by positivity)
  have hDm : D m ≠ 0 := by unfold D; exact ofReal_ne_zero.mpr (by positivity)
  simp only [psi, hd, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv, P,
    Polynomial.eval_mul, z]
  rw [← he, Complex.ofReal_mul]
  field_simp [hpos, hDn, hDm]
