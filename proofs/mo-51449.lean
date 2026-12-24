import OMAStatements.S_mo_51449
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace OMA.S_mo_51449_Proof

open NormedSpace
open scoped Topology

private lemma commuting_exp_hasDerivAt {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (A B : 𝔸) (w : ℝ → ℝ) (t w' : ℝ)
    (hAB : A * B = B * A) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s : ℝ => exp (s • A + w s • B))
      ((A + w' • B) * exp (t • A + w t • B)) t := by
  let : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  have hcomm (s : ℝ) : Commute (s • A) (w s • B) :=
    (Commute.smul_left hAB s).smul_right (w s)
  have heq : (fun s : ℝ => exp (s • A + w s • B)) =
      (fun s : ℝ => exp (s • A) * exp (w s • B)) :=
    funext fun s => exp_add_of_commute (hcomm s)
  have hf := hasDerivAt_exp_smul_const' A t
  have hg : HasDerivAt (fun s : ℝ => exp (w s • B)) ((w' • B) * exp (w t • B)) t := by
    simpa [Function.comp_def, smul_mul_assoc] using
      HasDerivAt.scomp t (hasDerivAt_exp_smul_const' B (w t)) hw
  have hc : Commute (exp (t • A)) (w' • B) :=
    ((Commute.smul_left hAB t).smul_right w').exp_left
  rw [heq, exp_add_of_commute (hcomm t), add_mul]
  have hprod := hf.mul hg
  change HasDerivAt (fun s : ℝ => exp (s • A) * exp (w s • B)) _ t at hprod
  rw [← mul_assoc (exp (t • A)) (w' • B), hc.eq] at hprod
  simpa only [mul_assoc] using hprod

private abbrev M := Matrix (Fin 2) (Fin 2) ℝ

private lemma exp_smul_idempotent (a : ℝ) (P : M) (hP : P * P = P) :
    exp (a • P) = 1 + (Real.exp a - 1) • P := by
  have hpow (n : ℕ) : P ^ (n + 1) = P := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, hP]
  have hscalar : HasSum (fun n : ℕ => a ^ n / (n.factorial : ℝ)) (Real.exp a) := by
    rw [Real.exp_eq_exp_ℝ]
    exact expSeries_div_hasSum_exp a
  have hzero : HasSum (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) 1 :=
    hasSum_ite_eq 0 1
  have hone : HasSum (fun n : ℕ => if n = 0 then (1 : M) else 0) 1 :=
    hasSum_ite_eq 0 1
  have hterms :
      (fun n : ℕ => (n.factorial : ℝ)⁻¹ • (a • P) ^ n) =
        fun n => (if n = 0 then (1 : M) else 0) +
          (a ^ n / (n.factorial : ℝ) - (if n = 0 then 1 else 0)) • P := by
    funext n
    cases n with
    | zero => simp
    | succ n => simp [smul_pow, hpow, smul_smul, div_eq_mul_inv, mul_comm]
  simp only [exp_eq_tsum ℝ, hterms]
  exact (hone.add ((hscalar.sub hzero).smul_const P)).tsum_eq

private lemma exp_upper_tri (s : ℝ) (hs : s ≠ 0) :
    exp (!![s ^ 2, s; (0 : ℝ), 0] : M) =
      !![Real.exp (s ^ 2), (Real.exp (s ^ 2) - 1) / s; 0, 1] := by
  let P : M := !![1, s⁻¹; 0, 0]
  have hP : P * P = P := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  have hsmul : (!![s ^ 2, s; (0 : ℝ), 0] : M) = (s ^ 2) • P := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, pow_two, hs]
  rw [hsmul, exp_smul_idempotent _ _ hP]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [P, Matrix.one_apply, div_eq_mul_inv]

private lemma noncommuting_counterexample :
    let A : M := !![0, 1; 0, 0]
    let B : M := !![1, 0; 0, 0]
    A * B ≠ B * A ∧
    deriv (fun s : ℝ => (exp (s • A + (s ^ 2) • B)) 0 1) 1 ≠
      ((A + (2 : ℝ) • B) * exp ((1 : ℝ) • A + (1 : ℝ) • B)) 0 1 := by
  intro A B
  refine ⟨?_, ?_⟩
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · have hlin (s : ℝ) : s • A + (s ^ 2) • B = !![s ^ 2, s; 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, B]
    have hev : (fun s : ℝ => (exp (s • A + (s ^ 2) • B)) 0 1) =ᶠ[𝓝 1]
        (fun s : ℝ => (Real.exp (s ^ 2) - 1) / s) := by
      filter_upwards [continuousAt_id.eventually_ne one_ne_zero] with s hs
      simp [hlin s, exp_upper_tri s hs]
    have hnum : HasDerivAt (fun s : ℝ => Real.exp (s ^ 2) - 1) (2 * Real.exp 1) 1 := by
      simpa [Function.comp_def, mul_comm] using
        ((Real.hasDerivAt_exp ((1 : ℝ) ^ 2)).comp 1 (hasDerivAt_pow 2 (1 : ℝ))).sub_const 1
    have hderiv : HasDerivAt (fun s : ℝ => (Real.exp (s ^ 2) - 1) / s)
        (Real.exp 1 + 1) 1 := by
      have h := hnum.div (hasDerivAt_id (1 : ℝ)) one_ne_zero
      have hvalue : ((2 * Real.exp 1) * 1 - (Real.exp ((1 : ℝ) ^ 2) - 1) * 1) /
          (1 : ℝ) ^ 2 = Real.exp 1 + 1 := by
        norm_num <;> ring
      change HasDerivAt (fun s : ℝ => (Real.exp (s ^ 2) - 1) / s) _ 1 at h
      simpa only [id_eq, hvalue] using h
    have hlhs : deriv (fun s : ℝ => (exp (s • A + (s ^ 2) • B)) 0 1) 1 = Real.exp 1 + 1 :=
      hev.deriv_eq.trans hderiv.deriv
    have hrhs_exp : exp ((1 : ℝ) • A + (1 : ℝ) • B) =
        !![Real.exp 1, Real.exp 1 - 1; 0, 1] := by
      simpa using (congrArg exp (hlin 1)).trans (exp_upper_tri 1 one_ne_zero)
    have hrhs : ((A + (2 : ℝ) • B) * exp ((1 : ℝ) • A + (1 : ℝ) • B)) 0 1 =
        2 * Real.exp 1 - 1 := by
      rw [hrhs_exp]
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [hlhs, hrhs]
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

end OMA.S_mo_51449_Proof

theorem OMA.solution : type_of% @OMA.S_mo_51449.main :=
  ⟨OMA.S_mo_51449_Proof.commuting_exp_hasDerivAt,
   OMA.S_mo_51449_Proof.noncommuting_counterexample⟩
