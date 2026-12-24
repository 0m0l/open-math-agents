import OMAStatements.S_mo_390384
import Mathlib

namespace OMA_H_O
open scoped Matrix

theorem dq0 (f : ℝ → ℝ) (h : ∀ s, f s = f 0 + (f 1 - f (-1))/2*s + ((f 1+f (-1))/2 - f 0)*s^2) (x : ℝ) :
    deriv f x = (f 1 - f (-1))/2 + ((f 1+f (-1)) - 2 * f 0)*x := by
  have e : f = fun s => f 0 + (f 1 - f (-1))/2*s + ((f 1+f (-1))/2 - f 0)*s^2 := funext h
  have h1 := (((hasDerivAt_id x).const_mul ((f 1 - f (-1))/2)).const_add (f 0)).add
    ((hasDerivAt_pow 2 x).const_mul ((f 1+f (-1))/2 - f 0))
  have h2 : HasDerivAt f ((f 1 - f (-1))/2 + ((f 1+f (-1)) - 2 * f 0)*x) x := by
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    · simp; ring
    · simpa using h s
  exact h2.deriv

theorem ddq (f : ℝ → ℝ) (h : ∀ s, f s = f 0 + (f 1 - f (-1))/2*s + ((f 1+f (-1))/2 - f 0)*s^2) (x : ℝ) :
    deriv (deriv f) x = (f 1+f (-1)) - 2 * f 0 := by
  have e : deriv f = fun x => (f 1 - f (-1))/2 + ((f 1+f (-1)) - 2 * f 0)*x := funext (dq0 f h)
  rw [e]
  have h1 := ((hasDerivAt_id x).const_mul ((f 1+f (-1)) - 2 * f 0)).const_add ((f 1 - f (-1))/2)
  simpa using h1.deriv

theorem pd (G B : Matrix (Fin 3) (Fin 3) ℝ) (hG : G.PosDef) (C : Matrix (Fin 3) (Fin 3) ℝ) (h : C * B = 1) :
    (Bᵀ * G * B).PosDef := by
  have := hG.conjTranspose_mul_mul_same (B := B) (by
    intro x y hxy
    have := congrArg C.mulVec hxy
    simpa [Matrix.mulVec_mulVec, h] using this)
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this

end OMA_H_O
set_option maxHeartbeats 4000000 in
open scoped Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_390384.main := by
  intro heisMul heisInv heisMat heisLie heisBracket oneParam AdMat JL JR psi psiInv Jpsi Gamma metricLeft metricFlat pderiv
  have hone : ∀ v l s, oneParam v s l = oneParam v 0 l + (oneParam v 1 l - oneParam v (-1) l)/2*s + ((oneParam v 1 l+oneParam v (-1) l)/2 - oneParam v 0 l)*s^2 := by
    intro v l s
    fin_cases l <;> simp [oneParam] <;> ring
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro p q h
    have h1 := congrFun (congrFun h 0) 1
    have h2 := congrFun (congrFun h 1) 2
    have h3 := congrFun (congrFun h 0) 2
    simp [heisMat] at h1 h2 h3
    ext i; fin_cases i <;> simp [h1, h2, h3]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [heisMat]
  · intro p q
    ext i j; fin_cases i <;> fin_cases j <;> simp [heisMat, heisMul, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  · intro p
    constructor <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [heisMat, heisInv, Matrix.mul_apply, Fin.sum_univ_three] <;> ring)
  · intro v s t
    ext i; fin_cases i <;> simp [oneParam, heisMul] <;> ring
  · intro v t
    have h3 : (t • heisLie v)^3 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [heisLie, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
    rw [NormedSpace.exp_eq_tsum ℝ]
    show (∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • (t • heisLie v)^n) = _
    rw [tsum_eq_sum (s := Finset.range 3)]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      ext i j; fin_cases i <;> fin_cases j <;> simp [heisLie, heisMat, oneParam, pow_succ, Matrix.mul_apply, Fin.sum_univ_three, Nat.factorial] <;> ring
    · intro n hn
      have : 3 ≤ n := by simpa using hn
      rw [pow_eq_zero_of_le this h3, smul_zero]
  · intro G hG
    have h22 := hG.diag_pos (i := 2)
    constructor
    · refine ⟨![1,0,0], fun h => ?_⟩
      have := congrFun (congrFun h 1) 2
      simp [AdMat, Matrix.mul_apply, Fin.sum_univ_three] at this
      linarith
    · by_cases h : G 2 0 = 0
      · refine ⟨![1,0,1], ![0,1,0], ?_⟩
        simp [heisBracket, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h, h22.ne']
      · refine ⟨![1,0,0], ![0,1,0], ?_⟩
        simp [heisBracket, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h]
  · intro G hG
    have h22 := hG.diag_pos (i := 2)
    have s02 : G 2 0 = G 0 2 := by simpa using hG.isHermitian.apply 0 2
    have s12 : G 2 1 = G 1 2 := by simpa using hG.isHermitian.apply 1 2
    refine ⟨fun p => ?_, fun p q => ?_, ?_⟩
    · refine OMA_H_O.pd G _ hG (JL p) ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp [JL, heisInv, Matrix.mul_apply, Fin.sum_univ_three]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [metricLeft, JL, heisInv, heisMul, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
    · have hp : ∀ i j k, pderiv (fun p => metricLeft G p j k) i 0 = (metricLeft G (Function.update 0 i 1) j k - metricLeft G (Function.update 0 i (-1)) j k)/2 := by
        intro i j k
        have := OMA_H_O.dq0 (fun s => metricLeft G (Function.update 0 i s) j k) (by
          intro s
          fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [metricLeft, JL, heisInv, Matrix.mul_apply, Fin.sum_univ_three, Function.update_apply] <;> ring) 0
        simpa [pderiv] using this
      have key : ∃ c : ℝ, G 0 2 + c * G 2 2 ≠ 0 := by
        by_cases h : G 0 2 = 0
        · exact ⟨1, by simp [h, h22.ne']⟩
        · exact ⟨0, by simpa using h⟩
      obtain ⟨c, hc⟩ := key
      refine ⟨![1,0,c], 1, fun h => hc ?_⟩
      simp only [hp, OMA_H_O.ddq _ (hone _ _), OMA_H_O.dq0 _ (hone _ _)] at h
      simp [metricLeft, JL, heisInv, oneParam, Matrix.mul_apply, Fin.sum_univ_three, Function.update_apply] at h
      linarith
  · intro k i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [Gamma]
  · intro i j k l
    fin_cases k <;> fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [Gamma, Fin.sum_univ_three]
  · intro p v t k γL γR
    have hL : ∀ l s, γL s l = γL 0 l + (γL 1 l - γL (-1) l)/2*s + ((γL 1 l+γL (-1) l)/2 - γL 0 l)*s^2 := by
      intro l s
      fin_cases l <;> simp [γL, heisMul, oneParam] <;> ring
    have hR : ∀ l s, γR s l = γR 0 l + (γR 1 l - γR (-1) l)/2*s + ((γR 1 l+γR (-1) l)/2 - γR 0 l)*s^2 := by
      intro l s
      fin_cases l <;> simp [γR, heisMul, oneParam] <;> ring
    constructor
    · simp only [OMA_H_O.ddq _ (hL _), OMA_H_O.dq0 _ (hL _)]
      fin_cases k <;> simp [γL, Gamma, heisMul, oneParam, Fin.sum_univ_three] <;> ring
    · simp only [OMA_H_O.ddq _ (hR _), OMA_H_O.dq0 _ (hR _)]
      fin_cases k <;> simp [γR, Gamma, heisMul, oneParam, Fin.sum_univ_three] <;> ring
  · intro p; ext i; fin_cases i <;> simp [psi, psiInv]
  · intro p; ext i; fin_cases i <;> simp [psi, psiInv]
  · intro p v
    refine ⟨⟨![v 0, v 1, v 2 + (p 0 * v 1 - v 0 * p 1)/2], fun t => ?_⟩, ⟨![v 0, v 1, v 2 + (v 0 * p 1 - p 0 * v 1)/2], fun t => ?_⟩⟩ <;>
    (ext i; fin_cases i <;> simp [psi, heisMul, oneParam] <;> ring)
  · intro G hG
    have h22 := hG.diag_pos (i := 2)
    have s01 : G 1 0 = G 0 1 := by simpa using hG.isHermitian.apply 0 1
    have s02 : G 2 0 = G 0 2 := by simpa using hG.isHermitian.apply 0 2
    have s12 : G 2 1 = G 1 2 := by simpa using hG.isHermitian.apply 1 2
    refine ⟨fun p => ?_, ?_, ?_, ?_⟩
    · refine OMA_H_O.pd G _ hG (Matrix.of ![![1, 0, 0], ![0, 1, 0], ![p 1 / 2, p 0 / 2, 1]]) ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp [Jpsi, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
    · have hp : ∀ p i j k, pderiv (fun q => metricFlat G q j k) i p = (metricFlat G (Function.update p i 1) j k - metricFlat G (Function.update p i (-1)) j k)/2 + ((metricFlat G (Function.update p i 1) j k + metricFlat G (Function.update p i (-1)) j k) - 2 * metricFlat G (Function.update p i 0) j k) * p i := by
        intro p i j k
        exact OMA_H_O.dq0 (fun s => metricFlat G (Function.update p i s) j k) (by
          intro s
          fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [metricFlat, Jpsi, Matrix.mul_apply, Fin.sum_univ_three, Function.update_apply] <;> ring) (p i)
      intro p i j k
      simp only [hp]
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff, metricFlat, Jpsi, Gamma, Matrix.mul_apply, Fin.sum_univ_three, Function.update_apply, s01, s02, s12] <;> ring
    · refine ⟨![1,0,0], 0, fun h => ?_⟩
      have := congrFun (congrFun h 1) 2
      simp [metricFlat, Jpsi, JL, heisMul, Matrix.mul_apply, Fin.sum_univ_three] at this
      linarith
    · refine ⟨![1,0,0], 0, fun h => ?_⟩
      have := congrFun (congrFun h 1) 2
      simp [metricFlat, Jpsi, JR, heisMul, Matrix.mul_apply, Fin.sum_univ_three] at this
      linarith
