import OMAStatements.S_mo_377008
import Mathlib

open MeasureTheory

namespace OMA.Mo377008Helper

private theorem combine {N : ℕ} (P A : Matrix (Fin N) (Fin N) ℝ)
    (v w : Fin N → ℝ) :
    (∑ i, ∑ j, P i j * v i * (∑ k, A j k * w k)) =
      ∑ i, ∑ j, (P * A) i j * v i * w j := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem symmetrize {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (v : Fin N → ℝ) :
    (∑ i, ∑ j, (M + M.transpose) i j * v i * v j) =
      2 * ∑ i, ∑ j, M i j * v i * v j := by
  have h : (∑ i, ∑ j, M j i * v i * v j) =
      ∑ i, ∑ j, M i j * v i * v j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [Matrix.add_apply, Matrix.transpose_apply, add_mul, Finset.sum_add_distrib, h]
  ring

private theorem energy {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (a b : ℝ) (u : Fin N → ℝ → ℝ)
    (hu : ∀ i, Differentiable ℝ (u i))
    (hv : ∀ i, Differentiable ℝ (deriv (u i)))
    (hw : ∀ i, Continuous (deriv (deriv (u i))))
    (ha : ∀ i, u i a = 0) (hb : ∀ i, u i b = 0) :
    (∫ x in a..b, ∑ i, ∑ j, M i j * u i x * deriv (deriv (u j)) x) =
      -(∫ x in a..b, ∑ i, ∑ j, M i j * deriv (u i) x * deriv (u j) x) := by
  let F : ℝ → ℝ := fun x => ∑ i, ∑ j, M i j * u i x * deriv (u j) x
  let G : ℝ → ℝ := fun x => ∑ i, ∑ j, M i j * deriv (u i) x * deriv (u j) x
  let H : ℝ → ℝ := fun x => ∑ i, ∑ j, M i j * u i x * deriv (deriv (u j)) x
  have cu (i : Fin N) : Continuous (u i) := (hu i).continuous
  have cv (i : Fin N) : Continuous (deriv (u i)) := (hv i).continuous
  have cG : Continuous G := by dsimp [G]; fun_prop
  have cH : Continuous H := by dsimp [H]; fun_prop
  have hd (x : ℝ) : HasDerivAt F (G x + H x) x := by
    have hs : HasDerivAt F (∑ i, ∑ j,
        (M i j * deriv (u i) x * deriv (u j) x +
          M i j * u i x * deriv (deriv (u j)) x)) x := by
      unfold F
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
      exact (((hu i x).hasDerivAt).const_mul (M i j)).mul ((hv j x).hasDerivAt)
    simpa only [Finset.sum_add_distrib, G, H] using hs
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) ((cG.add cH).intervalIntegrable a b)
  rw [intervalIntegral.integral_add (cG.intervalIntegrable a b)
    (cH.intervalIntegrable a b)] at hi
  have hFa : F a = 0 := by simp [F, ha]
  have hFb : F b = 0 := by simp [F, hb]
  rw [hFa, hFb] at hi
  change (∫ x in a..b, H x) = -(∫ x in a..b, G x)
  linarith

end OMA.Mo377008Helper

open OMA.Mo377008Helper

theorem OMA.solution : type_of% @OMA.S_mo_377008.main := by
  constructor
  · dsimp only
    constructor
    · norm_num [Fin.sum_univ_two, Matrix.of_apply]
    · intro v
      norm_num [Fin.sum_univ_two, Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply,
        Matrix.of_apply]
      nlinarith only [sq_nonneg (9 * v 0 + 20 * v 1), sq_nonneg (v 1)]
  · intro N A P c a b u hc hab hP hco hu hv hw ha hb
    let M := P * A
    let G : ℝ → ℝ := fun x => ∑ i, ∑ j, M i j * deriv (u i) x * deriv (u j) x
    let S : ℝ → ℝ := fun x =>
      ∑ i, ∑ j, (P * A + A.transpose * P) i j * deriv (u i) x * deriv (u j) x
    let Q : ℝ → ℝ := fun x => ∑ i, (deriv (u i) x) ^ 2
    have hS (x : ℝ) : S x = 2 * G x := by
      have ht : M.transpose = A.transpose * P := by
        dsimp [M]
        rw [Matrix.transpose_mul, hP]
      simpa only [S, G, M, ← ht] using symmetrize M (fun i => deriv (u i) x)
    have hI : (∫ x in a..b, S x) = 2 * (∫ x in a..b, G x) := by
      simp_rw [hS]
      exact intervalIntegral.integral_const_mul 2 G
    have hE : (∫ x in a..b,
        ∑ i, ∑ j, P i j * u i x * (∑ k, A j k * deriv (deriv (u k)) x)) =
        -(∫ x in a..b, G x) := by
      simp_rw [combine]
      exact energy M a b u hu hv hw ha hb
    have hvC (i : Fin N) : Continuous (deriv (u i)) := (hv i).continuous
    have cS : Continuous S := by dsimp [S]; fun_prop
    have cQ : Continuous Q := by dsimp [Q]; fun_prop
    have hle : c * (∫ x in a..b, Q x) ≤ ∫ x in a..b, S x := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hab
        ((continuous_const.mul cQ).intervalIntegrable a b)
        (cS.intervalIntegrable a b) (fun x _ => hco (fun i => deriv (u i) x))
    constructor
    · rw [hE]
      change 2 * -(∫ x in a..b, G x) = -(∫ x in a..b, S x)
      rw [hI]
      ring
    · rw [hE]
      change 2 * -(∫ x in a..b, G x) ≤ -c * (∫ x in a..b, Q x)
      linarith
