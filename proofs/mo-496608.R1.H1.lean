import OMAReductions.R_mo_496608_R1
import Mathlib

/- Credit: @bigdegenenergy.
The squared difference kernel has degree at most two in each coordinate.
Its evaluations on the clique give the delta functions, so nine monomials suffice. -/

open scoped BigOperators
open OMA.S_mo_496608 (UnitDifferences)

private def evaluateOnClique {K : Type} [Field K] (S : Finset (Fin 2 → K)) :
    (Fin 3 × Fin 3 → K) →ₗ[K] (S → K) where
  toFun c x := ∑ i : Fin 3, ∑ j : Fin 3, c (i, j) * x.val 0 ^ i.val * x.val 1 ^ j.val
  map_add' c d := by
    funext x
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    funext x
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private def squareCoeffs {K : Type} [Field K] (t : K) : Fin 3 → K :=
  ![t ^ 2, -(2 * t), 1]

private def deltaCoeffs {K : Type} [Field K] (y : Fin 2 → K) (i : Fin 3 × Fin 3) : K :=
  (if i = (0, 0) then 1 else 0) - squareCoeffs (y 0) i.1 * squareCoeffs (y 1) i.2

private theorem eval_deltaCoeffs {K : Type} [Field K] (S : Finset (Fin 2 → K))
    (x : S) (y : Fin 2 → K) :
    evaluateOnClique S (deltaCoeffs y) x =
      1 - ((x.val 0 - y 0) * (x.val 1 - y 1)) ^ 2 := by
  change (∑ i : Fin 3, ∑ j : Fin 3,
    deltaCoeffs y (i, j) * x.val 0 ^ i.val * x.val 1 ^ j.val) = _
  simp [Fin.sum_univ_three, deltaCoeffs, squareCoeffs]
  ring

private theorem cliqueEval_surjective {K : Type} [Field K] (S : Finset (Fin 2 → K))
    (hS : UnitDifferences S) : Function.Surjective (evaluateOnClique S) := by
  classical
  have hdiag (x y : S) : evaluateOnClique S (deltaCoeffs y.val) x =
      if y = x then 1 else 0 := by
    rw [eval_deltaCoeffs]
    by_cases h : y = x
    · subst y
      simp
    · have hv : x.val ≠ y.val := fun he => h (Subtype.ext he.symm)
      have hs := hS x.val x.property y.val y.property hv
      simp only [Fin.prod_univ_two] at hs
      rcases hs with hs | hs <;> simp [h, hs]
  intro g
  refine ⟨∑ y : S, g y • deltaCoeffs y.val, ?_⟩
  funext x
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hdiag]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [hy]
  · simp

theorem OMA.solution : OMA.R_mo_496608_R1.H1 := by
  intro K _ S hS
  have h := LinearMap.finrank_le_finrank_of_surjective (cliqueEval_surjective S hS)
  rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_prod,
    Fintype.card_fin] at h
  exact h.trans (by decide)
