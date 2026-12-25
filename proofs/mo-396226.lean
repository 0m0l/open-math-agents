import OMAStatements.S_mo_396226
import Mathlib

open OMA.S_mo_396226

theorem OMA.solution : type_of% @OMA.S_mo_396226.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Torsion-free symmetry ∇_s ∂_τ u = ∇_τ ∂_s u
    intro n Γ us uτ usτ uτs hsym hcomm
    rw [hcomm, hsym us uτ]
  · -- (2) Anticommutativity of J' and ∇J with J
    intro n J Γ s hdiff hJ2
    dsimp only
    set J' : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => deriv (fun t => J t i j) s
    have hanti : J' * J s + J s * J' = 0 := by
      ext i j
      have hd : HasDerivAt (fun t => (J t * J t) i j) ((J' * J s + J s * J') i j) s := by
        have hsum : HasDerivAt (fun t => ∑ k : Fin n, J t i k * J t k j)
            (∑ k : Fin n, (deriv (fun t => J t i k) s * J s k j +
              J s i k * deriv (fun t => J t k j) s)) s :=
          HasDerivAt.fun_sum fun k _ => (hdiff i k).hasDerivAt.fun_mul (hdiff k j).hasDerivAt
        have hfn : (fun t => ∑ k : Fin n, J t i k * J t k j) = fun t => (J t * J t) i j :=
          funext fun t => by simp [Matrix.mul_apply]
        have hval : (∑ k : Fin n, (deriv (fun t => J t i k) s * J s k j +
              J s i k * deriv (fun t => J t k j) s)) = (J' * J s + J s * J') i j := by
          simp [Matrix.add_apply, Matrix.mul_apply, J', Finset.sum_add_distrib]
        rwa [hfn, hval] at hsum
      have hc : (fun t => (J t * J t) i j) = fun _ => (-1 : Matrix (Fin n) (Fin n) ℝ) i j :=
        funext fun t => by rw [hJ2 t]
      rw [hc] at hd
      exact hd.unique (hasDerivAt_const s _)
    have hcov : covEnd n Γ (J s) J' * J s + J s * covEnd n Γ (J s) J' = 0 := by
      unfold covEnd
      have hJs : J s * J s = -1 := hJ2 s
      calc (J' + Γ * J s - J s * Γ) * J s + J s * (J' + Γ * J s - J s * Γ)
          = (J' * J s + J s * J') + (Γ * (J s * J s) - (J s * J s) * Γ) := by
            simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
              Matrix.mul_assoc]; abel
        _ = 0 + (Γ * (-1) - (-1) * Γ) := by rw [hanti, hJs]
        _ = 0 := by simp
    exact ⟨hanti, hcov⟩
  · -- (3) Covariant Leibniz rule and linearized ∂̄_J formula
    intro n Γr Γτ J J' ξ uτ ξτ uτr hcomm
    have hleib : covMat n Γr (J.mulVec uτ) (J'.mulVec uτ + J.mulVec uτr) =
        (covEnd n Γr J J').mulVec uτ + J.mulVec (covMat n Γr uτ ξτ) := by
      unfold covMat covEnd
      rw [hcomm, Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.add_mulVec,
        ← Matrix.mulVec_mulVec uτ Γr J, ← Matrix.mulVec_mulVec uτ J Γr]
      abel
    refine ⟨hleib, ?_⟩
    rw [hleib]; congr 1; abel
