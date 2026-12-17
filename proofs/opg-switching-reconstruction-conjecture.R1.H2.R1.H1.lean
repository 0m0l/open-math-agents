
import OMAReductions.R_opg_switching_reconstruction_conjecture_R1_H2_R1

open scoped BigOperators Matrix
open Polynomial

theorem OMA.solution :
    OMA.R_opg_switching_reconstruction_conjecture_R1_H2_R1.H1 := by
  intro V _ _ A p q hA hp hq
  classical
  let d := Fintype.card V
  have hd : 0 < d := by
    by_contra! h
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    exact hq (Subsingleton.elim _ _)
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let v (i : Fin d) := (A ^ (i : ℕ)).mulVec q
  have independent : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro c relation i
    let f : ℚ[X] := ∑ j : Fin d, monomial (j : ℕ) (c j)
    have hcoeff : f.coeff (i : ℕ) = c i := by
      simp only [f, finsetSum_coeff, coeff_monomial]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [show (j : ℕ) ≠ (i : ℕ) from fun h => hji (Fin.ext h)]
      · simp
    by_contra hc
    have hf : f ≠ 0 := by
      intro h
      exact hc (by simpa [h] using hcoeff.symm)
    have hdeg : f.natDegree < A.charpoly.natDegree := by
      rw [Matrix.charpoly_natDegree_eq_dim]
      change f.natDegree < d
      calc
        f.natDegree ≤ d - 1 :=
          natDegree_sum_le_of_forall_le _ _ fun j _ =>
            (natDegree_monomial_le (c j)).trans (by have := j.isLt; omega)
        _ < d := by have := i.isLt; omega
    have hann : (aeval A f).mulVec q = 0 := by
      simpa only [f, v, map_sum, aeval_monomial, ← Algebra.smul_def,
        Matrix.sum_mulVec, Matrix.smul_mulVec] using relation
    have hcop : IsCoprime A.charpoly f :=
      (hA.isCoprime_or_dvd f).resolve_right
        (fun hdvd => (not_le_of_gt hdeg) (natDegree_le_of_dvd hdvd hf))
    obtain ⟨a, b, hab⟩ := hcop
    have hmat : aeval A a * aeval A A.charpoly + aeval A b * aeval A f = 1 := by
      simpa only [map_add, map_mul, map_one] using congrArg (aeval A) hab
    apply hq
    simpa only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.aeval_self_charpoly,
      Matrix.zero_mulVec, hann, Matrix.mulVec_zero, add_zero, Matrix.one_mulVec]
      using (congrArg (fun M : Matrix V V ℚ => M.mulVec q) hmat).symm
  have spans : Submodule.span ℚ (Set.range v) = ⊤ :=
    independent.span_eq_top_of_card_eq_finrank (by simp [d])
  let L : (V → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun w => p ⬝ᵥ w
      map_add' := fun x y => dotProduct_add p x y
      map_smul' := fun c w => dotProduct_smul c p w }
  by_contra h
  push Not at h
  have hspan : Submodule.span ℚ (Set.range v) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply LinearMap.mem_ker.mpr
    change p ⬝ᵥ (A ^ (i : ℕ)).mulVec q = 0
    simpa only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using h i i.isLt
  rw [spans] at hspan
  apply hp
  funext x
  have hx : Pi.single x (1 : ℚ) ∈ LinearMap.ker L := hspan Submodule.mem_top
  have hx' := LinearMap.mem_ker.mp hx
  change p ⬝ᵥ Pi.single x (1 : ℚ) = 0 at hx'
  simpa [dotProduct_single] using hx'
