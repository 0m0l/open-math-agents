import OMAStatements.S_mo_188685
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open MvPolynomial OMA.S_mo_188685

namespace MatProof

private lemma subst_hom {R : Type} [CommRing R]
    (f : Fin 2 → MvPolynomial (Fin 2) R) (hf : ∀ i, (f i).IsHomogeneous 1)
    (d : ℕ) (P : MvPolynomial (Fin 2) R) (h : P.IsHomogeneous d) :
    (aeval f P).IsHomogeneous d := by
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isHomogeneous_zero ..
  | add p q _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial e r he =>
    rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
    apply IsHomogeneous.C_mul
    have hd : e.degree = d := by rwa [Finsupp.degree_eq_weight_one]
    rw [← hd]
    exact IsHomogeneous.prod e.support (fun i => f i ^ e i) (fun i => e i)
      (fun i _ => by simpa using (hf i).pow (e i))

end MatProof

theorem OMA.solution : type_of% @OMA.S_mo_188685.main := by
  intro R inst
  refine ⟨?_, ?_, ?_⟩
  · intro M d P h
    unfold matSubst
    apply MatProof.subst_hom _ _ d P h
    intro i
    fin_cases i <;> exact (isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)
  · intro P
    have h : matSubst (1 : Matrix (Fin 2) (Fin 2) R) =
        AlgHom.id R (MvPolynomial (Fin 2) R) := by
      ext i : 1
      fin_cases i <;> simp [matSubst]
    rw [h]
    rfl
  · intro A B P
    have h : matSubst (A * B) = (matSubst B).comp (matSubst A) := by
      ext i : 1
      fin_cases i <;> simp [matSubst, Matrix.mul_apply, Fin.sum_univ_two, algebraMap_eq] <;> ring
    rw [h]
    rfl
