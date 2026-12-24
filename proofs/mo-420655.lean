import OMAStatements.S_mo_420655
import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.Basic

theorem OMA.solution : type_of% @OMA.S_mo_420655.main := by
  intro H _ _ d A hsym
  have hhom : ∀ (c : ℂ) (v : H), A (fun _ => c • v) = c ^ d * A (fun _ => v) := by
    intro c v
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      A.map_smul_univ (fun _ : Fin d => c) (fun _ : Fin d => v)
  have hfderiv : ∀ v w : H,
      fderiv ℂ (fun x : H => A (fun _ => x)) v w =
        ∑ i : Fin d, A (Function.update (fun _ => v) i w) := by
    intro v w
    have hdiag : HasFDerivAt (fun x : H => fun _ : Fin d => x)
        (ContinuousLinearMap.pi fun _ : Fin d => ContinuousLinearMap.id ℂ H) v :=
      hasFDerivAt_pi.mpr fun _ => hasFDerivAt_id v
    have hcomp : HasFDerivAt (fun x : H => A (fun _ : Fin d => x))
        ((A.linearDeriv (fun _ => v)).comp
          (ContinuousLinearMap.pi fun _ : Fin d => ContinuousLinearMap.id ℂ H)) v :=
      (A.hasFDerivAt (fun _ => v)).comp v hdiag
    rw [hcomp.fderiv]
    simp [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply]
  refine ⟨hhom, ?_, ?_, ?_⟩
  · intro c v hc
    rw [hhom, mul_eq_zero]
    simp [pow_ne_zero d hc]
  · intro hd v w
    rw [hfderiv v w]
    have hterm : ∀ i : Fin d,
        A (Function.update (fun _ => v) i w) = A (Function.update (fun _ => v) ⟨0, hd⟩ w) := by
      intro i
      let σ : Equiv.Perm (Fin d) := Equiv.swap ⟨0, hd⟩ i
      have hupd : Function.update (fun _ => v) i w =
          (Function.update (fun _ => v) ⟨0, hd⟩ w) ∘ σ := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp [σ]
        · have hσ : σ j ≠ ⟨0, hd⟩ := by
            intro heq
            apply hj
            have := congrArg σ heq
            simpa [σ] using this
          simp [hj, hσ]
      rw [hupd, hsym σ]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · intro v
    rw [hfderiv v v]
    have hupd : ∀ i : Fin d, Function.update (fun _ => v) i v = fun _ => v := by
      intro i
      funext j
      by_cases hj : j = i <;> simp [hj]
    simp_rw [hupd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
