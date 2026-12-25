import OMAStatements.S_mo_420655

open OMA.S_mo_420655

theorem OMA.solution : type_of% @OMA.S_mo_420655.main := by
  intro H _ _ d A symmetric
  have homogeneity (c : ℂ) (v : H) :
      A (fun _ => c • v) = c ^ d * A (fun _ => v) := by
    simpa [smul_eq_mul] using A.map_smul_univ (fun _ => c) (fun _ => v)
  let diagonal : H →L[ℂ] (Fin d → H) :=
    ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℂ H)
  have derivative (v w : H) :
      fderiv ℂ (fun x : H => A (fun _ => x)) v w =
        ∑ i : Fin d, A (Function.update (fun _ => v) i w) := by
    have h := (A.hasFDerivAt (diagonal v)).comp v diagonal.hasFDerivAt
    change fderiv ℂ (A ∘ diagonal) v w = _
    rw [h.fderiv]
    change A.linearDeriv (fun _ => v) (fun _ => w) = _
    exact A.linearDeriv_apply _ _
  refine ⟨homogeneity, ?_, ?_, ?_⟩
  · intro c v hc
    rw [homogeneity, mul_eq_zero, or_iff_right (pow_ne_zero _ hc)]
  · intro hd v w
    let first : Fin d := ⟨0, hd⟩
    have equalTerm (i : Fin d) :
        A (Function.update (fun _ => v) i w) =
          A (Function.update (fun _ => v) first w) := by
      have h := symmetric (Equiv.swap i first) (Function.update (fun _ => v) first w)
      rw [Function.update_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_right] at h
      exact h
    rw [derivative]
    simp_rw [equalTerm]
    simp [nsmul_eq_mul, first]
  · intro v
    rw [derivative]
    have same (i : Fin d) : Function.update (fun _ : Fin d => v) i v = fun _ => v := by
      funext j
      simp [Function.update_apply]
    simp [same, nsmul_eq_mul]
