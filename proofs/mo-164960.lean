import OMAStatements.S_mo_164960

-- Problem: mo-164960
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Module Matrix Polynomial

namespace ComplexDecomposition

variable {n : ℕ}

lemma eigenbasis {f : End ℂ (Fin n → ℂ)} (hf : f.IsSemisimple) :
    ∃ b : Basis (Fin n) ℂ (Fin n → ℂ), ∀ i, ∃ μ : ℂ, f (b i) = μ • b i := by
  let s := {x | ∃ μ : ℂ, f x = μ • x}
  obtain ⟨t, ht, hspan, hli⟩ := exists_linearIndependent ℂ s
  have htop : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val : t → _)) := by
    rw [Subtype.range_coe, hspan, ← hf.iSup_eigenspace_eq_top]
    exact iSup_le fun μ x hx => Submodule.subset_span ⟨μ, End.mem_eigenspace_iff.mp hx⟩
  let b := Basis.mk hli htop
  refine ⟨b.reindex (b.indexEquiv (Pi.basisFun ℂ (Fin n))), fun i => ?_⟩
  simp only [Basis.reindex_apply, b, Basis.mk_apply]
  exact ht (Subtype.property _)

lemma semisimple_of_eigenbasis {f : End ℂ (Fin n → ℂ)}
    (b : Basis (Fin n) ℂ (Fin n → ℂ)) (d : Fin n → ℂ)
    (h : ∀ i, f (b i) = d i • b i) : f.IsSemisimple := by
  classical
  let s := Finset.univ.image d
  let p : ℂ[X] := ∏ z ∈ s, (X - C z)
  have hp : p.Separable :=
    (separable_prod_X_sub_C_iff' (f := id) (s := s)).mpr fun _ _ _ _ he => he
  apply End.isSemisimple_of_squarefree_aeval_eq_zero hp.squarefree
  apply b.ext
  intro i
  have hz : p.eval (d i) = 0 := by
    rw [show p = ∏ z ∈ s, (X - C z) from rfl, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_image_of_mem d (Finset.mem_univ i)) (by simp)
  rw [End.aeval_apply_of_mem_apply_eq_smul (h i), hz, zero_smul, LinearMap.zero_apply]

lemma conjugate_iff (A : Matrix (Fin n) (Fin n) ℂ)
    (P : Matrix.GeneralLinearGroup (Fin n) ℂ) (d : Fin n → ℂ) :
    (P⁻¹).val * A * P.val = diagonal d ↔
      ∀ j, toLinAlgEquiv' A (P.val.col j) = d j • P.val.col j := by
  rw [mul_assoc, Units.inv_mul_eq_iff_eq_mul]
  constructor
  · intro h j
    funext i
    change (A * P.val) i j = d j * P.val i j
    rw [h, mul_diagonal, mul_comm]
  · intro h
    ext i j
    rw [mul_diagonal, mul_comm]
    exact congrFun (h j) i

lemma basis_cols (P : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    ∃ b : Basis (Fin n) ℂ (Fin n → ℂ), ∀ j, b j = P.val.col j := by
  refine ⟨(Pi.basisFun ℂ (Fin n)).map (GeneralLinearGroup.toLin P).toLinearEquiv, ?_⟩
  intro j
  rw [Basis.map_apply, Pi.basisFun_apply]
  change P.val *ᵥ Pi.single j 1 = _
  rw [mulVec_single_one]

lemma matrixOfBasis (b : Basis (Fin n) ℂ (Fin n → ℂ)) :
    ∃ P : Matrix.GeneralLinearGroup (Fin n) ℂ, ∀ j, P.val.col j = b j := by
  let e := Pi.basisFun ℂ (Fin n)
  refine ⟨⟨e.toMatrix b, b.toMatrix e, e.toMatrix_mul_toMatrix_flip b,
    b.toMatrix_mul_toMatrix_flip e⟩, ?_⟩
  intro j
  funext i
  exact Pi.basisFun_repr ℂ (Fin n) (b j) i

lemma semisimple_iff_diagonal (A : Matrix (Fin n) (Fin n) ℂ) :
    End.IsSemisimple (toLinAlgEquiv' A) ↔
      ∃ (P : Matrix.GeneralLinearGroup (Fin n) ℂ) (d : Fin n → ℂ),
        (P⁻¹).val * A * P.val = diagonal d := by
  constructor
  · intro hs
    obtain ⟨b, hb⟩ := eigenbasis hs
    choose d hd using hb
    obtain ⟨P, hP⟩ := matrixOfBasis b
    refine ⟨P, d, (conjugate_iff A P d).mpr fun j => ?_⟩
    rw [hP, hd]
  · rintro ⟨P, d, h⟩
    obtain ⟨b, hb⟩ := basis_cols P
    apply semisimple_of_eigenbasis b d
    intro j
    rw [hb]
    exact (conjugate_iff A P d).mp h j

end ComplexDecomposition

open ComplexDecomposition

theorem OMA.solution : type_of% @OMA.S_mo_164960.main := by
  intro n M
  let e : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] End ℂ (Fin n → ℂ) := toLinAlgEquiv'
  obtain ⟨N, hN, D, hD, hn, hd, hM⟩ :=
    End.exists_isNilpotent_isSemisimple (f := e M)
  have hc : Commute N D :=
    Algebra.commute_of_mem_adjoin_singleton_of_commute hD
      (Algebra.commute_of_mem_adjoin_singleton_of_commute hN (Commute.refl _)).symm
  refine ⟨(e.symm D, e.symm N), ⟨?_, (hc.symm.map e.symm).eq, ?_, hn.map e.symm⟩, ?_⟩
  · apply e.injective
    change e M = e (e.symm D + e.symm N)
    rw [map_add, e.apply_symm_apply, e.apply_symm_apply, hM, add_comm]
  · apply (semisimple_iff_diagonal (e.symm D)).mp
    change End.IsSemisimple (e (e.symm D))
    rwa [e.apply_symm_apply]
  · rintro ⟨A, B⟩ ⟨heq, hcomm, hdiag, hnil⟩
    have hsum : e B + e A = N + D := by
      rw [add_comm, ← map_add, ← hM]
      exact congrArg e heq.symm
    have hab : Commute A B := hcomm
    obtain ⟨hb, ha⟩ := End.isNilpotent_isSemisimple_unique (hnil.map e)
      ((semisimple_iff_diagonal A).mpr hdiag) hn hd (hab.symm.map e) hc hsum
    exact Prod.ext (e.eq_symm_apply.mpr ha) (e.eq_symm_apply.mpr hb)
