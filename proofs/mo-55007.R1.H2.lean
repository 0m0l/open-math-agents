import OMAReductions.R_mo_55007_R1

/-!
# Triple products of antisymmetric elements in the root-of-unity group algebra

We prove hypothesis `H2` of reduction `mo-55007.R1`: for all `M, k : ℕ` and
`f, g, h : R M k`, if `f`, `g`, `h` are antisymmetric under permutations of the `k`
variables, then so is `f * g * h`.

Each permutation `σ` of `Fin k` induces an additive automorphism `a ↦ a ∘ σ` of
`Fin k → ZMod M` and hence a `ℂ`-algebra endomorphism `Φ σ` of `R M k` with
`(Φ σ f).coeff a = f.coeff (a ∘ σ⁻¹)`. Antisymmetry is equivalent to
`Φ σ f = (sign σ : ℂ) • f` for every `σ`. Because `Φ σ` is multiplicative and
`(sign σ)^3 = sign σ`, the triple product `f * g * h` satisfies the same identity.
-/

namespace OMA.Proof_mo_55007_R1_H2

open OMA.S_mo_55007

private def permAddEquiv (M k : ℕ) (σ : Equiv.Perm (Fin k)) :
    (Fin k → ZMod M) ≃+ (Fin k → ZMod M) where
  toFun a := a ∘ σ
  invFun a := a ∘ σ.symm
  left_inv a := by ext i; simp
  right_inv a := by ext i; simp
  map_add' _ _ := rfl

private noncomputable def permAlgHom (M k : ℕ) (σ : Equiv.Perm (Fin k)) :
    R M k →ₐ[ℂ] R M k :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (permAddEquiv M k σ).toAddMonoidHom

private lemma permAlgHom_coeff (M k : ℕ) (σ : Equiv.Perm (Fin k))
    (f : R M k) (a : Fin k → ZMod M) :
    (permAlgHom M k σ f).coeff a = f.coeff (a ∘ σ.symm) := by
  induction f using AddMonoidAlgebra.induction_on with
  | of b =>
    change (AddMonoidAlgebra.mapDomain (permAddEquiv M k σ) (AddMonoidAlgebra.single b (1 : ℂ))).coeff a =
      (AddMonoidAlgebra.single b (1 : ℂ)).coeff (a ∘ σ.symm)
    rw [AddMonoidAlgebra.mapDomain_single]
    simp only [AddMonoidAlgebra.coeff_single]
    by_cases h : permAddEquiv M k σ b = a
    · have h' : b = a ∘ σ.symm := by
        rw [← h]; ext i; simp [permAddEquiv]
      rw [h, h']; simp
    · have h' : b ≠ a ∘ σ.symm := by
        intro heq; apply h; rw [heq]; ext i; simp [permAddEquiv]
      simp [h, h']
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add]
    simp [ih₁, ih₂]
  | smul r f ih =>
    rw [map_smul]
    simp [ih]

private lemma permAlgHom_eq_of_antisym {M k : ℕ} {f : R M k} (hf : Antisym M k f)
    (σ : Equiv.Perm (Fin k)) :
    permAlgHom M k σ f = ((Equiv.Perm.sign σ : ℤ) : ℂ) • f := by
  ext a
  change (permAlgHom M k σ f).coeff a = ((Equiv.Perm.sign σ : ℤ) : ℂ) * f.coeff a
  rw [permAlgHom_coeff, hf σ.symm a]
  simp [Equiv.Perm.sign_symm]

end OMA.Proof_mo_55007_R1_H2

theorem OMA.solution : OMA.R_mo_55007_R1.H2 := by
  intro M k f g h hf hg hh σ a
  open OMA.Proof_mo_55007_R1_H2 in
  have h1 := permAlgHom_eq_of_antisym hf σ.symm
  have h2 := permAlgHom_eq_of_antisym hg σ.symm
  have h3 := permAlgHom_eq_of_antisym hh σ.symm
  have hmul : permAlgHom M k σ.symm (f * g * h) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) • (f * g * h) := by
    rw [map_mul, map_mul, h1, h2, h3]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  have hcoeff := congrArg (fun p : OMA.S_mo_55007.R M k => p.coeff a) hmul
  rw [permAlgHom_coeff] at hcoeff
  simpa using hcoeff
