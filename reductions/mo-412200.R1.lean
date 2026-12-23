import OMAStatements.S_mo_412200

-- Credit: @bigdegenenergy

namespace OMA.R_mo_412200_R1

open MvPolynomial
open OMA.S_mo_412200 (linSubst invariants IsPseudoReflection)

private lemma subst_one (n : ℕ) :
    linSubst n (1 : Matrix (Fin n) (Fin n) ℂ) = AlgHom.id ℂ _ := by
  classical
  apply MvPolynomial.algHom_ext
  intro i
  simp [linSubst, Matrix.one_apply, apply_ite C]

private lemma subst_mul (n : ℕ) (g h : Matrix (Fin n) (Fin n) ℂ) :
    linSubst n (g * h) = (linSubst n h).comp (linSubst n g) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, linSubst, aeval_X, map_mul, aeval_C,
    MvPolynomial.algebraMap_eq, Matrix.mul_apply, map_sum, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- Finite groups: neither discreteness nor generation by pseudo-reflections is needed. -/
def H1 : Prop :=
  ∀ (n : ℕ) (W : Subgroup (GL (Fin n) ℂ)), Finite W → (invariants n W).FG

/-- The remaining case is that of infinite discrete groups with the specified generators. -/
def H2 : Prop :=
  ∀ (n : ℕ) (W : Subgroup (GL (Fin n) ℂ)), Infinite W → DiscreteTopology W →
    (∃ S : Finset (GL (Fin n) ℂ), (∀ s ∈ S, IsPseudoReflection s) ∧
      W = Subgroup.closure (S : Set (GL (Fin n) ℂ))) →
    (invariants n W).FG

/-- The finite case follows from the integral extension given by the orbit polynomials,
followed by module finiteness and the Artin–Tate lemma. -/
lemma finite_case : H1 := by
  intro n W hW
  let R := MvPolynomial (Fin n) ℂ
  let A := invariants n W
  -- Pull back by the inverse so that the substitutions define a left action.
  let : MulSemiringAction W R :=
    { smul := fun g p => linSubst n ((↑(g⁻¹ : W) : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) p
      one_smul := fun p => by
        change linSubst n ((↑((1 : W)⁻¹) : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) p = p
        rw [inv_one, Subgroup.coe_one, Units.val_one, subst_one, AlgHom.id_apply]
      mul_smul := fun g h p => by
        change linSubst n ((↑((g * h)⁻¹ : W) : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) p =
          linSubst n ((↑(g⁻¹ : W) : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
            (linSubst n ((↑(h⁻¹ : W) : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) p)
        rw [mul_inv_rev, Subgroup.coe_mul, Units.val_mul, subst_mul, AlgHom.comp_apply]
      smul_zero := fun _ => map_zero _
      smul_add := fun _ => map_add _
      smul_one := fun _ => map_one _
      smul_mul := fun _ => map_mul _ }
  let : Algebra.IsInvariant A R W := ⟨fun p hp => by
    have hm : p ∈ A := by
      change p ∈ ⨅ g : W, AlgHom.equalizer
        (linSubst n ((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) (AlgHom.id ℂ R)
      rw [Algebra.mem_iInf]
      intro g
      have hg := hp g⁻¹
      change linSubst n ((↑((g⁻¹)⁻¹ : W) : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) p = p at hg
      change linSubst n ((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) p = p
      simpa only [inv_inv] using hg
    exact ⟨⟨p, hm⟩, rfl⟩⟩
  let : Algebra.IsIntegral A R := Algebra.IsInvariant.isIntegral A R W
  let : Algebra.FiniteType A R := Algebra.FiniteType.of_restrictScalars_finiteType ℂ A R
  let : Module.Finite A R := Algebra.IsIntegral.finite
  apply (Subalgebra.fg_top A).mp
  exact fg_of_fg_of_fg ℂ A R Algebra.FiniteType.out Module.Finite.fg_top Subtype.val_injective

/-- Finiteness of the group separates the orbit-polynomial case from the open remainder. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_412200.main := by
  intro h₁ h₂ n W hdiscrete hgenerators
  rcases finite_or_infinite W with hfinite | hinfinite
  · exact h₁ n W hfinite
  · exact h₂ n W hinfinite hdiscrete hgenerators

end OMA.R_mo_412200_R1
