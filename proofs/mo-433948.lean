import OMAStatements.S_mo_433948

open OMA.S_mo_433948

namespace OMA.P_mo_433948

noncomputable instance act {n : ℕ} (G : SimpleGraph (Fin n)) :
    MulSemiringAction (G ≃g G) (MvPolynomial (Fin n) ℂ) where
  smul σ p := MvPolynomial.rename σ p
  one_smul p := by
    change MvPolynomial.rename id p = p
    exact MvPolynomial.rename_id_apply p
  mul_smul σ τ p := by
    change MvPolynomial.rename (σ ∘ τ) p = MvPolynomial.rename σ (MvPolynomial.rename τ p)
    rw [MvPolynomial.rename_rename]
  smul_zero σ := map_zero (MvPolynomial.rename σ)
  smul_add σ p q := map_add (MvPolynomial.rename σ) p q
  smul_one σ := map_one (MvPolynomial.rename σ)
  smul_mul σ p q := map_mul (MvPolynomial.rename σ) p q

theorem fg {n : ℕ} (G : SimpleGraph (Fin n)) : (invariantSubalgebra G).FG := by
  haveI : Finite (G ≃g G) :=
    Finite.of_injective (fun σ : G ≃g G => (σ : Fin n → Fin n)) DFunLike.coe_injective
  haveI : Algebra.IsInvariant (invariantSubalgebra G) (MvPolynomial (Fin n) ℂ) (G ≃g G) :=
    ⟨fun b hb => ⟨⟨b, fun σ => hb σ⟩, rfl⟩⟩
  haveI : Algebra.IsIntegral (invariantSubalgebra G) (MvPolynomial (Fin n) ℂ) :=
    Algebra.IsInvariant.isIntegral _ _ (G ≃g G)
  haveI : Algebra.FiniteType (invariantSubalgebra G) (MvPolynomial (Fin n) ℂ) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ _ _
  haveI : Module.Finite (invariantSubalgebra G) (MvPolynomial (Fin n) ℂ) :=
    Algebra.IsIntegral.finite
  rw [← Subalgebra.fg_top]
  exact fg_of_fg_of_fg ℂ (invariantSubalgebra G) (MvPolynomial (Fin n) ℂ)
    Algebra.FiniteType.out Module.Finite.fg_top Subtype.val_injective

end OMA.P_mo_433948

theorem OMA.solution : type_of% @OMA.S_mo_433948.main := by
  intro n
  choose S hS using fun G : SimpleGraph (Fin n) => OMA.P_mo_433948.fg G
  obtain ⟨B, hB⟩ := (Set.finite_range
    (fun G : SimpleGraph (Fin n) => (S G).sup MvPolynomial.totalDegree)).bddAbove
  refine ⟨B, fun G => ⟨S G, fun p hp => ⟨?_, ?_⟩, hS G⟩⟩
  · rw [← hS G]
    exact Algebra.subset_adjoin hp
  · exact (Finset.le_sup (f := MvPolynomial.totalDegree) hp).trans (hB ⟨G, rfl⟩)
