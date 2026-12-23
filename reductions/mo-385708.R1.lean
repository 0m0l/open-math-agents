import OMAStatements.S_mo_385708

-- Credit: @bigdegenenergy

-- The checker requires the normalized namespace for the reduction declarations.
namespace OMA.R_mo_385708_R1

open OMA.S_mo_385708

/-- The number-field multiplication case. The action is transported from the additive
lattice of the ring of integers to the fundamental group, then passed to outer classes. -/
def H1 : Prop :=
  ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)),
    IsSmoothProjectiveIdeal I → ∀ x₀ : projectiveZeroLocus I,
      let G := FundamentalGroup (projectiveZeroLocus I) x₀
      let S := inducedOuterAutSubgroup I x₀
      (∃ (K : Type) (k : Field K),
        letI := k
        NumberField K ∧
          ∃ e : Multiplicative (NumberField.RingOfIntegers K) ≃* G,
            S ≤ ((QuotientGroup.mk' (innerAut G)).comp
              ((MulAut.congr e).toMonoidHom.comp
                ((MulAutMultiplicative (NumberField.RingOfIntegers K)).symm.toMonoidHom.comp
                  AddAut.mulLeft))).range) → S.FG

/-- The open remainder: no number-field lattice identification puts the entire image
inside the outer classes of multiplication by units. -/
def H2 : Prop :=
  ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)),
    IsSmoothProjectiveIdeal I → ∀ x₀ : projectiveZeroLocus I,
      let G := FundamentalGroup (projectiveZeroLocus I) x₀
      let S := inducedOuterAutSubgroup I x₀
      (¬ ∃ (K : Type) (k : Field K),
        letI := k
        NumberField K ∧
          ∃ e : Multiplicative (NumberField.RingOfIntegers K) ≃* G,
            S ≤ ((QuotientGroup.mk' (innerAut G)).comp
              ((MulAut.congr e).toMonoidHom.comp
                ((MulAutMultiplicative (NumberField.RingOfIntegers K)).symm.toMonoidHom.comp
                  AddAut.mulLeft))).range) → S.FG

theorem main : H1 → H2 → type_of% @OMA.S_mo_385708.main := by
  intro h₁ h₂ n I hI x₀
  exact Classical.byCases (h₁ n I hI x₀) (h₂ n I hI x₀)

end OMA.R_mo_385708_R1

namespace OMA.R_mo_385708.R1

open OMA.S_mo_385708

/-- Dirichlet gives a finite ℤ-module after writing the unit group additively.
The preimage of the outer image is a ℤ-submodule, hence finitely generated. -/
lemma numberFieldCase : OMA.R_mo_385708_R1.H1 := by
  intro n I _ x₀ G S h
  rcases h with ⟨K, k, hK, e, he⟩
  letI : Field K := k
  letI : NumberField K := hK
  let f : (NumberField.RingOfIntegers K)ˣ →* OuterAut G :=
    (QuotientGroup.mk' (innerAut G)).comp
      ((MulAut.congr e).toMonoidHom.comp
        ((MulAutMultiplicative (NumberField.RingOfIntegers K)).symm.toMonoidHom.comp
          AddAut.mulLeft))
  let P := S.comap f
  have hP : P.FG := by
    apply (Subgroup.fg_iff_add_fg P).2
    have hfg : P.toAddSubgroup.toIntSubmodule.FG := IsNoetherian.noetherian _
    simpa using (Submodule.fg_iff_addSubgroup_fg _).1 hfg
  have himage : P.map f = S := Subgroup.map_comap_eq_self he
  obtain ⟨s, hs, hfinite⟩ := (Subgroup.fg_iff P).1 hP
  refine (Subgroup.fg_iff S).2 ⟨f '' s, ?_, hfinite.image f⟩
  rw [← MonoidHom.map_closure, hs, himage]

end OMA.R_mo_385708.R1
