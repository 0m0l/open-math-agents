import OMAStatements.S_mo_45421

/-
Credit: @bigdegenenergy for the one-point example with ring ℤ and module ℤ/2.
We construct the latter as a cokernel in sheaves of modules, so that the
presentation is available without computing sheafification on sections.
-/

namespace OMA.R_mo_45421_R1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OMA.S_mo_45421 (ringCatSheaf)

/-- Realize the integers on a point, both on global sections and at the stalk. -/
def H1 : Prop :=
  ∃ (X : SheafedSpace.{1, 0, 0} CommRingCat.{0}) (x : X),
    Subsingleton X ∧ Nonempty (X.presheaf.obj (Opposite.op ⊤) ≃+* ℤ) ∧
    Nonempty (X.presheaf.stalk x ≃+* ℤ)

/-- Locality of stalks is necessary even for an isomorphism of ringed spaces. -/
def H2 : Prop :=
  ∀ (X : SheafedSpace.{1, 0, 0} CommRingCat.{0}) (S : Scheme.{0}),
    (X ≅ S.toSheafedSpace) → ∀ x : X, IsLocalRing (X.presheaf.stalk x)

/-- On the integral point doubling the free line is injective but not invertible. -/
def H3 : Prop :=
  ∀ (X : SheafedSpace.{1, 0, 0} CommRingCat.{0}), Nonempty X → Subsingleton X →
    (X.presheaf.obj (Opposite.op ⊤) ≃+* ℤ) →
    let F := SheafOfModules.free (R := ringCatSheaf X) Unit
    Mono (𝟙 F + 𝟙 F) ∧ ¬ IsIso (𝟙 F + 𝟙 F)

/-- On a point a nonzero locally free module has a nonzero coordinate projection. -/
def H4 : Prop :=
  ∀ (X : SheafedSpace.{1, 0, 0} CommRingCat.{0}), Nonempty X → Subsingleton X →
    ∀ M : SheafOfModules.{0} (ringCatSheaf X), M.IsLocallyFree → ¬ IsZero M →
      ∃ p : M ⟶ SheafOfModules.free (R := ringCatSheaf X) Unit, p ≠ 0

lemma integers_not_local : ¬ IsLocalRing ℤ := by
  intro h
  have hu := IsLocalRing.isUnit_or_isUnit_of_add_one (show (3 : ℤ) + (-2) = 1 by decide)
  norm_num [Int.isUnit_iff] at hu

lemma doubling_commutes {C : Type*} [Category C] [Preadditive C]
    {A B : C} (q : A ⟶ B) (p : B ⟶ A) :
    (q ≫ p) ≫ (𝟙 A + 𝟙 A) = ((𝟙 A + 𝟙 A) ≫ q) ≫ p := by
  simp only [Preadditive.comp_add, Preadditive.add_comp, Category.comp_id, Category.id_comp]

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_45421.main := by
  intro point locality doubling projection
  obtain ⟨X, x, hs, ⟨global⟩, ⟨stalk⟩⟩ := point
  refine ⟨X, ?_, ?_⟩
  · intro S
    refine ⟨fun e ↦ ?_⟩
    have := locality X S e x
    exact integers_not_local (IsLocalRing.of_surjective' stalk.toRingHom stalk.surjective)
  · let F := SheafOfModules.free (R := ringCatSheaf X) Unit
    let d : F ⟶ F := 𝟙 F + 𝟙 F
    obtain ⟨hm, hi⟩ : Mono d ∧ ¬ IsIso d := doubling X ⟨x⟩ hs global
    have hn : ¬ IsZero (cokernel d) := by
      intro hz
      have := Preadditive.epi_of_isZero_cokernel d hz
      exact hi (isIso_of_mono_of_epi d)
    refine ⟨cokernel d, ?_, hn, ?_⟩
    · exact (SheafOfModules.presentationOfIsCokernelFree d (cokernel.π d)
        (cokernel.condition d) (cokernelIsCokernel d)).isQuasicoherent
    · intro hfree
      obtain ⟨p, hp⟩ := projection X ⟨x⟩ hs (cokernel d) hfree hn
      apply hp
      apply (cancel_epi (cokernel.π d)).mp
      apply (cancel_mono d).mp
      rw [comp_zero, zero_comp]
      calc
        (cokernel.π d ≫ p) ≫ d = (d ≫ cokernel.π d) ≫ p :=
          doubling_commutes (cokernel.π d) p
        _ = 0 := by rw [cokernel.condition, zero_comp]

end OMA.R_mo_45421_R1
