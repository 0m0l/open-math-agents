import OMAStatements.S_mo_387137
import Mathlib

/-!
Hom x y is the unit when x = y and the initial object otherwise. Composition on the diagonal is
the left unitor (transported along the equality Hom x x = unit); elsewhere the source of the
composition is initial (an initial object tensored on either side stays initial), so it is the
unique map. In each axiom, either some index pair differs, and then the source is initial and
both sides agree, or all indices are equal, and the axiom is a coherence identity for the unit.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory in
theorem OMA.solution : type_of% @OMA.S_mo_387137.main := by
  intro V _ _ _ hL hR S
  classical
  obtain ⟨H, hd, ho⟩ : ∃ H : S → S → V, (∀ x, H x x = 𝟙_ V) ∧ ∀ x y, x ≠ y → H x y = ⊥_ V :=
    ⟨fun x y => if x = y then 𝟙_ V else ⊥_ V, fun _ => if_pos rfl, fun _ _ h => if_neg h⟩
  have hIL : ∀ A W : V, IsInitial A → IsInitial (A ⊗ W) := fun A W hA =>
    (hL W).ofIso (whiskerRightIso (initialIsInitial.uniqueUpToIso hA) W)
  have hIR : ∀ A W : V, IsInitial A → IsInitial (W ⊗ A) := fun A W hA =>
    (hR W).ofIso (whiskerLeftIso W (initialIsInitial.uniqueUpToIso hA))
  have hIH : ∀ x y, x ≠ y → IsInitial (H x y) := fun x y h =>
    initialIsInitial.ofIso (eqToIso (ho x y h).symm)
  have hsrc : ∀ x y z, ¬ (x = y ∧ y = z) → IsInitial (H x y ⊗ H y z) := by
    intro x y z h
    by_cases hxy : x = y
    · exact hIR _ _ (hIH y z fun hyz => h ⟨hxy, hyz⟩)
    · exact hIL _ _ (hIH x y hxy)
  obtain ⟨comp, hc⟩ : ∃ comp : ∀ x y z : S, H x y ⊗ H y z ⟶ H x z,
      ∀ x, comp x x x = eqToHom (hd x) ▷ H x x ≫ (λ_ (H x x)).hom := by
    refine ⟨fun x y z => if h : x = y ∧ y = z then
      eqToHom (by rw [h.1, h.2]) ≫ (eqToHom (hd z) ▷ H z z ≫ (λ_ (H z z)).hom) ≫
        eqToHom (by rw [h.1, h.2]) else (hsrc x y z h).to _, ?_⟩
    intro x
    simp
  have G1 : ∀ (A : V) (h : A = 𝟙_ V),
      (λ_ A).inv ≫ eqToHom h.symm ▷ A ≫ (eqToHom h ▷ A ≫ (λ_ A).hom) = 𝟙 _ := by
    intro A h
    subst h
    simp only [eqToHom_refl]
    monoidal
  have G2 : ∀ (A : V) (h : A = 𝟙_ V),
      (ρ_ A).inv ≫ A ◁ eqToHom h.symm ≫ (eqToHom h ▷ A ≫ (λ_ A).hom) = 𝟙 _ := by
    intro A h
    subst h
    simp only [eqToHom_refl]
    monoidal
  have G3 : ∀ (A : V) (h : A = 𝟙_ V),
      (α_ A A A).inv ≫ (eqToHom h ▷ A ≫ (λ_ A).hom) ▷ A ≫ (eqToHom h ▷ A ≫ (λ_ A).hom) =
        A ◁ (eqToHom h ▷ A ≫ (λ_ A).hom) ≫ (eqToHom h ▷ A ≫ (λ_ A).hom) := by
    intro A h
    subst h
    simp only [eqToHom_refl]
    monoidal
  have hid : ∀ X Y : S,
      (λ_ (H X Y)).inv ≫ eqToHom (hd X).symm ▷ H X Y ≫ comp X X Y = 𝟙 _ := by
    intro X Y
    by_cases h : X = Y
    · subst h
      rw [hc]
      exact G1 _ (hd _)
    · exact (hIH X Y h).hom_ext _ _
  have hcid : ∀ X Y : S,
      (ρ_ (H X Y)).inv ≫ H X Y ◁ eqToHom (hd Y).symm ≫ comp X Y Y = 𝟙 _ := by
    intro X Y
    by_cases h : X = Y
    · subst h
      rw [hc]
      exact G2 _ (hd _)
    · exact (hIH X Y h).hom_ext _ _
  have hassoc : ∀ W X Y Z : S,
      (α_ (H W X) (H X Y) (H Y Z)).inv ≫ comp W X Y ▷ H Y Z ≫ comp W Y Z =
        H W X ◁ comp X Y Z ≫ comp W X Z := by
    intro W X Y Z
    by_cases h1 : W = X
    · by_cases h2 : X = Y
      · by_cases h3 : Y = Z
        · subst h1 h2 h3
          rw [hc]
          exact G3 _ (hd _)
        · exact (hIR _ (H W X) (hIR (H Y Z) (H X Y) (hIH Y Z h3))).hom_ext _ _
      · exact (hIR _ (H W X) (hIL (H X Y) (H Y Z) (hIH X Y h2))).hom_ext _ _
    · exact (hIL (H W X) (H X Y ⊗ H Y Z) (hIH W X h1)).hom_ext _ _
  exact ⟨EnrichedCategory.mk (V := V) (C := S) H (fun x => eqToHom (hd x).symm) comp
    hid hcid hassoc, hd, ho⟩
