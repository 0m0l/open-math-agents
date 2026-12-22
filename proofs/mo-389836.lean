import OMAStatements.S_mo_389836
import Mathlib

/-!
The image Z of the zero module is a zero object of C. Taking X = Z, A = B = image of R, the
bijection shows that all maps Z ⨯ A ⟶ A are equal (Z is initial). Precomposing prod.snd and
prod.snd ≫ F.map 0 with the section A ⟶ Z ⨯ A gives 𝟙 A = F.map 0, hence 𝟙 R = 0 by
faithfulness, so 1 = 0 in R.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_389836.main := by
  intro R _ _ C _ e _ h
  let F := e.functor
  let Z := F.obj (ModuleCat.of R PUnit)
  let A := F.obj (ModuleCat.of R R)
  have hZ := ModuleCat.isZero_of_subsingleton (ModuleCat.of R PUnit)
  have hI : IsInitial Z := IsInitial.isInitialObj F _ hZ.isInitial
  have hT : IsTerminal Z := IsTerminal.isTerminalObj F _ hZ.isTerminal
  obtain ⟨E, hE⟩ := h A A
  obtain ⟨φ⟩ := hE Z
  have h1 : (prod.snd : Z ⨯ A ⟶ A) = prod.snd ≫ F.map 0 := φ.injective (hI.hom_ext _ _)
  have h2 := congrArg (fun g => prod.lift (hT.from A) (𝟙 A) ≫ g) h1
  simp only [prod.lift_snd] at h2
  rw [← Category.assoc, prod.lift_snd, Category.id_comp] at h2
  have h3 : (𝟙 (ModuleCat.of R R)) = 0 := F.map_injective (by rw [F.map_id]; exact h2)
  have h4 := congrArg (fun f => f.hom (1 : R)) h3
  simp only [ModuleCat.hom_id, ModuleCat.hom_zero, LinearMap.id_apply, LinearMap.zero_apply] at h4
  exact one_ne_zero h4
