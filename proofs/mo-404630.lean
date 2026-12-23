import OMAStatements.S_mo_404630
import Mathlib

/-!
If the comparison were surjective, the family of identities would be finitely supported,
so 𝟙 (m i) = 0 for some i. Then every morphism from m into the constant family ℚ vanishes
at i, so composing with 𝟙 or with the map that is 0 at i gives the same result;
faithfulness forces 𝟙 = 0 on ℚ, which is false.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_404630.main := by
  classical
  rintro ⟨m, hF, hS⟩
  obtain ⟨f, hf⟩ := hS (fun i => 𝟙 (m i))
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset f.support
  have h0 : 𝟙 (m i) = 0 := by
    have := congrFun hf i
    rw [← this]
    exact DFinsupp.notMem_support_iff.mp hi
  let X : OMA.S_mo_404630.Families := fun _ => ModuleCat.of ℚ ℚ
  let g : X ⟶ X := fun j => if j = i then 0 else 𝟙 (X j)
  have hfg : (coyoneda.obj (Opposite.op m)).map (𝟙 X) = (coyoneda.obj (Opposite.op m)).map g := by
    ext h
    change h ≫ 𝟙 X = h ≫ g
    rw [Category.comp_id]
    funext j
    rw [CategoryTheory.Pi.comp_apply]
    by_cases hj : j = i
    · subst hj
      have hh : h j = 0 := by
        rw [← Category.id_comp (h j), h0, Limits.zero_comp]
      simp [g, hh]
    · simp [g, hj]
  have hg := congrArg (fun φ : (∀ j, X j ⟶ X j) => φ i) (hF.map_injective hfg)
  simp only [CategoryTheory.Pi.id_apply, g, if_pos rfl] at hg
  have h1 := congrArg (fun φ : X i ⟶ X i => φ.hom (1 : ℚ)) hg
  simp [X] at h1
