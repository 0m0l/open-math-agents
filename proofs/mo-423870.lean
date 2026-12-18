import OMAStatements.S_mo_423870
import Mathlib

/-!
(→) For the unique coalgebra map `h` out of `(D.total, step)`, `D.incl ≫ h` is a coalgebra
endomorphism of the final coalgebra, hence the identity, so `h` is a coterm; uniqueness from `h`.
(←) Use the cofamily `coprod.inr : B ⟶ A ⨿ B` with the coalgebra built from `s` and `out`;
the coterm `t` gives `coprod.inl ≫ t`, and any other map `h'` yields the coterm `desc h' 𝟙`.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_423870.main := by
  intro C _ _ F B out
  constructor
  · intro hfin D step hD
    obtain ⟨h, hh, huniq⟩ := hfin D.total step
    have hid : D.incl ≫ h = 𝟙 B := by
      have h1 : out ≫ F.map (D.incl ≫ h) = (D.incl ≫ h) ≫ out := by
        rw [Functor.map_comp, ← Category.assoc, hD, Category.assoc, hh, Category.assoc]
      have h2 : out ≫ F.map (𝟙 B) = 𝟙 B ≫ out := by simp
      exact (hfin B out).unique h1 h2
    exact ⟨⟨h, hid⟩, hh, fun t' ht' => Subtype.ext (huniq t'.val ht')⟩
  · intro hfam A s
    obtain ⟨step, hstep⟩ : ∃ st : A ⨿ B ⟶ F.obj (A ⨿ B),
        st = coprod.desc (s ≫ F.map coprod.inl) (out ≫ F.map coprod.inr) := ⟨_, rfl⟩
    have hinl : coprod.inl ≫ step = s ≫ F.map coprod.inl := by rw [hstep, coprod.inl_desc]
    have hinr : coprod.inr ≫ step = out ≫ F.map coprod.inr := by rw [hstep, coprod.inr_desc]
    obtain ⟨t, ht, hut⟩ := hfam ⟨A ⨿ B, coprod.inr⟩ step hinr.symm
    have ht2 : step ≫ F.map (t.val : A ⨿ B ⟶ B) = (t.val : A ⨿ B ⟶ B) ≫ out := ht
    refine ⟨coprod.inl ≫ t.val, ?_, fun h' hh' => ?_⟩
    · calc s ≫ F.map (coprod.inl ≫ (t.val : A ⨿ B ⟶ B))
          = (coprod.inl ≫ step) ≫ F.map (t.val : A ⨿ B ⟶ B) := by
            rw [hinl, Functor.map_comp, Category.assoc]
        _ = (coprod.inl ≫ (t.val : A ⨿ B ⟶ B)) ≫ out := by
            rw [Category.assoc, ht2, Category.assoc]
    · have ht' : step ≫ F.map (coprod.desc h' (𝟙 B)) = coprod.desc h' (𝟙 B) ≫ out := by
        apply coprod.hom_ext
        · rw [← Category.assoc, hinl, Category.assoc, ← Functor.map_comp, coprod.inl_desc, hh',
            ← Category.assoc, coprod.inl_desc]
        · rw [← Category.assoc, hinr, Category.assoc, ← Functor.map_comp, coprod.inr_desc,
            CategoryTheory.Functor.map_id, Category.comp_id, ← Category.assoc, coprod.inr_desc, Category.id_comp]
      have := hut ⟨coprod.desc h' (𝟙 B), coprod.inr_desc _ _⟩ ht'
      rw [← this]
      exact (coprod.inl_desc h' (𝟙 B)).symm
