import OMAStatements.S_mo_391557
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_391557.main := by
  intro C _ _ _ X hX Y Z ⟨f⟩
  have h1 : (biprod.inl ≫ f.hom ≫ biprod.fst) ≫ (biprod.inl ≫ f.inv ≫ biprod.fst)
      + (biprod.inl ≫ f.hom ≫ biprod.snd ≫ biprod.inr ≫ f.inv ≫ biprod.fst) = 𝟙 X := by
    have : biprod.inl ≫ f.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ f.inv ≫ biprod.fst = 𝟙 X := by
      rw [biprod.total]; simp
    rw [← this]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
  obtain ⟨q, hq⟩ := hX _ _ _ h1
  let c : Z ⟶ X := biprod.inr ≫ f.inv ≫ biprod.fst ≫ q
  let N : X ⊞ Z ⟶ X ⊞ Z := biprod.snd ≫ c ≫ biprod.inl
  have hN : N ≫ N = 0 := by simp [N]
  let E : X ⊞ Z ≅ X ⊞ Z :=
    { hom := 𝟙 _ + N
      inv := 𝟙 _ - N
      hom_inv_id := by simp [Preadditive.add_comp, Preadditive.comp_sub, hN]
      inv_hom_id := by simp [Preadditive.sub_comp, Preadditive.comp_add, hN] }
  let F := f ≪≫ E
  have hc : biprod.inl ≫ F.hom ≫ biprod.fst = (biprod.inl ≫ f.hom ≫ biprod.fst)
      + (biprod.inl ≫ f.hom ≫ biprod.snd ≫ biprod.inr ≫ f.inv ≫ biprod.fst) ≫ q := by
    simp only [F, E, N, c, Iso.trans_hom, Category.assoc, Preadditive.add_comp,
      Preadditive.comp_add, Category.id_comp, Category.comp_id, biprod.inl_fst]
  have : IsIso (biprod.inl ≫ F.hom ≫ biprod.fst) := by rw [hc]; exact hq
  exact ⟨Biprod.isoElim F⟩
