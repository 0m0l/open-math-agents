import OMAStatements.S_mo_500852
import Mathlib

-- Problem: Does ho(Sp_ω) admit any nontrivial wide triangulated subcategories? (comment claim)
-- Source: https://mathoverflow.net/questions/500852
-- Credit: @yhay81

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_500852.main := by
  intro C _ _ T _ hIso hBiprod A B f
  obtain ⟨b, ⟨hb⟩, hInl, _, _, hSnd⟩ := hBiprod A B
  have hTotal : b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 b.pt :=
    BinaryCofan.IsColimit.hom_ext hb.isColimit
      (by simp [Preadditive.comp_add])
      (by simp [Preadditive.comp_add])
  let eHom : b.pt ⟶ b.pt := b.fst ≫ b.inl + b.fst ≫ f ≫ b.inr + b.snd ≫ b.inr
  let eInv : b.pt ⟶ b.pt := b.fst ≫ b.inl - b.fst ≫ f ≫ b.inr + b.snd ≫ b.inr
  have hInlE : b.inl ≫ eHom = b.inl + f ≫ b.inr := by
    simp [eHom, Preadditive.comp_add]
  have hInrE : b.inr ≫ eHom = b.inr := by
    simp [eHom, Preadditive.comp_add]
  have hInlI : b.inl ≫ eInv = b.inl - f ≫ b.inr := by
    simp [eInv, Preadditive.comp_add, Preadditive.comp_sub]
  have hInrI : b.inr ≫ eInv = b.inr := by
    simp [eInv, Preadditive.comp_add, Preadditive.comp_sub]
  have hHomInv : eHom ≫ eInv = 𝟙 b.pt := by
    calc eHom ≫ eInv
        = 𝟙 b.pt ≫ eHom ≫ eInv := (Category.id_comp _).symm
      _ = (b.fst ≫ b.inl + b.snd ≫ b.inr) ≫ eHom ≫ eInv := by rw [hTotal]
      _ = b.fst ≫ (b.inl ≫ eHom) ≫ eInv + b.snd ≫ (b.inr ≫ eHom) ≫ eInv := by
            simp [Preadditive.add_comp, Category.assoc]
      _ = b.fst ≫ (b.inl + f ≫ b.inr) ≫ eInv + b.snd ≫ b.inr ≫ eInv := by
            rw [hInlE, hInrE]
      _ = b.fst ≫ (b.inl ≫ eInv + f ≫ (b.inr ≫ eInv)) + b.snd ≫ (b.inr ≫ eInv) := by
            simp [Preadditive.add_comp, Category.assoc]
      _ = b.fst ≫ ((b.inl - f ≫ b.inr) + f ≫ b.inr) + b.snd ≫ b.inr := by
            rw [hInlI, hInrI]
      _ = b.fst ≫ b.inl + b.snd ≫ b.inr := by rw [sub_add_cancel]
      _ = 𝟙 b.pt := hTotal
  have hInvHom : eInv ≫ eHom = 𝟙 b.pt := by
    calc eInv ≫ eHom
        = 𝟙 b.pt ≫ eInv ≫ eHom := (Category.id_comp _).symm
      _ = (b.fst ≫ b.inl + b.snd ≫ b.inr) ≫ eInv ≫ eHom := by rw [hTotal]
      _ = b.fst ≫ (b.inl ≫ eInv) ≫ eHom + b.snd ≫ (b.inr ≫ eInv) ≫ eHom := by
            simp [Preadditive.add_comp, Category.assoc]
      _ = b.fst ≫ (b.inl - f ≫ b.inr) ≫ eHom + b.snd ≫ b.inr ≫ eHom := by
            rw [hInlI, hInrI]
      _ = b.fst ≫ (b.inl ≫ eHom - f ≫ (b.inr ≫ eHom)) + b.snd ≫ (b.inr ≫ eHom) := by
            simp [Preadditive.sub_comp, Category.assoc]
      _ = b.fst ≫ ((b.inl + f ≫ b.inr) - f ≫ b.inr) + b.snd ≫ b.inr := by
            rw [hInlE, hInrE]
      _ = b.fst ≫ b.inl + b.snd ≫ b.inr := by rw [add_sub_cancel_right]
      _ = 𝟙 b.pt := hTotal
  let e : b.pt ≅ b.pt := ⟨eHom, eInv, hHomInv, hInvHom⟩
  have hE : T e.hom := hIso e
  have hComp : T (b.inl ≫ e.hom ≫ b.snd) := T.comp_mem _ _ hInl (T.comp_mem _ _ hE hSnd)
  have hEq : b.inl ≫ e.hom ≫ b.snd = f := by
    calc b.inl ≫ e.hom ≫ b.snd
        = (b.inl ≫ eHom) ≫ b.snd := by simp [e, Category.assoc]
      _ = (b.inl + f ≫ b.inr) ≫ b.snd := by rw [hInlE]
      _ = b.inl ≫ b.snd + f ≫ (b.inr ≫ b.snd) := by simp [Preadditive.add_comp, Category.assoc]
      _ = 0 + f ≫ 𝟙 B := by simp
      _ = f := by simp
  rwa [hEq] at hComp
