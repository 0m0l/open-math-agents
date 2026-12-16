import OMAStatements.S_mo_470235
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.Algebra.Group.Defs

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_470235.main := by
  intro C _ _ _ X instG hmul0
  let _ : ∀ T : C, Group (T ⟶ X) := instG
  have hmul : ∀ (T' T : C) (f : T' ⟶ T) (g h : T ⟶ X), f ≫ (g * h) = (f ≫ g) * (f ≫ h) := hmul0
  have hone : ∀ (T' T : C) (f : T' ⟶ T), f ≫ (1 : T ⟶ X) = (1 : T' ⟶ X) := by
    intro T' T f
    have h1 : f ≫ ((1 : T ⟶ X) * (1 : T ⟶ X)) = (f ≫ (1 : T ⟶ X)) * (f ≫ (1 : T ⟶ X)) :=
      hmul T' T f 1 1
    rw [one_mul] at h1
    exact mul_left_cancel (h1.symm.trans (mul_one _).symm)
  have hinv : ∀ (T' T : C) (f : T' ⟶ T) (g : T ⟶ X), f ≫ g⁻¹ = (f ≫ g)⁻¹ := by
    intro T' T f g
    apply eq_inv_of_mul_eq_one_left
    rw [← hmul T' T f g⁻¹ g, inv_mul_cancel, hone]
  let m : X ⨯ X ⟶ X := (prod.fst : X ⨯ X ⟶ X) * (prod.snd : X ⨯ X ⟶ X)
  let e : ⊤_ C ⟶ X := (1 : ⊤_ C ⟶ X)
  let inv : X ⟶ X := (𝟙 X : X ⟶ X)⁻¹
  have hm_rec : ∀ (T : C) (g h : T ⟶ X), prod.lift g h ≫ m = g * h := by
    intro T g h
    simp only [m, hmul, prod.lift_fst, prod.lift_snd]
  have he_rec : ∀ (T : C), terminal.from T ≫ e = (1 : T ⟶ X) := fun T => hone T (⊤_ C) _
  have hinv_rec : ∀ (T : C) (g : T ⟶ X), g ≫ inv = g⁻¹ := by
    intro T g
    simp only [inv, hinv, Category.comp_id]
  refine ⟨(m, e, inv), ⟨hm_rec, he_rec, hinv_rec, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have h1 : prod.map m (𝟙 X) ≫ m =
        ((prod.fst ≫ prod.fst) * (prod.fst ≫ prod.snd)) * prod.snd := by
      have hmap : prod.map m (𝟙 X) = prod.lift (prod.fst ≫ m) (prod.snd ≫ 𝟙 X) := by
        apply prod.hom_ext
        · simp only [prod.map_fst, prod.lift_fst]
        · simp only [prod.map_snd, prod.lift_snd]
      rw [hmap, hm_rec, Category.comp_id]
      have hfst : (prod.fst : (X ⨯ X) ⨯ X ⟶ X ⨯ X) ≫ m =
          ((prod.fst : (X ⨯ X) ⨯ X ⟶ X ⨯ X) ≫ prod.fst) *
            ((prod.fst : (X ⨯ X) ⨯ X ⟶ X ⨯ X) ≫ prod.snd) := by
        simp only [m, hmul]
      rw [hfst]
    have h2 : (prod.associator X X X).hom ≫ prod.map (𝟙 X) m ≫ m =
        (prod.fst ≫ prod.fst) * ((prod.fst ≫ prod.snd) * prod.snd) := by
      have hmap : (prod.associator X X X).hom ≫ prod.map (𝟙 X) m =
          prod.lift (prod.fst ≫ prod.fst) (prod.lift (prod.fst ≫ prod.snd) prod.snd ≫ m) := by
        apply prod.hom_ext <;> simp
      rw [← Category.assoc, hmap, hm_rec, hm_rec]
    rw [h1, h2, mul_assoc]
  · rw [hm_rec, he_rec, one_mul]
  · rw [hm_rec, he_rec, mul_one]
  · dsimp only
    rw [hm_rec, he_rec]
    exact inv_mul_cancel (𝟙 X)
  · dsimp only
    rw [hm_rec, he_rec]
    exact mul_inv_cancel (𝟙 X)
  · rintro ⟨m', e', inv'⟩ ⟨hm', he', hinv', _⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · have h := hm' (X ⨯ X) prod.fst prod.snd
      rw [prod.lift_fst_snd, Category.id_comp] at h
      exact h
    · have h := he' (⊤_ C)
      have hid : terminal.from (⊤_ C) = 𝟙 (⊤_ C) := Subsingleton.elim _ _
      rw [hid, Category.id_comp] at h
      exact h
    · have h := hinv' X (𝟙 X)
      rw [Category.id_comp] at h
      exact h
