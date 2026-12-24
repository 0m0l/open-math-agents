import OMAStatements.S_arxiv_1801_08973
import Mathlib

open OMA.S_arxiv_1801_08973
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_08973.main := by
  refine ⟨?_, ?_⟩
  · intro i p h0 hi
    refine ⟨?_, ?_, ?_⟩
    · intro n a b ⟨e⟩
      exact le_antisymm (leOfHom e.hom) (leOfHom e.inv)
    · intro D _ F₁ F₂ hglue
      let objF : Fin (p + 1) → D := fun a =>
        if h : a.1 ≤ i then F₁.obj ⟨a.1, by omega⟩
        else F₂.obj ⟨a.1 - i, by omega⟩
      have hobj_left : ∀ a : Fin (i + 1), objF ⟨a.1, by omega⟩ = F₁.obj a := by
        intro a; simp [objF, Nat.le_of_lt_succ a.2]
      have hobj_right : ∀ b : Fin (p - i + 1), objF ⟨i + b.1, by omega⟩ = F₂.obj b := by
        intro b
        dsimp only [objF]
        split_ifs with h
        · have hb0 : b.1 = 0 := by omega
          have hb : b = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hb0
          have ha : (⟨i + b.1, by omega⟩ : Fin (i + 1)) = ⟨i, Nat.lt_succ_self i⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [ha, hb, hglue]
        · exact congrArg F₂.obj (Fin.ext (by dsimp only; omega))
      let mapF : ∀ a b : Fin (p + 1), (a ⟶ b) → (objF a ⟶ objF b) := fun a b f =>
        if ha : a.1 ≤ i then
          if hb : b.1 ≤ i then
            let a₁ : Fin (i + 1) := ⟨a.1, by omega⟩
            let b₁ : Fin (i + 1) := ⟨b.1, by omega⟩
            eqToHom (show objF a = F₁.obj a₁ by dsimp only [objF]; rw [dif_pos ha]) ≫
              F₁.map (homOfLE (show a₁ ≤ b₁ from leOfHom f)) ≫
              eqToHom (show F₁.obj b₁ = objF b by dsimp only [objF]; rw [dif_pos hb])
          else
            let a₁ : Fin (i + 1) := ⟨a.1, by omega⟩
            let b₂ : Fin (p - i + 1) := ⟨b.1 - i, by omega⟩
            eqToHom (show objF a = F₁.obj a₁ by dsimp only [objF]; rw [dif_pos ha]) ≫
              F₁.map (homOfLE (show a₁ ≤ ⟨i, Nat.lt_succ_self i⟩ from ha)) ≫
              eqToHom hglue ≫
              F₂.map (homOfLE (show ⟨0, Nat.zero_lt_succ _⟩ ≤ b₂ from Nat.zero_le _)) ≫
              eqToHom (show F₂.obj b₂ = objF b by dsimp only [objF]; rw [dif_neg hb])
        else
          have hb : ¬ b.1 ≤ i := by have := leOfHom f; omega
          let a₂ : Fin (p - i + 1) := ⟨a.1 - i, by omega⟩
          let b₂ : Fin (p - i + 1) := ⟨b.1 - i, by omega⟩
          eqToHom (show objF a = F₂.obj a₂ by dsimp only [objF]; rw [dif_neg ha]) ≫
            F₂.map (homOfLE (show a₂ ≤ b₂ from Nat.sub_le_sub_right (leOfHom f) i)) ≫
            eqToHom (show F₂.obj b₂ = objF b by dsimp only [objF]; rw [dif_neg hb])
      have hmid_eq : ∀ (a b c : Fin (p + 1)) (h₁ : a ≤ b) (h₂ : b ≤ c),
          mapF a b (homOfLE h₁) ≫ mapF b c (homOfLE h₂) = mapF a c (homOfLE (h₁.trans h₂)) := by
        intro a b c h₁ h₂
        dsimp only [mapF]
        by_cases ha : a.1 ≤ i <;> by_cases hb : b.1 ≤ i <;> by_cases hc : c.1 ≤ i
        · simp only [dif_pos ha, dif_pos hb, dif_pos hc, Category.assoc,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rw [← F₁.map_comp_assoc]; congr 1
        · simp only [dif_pos ha, dif_pos hb, dif_neg hc, Category.assoc,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rw [← F₁.map_comp_assoc]; congr 1
        · exact absurd (h₁.trans h₂) (by change ¬ a.1 ≤ c.1; omega)
        · simp only [dif_pos ha, dif_neg hb, dif_neg hc, Category.assoc,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rw [← F₂.map_comp_assoc]; congr 1
        · exact absurd h₁ (by change ¬ a.1 ≤ b.1; omega)
        · exact absurd h₁ (by change ¬ a.1 ≤ b.1; omega)
        · exact absurd h₂ (by change ¬ b.1 ≤ c.1; omega)
        · simp only [dif_neg ha, dif_neg hb, dif_neg hc, Category.assoc,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rw [← F₂.map_comp_assoc]; congr 1
      let F : Fin (p + 1) ⥤ D :=
        { obj := objF
          map := fun {a b} f => mapF a b f
          map_id := fun a => by
            dsimp only [mapF]
            by_cases ha : a.1 ≤ i
            · simp only [dif_pos ha]
              rw [show (homOfLE _ : (⟨a.1, by omega⟩ : Fin (i + 1)) ⟶ ⟨a.1, by omega⟩) = 𝟙 _ from Subsingleton.elim _ _,
                F₁.map_id]
              simp
            · simp only [dif_neg ha]
              rw [show (homOfLE _ : (⟨a.1 - i, by omega⟩ : Fin (p - i + 1)) ⟶ ⟨a.1 - i, by omega⟩) = 𝟙 _ from Subsingleton.elim _ _,
                F₂.map_id]
              simp
          map_comp := fun {a b c} f g => by
            have hf : f = homOfLE (leOfHom f) := Subsingleton.elim _ _
            have hg : g = homOfLE (leOfHom g) := Subsingleton.elim _ _
            rw [hf, hg]
            exact (hmid_eq a b c (leOfHom f) (leOfHom g)).symm }
      have hF_left : embLeft i p hi ⋙ F = F₁ := by
        refine CategoryTheory.Functor.ext hobj_left fun a b f => ?_
        have ha : a.1 ≤ i := Nat.le_of_lt_succ a.2
        have hb : b.1 ≤ i := Nat.le_of_lt_succ b.2
        change mapF ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ (homOfLE (leOfHom f)) = _
        dsimp only [mapF]
        simp only [dif_pos ha, dif_pos hb]
        congr 1
      have hF_right : embRight i p hi ⋙ F = F₂ := by
        refine CategoryTheory.Functor.ext hobj_right fun a b f => ?_
        change mapF ⟨i + a.1, by omega⟩ ⟨i + b.1, by omega⟩ (homOfLE (Nat.add_le_add_left (leOfHom f) i)) = _
        dsimp only [mapF]
        by_cases ha : i + a.1 ≤ i
        · have ha0 : a.1 = 0 := by omega
          by_cases hb : i + b.1 ≤ i
          · have hb0 : b.1 = 0 := by omega
            have hab : a = b := Fin.ext (by omega)
            subst hab
            have hfa : a = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext ha0
            subst hfa
            simp only [dif_pos ha]
            rw [show (homOfLE _ : (⟨i + 0, by omega⟩ : Fin (i + 1)) ⟶ ⟨i + 0, by omega⟩) = 𝟙 _ from Subsingleton.elim _ _,
              show f = 𝟙 _ from Subsingleton.elim _ _, F₁.map_id, F₂.map_id]
            simp only [Category.id_comp]
            rw [eqToHom_trans, eqToHom_refl]
            change 𝟙 (objF ⟨i + 0, by omega⟩) =
              eqToHom (hobj_right ⟨0, Nat.zero_lt_succ _⟩) ≫
              eqToHom (hobj_right ⟨0, Nat.zero_lt_succ _⟩).symm
            rw [eqToHom_trans, eqToHom_refl]
          · simp only [dif_pos ha, dif_neg hb]
            have hfa : a = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext ha0
            subst hfa
            rw [show (homOfLE _ : (⟨i + 0, by omega⟩ : Fin (i + 1)) ⟶ ⟨i, Nat.lt_succ_self i⟩) = 𝟙 _ from Subsingleton.elim _ _,
              F₁.map_id]
            have hb' : (⟨i + b.1 - i, by omega⟩ : Fin (p - i + 1)) = b := Fin.ext (by dsimp only; omega)
            have hm : (homOfLE (Nat.zero_le _) :
                (⟨0, Nat.zero_lt_succ _⟩ : Fin (p - i + 1)) ⟶ ⟨i + b.1 - i, by omega⟩) =
                f ≫ eqToHom hb'.symm := Subsingleton.elim _ _
            simp only [Category.id_comp, eqToHom_trans_assoc]
            rw [hm, F₂.map_comp]
            simp [eqToHom_map]
            rfl
        · have hb : ¬ i + b.1 ≤ i := by have := leOfHom f; omega
          simp only [dif_neg ha, dif_neg hb]
          have ha' : (⟨i + a.1 - i, by omega⟩ : Fin (p - i + 1)) = a := Fin.ext (by dsimp only; omega)
          have hb' : (⟨i + b.1 - i, by omega⟩ : Fin (p - i + 1)) = b := Fin.ext (by dsimp only; omega)
          have hm : (homOfLE (Nat.sub_le_sub_right (Nat.add_le_add_left (leOfHom f) i) i) :
              (⟨i + a.1 - i, by omega⟩ : Fin (p - i + 1)) ⟶ ⟨i + b.1 - i, by omega⟩) =
              eqToHom ha' ≫ f ≫ eqToHom hb'.symm := Subsingleton.elim _ _
          rw [hm, F₂.map_comp, F₂.map_comp]
          simp [eqToHom_map]
          rfl
      refine ⟨F, ⟨hF_left, hF_right⟩, ?_⟩
      intro F' ⟨hL', hR'⟩
      have hobj' : ∀ a : Fin (p + 1), F'.obj a = F.obj a := by
        intro a
        by_cases ha : a.1 ≤ i
        · have := congrArg (fun G : Fin (i + 1) ⥤ D => G.obj ⟨a.1, by omega⟩) (hL'.trans hF_left.symm)
          simpa [embLeft] using this
        · have ha_eq : (⟨i + (a.1 - i), by omega⟩ : Fin (p + 1)) = a := Fin.ext (by dsimp only; omega)
          have := congrArg (fun G : Fin (p - i + 1) ⥤ D => G.obj ⟨a.1 - i, by omega⟩) (hR'.trans hF_right.symm)
          simpa [embRight, ha_eq] using this
      refine CategoryTheory.Functor.ext hobj' fun a b f => ?_
      have hf : f = homOfLE (leOfHom f) := Subsingleton.elim _ _
      rw [hf]
      have hmap_L : ∀ (a b : Fin (p + 1)) (ha : a.1 ≤ i) (hb : b.1 ≤ i) (h : a ≤ b),
          F'.map (homOfLE h) = eqToHom (hobj' a) ≫ F.map (homOfLE h) ≫ eqToHom (hobj' b).symm := by
        intro a b ha hb h
        have hcomp := Functor.congr_hom (hL'.trans hF_left.symm)
          (homOfLE (show (⟨a.1, by omega⟩ : Fin (i + 1)) ≤ ⟨b.1, by omega⟩ from h))
        simpa [embLeft, Monotone.functor] using hcomp
      have hmap_R_aux : ∀ (x y : Fin (p - i + 1)) (hxy : x ≤ y),
          F'.map (homOfLE (show (⟨i + x.1, by omega⟩ : Fin (p + 1)) ≤ ⟨i + y.1, by omega⟩ from
            Nat.add_le_add_left hxy i)) =
          eqToHom (hobj' ⟨i + x.1, by omega⟩) ≫
          F.map (homOfLE (show (⟨i + x.1, by omega⟩ : Fin (p + 1)) ≤ ⟨i + y.1, by omega⟩ from
            Nat.add_le_add_left hxy i)) ≫
          eqToHom (hobj' ⟨i + y.1, by omega⟩).symm := by
        intro x y hxy
        have hcomp := Functor.congr_hom (hR'.trans hF_right.symm) (homOfLE hxy)
        simpa [embRight, Monotone.functor] using hcomp
      have hmap_R : ∀ (a b : Fin (p + 1)) (ha : i ≤ a.1) (hb : i ≤ b.1) (h : a ≤ b),
          F'.map (homOfLE h) = eqToHom (hobj' a) ≫ F.map (homOfLE h) ≫ eqToHom (hobj' b).symm := by
        intro a b ha hb h
        have hsub : (⟨a.1 - i, by omega⟩ : Fin (p - i + 1)) ≤ ⟨b.1 - i, by omega⟩ :=
          Nat.sub_le_sub_right h i
        have haux := hmap_R_aux ⟨a.1 - i, by omega⟩ ⟨b.1 - i, by omega⟩ hsub
        have ha_eq : (⟨i + (a.1 - i), by omega⟩ : Fin (p + 1)) = a := Fin.ext (by dsimp only; omega)
        have hb_eq : (⟨i + (b.1 - i), by omega⟩ : Fin (p + 1)) = b := Fin.ext (by dsimp only; omega)
        have := congrArg (fun k => eqToHom (congrArg F'.obj ha_eq.symm) ≫ k ≫ eqToHom (congrArg F'.obj hb_eq)) haux
        have hm : homOfLE (show (⟨i + (a.1 - i), by omega⟩ : Fin (p + 1)) ≤ ⟨i + (b.1 - i), by omega⟩ from
            Nat.add_le_add_left hsub i) = eqToHom ha_eq ≫ homOfLE h ≫ eqToHom hb_eq.symm :=
          Subsingleton.elim _ _
        rw [hm] at this
        simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
          eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id] at this
        exact this
      by_cases ha : a.1 ≤ i
      · by_cases hb : b.1 ≤ i
        · exact hmap_L a b ha hb (leOfHom f)
        · let mid : Fin (p + 1) := ⟨i, by omega⟩
          have h1 : a ≤ mid := ha
          have h2 : mid ≤ b := show i ≤ b.1 by omega
          have hsplit : homOfLE (leOfHom f) = homOfLE h1 ≫ homOfLE h2 := Subsingleton.elim _ _
          rw [hsplit, F'.map_comp, F.map_comp, hmap_L a mid ha le_rfl h1, hmap_R mid b le_rfl (by omega) h2]
          simp
      · exact hmap_R a b (by omega) (by have := leOfHom f; omega) (leOfHom f)
    · intro Z g₁ g₂ hglue
      let g : Fin (p + 1) → Z := fun a =>
        if h : a.1 ≤ i then g₁ ⟨a.1, by omega⟩ else g₂ ⟨a.1 - i, by omega⟩
      refine ⟨g, ⟨?_, ?_⟩, ?_⟩
      · intro a; simp [g, Nat.le_of_lt_succ a.2]
      · intro b
        dsimp only [g]
        split_ifs with h
        · have hb0 : b.1 = 0 := by omega
          have : (⟨i + b.1, by omega⟩ : Fin (i + 1)) = ⟨i, Nat.lt_succ_self i⟩ :=
            Fin.ext (by dsimp only; omega)
          have hb : b = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hb0
          rw [this, hb, hglue]
        · exact congrArg g₂ (Fin.ext (by dsimp only; omega))
      · intro g' ⟨hL', hR'⟩
        funext a
        by_cases ha : a.1 ≤ i
        · simpa [g, ha] using hL' ⟨a.1, by omega⟩
        · have ha_eq : (⟨i + (a.1 - i), by omega⟩ : Fin (p + 1)) = a := Fin.ext (by dsimp only; omega)
          simpa [g, ha, ha_eq] using hR' ⟨a.1 - i, by omega⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨{
        functor := { obj := fun _ => ⟨PUnit.unit⟩, map := fun _ => 𝟙 _ }
        inverse := { obj := fun _ => ⟨false⟩, map := fun _ => PUnit.unit }
        unitIso := NatIso.ofComponents (fun _ => ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩)
          (fun _ => rfl)
        counitIso := NatIso.ofComponents (fun _ => Iso.refl _)
          (fun {X Y} f => by cases X; cases Y; exact Subsingleton.elim _ _)
        functor_unitIso_comp := fun _ => by simp }⟩
    · intro D _ F X₀ X₁ h0 h2 h1 h3 h02 h13
      let f : X₀ ⟶ X₁ := eqToHom h0.symm ≫ F.map (homOfLE (by decide : (0 : Fin 4) ≤ 1)) ≫ eqToHom h1
      let g : X₁ ⟶ X₀ := eqToHom h1.symm ≫ F.map (homOfLE (by decide : (1 : Fin 4) ≤ 2)) ≫ eqToHom h2
      let f' : X₀ ⟶ X₁ := eqToHom h2.symm ≫ F.map (homOfLE (by decide : (2 : Fin 4) ≤ 3)) ≫ eqToHom h3
      have hfg : f ≫ g = 𝟙 X₀ := by
        dsimp only [f, g]
        have hcomp : F.map (homOfLE (by decide : (0 : Fin 4) ≤ 1)) ≫
            F.map (homOfLE (by decide : (1 : Fin 4) ≤ 2)) =
            F.map (homOfLE (by decide : (0 : Fin 4) ≤ 2)) := by
          rw [← F.map_comp]; congr 1
        simp only [Category.assoc]
        rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← Category.assoc (F.map _), hcomp, h02]
        simp
      have hgf' : g ≫ f' = 𝟙 X₁ := by
        dsimp only [g, f']
        have hcomp : F.map (homOfLE (by decide : (1 : Fin 4) ≤ 2)) ≫
            F.map (homOfLE (by decide : (2 : Fin 4) ≤ 3)) =
            F.map (homOfLE (by decide : (1 : Fin 4) ≤ 3)) := by
          rw [← F.map_comp]; congr 1
        simp only [Category.assoc]
        rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← Category.assoc (F.map _), hcomp, h13]
        simp
      have hff' : f = f' := by
        calc f = f ≫ 𝟙 X₁ := (Category.comp_id f).symm
          _ = f ≫ (g ≫ f') := by rw [hgf']
          _ = (f ≫ g) ≫ f' := (Category.assoc f g f').symm
          _ = 𝟙 X₀ ≫ f' := by rw [hfg]
          _ = f' := Category.id_comp f'
      have hgf : g ≫ f = 𝟙 X₁ := by rwa [hff']
      let iso : X₀ ≅ X₁ := ⟨f, g, hfg, hgf⟩
      refine ⟨iso, rfl, rfl, hff', ?_⟩
      let Gobj : OMA.S_arxiv_1801_08973.WalkingIso → D := fun a => if a.val then X₁ else X₀
      let Gmap : ∀ (a b : OMA.S_arxiv_1801_08973.WalkingIso), (a ⟶ b) → (Gobj a ⟶ Gobj b) := fun a b _ =>
        match a, b with
        | ⟨false⟩, ⟨false⟩ => 𝟙 X₀
        | ⟨false⟩, ⟨true⟩ => f
        | ⟨true⟩, ⟨false⟩ => g
        | ⟨true⟩, ⟨true⟩ => 𝟙 X₁
      let G : OMA.S_arxiv_1801_08973.WalkingIso ⥤ D :=
        { obj := Gobj
          map := fun {a b} m => Gmap a b m
          map_id := fun a => by rcases a with ⟨_ | _⟩ <;> rfl
          map_comp := fun {a b c} m₁ m₂ => by
            rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;>
              dsimp only [Gmap, Gobj] <;> simp [hfg, hgf] }
      have hGobj : ∀ j : Fin 4, (fin4ToIso ⋙ G).obj j = F.obj j := by
        intro j; fin_cases j
        · exact h0.symm
        · exact h1.symm
        · exact h2.symm
        · exact h3.symm
      have hGF : fin4ToIso ⋙ G = F := by
        refine CategoryTheory.Functor.ext hGobj fun a b m => ?_
        have hm : m = homOfLE (leOfHom m) := Subsingleton.elim _ _
        rw [hm]
        have hle : a.1 ≤ b.1 := leOfHom m
        fin_cases a <;> fin_cases b
        · change 𝟙 X₀ = eqToHom h0.symm ≫ F.map (𝟙 0) ≫ eqToHom h0; simp
        · simp [G, Gmap, fin4ToIso, f]
        · change 𝟙 X₀ = eqToHom h0.symm ≫ F.map (homOfLE (by decide : (0 : Fin 4) ≤ 2)) ≫ eqToHom h2
          rw [h02]; simp
        · have h03 : F.map (homOfLE (by decide : (0 : Fin 4) ≤ 3)) =
              F.map (homOfLE (by decide : (0 : Fin 4) ≤ 2)) ≫ F.map (homOfLE (by decide : (2 : Fin 4) ≤ 3)) := by
            rw [← F.map_comp]; congr 1
          change f = eqToHom h0.symm ≫ F.map (homOfLE (by decide : (0 : Fin 4) ≤ 3)) ≫ eqToHom h3
          rw [h03, h02, hff']; dsimp only [f']; simp
        · exact absurd hle (by decide)
        · change 𝟙 X₁ = eqToHom h1.symm ≫ F.map (𝟙 1) ≫ eqToHom h1; simp
        · simp [G, Gmap, fin4ToIso, g]
        · change 𝟙 X₁ = eqToHom h1.symm ≫ F.map (homOfLE (by decide : (1 : Fin 4) ≤ 3)) ≫ eqToHom h3
          rw [h13]; simp
        · exact absurd hle (by decide)
        · exact absurd hle (by decide)
        · change 𝟙 X₀ = eqToHom h2.symm ≫ F.map (𝟙 2) ≫ eqToHom h2; simp
        · simp [G, Gmap, fin4ToIso, hff', f']
        · exact absurd hle (by decide)
        · exact absurd hle (by decide)
        · exact absurd hle (by decide)
        · change 𝟙 X₁ = eqToHom h3.symm ≫ F.map (𝟙 3) ≫ eqToHom h3; simp
      refine ⟨G, ⟨hGF, rfl, rfl⟩, ?_⟩
      intro G' ⟨hG'F, hG'0, hG'1⟩
      have hobj' : ∀ a : OMA.S_arxiv_1801_08973.WalkingIso, G'.obj a = G.obj a := by
        rintro ⟨_ | _⟩
        · exact hG'0
        · exact hG'1
      refine CategoryTheory.Functor.ext hobj' fun a b m => ?_
      have h01 : G'.map (PUnit.unit : (⟨false⟩ : OMA.S_arxiv_1801_08973.WalkingIso) ⟶ ⟨true⟩) =
          eqToHom hG'0 ≫ f ≫ eqToHom hG'1.symm := by
        have h := Functor.congr_hom hG'F (homOfLE (by decide : (0 : Fin 4) ≤ 1))
        dsimp only [Functor.comp_map, fin4ToIso, f] at h ⊢
        rw [h]; simp
      have h12 : G'.map (PUnit.unit : (⟨true⟩ : OMA.S_arxiv_1801_08973.WalkingIso) ⟶ ⟨false⟩) =
          eqToHom hG'1 ≫ g ≫ eqToHom hG'0.symm := by
        have h := Functor.congr_hom hG'F (homOfLE (by decide : (1 : Fin 4) ≤ 2))
        dsimp only [Functor.comp_map, fin4ToIso, g] at h ⊢
        rw [h]; simp
      rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases m with ⟨⟩
      · change G'.map (𝟙 ⟨false⟩) = _; rw [G'.map_id]
        change 𝟙 (G'.obj ⟨false⟩) = eqToHom hG'0 ≫ 𝟙 X₀ ≫ eqToHom hG'0.symm; simp
      · exact h01
      · exact h12
      · change G'.map (𝟙 ⟨true⟩) = _; rw [G'.map_id]
        change 𝟙 (G'.obj ⟨true⟩) = eqToHom hG'1 ≫ 𝟙 X₁ ≫ eqToHom hG'1.symm; simp
    · exact fun ⟨⟩ => ⟨Quot.mk PushoutRel (Sum.inr false), rfl⟩
    · let toBool : Quot PushoutRel → Bool := Quot.lift
        (fun s => match s with
          | Sum.inl ⟨0, _⟩ => false
          | Sum.inl ⟨2, _⟩ => false
          | Sum.inl ⟨1, _⟩ => true
          | Sum.inl ⟨3, _⟩ => true
          | Sum.inr b => b)
        (fun a b hab => by
          cases hab with
          | glue x =>
            rcases x with ⟨k, hk⟩ | ⟨k, hk⟩ <;> interval_cases k <;> rfl)
      let fromBool : Bool → Quot PushoutRel := fun b => Quot.mk PushoutRel (Sum.inr b)
      refine ⟨{
        toFun := toBool
        invFun := fromBool
        left_inv := fun q => by
          induction q using Quot.inductionOn with
          | h s =>
            rcases s with ⟨k, hk⟩ | b
            · interval_cases k
              · exact Quot.sound (PushoutRel.glue (Sum.inl 0)) |>.symm
              · exact Quot.sound (PushoutRel.glue (Sum.inr 0)) |>.symm
              · exact Quot.sound (PushoutRel.glue (Sum.inl 1)) |>.symm
              · exact Quot.sound (PushoutRel.glue (Sum.inr 1)) |>.symm
            · rfl
        right_inv := fun b => rfl }⟩
