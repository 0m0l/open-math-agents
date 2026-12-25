import OMAStatements.S_mo_419576
import Mathlib

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory CategoryTheory.SymmetricCategory CategoryTheory.MonoidalClosed
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_419576.main := by
  constructor
  · intro C _ _ _ _ R
    dsimp only
    let D : C → C := fun M => (ihom M).obj R
    let dualMap : ∀ {M N : C}, (M ⟶ N) → (D N ⟶ D M) := fun f => (MonoidalClosed.pre f).app R
    let ev : ∀ M : C, M ⟶ D (D M) :=
      fun M => MonoidalClosed.curry ((BraidedCategory.braiding (D M) M).hom ≫ (ihom.ev M).app R)
    have huncurry_inj : ∀ {A Y X : C} {f g : Y ⟶ (ihom A).obj X},
        uncurry f = uncurry g → f = g := fun {A Y X f g} h => by
      rw [← curry_uncurry f, h, curry_uncurry]
    have hdual_id : ∀ M : C, dualMap (𝟙 M) = 𝟙 (D M) := fun M => by
      dsimp [dualMap, D]; simp
    have hdual_comp : ∀ {M N K : C} (f : M ⟶ N) (g : N ⟶ K),
        dualMap (f ≫ g) = dualMap g ≫ dualMap f := fun f g => by
      dsimp [dualMap]
      have := congrArg (fun η => η.app R) (MonoidalClosed.pre_map f g)
      exact this
    have huncurry_id : ∀ M : C, uncurry (𝟙 (D M)) = (ihom.ev M).app R := fun M => by
      rw [uncurry_id_eq_ev]
    have huncurry_ev : ∀ M : C, uncurry (ev M) = (BraidedCategory.braiding (D M) M).hom ≫ (ihom.ev M).app R :=
      fun M => uncurry_curry _
    have huncurry_dual : ∀ {M N : C} (f : M ⟶ N),
        uncurry (dualMap f) = (f ▷ D N) ≫ (ihom.ev N).app R := fun {M N} f => by
      dsimp [dualMap]
      rw [← Category.id_comp ((MonoidalClosed.pre f).app R),
        uncurry_pre_app (f := 𝟙 (D N)) (g := f), huncurry_id]
    -- (a) Self-adjunction (M ⟶ D N) ≃ (N ⟶ D M)
    have hself : ∀ M N : C, Nonempty ((M ⟶ D N) ≃ (N ⟶ D M)) := fun M N =>
      ⟨{ toFun := fun f => curry ((BraidedCategory.braiding M N).hom ≫ uncurry f)
         invFun := fun g => curry ((BraidedCategory.braiding N M).hom ≫ uncurry g)
         left_inv := fun f => by
           dsimp only
           rw [uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry,
             Category.id_comp, curry_uncurry]
         right_inv := fun g => by
           dsimp only
           rw [uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry,
             Category.id_comp, curry_uncurry] }⟩
    -- (b) Naturality of ev
    have hev_nat : ∀ {M N : C} (f : M ⟶ N),
        ev M ≫ dualMap (dualMap f) = f ≫ ev N := fun {M N} f => by
      apply huncurry_inj
      have hL : uncurry (ev M ≫ dualMap (dualMap f)) =
          (dualMap f ▷ M) ≫ uncurry (ev M) := by
        dsimp [dualMap]
        rw [uncurry_pre_app (f := ev M) (g := dualMap f)]
      have hR : uncurry (f ≫ ev N) = (D N ◁ f) ≫ uncurry (ev N) := by
        rw [uncurry_natural_left]
      rw [hL, hR, huncurry_ev, huncurry_ev, ← Category.assoc, ← Category.assoc]
      rw [braiding_naturality_left, braiding_naturality_right]
      rw [Category.assoc, Category.assoc]
      congr 1
      rw [← huncurry_id M, ← uncurry_natural_left, Category.comp_id, huncurry_dual f]
    -- Helper: uncurry (ev X ≫ dualMap g) = ...
    have hcomp_dual : ∀ {M N : C} (g : M ⟶ D N),
        ev N ≫ dualMap g = curry ((BraidedCategory.braiding M N).hom ≫ uncurry g) := fun {M N} g => by
      rw [← curry_uncurry (ev N ≫ dualMap g)]
      congr 1
      dsimp [dualMap]
      rw [uncurry_pre_app (f := ev N) (g := g), huncurry_ev, ← Category.assoc,
        braiding_naturality_left, Category.assoc, ← huncurry_id N, ← uncurry_natural_left,
        Category.comp_id]
    -- (c) Triple-dual triangle identity
    have htri : ∀ M : C, ev (D M) ≫ dualMap (ev M) = 𝟙 (D M) := fun M => by
      rw [hcomp_dual (ev M), huncurry_ev, ← Category.assoc,
        SymmetricCategory.symmetry, Category.id_comp, ← huncurry_id M, curry_uncurry]
    -- (d) Reflexivity preservation
    have hrefl_dual : ∀ M : C, IsIso (ev M) → IsIso (ev (D M)) := fun M hM => by
      have := hM
      have hinv : dualMap (ev M) ≫ dualMap (inv (ev M)) = 𝟙 (D (D (D M))) := by
        rw [← hdual_comp, IsIso.inv_hom_id, hdual_id]
      have hev_eq : ev (D M) = dualMap (inv (ev M)) := by
        have h := congrArg (fun k => k ≫ dualMap (inv (ev M))) (htri M)
        rw [Category.assoc, hinv, Category.comp_id, Category.id_comp] at h
        exact h
      exact ⟨dualMap (ev M), htri M, by rw [hev_eq, hinv]⟩
    -- (e) TFAE for idempotent adjunction
    have htfae : ∀ M : C,
        (IsIso (ev (D M)) ↔ IsIso (dualMap (ev M))) ∧
        (IsIso (dualMap (ev M)) ↔ Epi (ev (D M))) := fun M => by
      constructor
      · constructor
        · intro h
          have := h
          exact ⟨ev (D M),
            by
              have h1 := congrArg (fun k => inv (ev (D M)) ≫ k) (htri M)
              rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp, Category.comp_id] at h1
              rw [h1, IsIso.inv_hom_id],
            htri M⟩
        · intro h
          have := h
          exact ⟨dualMap (ev M), htri M, by
            have h1 := congrArg (fun k => k ≫ inv (dualMap (ev M))) (htri M)
            rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp] at h1
            rw [h1, IsIso.hom_inv_id]⟩
      · constructor
        · intro h
          have := h
          have heq : ev (D M) = inv (dualMap (ev M)) := by
            have h1 := congrArg (fun k => k ≫ inv (dualMap (ev M))) (htri M)
            rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp] at h1
            exact h1
          rw [heq]; infer_instance
        · intro hepi
          have := hepi
          refine ⟨ev (D M), ?_, htri M⟩
          apply (cancel_epi (ev (D M))).1
          rw [← Category.assoc, htri M, Category.id_comp, Category.comp_id]
    -- (f) Full faithfulness on reflexive objects
    have hff : ∀ {M N : C}, IsIso (ev M) → IsIso (ev N) →
        Function.Bijective (fun f : M ⟶ N => dualMap f) ∧
        (∀ f : M ⟶ N, IsIso (dualMap f) → IsIso f) := fun {M N} hM hN => by
      have := hM; have := hN
      constructor
      · constructor
        · intro f1 f2 h
          dsimp only at h
          have h1 : f1 ≫ ev N = f2 ≫ ev N := by
            rw [← hev_nat f1, ← hev_nat f2, h]
          exact (cancel_mono (ev N)).1 h1
        · intro g
          refine ⟨ev M ≫ dualMap g ≫ inv (ev N), ?_⟩
          dsimp only
          have hinvN : dualMap (ev N) ≫ dualMap (inv (ev N)) = 𝟙 (D (D (D N))) := by
            rw [← hdual_comp, IsIso.inv_hom_id, hdual_id]
          have hinv : dualMap (inv (ev N)) = ev (D N) := by
            have h := congrArg (fun k => k ≫ dualMap (inv (ev N))) (htri N)
            rw [Category.assoc, hinvN, Category.comp_id, Category.id_comp] at h
            exact h.symm
          rw [hdual_comp, hdual_comp, hinv, hev_nat g,
            Category.assoc, htri M, Category.comp_id]
      · intro f hf
        have := hf
        have hdd : IsIso (dualMap (dualMap f)) := by
          refine ⟨dualMap (inv (dualMap f)), ?_, ?_⟩
          · rw [← hdual_comp, IsIso.inv_hom_id, hdual_id]
          · rw [← hdual_comp, IsIso.hom_inv_id, hdual_id]
        have := hdd
        have heq : f = ev M ≫ dualMap (dualMap f) ≫ inv (ev N) := by
          rw [← Category.assoc, hev_nat f, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
        rw [heq]; infer_instance
    -- (g) Monad laws and idempotence
    have hmonad : ∀ M : C,
        ev (D (D M)) ≫ dualMap (ev (D M)) = 𝟙 (D (D M)) ∧
        dualMap (dualMap (ev M)) ≫ dualMap (ev (D M)) = 𝟙 (D (D M)) ∧
        dualMap (dualMap (dualMap (ev (D M)))) ≫ dualMap (ev (D M)) =
          dualMap (ev (D (D (D M)))) ≫ dualMap (ev (D M)) ∧
        (IsIso (ev (D M)) → IsIso (dualMap (ev (D M))) ∧ IsIso (ev (D (D M)))) := fun M => by
      refine ⟨htri (D M), ?_, ?_, ?_⟩
      · rw [← hdual_comp, htri M, hdual_id]
      · rw [← hdual_comp, ← hdual_comp, hev_nat (ev (D M))]
      · intro h
        have := h
        have h2 := hrefl_dual (D M) h
        exact ⟨(htfae (D M)).1.1 h2, h2⟩
    -- (h) Currying iso, unit iso, and comparison map κ
    have hcurry_iso : ∀ M N : C, Nonempty ((ihom (M ⊗ N)).obj R ≅ (ihom M).obj ((ihom N).obj R)) := fun M N =>
      ⟨{ hom := curry (curry ((MonoidalCategory.associator N M _).inv ≫ (BraidedCategory.braiding N M).hom ▷ _ ≫ (ihom.ev (M ⊗ N)).app R))
         inv := curry ((BraidedCategory.braiding M N).hom ▷ _ ≫ (MonoidalCategory.associator N M _).hom ≫
           (N ◁ (ihom.ev M).app ((ihom N).obj R)) ≫ (ihom.ev N).app R)
         hom_inv_id := by
           apply huncurry_inj
           rw [uncurry_natural_left, uncurry_curry, ← huncurry_id (M ⊗ N)]
           let φ : (ihom (M ⊗ N)).obj R ⟶ (ihom M).obj ((ihom N).obj R) :=
             curry (curry ((MonoidalCategory.associator N M _).inv ≫
               (BraidedCategory.braiding N M).hom ▷ _ ≫ (ihom.ev (M ⊗ N)).app R))
           have h1 : (N ◁ (M ◁ φ)) ≫
               (N ◁ (ihom.ev M).app ((ihom N).obj R)) ≫ (ihom.ev N).app R =
               (MonoidalCategory.associator N M _).inv ≫ (BraidedCategory.braiding N M).hom ▷ _ ≫
                 (ihom.ev (M ⊗ N)).app R := by
             rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← uncurry_id_eq_ev,
               ← uncurry_natural_left, Category.comp_id, ← uncurry_id_eq_ev,
               ← uncurry_natural_left]
             dsimp only [Functor.id_obj]
             rw [Category.comp_id, uncurry_curry, uncurry_curry]
           have hcomm : ((M ⊗ N) ◁ φ) ≫ (BraidedCategory.braiding M N).hom ▷ _ ≫
               (MonoidalCategory.associator N M _).hom =
               (BraidedCategory.braiding M N).hom ▷ _ ≫ (MonoidalCategory.associator N M _).hom ≫
               (N ◁ (M ◁ φ)) := by
             rw [← Category.assoc, whisker_exchange, Category.assoc,
               associator_naturality_right]
           rw [show ((ihom.ev (M ⊗ N)).app R) = uncurry (𝟙 ((ihom (M ⊗ N)).obj R)) from
             (uncurry_id_eq_ev _ _).symm] at h1
           have hmain : ((M ⊗ N) ◁ φ) ≫ (BraidedCategory.braiding M N).hom ▷ _ ≫
                 (MonoidalCategory.associator N M _).hom ≫
                 (N ◁ (ihom.ev M).app ((ihom N).obj R)) ≫ (ihom.ev N).app R =
               uncurry (𝟙 ((ihom (M ⊗ N)).obj R)) := by
             calc ((M ⊗ N) ◁ φ) ≫ (BraidedCategory.braiding M N).hom ▷ _ ≫
                   (MonoidalCategory.associator N M _).hom ≫
                   (N ◁ (ihom.ev M).app ((ihom N).obj R)) ≫ (ihom.ev N).app R
                 = (((M ⊗ N) ◁ φ) ≫ (BraidedCategory.braiding M N).hom ▷ _ ≫
                   (MonoidalCategory.associator N M _).hom) ≫
                   (N ◁ (ihom.ev M).app ((ihom N).obj R)) ≫ (ihom.ev N).app R := by
                   simp only [Category.assoc]
               _ = (BraidedCategory.braiding M N).hom ▷ _ ≫ (MonoidalCategory.associator N M _).hom ≫
                   (N ◁ (M ◁ φ)) ≫ (N ◁ (ihom.ev M).app ((ihom N).obj R)) ≫ (ihom.ev N).app R := by
                   rw [hcomm]; simp only [Category.assoc]
               _ = (BraidedCategory.braiding M N).hom ▷ _ ≫ (MonoidalCategory.associator N M _).hom ≫
                   (MonoidalCategory.associator N M _).inv ≫ (BraidedCategory.braiding N M).hom ▷ _ ≫
                   uncurry (𝟙 ((ihom (M ⊗ N)).obj R)) := by
                   rw [h1]
               _ = uncurry (𝟙 ((ihom (M ⊗ N)).obj R)) := by
                   rw [← Category.assoc (MonoidalCategory.associator N M _).hom, Iso.hom_inv_id,
                     Category.id_comp, ← Category.assoc, ← comp_whiskerRight,
                     SymmetricCategory.symmetry, id_whiskerRight, Category.id_comp]
           simpa only [φ, huncurry_id] using hmain
         inv_hom_id := by
           apply huncurry_inj
           rw [uncurry_natural_left, uncurry_curry]
           apply huncurry_inj
           rw [uncurry_natural_left, uncurry_curry]
           let ψ : (ihom M).obj ((ihom N).obj R) ⟶ (ihom (M ⊗ N)).obj R :=
             curry ((BraidedCategory.braiding M N).hom ▷ _ ≫
               (MonoidalCategory.associator N M _).hom ≫
               (N ◁ (ihom.ev M).app ((ihom N).obj R)) ≫ (ihom.ev N).app R)
           have hcomm : (N ◁ (M ◁ ψ)) ≫ (MonoidalCategory.associator N M _).inv ≫
               (BraidedCategory.braiding N M).hom ▷ _ =
               (MonoidalCategory.associator N M _).inv ≫ (BraidedCategory.braiding N M).hom ▷ _ ≫
               ((M ⊗ N) ◁ ψ) := by
             rw [← Category.assoc, associator_inv_naturality_right, Category.assoc,
               whisker_exchange]
           calc (N ◁ (M ◁ ψ)) ≫ (MonoidalCategory.associator N M _).inv ≫
                 (BraidedCategory.braiding N M).hom ▷ _ ≫ (ihom.ev (M ⊗ N)).app R
               = ((N ◁ (M ◁ ψ)) ≫ (MonoidalCategory.associator N M _).inv ≫
                 (BraidedCategory.braiding N M).hom ▷ _) ≫ (ihom.ev (M ⊗ N)).app R := by
                 simp only [Category.assoc]
             _ = (MonoidalCategory.associator N M _).inv ≫ (BraidedCategory.braiding N M).hom ▷ _ ≫
                 ((M ⊗ N) ◁ ψ) ≫ (ihom.ev (M ⊗ N)).app R := by
                 rw [hcomm]; simp only [Category.assoc]
             _ = (MonoidalCategory.associator N M _).inv ≫ (BraidedCategory.braiding N M).hom ▷ _ ≫
                 (BraidedCategory.braiding M N).hom ▷ _ ≫ (MonoidalCategory.associator N M _).hom ≫
                 (N ◁ (ihom.ev M).app ((ihom N).obj R)) ≫ (ihom.ev N).app R := by
                 rw [← huncurry_id (M ⊗ N), ← uncurry_natural_left, Category.comp_id, uncurry_curry]
             _ = (N ◁ (ihom.ev M).app ((ihom N).obj R)) ≫ (ihom.ev N).app R := by
                 rw [← Category.assoc ((BraidedCategory.braiding N M).hom ▷ _), ← comp_whiskerRight,
                   SymmetricCategory.symmetry, id_whiskerRight, Category.id_comp,
                   ← Category.assoc (MonoidalCategory.associator N M _).inv,
                   Iso.inv_hom_id, Category.id_comp]
             _ = uncurry (uncurry (𝟙 ((ihom M).obj ((ihom N).obj R)))) := by
                 rw [← uncurry_id_eq_ev N R, ← uncurry_natural_left, uncurry_id_eq_ev M]
                 exact congrArg uncurry (Category.comp_id _) }⟩
    have hunit_iso : Nonempty ((ihom (𝟙_ C)).obj R ≅ R) :=
      ⟨{ hom := (MonoidalCategory.leftUnitor _).inv ≫ (ihom.ev (𝟙_ C)).app R
         inv := curry (MonoidalCategory.leftUnitor R).hom
         hom_inv_id := by
           apply huncurry_inj
           rw [uncurry_natural_left, uncurry_curry, ← huncurry_id (𝟙_ C),
             MonoidalCategory.whiskerLeft_comp, Category.assoc, leftUnitor_naturality,
             ← Category.assoc]
           have hcoh : 𝟙_ C ◁ (MonoidalCategory.leftUnitor ((ihom (𝟙_ C)).obj R)).inv ≫
               (MonoidalCategory.leftUnitor (𝟙_ C ⊗ (ihom (𝟙_ C)).obj R)).hom =
               𝟙 (𝟙_ C ⊗ (ihom (𝟙_ C)).obj R) := by
             have hL : (MonoidalCategory.leftUnitor (𝟙_ C ⊗ (ihom (𝟙_ C)).obj R)).hom =
                 𝟙_ C ◁ (MonoidalCategory.leftUnitor ((ihom (𝟙_ C)).obj R)).hom := by
               rw [leftUnitor_tensor_hom', unitors_equal, tensorHom_id, ← triangle,
                 Iso.inv_hom_id_assoc]
             rw [hL, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
               MonoidalCategory.whiskerLeft_id]
           rw [hcoh, Category.id_comp]
         inv_hom_id := by
           rw [← huncurry_id (𝟙_ C)]
           have h := (leftUnitor_inv_naturality (curry (MonoidalCategory.leftUnitor R).hom)).symm
           rw [← Category.assoc, ← h, Category.assoc, ← uncurry_natural_left,
             Category.comp_id, uncurry_curry, Iso.inv_hom_id] }⟩
    have hkappa : ∀ (mulR : R ⊗ R ⟶ R),
        ∃ κ : ∀ M N : C, D M ⊗ D N ⟶ D (M ⊗ N),
        ∀ {M₁ M₂ N₁ N₂ : C} (f : M₁ ⟶ M₂) (g : N₁ ⟶ N₂),
          (dualMap f ⊗ₘ dualMap g) ≫ κ M₁ N₁ = κ M₂ N₂ ≫ dualMap (f ⊗ₘ g) := fun mulR => by
      let mid : ∀ M N : C, (M ⊗ N) ⊗ (D M ⊗ D N) ⟶ (M ⊗ D M) ⊗ (N ⊗ D N) :=
        fun M N => tensorμ M N (D M) (D N)
      let κ : ∀ M N : C, D M ⊗ D N ⟶ D (M ⊗ N) :=
        fun M N => curry (mid M N ≫ ((ihom.ev M).app R ⊗ₘ (ihom.ev N).app R) ≫ mulR)
      refine ⟨κ, fun {M₁ M₂ N₁ N₂} f g => ?_⟩
      apply huncurry_inj
      have hL : uncurry ((dualMap f ⊗ₘ dualMap g) ≫ κ M₁ N₁) =
          ((M₁ ⊗ N₁) ◁ (dualMap f ⊗ₘ dualMap g)) ≫
            mid M₁ N₁ ≫ ((ihom.ev M₁).app R ⊗ₘ (ihom.ev N₁).app R) ≫ mulR := by
        rw [uncurry_natural_left, uncurry_curry]
      have hR : uncurry (κ M₂ N₂ ≫ dualMap (f ⊗ₘ g)) =
          ((f ⊗ₘ g) ▷ (D M₂ ⊗ D N₂)) ≫
            mid M₂ N₂ ≫ ((ihom.ev M₂).app R ⊗ₘ (ihom.ev N₂).app R) ≫ mulR := by
        dsimp [dualMap]
        rw [uncurry_pre_app (f := κ M₂ N₂) (g := f ⊗ₘ g), uncurry_curry]
      rw [hL, hR]
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
      have hnat1 : ((M₁ ⊗ N₁) ◁ (dualMap f ⊗ₘ dualMap g)) ≫ mid M₁ N₁ =
          tensorμ M₁ N₁ (D M₂) (D N₂) ≫ ((M₁ ◁ dualMap f) ⊗ₘ (N₁ ◁ dualMap g)) := by
        dsimp [mid]; exact tensorμ_natural_right M₁ N₁ (dualMap f) (dualMap g)
      have hnat2 : ((f ⊗ₘ g) ▷ (D M₂ ⊗ D N₂)) ≫ mid M₂ N₂ =
          tensorμ M₁ N₁ (D M₂) (D N₂) ≫ ((f ▷ D M₂) ⊗ₘ (g ▷ D N₂)) := by
        dsimp [mid]; exact tensorμ_natural_left f g (D M₂) (D N₂)
      rw [hnat1, hnat2]; simp only [Category.assoc]
      apply congrArg (tensorμ M₁ N₁ (D M₂) (D N₂) ≫ ·)
      rw [← Category.assoc (M₁ ◁ dualMap f ⊗ₘ N₁ ◁ dualMap g),
        ← Category.assoc (f ▷ D M₂ ⊗ₘ g ▷ D N₂),
        tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
      have hev1 : (M₁ ◁ dualMap f) ≫ (ihom.ev M₁).app R = (f ▷ D M₂) ≫ (ihom.ev M₂).app R := by
        rw [← huncurry_id M₁, ← uncurry_natural_left, Category.comp_id, huncurry_dual f]
      have hev2 : (N₁ ◁ dualMap g) ≫ (ihom.ev N₁).app R = (g ▷ D N₂) ≫ (ihom.ev N₂).app R := by
        rw [← huncurry_id N₁, ← uncurry_natural_left, Category.comp_id, huncurry_dual g]
      rw [hev1, hev2]
    exact ⟨hself, hev_nat, htri, hrefl_dual, htfae, hff, hmonad, hcurry_iso, hunit_iso, hkappa⟩
  · -- Part 2: Infinite-dimensional counterexample over any field k
    intro k _
    dsimp only
    let V := ℕ →₀ k
    constructor
    · -- Injectivity of evaluation v ↦ (φ ↦ φ v)
      intro v1 v2 h
      apply Finsupp.ext; intro i
      have hi := congrArg (fun f : (V →ₗ[k] k) →ₗ[k] k => f (Finsupp.lapply i)) h
      exact hi
    · -- Non-surjectivity of κ : V* ⊗ V* → (V ⊗ V)*
      let κBilin : (V →ₗ[k] k) →ₗ[k] (V →ₗ[k] k) →ₗ[k] ((V ⊗[k] V) →ₗ[k] k) :=
        { toFun := fun φ =>
            { toFun := fun ψ =>
                TensorProduct.lift
                  { toFun := fun v =>
                      { toFun := fun w => φ v * ψ w
                        map_add' := fun w1 w2 => by rw [map_add, mul_add]
                        map_smul' := fun r w => by
                          simp only [map_smul, smul_eq_mul, RingHom.id_apply]; ring }
                    map_add' := fun v1 v2 => by
                      apply LinearMap.ext; intro w; dsimp; rw [map_add, add_mul]
                    map_smul' := fun r v => by
                      apply LinearMap.ext; intro w; dsimp; simp [smul_eq_mul, mul_assoc] }
              map_add' := fun ψ1 ψ2 => by
                apply TensorProduct.ext; apply LinearMap.ext; intro v; apply LinearMap.ext; intro w
                change φ v * (ψ1 w + ψ2 w) = φ v * ψ1 w + φ v * ψ2 w; ring
              map_smul' := fun r ψ => by
                apply TensorProduct.ext; apply LinearMap.ext; intro v; apply LinearMap.ext; intro w
                change φ v * (r * ψ w) = r * (φ v * ψ w); ring }
          map_add' := fun φ1 φ2 => by
            apply LinearMap.ext; intro ψ
            apply TensorProduct.ext; apply LinearMap.ext; intro v; apply LinearMap.ext; intro w
            change (φ1 v + φ2 v) * ψ w = φ1 v * ψ w + φ2 v * ψ w; ring
          map_smul' := fun r φ => by
            apply LinearMap.ext; intro ψ
            apply TensorProduct.ext; apply LinearMap.ext; intro v; apply LinearMap.ext; intro w
            change (r * φ v) * ψ w = r * (φ v * ψ w); ring }
      let κ := TensorProduct.lift κBilin
      refine ⟨κ, fun φ ψ v w => rfl, ?_⟩
      -- Kronecker delta functional δ(v ⊗ w) = ∑ i, v i * w i
      let δBilin : V →ₗ[k] V →ₗ[k] k :=
        { toFun := fun v =>
            { toFun := fun w => v.sum (fun i a => a * w i)
              map_add' := fun w1 w2 => by
                dsimp only [Finsupp.sum]
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => by
                  rw [Finsupp.coe_add, Pi.add_apply, mul_add]
              map_smul' := fun r w => by
                dsimp only [Finsupp.sum]
                simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by
                  rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]; ring }
          map_add' := fun v1 v2 => by
            apply LinearMap.ext; intro w
            change (v1 + v2).sum (fun i a => a * w i) = _
            exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
          map_smul' := fun r v => by
            apply LinearMap.ext; intro w
            change (r • v).sum (fun i a => a * w i) = r * v.sum (fun i a => a * w i)
            rw [Finsupp.sum_smul_index' (fun _ => zero_mul _)]
            simp only [Finsupp.sum, Finset.mul_sum, smul_eq_mul]
            refine Finset.sum_congr rfl fun i _ => by ring }
      let δ : (V ⊗[k] V) →ₗ[k] k := TensorProduct.lift δBilin
      intro hsurj
      obtain ⟨t, ht⟩ := hsurj δ
      -- Every tensor t is a finite sum of pure tensors
      have hdecomp : ∀ x : (V →ₗ[k] k) ⊗[k] (V →ₗ[k] k),
          ∃ (m : ℕ) (φ ψ : Fin m → (V →ₗ[k] k)),
            x = ∑ r : Fin m, φ r ⊗ₜ[k] ψ r := by
        intro x
        induction x using TensorProduct.induction_on with
        | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
        | tmul φ ψ => exact ⟨1, fun _ => φ, fun _ => ψ, by simp⟩
        | add x1 x2 ih1 ih2 =>
          obtain ⟨m1, φ1, ψ1, h1⟩ := ih1
          obtain ⟨m2, φ2, ψ2, h2⟩ := ih2
          refine ⟨m1 + m2, Fin.append φ1 φ2, Fin.append ψ1 ψ2, ?_⟩
          rw [h1, h2, Fin.sum_univ_add]
          simp [Fin.append_left, Fin.append_right]
      obtain ⟨m, φ, ψ, rfl⟩ := hdecomp t
      -- Define L : (Fin (m+1) → k) →ₗ[k] (Fin m → k) by (L c) r = ∑ i, c i * φ r (e_i)
      let e : ℕ → V := fun i => Finsupp.single i (1 : k)
      let L : (Fin (m + 1) → k) →ₗ[k] (Fin m → k) :=
        { toFun := fun c r => ∑ i : Fin (m + 1), c i * φ r (e i.1)
          map_add' := fun c1 c2 => by
            funext r; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := fun a c => by
            funext r; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring }
      have hL_inj : Function.Injective L := by
        rw [injective_iff_map_eq_zero]
        intro c hc
        funext j
        have hsum : ∑ i : Fin (m + 1), c i * δ (e i.1 ⊗ₜ[k] e j.1) = c j := by
          rw [Finset.sum_eq_single j]
          · change c j * ((Finsupp.single j.1 (1 : k)).sum (fun i a => a * (Finsupp.single j.1 (1 : k)) i)) = c j
            simp [Finsupp.sum_single_index]
          · intro i _ hne
            have hne' : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
            change c i * ((Finsupp.single i.1 (1 : k)).sum (fun t a => a * (Finsupp.single j.1 (1 : k)) t)) = 0
            simp [Finsupp.sum_single_index, hne']
          · intro hh; exact absurd (Finset.mem_univ j) hh
        rw [← hsum]
        have hκeq : ∀ i : Fin (m + 1),
            δ (e i.1 ⊗ₜ[k] e j.1) = ∑ r : Fin m, φ r (e i.1) * ψ r (e j.1) := by
          intro i
          rw [← ht, map_sum, LinearMap.sum_apply]
          rfl
        simp_rw [hκeq, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero; intro r _
        have hr : ∑ i : Fin (m + 1), c i * φ r (e i.1) = 0 := congrFun hc r
        calc ∑ i : Fin (m + 1), c i * (φ r (e i.1) * ψ r (e j.1))
            = (∑ i : Fin (m + 1), c i * φ r (e i.1)) * ψ r (e j.1) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := by rw [hr, zero_mul]
      have hrank := LinearMap.finrank_le_finrank_of_injective hL_inj
      simp at hrank
