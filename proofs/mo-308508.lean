import OMAStatements.S_mo_308508

open CategoryTheory MonoidalCategory

private theorem fin_eq_of_equiv {n m : ℕ} (e : Fin n ≃ Fin m) : n = m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rfl
    | succ m' => exact Fin.elim0 (e.symm ⟨0, Nat.zero_lt_succ m'⟩)
  | succ n ih =>
    cases m with
    | zero => exact Fin.elim0 (e ⟨0, Nat.zero_lt_succ n⟩)
    | succ m' =>
      let k : Fin (m' + 1) := e (Fin.last n)
      let σ : Fin (m' + 1) ≃ Fin (m' + 1) :=
        { toFun := fun j =>
            if j = k then Fin.last m' else if j = Fin.last m' then k else j
          invFun := fun j =>
            if j = k then Fin.last m' else if j = Fin.last m' then k else j
          left_inv := fun j => by
            by_cases h1 : j = k
            · rw [h1]
              by_cases h2 : Fin.last m' = k <;> simp [h2]
            · by_cases h2 : j = Fin.last m'
              · rw [h2]; simp
              · simp [h1, h2]
          right_inv := fun j => by
            by_cases h1 : j = k
            · rw [h1]
              by_cases h2 : Fin.last m' = k <;> simp [h2]
            · by_cases h2 : j = Fin.last m'
              · rw [h2]; simp
              · simp [h1, h2] }
      let e' : Fin (n + 1) ≃ Fin (m' + 1) := e.trans σ
      have hlast : e' (Fin.last n) = Fin.last m' := by
        show (if e (Fin.last n) = k then Fin.last m'
          else if e (Fin.last n) = Fin.last m' then k else e (Fin.last n)) = Fin.last m'
        simp [k]
      have hlt : ∀ i : Fin n, (e' (Fin.castSucc i)).val < m' := by
        intro i
        have hne : e' (Fin.castSucc i) ≠ Fin.last m' := by
          intro h
          have hinj := e'.injective (h.trans hlast.symm)
          have hval := congrArg Fin.val hinj
          simp [Fin.castSucc, Fin.last] at hval
          omega
        have hval_ne : (e' (Fin.castSucc i)).val ≠ m' := by
          intro h
          apply hne
          ext
          exact h
        omega
      have hlt_symm : ∀ j : Fin m', (e'.symm (Fin.castSucc j)).val < n := by
        intro j
        have hne : e'.symm (Fin.castSucc j) ≠ Fin.last n := by
          intro h
          have := congrArg e' h
          rw [Equiv.apply_symm_apply, hlast] at this
          have hval := congrArg Fin.val this
          simp [Fin.castSucc, Fin.last] at hval
          omega
        have hval_ne : (e'.symm (Fin.castSucc j)).val ≠ n := by
          intro h
          apply hne
          ext
          exact h
        omega
      let e_sub : Fin n ≃ Fin m' :=
        { toFun := fun i => ⟨(e' (Fin.castSucc i)).val, hlt i⟩
          invFun := fun j => ⟨(e'.symm (Fin.castSucc j)).val, hlt_symm j⟩
          left_inv := fun i => by
            ext
            have hcast : Fin.castSucc ⟨(e' (Fin.castSucc i)).val, hlt i⟩ = e' (Fin.castSucc i) := by
              ext; rfl
            change (e'.symm (Fin.castSucc ⟨(e' (Fin.castSucc i)).val, hlt i⟩)).val = i.val
            rw [hcast, Equiv.symm_apply_apply]
            rfl
          right_inv := fun j => by
            ext
            have hcast : Fin.castSucc ⟨(e'.symm (Fin.castSucc j)).val, hlt_symm j⟩ =
                e'.symm (Fin.castSucc j) := by
              ext; rfl
            change (e' (Fin.castSucc ⟨(e'.symm (Fin.castSucc j)).val, hlt_symm j⟩)).val = j.val
            rw [hcast, Equiv.apply_symm_apply]
            rfl }
      exact congrArg Nat.succ (ih e_sub)

private def extendFinEmb : ∀ (a b : ℕ) (ι : Fin a ↪ Fin b),
    Σ x : ℕ, { f : Fin (x + a) ≃ Fin b // ∀ i : Fin a, f (Fin.natAdd x i) = ι i }
  | 0, b, _ =>
    ⟨b, { toFun := fun i => ⟨i.val, by omega⟩
          invFun := fun i => ⟨i.val, by omega⟩
          left_inv := fun i => by ext; rfl
          right_inv := fun i => by ext; rfl }, fun i => Fin.elim0 i⟩
  | a + 1, 0, ι => Fin.elim0 (ι ⟨0, Nat.zero_lt_succ a⟩)
  | a + 1, b + 1, ι =>
    let k : Fin (b + 1) := ι (Fin.last a)
    let σ : Fin (b + 1) ≃ Fin (b + 1) :=
      { toFun := fun j =>
          if j = k then Fin.last b else if j = Fin.last b then k else j
        invFun := fun j =>
          if j = k then Fin.last b else if j = Fin.last b then k else j
        left_inv := fun j => by
          by_cases h1 : j = k
          · rw [h1]
            by_cases h2 : Fin.last b = k <;> simp [h2]
          · by_cases h2 : j = Fin.last b
            · rw [h2]; simp
            · simp [h1, h2]
        right_inv := fun j => by
          by_cases h1 : j = k
          · rw [h1]
            by_cases h2 : Fin.last b = k <;> simp [h2]
          · by_cases h2 : j = Fin.last b
            · rw [h2]; simp
            · simp [h1, h2] }
    have hσ_k : σ k = Fin.last b := by
      show (if k = k then Fin.last b else if k = Fin.last b then k else k) = Fin.last b
      simp
    have hσ_last : σ (Fin.last b) = k := by
      show (if Fin.last b = k then Fin.last b else if Fin.last b = Fin.last b then k else Fin.last b) = k
      by_cases h : Fin.last b = k <;> simp [h]
    have hlt : ∀ i : Fin a, (σ (ι (Fin.castSucc i))).val < b := by
      intro i
      have hne : σ (ι (Fin.castSucc i)) ≠ Fin.last b := by
        intro h
        have h1 : ι (Fin.castSucc i) = k := σ.injective (h.trans hσ_k.symm)
        have h2 : Fin.castSucc i = Fin.last a := ι.injective h1
        have hval := congrArg Fin.val h2
        simp [Fin.castSucc, Fin.last] at hval
        omega
      have hval_ne : (σ (ι (Fin.castSucc i))).val ≠ b := by
        intro h
        apply hne
        ext
        exact h
      omega
    let ι' : Fin a ↪ Fin b :=
      { toFun := fun i => ⟨(σ (ι (Fin.castSucc i))).val, hlt i⟩
        inj' := fun i₁ i₂ h => by
          have hval : (σ (ι (Fin.castSucc i₁))).val = (σ (ι (Fin.castSucc i₂))).val :=
            congrArg (fun x : Fin b => x.val) h
          have heq : σ (ι (Fin.castSucc i₁)) = σ (ι (Fin.castSucc i₂)) := Fin.ext hval
          have hcast : Fin.castSucc i₁ = Fin.castSucc i₂ := ι.injective (σ.injective heq)
          exact Fin.ext (congrArg (fun x : Fin (a + 1) => x.val) hcast) }
    let rec_res := extendFinEmb a b ι'
    let x := rec_res.1
    let f' := rec_res.2.1
    let hf' := rec_res.2.2
    let f'' : Fin (x + (a + 1)) ≃ Fin (b + 1) :=
      { toFun := fun i =>
          if h : i.val < x + a then Fin.castSucc (f' ⟨i.val, h⟩) else Fin.last b
        invFun := fun j =>
          if h : j.val < b then ⟨(f'.symm ⟨j.val, h⟩).val, by omega⟩
          else ⟨x + a, by omega⟩
        left_inv := fun i => by
          by_cases h : i.val < x + a
          · have hlt' : (f' ⟨i.val, h⟩).val < b := (f' ⟨i.val, h⟩).isLt
            ext
            simp [h, hlt']
          · ext
            simp [h]
            omega
        right_inv := fun j => by
          by_cases h : j.val < b
          · have hlt' : (f'.symm ⟨j.val, h⟩).val < x + a := (f'.symm ⟨j.val, h⟩).isLt
            ext
            simp [h, hlt']
          · ext
            simp [h]
            omega }
    ⟨x, f''.trans σ, fun i => by
      by_cases h : i.val < a
      · have hlt_xa : (Fin.natAdd x i).val < x + a := by
          simp [Fin.natAdd]; omega
        have hi_eq : (⟨(Fin.natAdd x i).val, hlt_xa⟩ : Fin (x + a)) =
            Fin.natAdd x ⟨i.val, h⟩ := by
          ext; simp [Fin.natAdd]
        have hf''_val : f'' (Fin.natAdd x i) = Fin.castSucc (f' (Fin.natAdd x ⟨i.val, h⟩)) := by
          change (if h' : (Fin.natAdd x i).val < x + a then
            Fin.castSucc (f' ⟨(Fin.natAdd x i).val, h'⟩) else Fin.last b) = _
          rw [dif_pos hlt_xa, hi_eq]
        change σ (f'' (Fin.natAdd x i)) = ι i
        rw [hf''_val, hf' ⟨i.val, h⟩]
        have hcast_eq : Fin.castSucc (ι' ⟨i.val, h⟩) = σ (ι (Fin.castSucc ⟨i.val, h⟩)) := by
          ext; rfl
        have hi_cast : Fin.castSucc (⟨i.val, h⟩ : Fin a) = i := by ext; rfl
        rw [hcast_eq, hi_cast]
        exact σ.left_inv (ι i)
      · have hnot : ¬ ((Fin.natAdd x i).val < x + a) := by
          simp [Fin.natAdd]; omega
        have hi_last : i = Fin.last a := by
          ext; simp [Fin.last]; omega
        change σ (f'' (Fin.natAdd x i)) = ι i
        have hf''_val : f'' (Fin.natAdd x i) = Fin.last b := by
          change (if h' : (Fin.natAdd x i).val < x + a then
            Fin.castSucc (f' ⟨(Fin.natAdd x i).val, h'⟩) else Fin.last b) = _
          rw [dif_neg hnot]
        rw [hf''_val, hσ_last, hi_last]⟩

theorem OMA.solution : type_of% @OMA.S_mo_308508.main := by
  refine ⟨?_, ?_⟩
  · -- Part 1: Category structure, initial unit, and universal enveloping property of UG
    intro G _ _
    let Rel : ∀ (A B : G), (Σ X : G, (X ⊗ A ⟶ B)) → (Σ X : G, (X ⊗ A ⟶ B)) → Prop :=
      fun A B p q => ∃ g : p.1 ⟶ q.1, (g ▷ A) ≫ q.2 = p.2
    let HomU : G → G → Type := fun A B => Quot (Rel A B)
    let idU : ∀ A : G, HomU A A := fun A => Quot.mk (Rel A A) ⟨𝟙_ G, (λ_ A).hom⟩
    let eta : ∀ {A B : G}, (A ⟶ B) → HomU A B :=
      fun {A B} f => Quot.mk (Rel A B) ⟨𝟙_ G, (λ_ A).hom ≫ f⟩
    let compU : ∀ {A B C : G}, HomU A B → HomU B C → HomU A C := fun {A B C} =>
      Quot.lift
        (fun p => Quot.lift
          (fun q => Quot.mk (Rel A C) ⟨q.1 ⊗ p.1, (α_ q.1 p.1 A).hom ≫ (q.1 ◁ p.2) ≫ q.2⟩)
          (fun q₁ q₂ ⟨k, hk⟩ => by
            apply Quot.sound
            refine ⟨k ▷ p.1, ?_⟩
            dsimp only
            rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, hk]))
        (fun p₁ p₂ ⟨g, hg⟩ => by
          funext m₂
          induction m₂ using Quot.ind with
          | _ q =>
            apply Quot.sound
            refine ⟨q.1 ◁ g, ?_⟩
            dsimp only
            rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, hg])
    let whiskerU : ∀ {X Y : G}, HomU X Y → ∀ (A : G), HomU (X ⊗ A) (Y ⊗ A) := fun {X Y} m A =>
      Quot.lift
        (fun p => Quot.mk (Rel (X ⊗ A) (Y ⊗ A)) ⟨p.1, (α_ p.1 X A).inv ≫ (p.2 ▷ A)⟩)
        (fun p₁ p₂ ⟨g, hg⟩ => by
          apply Quot.sound
          refine ⟨g, ?_⟩
          dsimp only
          rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, hg])
        m
    refine ⟨compU, whiskerU, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro A B C X Y f h; rfl
    · intro X Y Z f A; rfl
    · intro A B m
      induction m using Quot.ind with
      | _ q =>
        apply Quot.sound
        refine ⟨(ρ_ q.1).hom, ?_⟩
        dsimp only
        rw [← triangle, Category.assoc]
    · intro A B m
      induction m using Quot.ind with
      | _ p =>
        apply Quot.sound
        refine ⟨(λ_ p.1).hom, ?_⟩
        dsimp only
        have hlt : (λ_ p.1).hom ▷ A = (α_ (𝟙_ G) p.1 A).hom ≫ (λ_ (p.1 ⊗ A)).hom := by
          rw [leftUnitor_tensor_hom, Iso.hom_inv_id_assoc]
        rw [hlt, Category.assoc, ← leftUnitor_naturality]
    · intro A B C D m₁ m₂ m₃
      induction m₁ using Quot.ind with
      | _ p =>
        induction m₂ using Quot.ind with
        | _ q =>
          induction m₃ using Quot.ind with
          | _ r =>
            apply Quot.sound
            refine ⟨(α_ r.1 q.1 p.1).inv, ?_⟩
            dsimp only
            have hpent : ((α_ r.1 q.1 p.1).inv ▷ A) ≫ (α_ (r.1 ⊗ q.1) p.1 A).hom =
                (α_ r.1 (q.1 ⊗ p.1) A).hom ≫ (r.1 ◁ (α_ q.1 p.1 A).hom) ≫
                  (α_ r.1 q.1 (p.1 ⊗ A)).inv := by
              rw [← Category.assoc ((α_ r.1 (q.1 ⊗ p.1) A).hom), Iso.eq_comp_inv]
              have hp := pentagon r.1 q.1 p.1 A
              rw [Category.assoc, ← hp, ← comp_whiskerRight_assoc,
                Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
            rw [← Category.assoc, ← Category.assoc, hpent]
            simp only [Category.assoc]
            congr 1
            rw [← Category.assoc ((α_ r.1 q.1 (p.1 ⊗ A)).inv),
              ← associator_inv_naturality_right, Category.assoc,
              ← Category.assoc ((α_ r.1 q.1 B).inv), Iso.inv_hom_id, Category.id_comp,
              ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, Category.assoc]
    · intro A
      change Quot.mk (Rel A A) ⟨𝟙_ G, (λ_ A).hom ≫ 𝟙 A⟩ = Quot.mk (Rel A A) ⟨𝟙_ G, (λ_ A).hom⟩
      rw [Category.comp_id]
    · intro A B C f g
      apply Eq.symm
      apply Quot.sound
      refine ⟨(λ_ (𝟙_ G)).hom, ?_⟩
      dsimp only
      have hlt : (λ_ (𝟙_ G)).hom ▷ A = (α_ (𝟙_ G) (𝟙_ G) A).hom ≫ (λ_ (𝟙_ G ⊗ A)).hom := by
        rw [leftUnitor_tensor_hom, Iso.hom_inv_id_assoc]
      rw [hlt, Category.assoc, ← leftUnitor_naturality_assoc (λ_ A).hom,
        ← leftUnitor_naturality_assoc f, whiskerLeft_comp_assoc]
    · intro B m
      induction m using Quot.ind with
      | _ p =>
        apply Quot.sound
        refine ⟨(ρ_ p.1).inv ≫ p.2, ?_⟩
        dsimp only
        rw [rightUnitor_naturality, Iso.hom_inv_id_assoc]
    · -- Universal enveloping property
      intro D _ _ initD F ε μ hμ_nat hμ_assoc h_leftUnitor
      have hμ_whiskerRight : ∀ {X₁ X₂ : G} (f : X₁ ⟶ X₂) (Y : G),
          (F.map f ▷ F.obj Y) ≫ (μ X₂ Y).hom = (μ X₁ Y).hom ≫ F.map (f ▷ Y) := by
        intro X₁ X₂ f Y
        have h := hμ_nat f (𝟙 Y)
        rw [F.map_id, tensorHom_id, tensorHom_id] at h
        exact h
      have hμ_whiskerLeft : ∀ (X : G) {Y₁ Y₂ : G} (g : Y₁ ⟶ Y₂),
          (F.obj X ◁ F.map g) ≫ (μ X Y₂).hom = (μ X Y₁).hom ≫ F.map (X ◁ g) := by
        intro X Y₁ Y₂ g
        have h := hμ_nat (𝟙 X) g
        rw [F.map_id, id_tensorHom, id_tensorHom] at h
        exact h
      let u : ∀ Y : D, 𝟙_ D ⟶ Y := fun Y => (initD Y).default
      have hu_uniq : ∀ {Y : D} (v : 𝟙_ D ⟶ Y), v = u Y := fun {Y} v => (initD Y).uniq v
      let Ftilde : ∀ {A B : G}, HomU A B → (F.obj A ⟶ F.obj B) := fun {A B} =>
        Quot.lift
          (fun p => (λ_ (F.obj A)).inv ≫ (u (F.obj p.1) ▷ F.obj A) ≫ (μ p.1 A).hom ≫ F.map p.2)
          (fun p₁ p₂ ⟨g, hg⟩ => by
            have hu_g : u (F.obj p₁.1) ≫ F.map g = u (F.obj p₂.1) := hu_uniq _
            rw [← hu_g, comp_whiskerRight_assoc, ← Category.assoc (F.map g ▷ F.obj A), hμ_whiskerRight, Category.assoc, ← F.map_comp, hg])
      refine ⟨Ftilde, ?_, ?_, ?_, ?_, ?_⟩
      · intro A
        have hu_unit : u (F.obj (𝟙_ G)) = ε.hom := (hu_uniq ε.hom).symm
        change (λ_ (F.obj A)).inv ≫ (u (F.obj (𝟙_ G)) ▷ F.obj A) ≫
            (μ (𝟙_ G) A).hom ≫ F.map (λ_ A).hom = 𝟙 (F.obj A)
        rw [hu_unit, ← h_leftUnitor A, Iso.inv_hom_id]
      · intro A B C m₁ m₂
        induction m₁ using Quot.ind with
        | _ p =>
          induction m₂ using Quot.ind with
          | _ q =>
            change (λ_ (F.obj A)).inv ≫ (u (F.obj (q.1 ⊗ p.1)) ▷ F.obj A) ≫
                (μ (q.1 ⊗ p.1) A).hom ≫ F.map ((α_ q.1 p.1 A).hom ≫ (q.1 ◁ p.2) ≫ q.2) =
              ((λ_ (F.obj A)).inv ≫ (u (F.obj p.1) ▷ F.obj A) ≫ (μ p.1 A).hom ≫ F.map p.2) ≫
                ((λ_ (F.obj B)).inv ≫ (u (F.obj q.1) ▷ F.obj B) ≫ (μ q.1 B).hom ≫ F.map q.2)
            have hu_prod : u (F.obj (q.1 ⊗ p.1)) =
                u (F.obj p.1) ≫ (λ_ (F.obj p.1)).inv ≫ (u (F.obj q.1) ▷ F.obj p.1) ≫
                  (μ q.1 p.1).hom := (hu_uniq _).symm
            rw [hu_prod, comp_whiskerRight_assoc, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
              F.map_comp, F.map_comp,
              ← Category.assoc ((μ q.1 p.1).hom ▷ F.obj A),
              ← Category.assoc (((μ q.1 p.1).hom ▷ F.obj A) ≫ (μ (q.1 ⊗ p.1) A).hom),
              Category.assoc ((μ q.1 p.1).hom ▷ F.obj A),
              hμ_assoc q.1 p.1 A]
            simp only [Category.assoc]
            rw [← Category.assoc ((μ q.1 (p.1 ⊗ A)).hom),
              ← hμ_whiskerLeft q.1 p.2, Category.assoc,
              ← whiskerLeft_comp_assoc (F.obj q.1) ((μ p.1 A).hom) (F.map p.2)]
            have hstep : ((u (F.obj q.1) ▷ F.obj p.1) ▷ F.obj A) ≫
                (α_ (F.obj q.1) (F.obj p.1) (F.obj A)).hom =
                (α_ (𝟙_ D) (F.obj p.1) (F.obj A)).hom ≫ (u (F.obj q.1) ▷ (F.obj p.1 ⊗ F.obj A)) :=
              associator_naturality_left (u (F.obj q.1)) (F.obj p.1) (F.obj A)
            rw [← Category.assoc ((u (F.obj q.1) ▷ F.obj p.1) ▷ F.obj A), hstep, Category.assoc,
              ← whisker_exchange_assoc (u (F.obj q.1)) ((μ p.1 A).hom ≫ F.map p.2)]
            rw [← Category.assoc ((λ_ (F.obj p.1)).inv ▷ F.obj A), ← leftUnitor_tensor_inv,
              ← leftUnitor_inv_naturality_assoc ((μ p.1 A).hom ≫ F.map p.2)]
            simp only [Category.assoc]
      · intro A B f
        have hu_unit : u (F.obj (𝟙_ G)) = ε.hom := (hu_uniq ε.hom).symm
        change (λ_ (F.obj A)).inv ≫ (u (F.obj (𝟙_ G)) ▷ F.obj A) ≫
            (μ (𝟙_ G) A).hom ≫ F.map ((λ_ A).hom ≫ f) = F.map f
        rw [F.map_comp, hu_unit, ← Category.assoc (ε.hom ▷ F.obj A),
          ← Category.assoc ((ε.hom ▷ F.obj A) ≫ (μ (𝟙_ G) A).hom),
          Category.assoc (ε.hom ▷ F.obj A), ← h_leftUnitor A, Iso.inv_hom_id_assoc]
      · intro X Y m A
        induction m using Quot.ind with
        | _ p =>
          change (μ X A).hom ≫ (λ_ (F.obj (X ⊗ A))).inv ≫
              (u (F.obj p.1) ▷ F.obj (X ⊗ A)) ≫ (μ p.1 (X ⊗ A)).hom ≫
                F.map ((α_ p.1 X A).inv ≫ (p.2 ▷ A)) =
            (((λ_ (F.obj X)).inv ≫ (u (F.obj p.1) ▷ F.obj X) ≫
                (μ p.1 X).hom ≫ F.map p.2) ▷ F.obj A) ≫ (μ Y A).hom
          rw [F.map_comp, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
            comp_whiskerRight_assoc, hμ_whiskerRight]
          have hassoc_inv : (μ p.1 (X ⊗ A)).hom ≫ F.map (α_ p.1 X A).inv =
              (F.obj p.1 ◁ (μ X A).inv) ≫ (α_ (F.obj p.1) (F.obj X) (F.obj A)).inv ≫
                ((μ p.1 X).hom ▷ F.obj A) ≫ (μ (p.1 ⊗ X) A).hom := by
            have h := hμ_assoc p.1 X A
            have h' : (α_ (F.obj p.1) (F.obj X) (F.obj A)).hom ≫
                (F.obj p.1 ◁ (μ X A).hom) ≫ (μ p.1 (X ⊗ A)).hom ≫ F.map (α_ p.1 X A).inv =
                ((μ p.1 X).hom ▷ F.obj A) ≫ (μ (p.1 ⊗ X) A).hom := by
              rw [← Category.assoc (F.obj p.1 ◁ (μ X A).hom), ← Category.assoc, ← h,
                Category.assoc, Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id,
                Category.comp_id]
            calc (μ p.1 (X ⊗ A)).hom ≫ F.map (α_ p.1 X A).inv
                = (F.obj p.1 ◁ (μ X A).inv) ≫ (F.obj p.1 ◁ (μ X A).hom) ≫
                    (μ p.1 (X ⊗ A)).hom ≫ F.map (α_ p.1 X A).inv := by
                  rw [← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
              _ = (F.obj p.1 ◁ (μ X A).inv) ≫ (α_ (F.obj p.1) (F.obj X) (F.obj A)).inv ≫
                    ((α_ (F.obj p.1) (F.obj X) (F.obj A)).hom ≫ (F.obj p.1 ◁ (μ X A).hom) ≫
                      (μ p.1 (X ⊗ A)).hom ≫ F.map (α_ p.1 X A).inv) := by
                  rw [Iso.inv_hom_id_assoc]
              _ = (F.obj p.1 ◁ (μ X A).inv) ≫ (α_ (F.obj p.1) (F.obj X) (F.obj A)).inv ≫
                    ((μ p.1 X).hom ▷ F.obj A) ≫ (μ (p.1 ⊗ X) A).hom := by
                  rw [h']
          rw [← Category.assoc ((μ p.1 (X ⊗ A)).hom), hassoc_inv]
          simp only [Category.assoc]
          rw [leftUnitor_inv_naturality_assoc (μ X A).hom,
            whisker_exchange_assoc (u (F.obj p.1)) (μ X A).hom,
            ← whiskerLeft_comp_assoc (F.obj p.1) (μ X A).hom (μ X A).inv,
            Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]
          have hlu_inv : (λ_ (F.obj X ⊗ F.obj A)).inv ≫
              (u (F.obj p.1) ▷ (F.obj X ⊗ F.obj A)) ≫
              (α_ (F.obj p.1) (F.obj X) (F.obj A)).inv =
              ((λ_ (F.obj X)).inv ▷ F.obj A) ≫ ((u (F.obj p.1) ▷ F.obj X) ▷ F.obj A) := by
            rw [associator_inv_naturality_left, ← Category.assoc, leftUnitor_tensor_inv,
              Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
          rw [← Category.assoc (u (F.obj p.1) ▷ (F.obj X ⊗ F.obj A)),
            ← Category.assoc (λ_ (F.obj X ⊗ F.obj A)).inv, hlu_inv, Category.assoc]
      · -- Uniqueness of H
        intro H hH_comp hH_eta hH_whisker A B m
        induction m using Quot.ind with
        | _ p =>
          let ι : HomU (𝟙_ G) p.1 := Quot.mk (Rel (𝟙_ G) p.1) ⟨p.1, (ρ_ p.1).hom⟩
          have hfactor : Quot.mk (Rel A B) p =
              compU (compU (eta (λ_ A).inv) (whiskerU ι A)) (eta p.2) := by
            have h1 : compU (eta (λ_ A).inv) (whiskerU ι A) =
                Quot.mk (Rel A (p.1 ⊗ A)) ⟨p.1, 𝟙 (p.1 ⊗ A)⟩ := by
              apply Quot.sound
              refine ⟨(ρ_ p.1).hom, ?_⟩
              dsimp only
              rw [Category.comp_id, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp,
                Iso.hom_inv_id_assoc]
            rw [h1]
            apply Eq.symm
            apply Quot.sound
            refine ⟨(λ_ p.1).hom, ?_⟩
            dsimp only
            have hlt : (λ_ p.1).hom ▷ A = (α_ (𝟙_ G) p.1 A).hom ≫ (λ_ (p.1 ⊗ A)).hom := by
              rw [leftUnitor_tensor_hom, Iso.hom_inv_id_assoc]
            rw [hlt, Category.assoc, whiskerLeft_id, Category.id_comp]
          have hstep1 : H (Quot.mk (Rel A B) p) =
              F.map (λ_ A).inv ≫ H (whiskerU ι A) ≫ F.map p.2 := by
            rw [hfactor, hH_comp (compU (eta (λ_ A).inv) (whiskerU ι A)) (eta p.2),
              hH_comp (eta (λ_ A).inv) (whiskerU ι A), hH_eta (λ_ A).inv, hH_eta p.2,
              Category.assoc]
          have hH_w : H (whiskerU ι A) =
              (μ (𝟙_ G) A).inv ≫ (H ι ▷ F.obj A) ≫ (μ p.1 A).hom := by
            rw [Iso.eq_inv_comp, hH_whisker ι A]
          rw [hstep1, hH_w]
          have hlu_inv2 : F.map (λ_ A).inv ≫ (μ (𝟙_ G) A).inv =
              (λ_ (F.obj A)).inv ≫ (ε.hom ▷ F.obj A) := by
            rw [Iso.comp_inv_eq, Category.assoc]
            have h := congrArg (fun x => (λ_ (F.obj A)).inv ≫ x ≫ F.map (λ_ A).inv) (h_leftUnitor A)
            simp only [Iso.inv_hom_id_assoc, Category.assoc, ← F.map_comp, Iso.hom_inv_id,
              F.map_id, Category.comp_id] at h
            exact h
          simp only [Category.assoc]
          rw [← Category.assoc (F.map (λ_ A).inv), hlu_inv2, Category.assoc,
            ← comp_whiskerRight_assoc]
          have hu_eq : ε.hom ≫ H ι = u (F.obj p.1) := hu_uniq _
          rw [hu_eq]
  · -- Part 2: Canonical example UΣ ≅ FI and underlying groupoid of UΣ
    let blockEquiv : ∀ {x x' a : ℕ}, (Fin x ≃ Fin x') → (Fin (x + a) ≃ Fin (x' + a)) :=
      fun {x x' a} g =>
        { toFun := fun i =>
            if h : i.val < x then Fin.castAdd a (g ⟨i.val, h⟩)
            else Fin.natAdd x' ⟨i.val - x, by omega⟩
          invFun := fun j =>
            if h : j.val < x' then Fin.castAdd a (g.symm ⟨j.val, h⟩)
            else Fin.natAdd x ⟨j.val - x', by omega⟩
          left_inv := fun i => by
            by_cases h : i.val < x
            · simp [h, Fin.is_lt]
            · have h' : ¬ (x' + (i.val - x) < x') := by omega
              ext; simp [h, h']; omega
          right_inv := fun j => by
            by_cases h : j.val < x'
            · simp [h, Fin.is_lt]
            · have h' : ¬ (x + (j.val - x') < x) := by omega
              ext; simp [h, h']; omega }
    let RelFin : ∀ (a b : ℕ), (Σ x : ℕ, (Fin (x + a) ≃ Fin b)) →
        (Σ x : ℕ, (Fin (x + a) ≃ Fin b)) → Prop :=
      fun a b p q => ∃ g : Fin p.1 ≃ Fin q.1, ∀ i : Fin (p.1 + a), q.2 (blockEquiv g i) = p.2 i
    let HomFin : ℕ → ℕ → Type := fun a b => Quot (RelFin a b)
    let idFin : ∀ a : ℕ, HomFin a a :=
      fun a => Quot.mk (RelFin a a) ⟨0, { toFun := fun i => ⟨i.val, by omega⟩
                                          invFun := fun i => ⟨i.val, by omega⟩
                                          left_inv := fun i => by ext; rfl
                                          right_inv := fun i => by ext; rfl }⟩
    let toEmb : ∀ a b : ℕ, HomFin a b → (Fin a ↪ Fin b) := fun a b =>
      Quot.lift
        (fun p =>
          { toFun := fun i => p.2 (Fin.natAdd p.1 i)
            inj' := fun i₁ i₂ h => by
              have h' := p.2.injective h
              have hv := congrArg Fin.val h'
              simp [Fin.natAdd] at hv
              exact Fin.ext hv })
        (fun p q ⟨g, hg⟩ => by
          apply Function.Embedding.ext
          intro i
          have h := hg (Fin.natAdd p.1 i)
          have hnot : ¬ ((Fin.natAdd p.1 i).val < p.1) := by simp [Fin.natAdd]
          have hbe : blockEquiv g (Fin.natAdd p.1 i) = Fin.natAdd q.1 i := by
            have h1 : blockEquiv g (Fin.natAdd p.1 i) =
                Fin.natAdd q.1 ⟨(Fin.natAdd p.1 i).val - p.1, by simp [Fin.natAdd]⟩ := by
              change (if h' : (Fin.natAdd p.1 i).val < p.1 then _ else _) = _
              rw [dif_neg hnot]
            rw [h1]
            ext
            simp [Fin.natAdd]
          rw [hbe] at h
          exact h.symm)
    have htoEmb_inj : ∀ a b : ℕ, Function.Injective (toEmb a b) := by
      intro a b m₁ m₂ h
      induction m₁ using Quot.ind with
      | _ p =>
        induction m₂ using Quot.ind with
        | _ q =>
          rcases p with ⟨x, f⟩
          rcases q with ⟨x', f'⟩
          have hx : x = x' := by
            have h1 := fin_eq_of_equiv f
            have h2 := fin_eq_of_equiv f'
            omega
          subst hx
          have hagree : ∀ i : Fin a, f (Fin.natAdd x i) = f' (Fin.natAdd x i) := fun i =>
            congrArg (fun (e : Fin a ↪ Fin b) => e i) h
          have hlt₁ : ∀ j : Fin x, (f'.symm (f (Fin.castAdd a j))).val < x := by
            intro j
            by_contra hge
            have hge' : x ≤ (f'.symm (f (Fin.castAdd a j))).val := Nat.le_of_not_lt hge
            let i : Fin a := ⟨(f'.symm (f (Fin.castAdd a j))).val - x, by omega⟩
            have heq : f'.symm (f (Fin.castAdd a j)) = Fin.natAdd x i := by
              ext; simp [Fin.natAdd, i]; omega
            have hfa : f (Fin.castAdd a j) = f (Fin.natAdd x i) := by
              rw [hagree i, ← heq, Equiv.apply_symm_apply]
            have hval := congrArg Fin.val (f.injective hfa)
            simp [Fin.castAdd, Fin.natAdd] at hval
            omega
          have hlt₂ : ∀ j : Fin x, (f.symm (f' (Fin.castAdd a j))).val < x := by
            intro j
            by_contra hge
            have hge' : x ≤ (f.symm (f' (Fin.castAdd a j))).val := Nat.le_of_not_lt hge
            let i : Fin a := ⟨(f.symm (f' (Fin.castAdd a j))).val - x, by omega⟩
            have heq : f.symm (f' (Fin.castAdd a j)) = Fin.natAdd x i := by
              ext; simp [Fin.natAdd, i]; omega
            have hfa : f' (Fin.castAdd a j) = f' (Fin.natAdd x i) := by
              rw [← hagree i, ← heq, Equiv.apply_symm_apply]
            have hval := congrArg Fin.val (f'.injective hfa)
            simp [Fin.castAdd, Fin.natAdd] at hval
            omega
          let g : Fin x ≃ Fin x :=
            { toFun := fun j => ⟨(f'.symm (f (Fin.castAdd a j))).val, hlt₁ j⟩
              invFun := fun j => ⟨(f.symm (f' (Fin.castAdd a j))).val, hlt₂ j⟩
              left_inv := fun j => by
                ext
                have hcast : Fin.castAdd a ⟨(f'.symm (f (Fin.castAdd a j))).val, hlt₁ j⟩ =
                    f'.symm (f (Fin.castAdd a j)) := by ext; rfl
                change (f.symm (f' (Fin.castAdd a ⟨(f'.symm (f (Fin.castAdd a j))).val, hlt₁ j⟩))).val =
                  j.val
                rw [hcast, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
                rfl
              right_inv := fun j => by
                ext
                have hcast : Fin.castAdd a ⟨(f.symm (f' (Fin.castAdd a j))).val, hlt₂ j⟩ =
                    f.symm (f' (Fin.castAdd a j)) := by ext; rfl
                change (f'.symm (f (Fin.castAdd a ⟨(f.symm (f' (Fin.castAdd a j))).val, hlt₂ j⟩))).val =
                  j.val
                rw [hcast, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
                rfl }
          apply Quot.sound
          refine ⟨g, fun i => ?_⟩
          by_cases hi : i.val < x
          · have hbe : blockEquiv g i = Fin.castAdd a (g ⟨i.val, hi⟩) := by
              change (if h' : i.val < x then Fin.castAdd a (g ⟨i.val, h'⟩) else _) = _
              rw [dif_pos hi]
            have hcast : Fin.castAdd a (g ⟨i.val, hi⟩) = f'.symm (f (Fin.castAdd a ⟨i.val, hi⟩)) := by
              ext; rfl
            have hi_eq : Fin.castAdd a (⟨i.val, hi⟩ : Fin x) = i := by ext; rfl
            rw [hbe, hcast, hi_eq, Equiv.apply_symm_apply]
          · have hi_lt : i.val < x + a := i.isLt
            have hbe : blockEquiv g i = Fin.natAdd x ⟨i.val - x, by omega⟩ := by
              change (if h' : i.val < x then _ else Fin.natAdd x ⟨i.val - x, _⟩) = _
              rw [dif_neg hi]
            have hi_eq : Fin.natAdd x (⟨i.val - x, by omega⟩ : Fin a) = i := by
              ext; simp [Fin.natAdd]; omega
            rw [hbe, ← hagree ⟨i.val - x, by omega⟩, hi_eq]
    let Φ : ∀ a b : ℕ, HomFin a b ≃ (Fin a ↪ Fin b) := fun a b =>
      { toFun := toEmb a b
        invFun := fun ι => Quot.mk (RelFin a b) ⟨(extendFinEmb a b ι).1, (extendFinEmb a b ι).2.1⟩
        left_inv := fun m => by
          apply htoEmb_inj a b
          apply Function.Embedding.ext
          intro i
          exact (extendFinEmb a b (toEmb a b m)).2.2 i
        right_inv := fun ι => by
          apply Function.Embedding.ext
          intro i
          exact (extendFinEmb a b ι).2.2 i }
    let compFin : ∀ {a b c : ℕ}, HomFin a b → HomFin b c → HomFin a c :=
      fun {a b c} m₁ m₂ => (Φ a c).symm ((Φ a b m₁).trans (Φ b c m₂))
    refine ⟨compFin, Φ, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b x f i; rfl
    · intro a
      apply Function.Embedding.ext
      intro i
      ext
      simp [Φ, toEmb, Fin.natAdd]
    · intro a b c m₁ m₂
      exact (Φ a c).apply_symm_apply _
    · intro a b m
      constructor
      · rintro ⟨n, -, -⟩
        induction m using Quot.ind with
        | _ p =>
          induction n using Quot.ind with
          | _ q =>
            have h1 := fin_eq_of_equiv p.2
            have h2 := fin_eq_of_equiv q.2
            omega
      · rintro rfl
        induction m using Quot.ind with
        | _ p =>
          rcases p with ⟨x, f⟩
          have hx : x = 0 := by
            have h1 := fin_eq_of_equiv f
            omega
          subst hx
          let e0 : Fin a ≃ Fin a :=
            { toFun := fun i => f (Fin.natAdd 0 i)
              invFun := fun j => ⟨(f.symm j).val, by omega⟩
              left_inv := fun i => by
                ext
                change (f.symm (f (Fin.natAdd 0 i))).val = i.val
                rw [Equiv.symm_apply_apply]
                simp [Fin.natAdd]
              right_inv := fun j => by
                have hnat : Fin.natAdd 0 (⟨(f.symm j).val, by omega⟩ : Fin a) = f.symm j := by
                  ext; simp [Fin.natAdd]
                change f (Fin.natAdd 0 ⟨(f.symm j).val, _⟩) = j
                rw [hnat, Equiv.apply_symm_apply] }
          refine ⟨(Φ a a).symm e0.symm.toEmbedding, ?_, ?_⟩
          · apply (Φ a a).injective
            rw [(Φ a a).apply_symm_apply]
            apply Function.Embedding.ext
            intro i
            have h1 : ((Φ a a) (Quot.mk (RelFin a a) ⟨0, f⟩)).trans
                ((Φ a a) ((Φ a a).symm e0.symm.toEmbedding)) i = e0.symm (f (Fin.natAdd 0 i)) := by
              rw [Function.Embedding.trans_apply, (Φ a a).apply_symm_apply]
              rfl
            have h2 : (Φ a a) (idFin a) i = i := by
              ext; change 0 + i.val = i.val; omega
            rw [h1, h2]
            exact e0.left_inv i
          · apply (Φ a a).injective
            rw [(Φ a a).apply_symm_apply]
            apply Function.Embedding.ext
            intro i
            have h1 : ((Φ a a) ((Φ a a).symm e0.symm.toEmbedding)).trans
                ((Φ a a) (Quot.mk (RelFin a a) ⟨0, f⟩)) i = f (Fin.natAdd 0 (e0.symm i)) := by
              rw [Function.Embedding.trans_apply, (Φ a a).apply_symm_apply]
              rfl
            have h2 : (Φ a a) (idFin a) i = i := by
              ext; change 0 + i.val = i.val; omega
            rw [h1, h2]
            exact e0.right_inv i
    · intro a m
      induction m using Quot.ind with
      | _ p =>
        rcases p with ⟨x, f⟩
        have hx : x = 0 := by
          have h1 := fin_eq_of_equiv f
          omega
        subst hx
        refine ⟨f, rfl, ?_⟩
        intro f' hf'
        have heq := congrArg (Φ a a) hf'
        apply Equiv.ext
        intro j
        have hj : j = Fin.natAdd 0 ⟨j.val, by omega⟩ := by ext; simp [Fin.natAdd]
        rw [hj]
        have h := congrArg (fun (e : Fin a ↪ Fin a) => e ⟨j.val, by omega⟩) heq
        exact h.symm
