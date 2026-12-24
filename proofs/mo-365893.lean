import OMAStatements.S_mo_365893
import Mathlib

open CategoryTheory CategoryTheory.Limits OMA.S_mo_365893

private lemma map_const_comp_pi.{u} {A : SimplicialObject CommRingCat.{u}} {n : ℕ}
    (i j : Fin (n + 1)) :
    A.map (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk n) i).op ≫
      coequalizer.π (A.δ 0) (A.δ 1) =
    A.map (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk n) j).op ≫
      coequalizer.π (A.δ 0) (A.δ 1) := by
  have hle : ∀ (a b : Fin (n + 1)), a ≤ b →
      A.map (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk n) a).op ≫
        coequalizer.π (A.δ 0) (A.δ 1) =
      A.map (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk n) b).op ≫
        coequalizer.π (A.δ 0) (A.δ 1) := by
    intro a b hab
    let γ : SimplexCategory.mk 1 ⟶ SimplexCategory.mk n := SimplexCategory.mkOfLe a b hab
    have h1 : SimplexCategory.δ (1 : Fin 2) ≫ γ =
        SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk n) a := by
      ext x; fin_cases x; rfl
    have h0 : SimplexCategory.δ (0 : Fin 2) ≫ γ =
        SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk n) b := by
      ext x; fin_cases x; rfl
    rw [← h1, ← h0, op_comp, op_comp, Functor.map_comp, Functor.map_comp,
      Category.assoc, Category.assoc]
    change A.map γ.op ≫ A.δ 1 ≫ coequalizer.π (A.δ 0) (A.δ 1) =
      A.map γ.op ≫ A.δ 0 ≫ coequalizer.π (A.δ 0) (A.δ 1)
    rw [coequalizer.condition]
  rcases le_total i j with hij | hji
  · exact hle i j hij
  · exact (hle j i hji).symm

private noncomputable def pi0Adj.{u} : pi0Functor.{u} ⊣ constS.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A R =>
        { toFun := fun g =>
            let g' : coequalizer (A.δ 0) (A.δ 1) ⟶ R := g
            { app := fun n =>
                A.map (SimplexCategory.const (SimplexCategory.mk 0) n.unop 0).op ≫
                  coequalizer.π (A.δ 0) (A.δ 1) ≫ g'
              naturality := fun m n f => by
                change (A.map f ≫ A.map (SimplexCategory.const (SimplexCategory.mk 0) n.unop 0).op) ≫
                  coequalizer.π (A.δ 0) (A.δ 1) ≫ g' =
                  A.map (SimplexCategory.const (SimplexCategory.mk 0) m.unop 0).op ≫
                  coequalizer.π (A.δ 0) (A.δ 1) ≫ g' ≫ 𝟙 R
                rw [Category.comp_id]
                have hc : f ≫ (SimplexCategory.const (SimplexCategory.mk 0) n.unop 0).op =
                    (SimplexCategory.const (SimplexCategory.mk 0) m.unop (f.unop.toOrderHom 0)).op := by
                  apply Quiver.Hom.unop_inj; ext x; fin_cases x; rfl
                rw [← Functor.map_comp, hc]
                have heq := map_const_comp_pi (A := A) (n := m.unop.len)
                  (f.unop.toOrderHom 0) 0
                rw [← Category.assoc, ← Category.assoc]
                exact congrArg (· ≫ g') heq }
          invFun := fun f =>
            let f0 : A.obj (Opposite.op (SimplexCategory.mk 0)) ⟶ R :=
              f.app (Opposite.op (SimplexCategory.mk 0))
            coequalizer.desc f0 (by
              have h0 : A.δ 0 ≫ f0 = f.app (Opposite.op (SimplexCategory.mk 1)) := by
                have := f.naturality (SimplexCategory.δ (n := 0) 0).op
                exact this.trans (Category.comp_id (f.app (Opposite.op (SimplexCategory.mk 1))))
              have h1 : A.δ 1 ≫ f0 = f.app (Opposite.op (SimplexCategory.mk 1)) := by
                have := f.naturality (SimplexCategory.δ (n := 0) 1).op
                exact this.trans (Category.comp_id (f.app (Opposite.op (SimplexCategory.mk 1))))
              exact h0.trans h1.symm)
          left_inv := fun g => by
            let g' : coequalizer (A.δ 0) (A.δ 1) ⟶ R := g
            apply coequalizer.hom_ext
            change coequalizer.π (A.δ 0) (A.δ 1) ≫
                coequalizer.desc
                  (A.map (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 0) 0).op ≫
                    coequalizer.π (A.δ 0) (A.δ 1) ≫ g') _ =
              coequalizer.π (A.δ 0) (A.δ 1) ≫ g'
            rw [coequalizer.π_desc]
            have hid : SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 0) 0 =
                𝟙 (SimplexCategory.mk 0) := by
              ext x; fin_cases x; rfl
            rw [hid, op_id, CategoryTheory.Functor.map_id, Category.id_comp]
          right_inv := fun f => by
            apply NatTrans.ext; funext n
            let f0 : A.obj (Opposite.op (SimplexCategory.mk 0)) ⟶ R :=
              f.app (Opposite.op (SimplexCategory.mk 0))
            change A.map (SimplexCategory.const (SimplexCategory.mk 0) n.unop 0).op ≫
              coequalizer.π (A.δ 0) (A.δ 1) ≫ coequalizer.desc f0 _ = f.app n
            rw [coequalizer.π_desc]
            have hnat := f.naturality (SimplexCategory.const (SimplexCategory.mk 0) n.unop 0).op
            exact hnat.trans (Category.comp_id (f.app n)) }
      homEquiv_naturality_left_symm := fun {A B R} t f => by
        let f0 : B.obj (Opposite.op (SimplexCategory.mk 0)) ⟶ R :=
          f.app (Opposite.op (SimplexCategory.mk 0))
        let t0 : A.obj (Opposite.op (SimplexCategory.mk 0)) ⟶ B.obj (Opposite.op (SimplexCategory.mk 0)) :=
          t.app (Opposite.op (SimplexCategory.mk 0))
        apply coequalizer.hom_ext
        have hcond : A.δ 0 ≫ (t0 ≫ f0) = A.δ 1 ≫ (t0 ≫ f0) := by
          have h0 : B.δ 0 ≫ f0 = f.app (Opposite.op (SimplexCategory.mk 1)) :=
            (f.naturality (SimplexCategory.δ (n := 0) 0).op).trans (Category.comp_id _)
          have h1 : B.δ 1 ≫ f0 = f.app (Opposite.op (SimplexCategory.mk 1)) :=
            (f.naturality (SimplexCategory.δ (n := 0) 1).op).trans (Category.comp_id _)
          have ht0 : A.δ 0 ≫ t0 = t.app (Opposite.op (SimplexCategory.mk 1)) ≫ B.δ 0 :=
            t.naturality (SimplexCategory.δ (n := 0) 0).op
          have ht1 : A.δ 1 ≫ t0 = t.app (Opposite.op (SimplexCategory.mk 1)) ≫ B.δ 1 :=
            t.naturality (SimplexCategory.δ (n := 0) 1).op
          rw [← Category.assoc, ht0, Category.assoc, h0, ← Category.assoc, ht1, Category.assoc, h1]
        have hlhs : coequalizer.π (A.δ 0) (A.δ 1) ≫ coequalizer.desc (t0 ≫ f0) hcond = t0 ≫ f0 :=
          coequalizer.π_desc _ _
        refine hlhs.trans ?_
        change t0 ≫ f0 =
          coequalizer.π (A.δ 0) (A.δ 1) ≫
            coequalizer.desc (t0 ≫ coequalizer.π (B.δ 0) (B.δ 1)) _ ≫
            coequalizer.desc f0 _
        rw [← Category.assoc, coequalizer.π_desc, Category.assoc, coequalizer.π_desc]
      homEquiv_naturality_right := fun {A R S} f g => by
        let f' : coequalizer (A.δ 0) (A.δ 1) ⟶ R := f
        apply NatTrans.ext; funext n
        change A.map (SimplexCategory.const (SimplexCategory.mk 0) n.unop 0).op ≫
            coequalizer.π (A.δ 0) (A.δ 1) ≫ (f' ≫ g) =
          (A.map (SimplexCategory.const (SimplexCategory.mk 0) n.unop 0).op ≫
            coequalizer.π (A.δ 0) (A.δ 1) ≫ f') ≫ g
        simp only [Category.assoc] }

theorem OMA.solution : type_of% @OMA.S_mo_365893.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  -- 1. General categorical pullback preservation
  · intro C D E _ _ _ i H F hi hH ⟨e⟩
    have := hi; have := hH
    exact preservesLimitsOfShape_of_natIso e
  -- 2. constS preserves pullbacks
  · dsimp [constS]; infer_instance
  -- 3. pi0Functor ⊣ constS
  · exact ⟨pi0Adj⟩
  -- 4. Pro-representability descent along pi0Functor
  · intro I _ _ A H α hα
    let adj : pi0Functor ⊣ constS := pi0Adj
    let fwd : ∀ R : CommRingCat,
        Quotient (proSetoid (A ⋙ pi0Functor) R) →
        Quotient (proSetoid A (constS.obj R)) :=
      fun R => Quotient.map (fun x => ⟨x.1, adj.homEquiv _ _ x.2⟩) (by
        intro x y ⟨l, h1, h2, heq⟩
        refine ⟨l, h1, h2, ?_⟩
        rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left]
        exact congrArg (adj.homEquiv _ _) heq)
    let bwd : ∀ R : CommRingCat,
        Quotient (proSetoid A (constS.obj R)) →
        Quotient (proSetoid (A ⋙ pi0Functor) R) :=
      fun R => Quotient.map (fun x => ⟨x.1, (adj.homEquiv _ _).symm x.2⟩) (by
        intro x y ⟨l, h1, h2, heq⟩
        refine ⟨l, h1, h2, ?_⟩
        dsimp only [Functor.comp_map]
        rw [← adj.homEquiv_naturality_left_symm, ← adj.homEquiv_naturality_left_symm]
        exact congrArg (adj.homEquiv _ _).symm heq)
    let eqv : ∀ R : CommRingCat,
        Quotient (proSetoid (A ⋙ pi0Functor) R) ≃
        Quotient (proSetoid A (constS.obj R)) :=
      fun R =>
        { toFun := fwd R
          invFun := bwd R
          left_inv := fun q => by
            induction q using Quotient.ind with
            | _ x => simp [fwd, bwd]
          right_inv := fun q => by
            induction q using Quotient.ind with
            | _ x => simp [fwd, bwd] }
    refine ⟨fun R => (eqv R).trans (α R), ?_⟩
    intro R S g i f
    change α S (Quotient.mk _ ⟨i, adj.homEquiv _ _ (f ≫ g)⟩) =
      H.map (constS.map g) (α R (Quotient.mk _ ⟨i, adj.homEquiv _ _ f⟩))
    rw [adj.homEquiv_naturality_right]
    exact hα R S g i (adj.homEquiv _ _ f)
