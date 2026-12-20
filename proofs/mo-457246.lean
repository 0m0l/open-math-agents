import OMAStatements.S_mo_457246

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open OMA.S_mo_457246

private structure FinSkel : Type where
  val : ℕ

private instance : SmallCategory FinSkel where
  Hom m n := Fin m.val → Fin n.val
  id _ := id
  comp f g := g ∘ f

private lemma finSkel_id (m : FinSkel) (x : Fin m.val) :
    (𝟙 m : Fin m.val → Fin m.val) x = x := rfl

private lemma finSkel_comp {a b c : FinSkel} (f : a ⟶ b) (g : b ⟶ c) (x : Fin a.val) :
    (f ≫ g : Fin a.val → Fin c.val) x = g (f x) := rfl

private def finSkelTerminalLimitCone : LimitCone (Functor.empty.{0} FinSkel) where
  cone := { pt := ⟨1⟩, π := { app := fun j => j.as.elim } }
  isLimit :=
    { lift := fun _ _ => 0
      fac := fun _ j => j.as.elim
      uniq := fun _ _ _ => funext fun _ => Subsingleton.elim _ _ }

private def finSkelBinaryProductLimitCone (m n : FinSkel) : LimitCone (pair m n) where
  cone := BinaryFan.mk (P := ⟨m.val * n.val⟩)
    (fun k => (finProdFinEquiv.symm k).1)
    (fun k => (finProdFinEquiv.symm k).2)
  isLimit := BinaryFan.isLimitMk
    (fun s k => finProdFinEquiv (s.π.app ⟨.left⟩ k, s.π.app ⟨.right⟩ k))
    (fun s => funext fun k => by
      change (finProdFinEquiv.symm (finProdFinEquiv (s.π.app ⟨.left⟩ k, s.π.app ⟨.right⟩ k))).1 = _
      rw [finProdFinEquiv.symm_apply_apply])
    (fun s => funext fun k => by
      change (finProdFinEquiv.symm (finProdFinEquiv (s.π.app ⟨.left⟩ k, s.π.app ⟨.right⟩ k))).2 = _
      rw [finProdFinEquiv.symm_apply_apply])
    (fun s m' h1 h2 => funext fun k => by
      have h1k : (finProdFinEquiv.symm (m' k)).1 = s.π.app ⟨.left⟩ k := congrFun h1 k
      have h2k : (finProdFinEquiv.symm (m' k)).2 = s.π.app ⟨.right⟩ k := congrFun h2 k
      have heq : finProdFinEquiv.symm (m' k) = (s.π.app ⟨.left⟩ k, s.π.app ⟨.right⟩ k) :=
        Prod.ext h1k h2k
      simpa [heq] using (finProdFinEquiv.apply_symm_apply (m' k)).symm)

private instance : CartesianMonoidalCategory FinSkel where
  tensorObj m n := ⟨m.val * n.val⟩
  tensorUnit := ⟨1⟩
  __ := CartesianMonoidalCategory.ofChosenFiniteProducts
    finSkelTerminalLimitCone finSkelBinaryProductLimitCone

private lemma finSkel_fst (m n : FinSkel) (k : Fin (m.val * n.val)) :
    (fst m n : Fin (m.val * n.val) → Fin m.val) k = (finProdFinEquiv.symm k).1 := rfl

private lemma finSkel_snd (m n : FinSkel) (k : Fin (m.val * n.val)) :
    (snd m n : Fin (m.val * n.val) → Fin n.val) k = (finProdFinEquiv.symm k).2 := rfl

private lemma finSkel_lift {X m n : FinSkel} (f : X ⟶ m) (g : X ⟶ n) (k : Fin X.val) :
    (CartesianMonoidalCategory.lift f g : Fin X.val → Fin (m.val * n.val)) k =
      finProdFinEquiv (f k, g k) := rfl

private lemma finSkel_whiskerLeft (m : FinSkel) {A B : FinSkel} (f : A ⟶ B)
    (p : Fin (m.val * A.val)) :
    (m ◁ f : Fin (m.val * A.val) → Fin (m.val * B.val)) p =
      finProdFinEquiv ((finProdFinEquiv.symm p).1, f (finProdFinEquiv.symm p).2) := rfl

private noncomputable def finHomEquiv (m n : FinSkel) :
    (Fin m.val → Fin n.val) ≃ Fin (n.val ^ m.val) :=
  Fintype.equivFinOfCardEq (by simp)

private noncomputable instance : MonoidalClosed FinSkel where
  closed m :=
    { rightAdj :=
        { obj := fun n => ⟨n.val ^ m.val⟩
          map := fun f h => finHomEquiv m _ (f ∘ (finHomEquiv m _).symm h)
          map_id := fun n => funext fun h => by
            change finHomEquiv m n (id ∘ (finHomEquiv m n).symm h) = h
            simp
          map_comp := fun f g => funext fun h => by
            change finHomEquiv m _ ((g ∘ f) ∘ (finHomEquiv m _).symm h) =
              finHomEquiv m _ (g ∘ (finHomEquiv m _).symm (finHomEquiv m _ (f ∘ (finHomEquiv m _).symm h)))
            simp [Function.comp_assoc] }
      adj := Adjunction.mkOfHomEquiv
        { homEquiv := fun A B =>
            { toFun := fun f a => finHomEquiv m B (fun i => f (finProdFinEquiv (i, a)))
              invFun := fun g p =>
                (finHomEquiv m B).symm (g (finProdFinEquiv.symm p).2) (finProdFinEquiv.symm p).1
              left_inv := fun f => funext fun p => by
                dsimp only
                rw [Equiv.symm_apply_apply]
                have hp : finProdFinEquiv ((finProdFinEquiv.symm p).1, (finProdFinEquiv.symm p).2) = p := by
                  rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
                rw [hp]
              right_inv := fun g => funext fun a => by
                have h : (fun i => (finHomEquiv m B).symm (g (finProdFinEquiv.symm (finProdFinEquiv (i, a))).2)
                    (finProdFinEquiv.symm (finProdFinEquiv (i, a))).1) = (finHomEquiv m B).symm (g a) := by
                  funext i
                  rw [finProdFinEquiv.symm_apply_apply]
                change finHomEquiv m B _ = g a
                rw [h]
                simp }
          homEquiv_naturality_left_symm := fun {A' A B} f g => funext fun p => by
            change (finHomEquiv m B).symm (g (f (finProdFinEquiv.symm p).2)) (finProdFinEquiv.symm p).1 =
              (finHomEquiv m B).symm (g (finProdFinEquiv.symm ((m ◁ f) p)).2)
                (finProdFinEquiv.symm ((m ◁ f) p)).1
            rw [finSkel_whiskerLeft, finProdFinEquiv.symm_apply_apply]
          homEquiv_naturality_right := fun {A B B'} f g => funext fun a => by
            change finHomEquiv m B' (fun i => g (f (finProdFinEquiv (i, a)))) =
              finHomEquiv m B' (g ∘ (finHomEquiv m B).symm (finHomEquiv m B (fun i => f (finProdFinEquiv (i, a)))))
            simp [Function.comp_def] } }

private lemma finSkel_ev_apply (m n : FinSkel) (i : Fin m.val) (h : Fin (n.val ^ m.val)) :
    ((ihom.ev m).app n : Fin (m.val * (n.val ^ m.val)) → Fin n.val) (finProdFinEquiv (i, h)) =
      (finHomEquiv m n).symm h i := by
  change (finHomEquiv m n).symm (id (finProdFinEquiv.symm (finProdFinEquiv (i, h))).2)
    (finProdFinEquiv.symm (finProdFinEquiv (i, h))).1 = (finHomEquiv m n).symm h i
  rw [finProdFinEquiv.symm_apply_apply]
  rfl

private noncomputable def finSigmaEquiv {J : Type} [Fintype J] (D : Discrete J ⥤ FinSkel) :
    (Σ j : J, Fin (D.obj ⟨j⟩).val) ≃ Fin (∑ j : J, (D.obj ⟨j⟩).val) :=
  Fintype.equivFinOfCardEq (by simp)

private noncomputable def finSkelColimitCocone {J : Type} [Fintype J] (D : Discrete J ⥤ FinSkel) :
    ColimitCocone D where
  cocone :=
    { pt := ⟨∑ j : J, (D.obj ⟨j⟩).val⟩
      ι := Discrete.natTrans (fun ⟨j⟩ i => finSigmaEquiv D ⟨j, i⟩) }
  isColimit :=
    { desc := fun s k =>
        s.ι.app ⟨((finSigmaEquiv D).symm k).1⟩ ((finSigmaEquiv D).symm k).2
      fac := fun s ⟨j⟩ => funext fun i => by
        change s.ι.app ⟨((finSigmaEquiv D).symm (finSigmaEquiv D ⟨j, i⟩)).1⟩
          ((finSigmaEquiv D).symm (finSigmaEquiv D ⟨j, i⟩)).2 = s.ι.app ⟨j⟩ i
        have h : (finSigmaEquiv D).symm (finSigmaEquiv D ⟨j, i⟩) = ⟨j, i⟩ :=
          (finSigmaEquiv D).symm_apply_apply ⟨j, i⟩
        rw [h]
      uniq := fun s m hm => funext fun k => by
        set p := (finSigmaEquiv D).symm k
        have hpk : finSigmaEquiv D p = k := (finSigmaEquiv D).apply_symm_apply k
        have hmp : m (finSigmaEquiv D ⟨p.1, p.2⟩) = s.ι.app ⟨p.1⟩ p.2 := congrFun (hm ⟨p.1⟩) p.2
        simpa [hpk] using hmp }

private instance : HasFiniteCoproducts FinSkel where
  out _ := ⟨fun D => ⟨⟨finSkelColimitCocone D⟩⟩⟩

private noncomputable def finPowLimitCone (m n : FinSkel) :
    LimitCone (Discrete.functor (fun _ : Fin m.val => n)) where
  cone :=
    { pt := ⟨n.val ^ m.val⟩
      π := Discrete.natTrans (fun ⟨i⟩ h => (finHomEquiv m n).symm h i) }
  isLimit :=
    { lift := fun s x => finHomEquiv m n (fun i => s.π.app ⟨i⟩ x)
      fac := fun s ⟨i⟩ => funext fun x => by
        change (finHomEquiv m n).symm (finHomEquiv m n (fun j => s.π.app ⟨j⟩ x)) i = s.π.app ⟨i⟩ x
        simp
      uniq := fun s g hg => funext fun x => by
        apply (finHomEquiv m n).symm.injective
        funext i
        rw [Equiv.symm_apply_apply]
        exact congrFun (hg ⟨i⟩) x }

private def finUnitColimitCocone (n : FinSkel) :
    ColimitCocone (Discrete.functor (fun _ : Fin n.val => (⟨1⟩ : FinSkel))) where
  cocone :=
    { pt := n
      ι := Discrete.natTrans (fun ⟨i⟩ _ => i) }
  isColimit :=
    { desc := fun s i => s.ι.app ⟨i⟩ (0 : Fin 1)
      fac := fun s ⟨i⟩ => funext fun x => by
        have hx : x = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) x (0 : Fin 1)
        change s.ι.app ⟨i⟩ (0 : Fin 1) = s.ι.app ⟨i⟩ x
        rw [hx]
      uniq := fun s g hg => funext fun i => by
        exact congrFun (hg ⟨i⟩) (0 : Fin 1) }

private def toType : FinSkel ⥤ Type where
  obj m := Fin m.val
  map f := TypeCat.ofHom f
  map_id _ := rfl
  map_comp _ _ := rfl

private instance : toType.Full where
  map_surjective f := ⟨fun x => f x, by ext x; rfl⟩

private instance : toType.Faithful where
  map_injective h := funext fun x => congrFun (congrArg (fun u => (fun y => u y)) h) x

private lemma isBCCCFunctor_toType : IsBCCCFunctor toType := by
  have hterm : IsIso (CartesianMonoidalCategory.terminalComparison toType) := by
    refine ⟨⟨TypeCat.ofHom (fun _ => (0 : Fin 1)), ?_, ?_⟩⟩
    · ext x
      exact Subsingleton.elim (α := Fin 1) _ _
    · ext
  have hprod : ∀ m n : FinSkel, IsIso (CartesianMonoidalCategory.prodComparison toType m n) := by
    intro m n
    refine ⟨⟨TypeCat.ofHom (fun p => finProdFinEquiv p), ?_, ?_⟩⟩
    · ext k
      exact finProdFinEquiv.apply_symm_apply (k : Fin (m.val * n.val))
    · ext p
      · exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (p : Fin m.val × Fin n.val))
      · exact congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (p : Fin m.val × Fin n.val))
  have hpresBin : PreservesLimitsOfShape (Discrete WalkingPair) toType :=
    preservesLimitsOfShape_discrete_walkingPair_of_isIso_prodComparison toType
  have hpresTerm : PreservesLimitsOfShape (Discrete PEmpty.{1}) toType := by
    have : PreservesLimit (Functor.empty.{0} FinSkel) toType :=
      preservesLimit_empty_of_isIso_terminalComparison toType
    exact preservesLimitsOfShape_pempty_of_preservesTerminal toType
  have hpresFP : PreservesFiniteProducts toType :=
    PreservesFiniteProducts.of_preserves_binary_and_terminal toType
  have hpresFC : PreservesFiniteCoproducts toType := by
    refine ⟨fun _ => ?_⟩
    refine ⟨fun {D} => preservesColimit_of_preserves_colimit_cocone (finSkelColimitCocone D).isColimit ?_⟩
    exact
      { desc := fun s => TypeCat.ofHom (fun k =>
          (s.ι.app ⟨((finSigmaEquiv D).symm k).1⟩) ((finSigmaEquiv D).symm k).2)
        fac := fun s ⟨j⟩ => by
          ext i
          change (s.ι.app ⟨((finSigmaEquiv D).symm (finSigmaEquiv D ⟨j, i⟩)).1⟩)
            ((finSigmaEquiv D).symm (finSigmaEquiv D ⟨j, i⟩)).2 = (s.ι.app ⟨j⟩) i
          have h : (finSigmaEquiv D).symm (finSigmaEquiv D ⟨j, i⟩) = ⟨j, i⟩ :=
            (finSigmaEquiv D).symm_apply_apply ⟨j, i⟩
          rw [h]
        uniq := fun s m hm => by
          ext k
          set p := (finSigmaEquiv D).symm k
          have hpk : finSigmaEquiv D p = k := (finSigmaEquiv D).apply_symm_apply k
          have hmp : m (finSigmaEquiv D ⟨p.1, p.2⟩) = (s.ι.app ⟨p.1⟩) p.2 :=
            congrFun (congrArg (fun u => (fun y => u y)) (hm ⟨p.1⟩)) p.2
          simpa [hpk] using hmp }
  refine ⟨hpresFP, hpresFC, ?_⟩
  have := hpresFP
  refine ⟨fun m => ?_⟩
  have : ∀ n : FinSkel, IsIso ((expComparison toType m).natTrans.app n) := by
    intro n
    let fw : (ihom m ⋙ toType).obj n ⟶ (toType ⋙ ihom (toType.obj m)).obj n :=
      TypeCat.ofHom (fun h : Fin (n.val ^ m.val) =>
        (TypeCat.ofHom ((finHomEquiv m n).symm h) : Fin m.val ⟶ Fin n.val))
    let bw : (toType ⋙ ihom (toType.obj m)).obj n ⟶ (ihom m ⋙ toType).obj n :=
      TypeCat.ofHom (fun f : (Fin m.val ⟶ Fin n.val) =>
        finHomEquiv m n (fun i => f i))
    have hcomp_eq : (expComparison toType m).natTrans.app n = fw := by
      ext h
      change (_ : Fin m.val ⟶ Fin n.val) = _
      ext i
      have hu := congrFun (congrArg (fun u => (fun y => u y)) (uncurry_expComparison toType m n)) (i, h)
      have hinv : (inv (CartesianMonoidalCategory.prodComparison toType m ((ihom m).obj n))) (i, h) =
          finProdFinEquiv (i, h) := by
        have hpc := congrFun
          (congrArg (fun u => (fun y => u y))
            (IsIso.hom_inv_id (CartesianMonoidalCategory.prodComparison toType m ((ihom m).obj n))))
          (finProdFinEquiv (i, h))
        change (inv (CartesianMonoidalCategory.prodComparison toType m ((ihom m).obj n)))
          ((CartesianMonoidalCategory.prodComparison toType m ((ihom m).obj n)) (finProdFinEquiv (i, h))) =
          finProdFinEquiv (i, h) at hpc
        have hpc_eval : (CartesianMonoidalCategory.prodComparison toType m ((ihom m).obj n))
            (finProdFinEquiv (i, h)) = (i, h) := by
          apply Prod.ext
          · exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, h))
          · exact congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, h))
        rwa [hpc_eval] at hpc
      change (MonoidalClosed.uncurry ((expComparison toType m).natTrans.app n)) (i, h) =
        (finHomEquiv m n).symm h i
      rw [hu]
      change (ihom.ev m).app n
        ((inv (CartesianMonoidalCategory.prodComparison toType m ((ihom m).obj n))) (i, h)) =
        (finHomEquiv m n).symm h i
      rw [hinv]
      exact finSkel_ev_apply m n i h
    rw [hcomp_eq]
    refine ⟨⟨bw, ?_, ?_⟩⟩
    · ext h
      exact (finHomEquiv m n).apply_symm_apply (h : Fin (n.val ^ m.val))
    · ext f
      change (_ : Fin m.val ⟶ Fin n.val) = _
      ext i
      let f' : Fin m.val ⟶ Fin n.val := f
      exact congrFun ((finHomEquiv m n).symm_apply_apply (fun j => f' j)) i
  exact NatIso.isIso_of_isIso_app _

private noncomputable def canonFunctor (C : Type) [SmallCategory C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] [HasFiniteCoproducts C] : FinSkel ⥤ C where
  obj n := ∐ (fun _ : Fin n.val => 𝟙_ C)
  map f := Sigma.desc (fun i => Sigma.ι (fun _ : Fin _ => 𝟙_ C) (f i))
  map_id n := by
    apply Sigma.hom_ext
    intro i
    simp [finSkel_id]
  map_comp f g := by
    apply Sigma.hom_ext
    intro i
    simp [finSkel_comp]

private noncomputable def canonIn (C : Type) [SmallCategory C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] [HasFiniteCoproducts C]
    (n : FinSkel) (i : Fin n.val) : 𝟙_ C ⟶ (canonFunctor C).obj n :=
  Sigma.ι (fun _ : Fin n.val => 𝟙_ C) i

private noncomputable def canonDesc {C : Type} [SmallCategory C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] [HasFiniteCoproducts C]
    {n : FinSkel} {X : C} (f : Fin n.val → (𝟙_ C ⟶ X)) : (canonFunctor C).obj n ⟶ X :=
  Sigma.desc f

private lemma canonIn_desc {C : Type} [SmallCategory C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] [HasFiniteCoproducts C]
    {n : FinSkel} {X : C} (f : Fin n.val → (𝟙_ C ⟶ X)) (i : Fin n.val) :
    canonIn C n i ≫ canonDesc f = f i :=
  Sigma.ι_desc f i

private lemma canon_hom_ext {C : Type} [SmallCategory C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] [HasFiniteCoproducts C]
    {n : FinSkel} {X : C} {f g : (canonFunctor C).obj n ⟶ X}
    (h : ∀ i : Fin n.val, canonIn C n i ≫ f = canonIn C n i ≫ g) : f = g :=
  Sigma.hom_ext _ _ h

private lemma canonIn_map {C : Type} [SmallCategory C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] [HasFiniteCoproducts C]
    {m n : FinSkel} (f : m ⟶ n) (i : Fin m.val) :
    canonIn C m i ≫ (canonFunctor C).map f = canonIn C n (f i) :=
  Sigma.ι_desc _ i

private lemma tensorLeft_canon_hom_ext {C : Type} [SmallCategory C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] [HasFiniteCoproducts C]
    {m : FinSkel} {X Y : C} {f g : (canonFunctor C).obj m ⊗ X ⟶ Y}
    (h : ∀ i : Fin m.val, (canonIn C m i ▷ X) ≫ f = (canonIn C m i ▷ X) ≫ g) : f = g := by
  let _ : BraidedCategory C := .ofCartesianMonoidalCategory
  suffices hβ : (β_ X ((canonFunctor C).obj m)).hom ≫ f =
      (β_ X ((canonFunctor C).obj m)).hom ≫ g by
    exact (cancel_epi (β_ X ((canonFunctor C).obj m)).hom).mp hβ
  apply MonoidalClosed.curry_injective
  apply canon_hom_ext
  intro i
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  rw [← Category.assoc, ← Category.assoc, BraidedCategory.braiding_naturality_right]
  rw [Category.assoc, Category.assoc, h i]

private lemma isBCCCFunctor_canonFunctor (C : Type) [SmallCategory C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] [HasFiniteCoproducts C] :
    IsBCCCFunctor (canonFunctor C) := by
  have hterm : IsIso (CartesianMonoidalCategory.terminalComparison (canonFunctor C)) := by
    refine ⟨⟨canonIn C (𝟙_ FinSkel) (0 : Fin 1), ?_, ?_⟩⟩
    · apply canon_hom_ext
      intro i
      have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i (0 : Fin 1)
      subst hi
      have h1 : canonIn C (𝟙_ FinSkel) (0 : Fin 1) ≫
          CartesianMonoidalCategory.terminalComparison (canonFunctor C) = 𝟙 (𝟙_ C) :=
        toUnit_unique _ _
      rw [← Category.assoc, h1, Category.id_comp, Category.comp_id]
    · exact toUnit_unique _ _
  have hprod : ∀ m n : FinSkel, IsIso (CartesianMonoidalCategory.prodComparison (canonFunctor C) m n) := by
    intro m n
    let col : Fin n.val → ((canonFunctor C).obj m ⟶ (canonFunctor C).obj (m ⊗ n)) := fun j =>
      canonDesc (fun i => canonIn C (m ⊗ n) (finProdFinEquiv (i, j)))
    let g : (canonFunctor C).obj n ⟶ (ihom ((canonFunctor C).obj m)).obj ((canonFunctor C).obj (m ⊗ n)) :=
      canonDesc (fun j => MonoidalClosed.curry ((ρ_ ((canonFunctor C).obj m)).hom ≫ col j))
    let pinv : (canonFunctor C).obj m ⊗ (canonFunctor C).obj n ⟶ (canonFunctor C).obj (m ⊗ n) :=
      MonoidalClosed.uncurry g
    have hpinv_j : ∀ j : Fin n.val,
        ((canonFunctor C).obj m ◁ canonIn C n j) ≫ pinv =
          (ρ_ ((canonFunctor C).obj m)).hom ≫ col j := by
      intro j
      dsimp only [pinv]
      rw [← MonoidalClosed.uncurry_natural_left]
      dsimp only [g]
      rw [canonIn_desc, MonoidalClosed.uncurry_curry]
    have hpinv_ij : ∀ (i : Fin m.val) (j : Fin n.val),
        CartesianMonoidalCategory.lift (canonIn C m i) (canonIn C n j) ≫ pinv =
          canonIn C (m ⊗ n) (finProdFinEquiv (i, j)) := by
      intro i j
      have hlift : CartesianMonoidalCategory.lift (canonIn C m i) (canonIn C n j) =
          (ρ_ (𝟙_ C)).inv ≫ (canonIn C m i ▷ 𝟙_ C) ≫
            ((canonFunctor C).obj m ◁ canonIn C n j) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [CartesianMonoidalCategory.lift_fst, Category.assoc, Category.assoc,
            whiskerLeft_fst, whiskerRight_fst, ← Category.assoc,
            toUnit_unique ((ρ_ (𝟙_ C)).inv ≫ fst (𝟙_ C) (𝟙_ C)) (𝟙 (𝟙_ C)), Category.id_comp]
        · rw [CartesianMonoidalCategory.lift_snd, Category.assoc, Category.assoc,
            whiskerLeft_snd, ← Category.assoc (canonIn C m i ▷ 𝟙_ C), whiskerRight_snd,
            ← Category.assoc, toUnit_unique ((ρ_ (𝟙_ C)).inv ≫ snd (𝟙_ C) (𝟙_ C)) (𝟙 (𝟙_ C)),
            Category.id_comp]
      rw [hlift, Category.assoc, Category.assoc, hpinv_j j,
        ← Category.assoc (canonIn C m i ▷ 𝟙_ C), rightUnitor_naturality,
        Category.assoc, ← Category.assoc (ρ_ (𝟙_ C)).inv, Iso.inv_hom_id, Category.id_comp]
      exact canonIn_desc _ i
    refine ⟨⟨pinv, ?_, ?_⟩⟩
    · apply canon_hom_ext
      intro k
      set p := finProdFinEquiv.symm k
      have hpk : finProdFinEquiv p = k := finProdFinEquiv.apply_symm_apply k
      have hpc : canonIn C (m ⊗ n) k ≫
          CartesianMonoidalCategory.prodComparison (canonFunctor C) m n =
          CartesianMonoidalCategory.lift (canonIn C m p.1) (canonIn C n p.2) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.prodComparison_fst,
            CartesianMonoidalCategory.lift_fst, canonIn_map]
          rfl
        · rw [Category.assoc, CartesianMonoidalCategory.prodComparison_snd,
            CartesianMonoidalCategory.lift_snd, canonIn_map]
          rfl
      rw [← Category.assoc, hpc, hpinv_ij p.1 p.2, hpk, Category.comp_id]
    · apply MonoidalClosed.curry_injective
      apply canon_hom_ext
      intro j
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry, Category.comp_id]
      rw [← Category.assoc, hpinv_j j, Category.assoc]
      rw [← cancel_epi (ρ_ ((canonFunctor C).obj m)).inv, ← Category.assoc,
        Iso.inv_hom_id, Category.id_comp]
      apply canon_hom_ext
      intro i
      rw [← Category.assoc]
      have hcol : canonIn C m i ≫ col j = canonIn C (m ⊗ n) (finProdFinEquiv (i, j)) :=
        canonIn_desc _ i
      rw [hcol]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.prodComparison_fst, canonIn_map,
          finSkel_fst, finProdFinEquiv.symm_apply_apply]
        have hrfst : (ρ_ ((canonFunctor C).obj m)).inv ≫ fst ((canonFunctor C).obj m) (𝟙_ C) =
            𝟙 ((canonFunctor C).obj m) := by
          have hu : CartesianMonoidalCategory.isTerminalTensorUnit.from (𝟙_ C) = 𝟙 (𝟙_ C) :=
            toUnit_unique _ _
          rw [SemiCartesianMonoidalCategory.fst_def, hu,
            MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]
        rw [Category.assoc, Category.assoc, whiskerLeft_fst, hrfst, Category.comp_id]
      · rw [Category.assoc, CartesianMonoidalCategory.prodComparison_snd, canonIn_map,
          finSkel_snd, finProdFinEquiv.symm_apply_apply]
        rw [Category.assoc, Category.assoc, whiskerLeft_snd, ← Category.assoc, ← Category.assoc,
          toUnit_unique ((canonIn C m i ≫ (ρ_ ((canonFunctor C).obj m)).inv) ≫
            snd ((canonFunctor C).obj m) (𝟙_ C)) (𝟙 (𝟙_ C)), Category.id_comp]
  have hpresBin : PreservesLimitsOfShape (Discrete WalkingPair) (canonFunctor C) :=
    preservesLimitsOfShape_discrete_walkingPair_of_isIso_prodComparison (canonFunctor C)
  have hpresTerm : PreservesLimitsOfShape (Discrete PEmpty.{1}) (canonFunctor C) := by
    have : PreservesLimit (Functor.empty.{0} FinSkel) (canonFunctor C) :=
      preservesLimit_empty_of_isIso_terminalComparison (canonFunctor C)
    exact preservesLimitsOfShape_pempty_of_preservesTerminal (canonFunctor C)
  have hpresFP : PreservesFiniteProducts (canonFunctor C) :=
    PreservesFiniteProducts.of_preserves_binary_and_terminal (canonFunctor C)
  have hpresFC : PreservesFiniteCoproducts (canonFunctor C) := by
    refine ⟨fun _ => ?_⟩
    refine ⟨fun {D} => preservesColimit_of_preserves_colimit_cocone (finSkelColimitCocone D).isColimit ?_⟩
    exact
      { desc := fun s =>
          canonDesc (fun k =>
            canonIn C (D.obj ⟨((finSigmaEquiv D).symm k).1⟩)
              ((finSigmaEquiv D).symm k).2 ≫ s.ι.app ⟨((finSigmaEquiv D).symm k).1⟩)
        fac := fun s ⟨j⟩ => by
          apply canon_hom_ext
          intro i
          dsimp only [Functor.mapCocone_ι_app]
          rw [← Category.assoc, canonIn_map, canonIn_desc]
          change canonIn C (D.obj ⟨((finSigmaEquiv D).symm (finSigmaEquiv D ⟨j, i⟩)).1⟩)
              ((finSigmaEquiv D).symm (finSigmaEquiv D ⟨j, i⟩)).2 ≫
              s.ι.app ⟨((finSigmaEquiv D).symm (finSigmaEquiv D ⟨j, i⟩)).1⟩ =
            canonIn C (D.obj ⟨j⟩) i ≫ s.ι.app ⟨j⟩
          have h : (finSigmaEquiv D).symm (finSigmaEquiv D ⟨j, i⟩) = ⟨j, i⟩ :=
            (finSigmaEquiv D).symm_apply_apply ⟨j, i⟩
          rw [h]
        uniq := fun s m hm => by
          apply canon_hom_ext
          intro k
          set p := (finSigmaEquiv D).symm k
          have hpk : finSigmaEquiv D p = k := (finSigmaEquiv D).apply_symm_apply k
          have h1 : (canonFunctor C).map ((finSkelColimitCocone D).cocone.ι.app ⟨p.1⟩) ≫ m =
              s.ι.app ⟨p.1⟩ := hm ⟨p.1⟩
          have h2 : canonIn C (D.obj ⟨p.1⟩) p.2 ≫
              (canonFunctor C).map ((finSkelColimitCocone D).cocone.ι.app ⟨p.1⟩) ≫ m =
              canonIn C (D.obj ⟨p.1⟩) p.2 ≫ s.ι.app ⟨p.1⟩ := by
            rw [h1]
          rw [← Category.assoc, canonIn_map] at h2
          change canonIn C (finSkelColimitCocone D).cocone.pt (finSigmaEquiv D p) ≫ m = _ at h2
          rw [hpk] at h2
          rw [h2, canonIn_desc] }
  refine ⟨hpresFP, hpresFC, ?_⟩
  have := hpresFP
  refine ⟨fun m => ?_⟩
  have : ∀ n : FinSkel, IsIso ((expComparison (canonFunctor C) m).natTrans.app n) := by
    intro n
    have : PreservesLimit (Discrete.functor (fun _ : Fin m.val => n)) (canonFunctor C) := inferInstance
    have hc : IsLimit ((canonFunctor C).mapCone (finPowLimitCone m n).cone) :=
      isLimitOfPreserves (canonFunctor C) (finPowLimitCone m n).isLimit
    let evalCone : Cone (Discrete.functor (fun _ : Fin m.val => n) ⋙ canonFunctor C) :=
      { pt := (ihom ((canonFunctor C).obj m)).obj ((canonFunctor C).obj n)
        π := Discrete.natTrans (fun ⟨i⟩ =>
          (λ_ ((ihom ((canonFunctor C).obj m)).obj ((canonFunctor C).obj n))).inv ≫
            (canonIn C m i ▷ (ihom ((canonFunctor C).obj m)).obj ((canonFunctor C).obj n)) ≫
            (ihom.ev ((canonFunctor C).obj m)).app ((canonFunctor C).obj n)) }
    let einv : (ihom ((canonFunctor C).obj m)).obj ((canonFunctor C).obj n) ⟶
        (canonFunctor C).obj ((ihom m).obj n) := hc.lift evalCone
    have hcomp_eval : ∀ i : Fin m.val,
        ((expComparison (canonFunctor C) m).natTrans.app n) ≫ evalCone.π.app ⟨i⟩ =
          (canonFunctor C).map ((finPowLimitCone m n).cone.π.app ⟨i⟩) := by
      intro i
      have heval_i : evalCone.π.app ⟨i⟩ =
          (λ_ ((ihom ((canonFunctor C).obj m)).obj ((canonFunctor C).obj n))).inv ≫
            (canonIn C m i ▷ (ihom ((canonFunctor C).obj m)).obj ((canonFunctor C).obj n)) ≫
            (ihom.ev ((canonFunctor C).obj m)).app ((canonFunctor C).obj n) := rfl
      rw [heval_i]
      have hcomm : ((expComparison (canonFunctor C) m).natTrans.app n) ≫
          (λ_ ((ihom ((canonFunctor C).obj m)).obj ((canonFunctor C).obj n))).inv ≫
            (canonIn C m i ▷ (ihom ((canonFunctor C).obj m)).obj ((canonFunctor C).obj n)) =
          (λ_ ((canonFunctor C).obj ((ihom m).obj n))).inv ≫
            (canonIn C m i ▷ (canonFunctor C).obj ((ihom m).obj n)) ≫
            ((canonFunctor C).obj m ◁ ((expComparison (canonFunctor C) m).natTrans.app n)) := by
        rw [← Category.assoc]
        have hlu : ((expComparison (canonFunctor C) m).natTrans.app n) ≫
            (λ_ ((ihom ((canonFunctor C).obj m)).obj ((canonFunctor C).obj n))).inv =
            (λ_ ((canonFunctor C).obj ((ihom m).obj n))).inv ≫
              (𝟙_ C ◁ ((expComparison (canonFunctor C) m).natTrans.app n)) :=
          leftUnitor_inv_naturality ((expComparison (canonFunctor C) m).natTrans.app n)
        rw [hlu, Category.assoc]
        congr 1
        exact MonoidalCategory.whisker_exchange _ _
      rw [← Category.assoc ((expComparison (canonFunctor C) m).natTrans.app n),
        Category.assoc ((expComparison (canonFunctor C) m).natTrans.app n),
        ← Category.assoc ((expComparison (canonFunctor C) m).natTrans.app n),
        ← Category.assoc]
      have hstep : (((expComparison (canonFunctor C) m).natTrans.app n ≫
            (λ_ ((ihom ((canonFunctor C).obj m)).obj ((canonFunctor C).obj n))).inv) ≫
            (canonIn C m i ▷ (ihom ((canonFunctor C).obj m)).obj ((canonFunctor C).obj n))) ≫
            (ihom.ev ((canonFunctor C).obj m)).app ((canonFunctor C).obj n) =
          (λ_ ((canonFunctor C).obj ((ihom m).obj n))).inv ≫
            (canonIn C m i ▷ (canonFunctor C).obj ((ihom m).obj n)) ≫
            ((canonFunctor C).obj m ◁ ((expComparison (canonFunctor C) m).natTrans.app n)) ≫
            (ihom.ev ((canonFunctor C).obj m)).app ((canonFunctor C).obj n) := by
        rw [Category.assoc ((expComparison (canonFunctor C) m).natTrans.app n), hcomm,
          Category.assoc, Category.assoc]
      rw [hstep, expComparison_ev]
      let pairMap : ((ihom m).obj n) ⟶ m ⊗ ((ihom m).obj n) :=
        CartesianMonoidalCategory.lift (fun _ => i) (𝟙 ((ihom m).obj n))
      have hpm : (λ_ ((canonFunctor C).obj ((ihom m).obj n))).inv ≫
          (canonIn C m i ▷ (canonFunctor C).obj ((ihom m).obj n)) ≫
          inv (CartesianMonoidalCategory.prodComparison (canonFunctor C) m ((ihom m).obj n)) =
          (canonFunctor C).map pairMap := by
        rw [← Category.assoc, IsIso.comp_inv_eq]
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.prodComparison_fst,
            ← (canonFunctor C).map_comp]
          apply canon_hom_ext
          intro h
          rw [canonIn_map]
          have h1 : canonIn C ((ihom m).obj n) h ≫
              (λ_ ((canonFunctor C).obj ((ihom m).obj n))).inv ≫
              (canonIn C m i ▷ (canonFunctor C).obj ((ihom m).obj n)) ≫
              fst ((canonFunctor C).obj m) ((canonFunctor C).obj ((ihom m).obj n)) =
              canonIn C m i := by
            rw [whiskerRight_fst, ← Category.assoc, ← Category.assoc,
              toUnit_unique ((canonIn C ((ihom m).obj n) h ≫
                (λ_ ((canonFunctor C).obj ((ihom m).obj n))).inv) ≫
                fst (𝟙_ C) ((canonFunctor C).obj ((ihom m).obj n))) (𝟙 (𝟙_ C)),
              Category.id_comp]
          rw [h1]
          change canonIn C m i = canonIn C m ((pairMap ≫ fst m ((ihom m).obj n)) h)
          dsimp only [pairMap]
          rw [finSkel_comp, finSkel_lift, finSkel_fst, finProdFinEquiv.symm_apply_apply]
        · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.prodComparison_snd,
            ← (canonFunctor C).map_comp]
          have h2 : (λ_ ((canonFunctor C).obj ((ihom m).obj n))).inv ≫
              (canonIn C m i ▷ (canonFunctor C).obj ((ihom m).obj n)) ≫
              snd ((canonFunctor C).obj m) ((canonFunctor C).obj ((ihom m).obj n)) =
              𝟙 ((canonFunctor C).obj ((ihom m).obj n)) := by
            have hu : CartesianMonoidalCategory.isTerminalTensorUnit.from (𝟙_ C) = 𝟙 (𝟙_ C) :=
              toUnit_unique _ _
            rw [whiskerRight_snd, SemiCartesianMonoidalCategory.snd_def, hu,
              MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
          rw [h2]
          have hps : pairMap ≫ snd m ((ihom m).obj n) = 𝟙 ((ihom m).obj n) := by
            funext h
            dsimp only [pairMap]
            rw [finSkel_comp, finSkel_lift, finSkel_snd, finProdFinEquiv.symm_apply_apply]
          rw [hps, (canonFunctor C).map_id]
      rw [← Category.assoc (canonIn C m i ▷ _), ← Category.assoc (λ_ _).inv,
        hpm, ← (canonFunctor C).map_comp]
      congr 1
      funext h
      simpa [pairMap, finSkel_comp, finSkel_lift, finSkel_id, finPowLimitCone] using
        finSkel_ev_apply m n i h
    refine ⟨⟨einv, ?_, ?_⟩⟩
    · apply hc.hom_ext
      intro ⟨i⟩
      have hfac : einv ≫ (canonFunctor C).map ((finPowLimitCone m n).cone.π.app ⟨i⟩) =
          evalCone.π.app ⟨i⟩ := hc.fac evalCone ⟨i⟩
      change ((expComparison (canonFunctor C) m).natTrans.app n ≫ einv) ≫
          (canonFunctor C).map ((finPowLimitCone m n).cone.π.app ⟨i⟩) =
        𝟙 ((canonFunctor C).obj ((ihom m).obj n)) ≫
          (canonFunctor C).map ((finPowLimitCone m n).cone.π.app ⟨i⟩)
      rw [Category.assoc, hfac, Category.id_comp]
      exact hcomp_eval i
    · apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq,
        MonoidalCategory.whiskerLeft_id, Category.id_comp,
        MonoidalCategory.whiskerLeft_comp, Category.assoc]
      apply tensorLeft_canon_hom_ext
      intro i
      have hfac : einv ≫ (canonFunctor C).map ((finPowLimitCone m n).cone.π.app ⟨i⟩) =
          evalCone.π.app ⟨i⟩ := hc.fac evalCone ⟨i⟩
      have h1 := hcomp_eval i
      have h2 : (canonIn C m i ▷ (ihom ((canonFunctor C).obj m)).obj ((canonFunctor C).obj n)) ≫
          ((canonFunctor C).obj m ◁ einv) ≫
          ((canonFunctor C).obj m ◁ (expComparison (canonFunctor C) m).natTrans.app n) ≫
            (ihom.ev ((canonFunctor C).obj m)).app ((canonFunctor C).obj n) =
          (λ_ ((ihom ((canonFunctor C).obj m)).obj ((canonFunctor C).obj n))).hom ≫
            einv ≫ ((expComparison (canonFunctor C) m).natTrans.app n) ≫ evalCone.π.app ⟨i⟩ := by
        have heval_i : evalCone.π.app ⟨i⟩ =
            (λ_ ((ihom ((canonFunctor C).obj m)).obj ((canonFunctor C).obj n))).inv ≫
              (canonIn C m i ▷ (ihom ((canonFunctor C).obj m)).obj ((canonFunctor C).obj n)) ≫
              (ihom.ev ((canonFunctor C).obj m)).app ((canonFunctor C).obj n) := rfl
        rw [heval_i]
        have hnat : (λ_ ((ihom ((canonFunctor C).obj m)).obj ((canonFunctor C).obj n))).hom ≫
            (einv ≫ ((expComparison (canonFunctor C) m).natTrans.app n)) ≫
            (λ_ ((ihom ((canonFunctor C).obj m)).obj ((canonFunctor C).obj n))).inv =
            𝟙_ C ◁ (einv ≫ ((expComparison (canonFunctor C) m).natTrans.app n)) := by
          have hlu := leftUnitor_inv_naturality
            (einv ≫ (expComparison (canonFunctor C) m).natTrans.app n)
          dsimp only [Functor.comp_obj] at hlu
          rw [hlu, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
        calc (canonIn C m i ▷ (ihom ((canonFunctor C).obj m)).obj ((canonFunctor C).obj n)) ≫
              ((canonFunctor C).obj m ◁ einv) ≫
              ((canonFunctor C).obj m ◁ (expComparison (canonFunctor C) m).natTrans.app n) ≫
                (ihom.ev ((canonFunctor C).obj m)).app ((canonFunctor C).obj n)
            = ((canonIn C m i ▷ (ihom ((canonFunctor C).obj m)).obj ((canonFunctor C).obj n)) ≫
                ((canonFunctor C).obj m ◁ (einv ≫ (expComparison (canonFunctor C) m).natTrans.app n))) ≫
                (ihom.ev ((canonFunctor C).obj m)).app ((canonFunctor C).obj n) := by
              rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc]
          _ = (𝟙_ C ◁ (einv ≫ (expComparison (canonFunctor C) m).natTrans.app n)) ≫
                (canonIn C m i ▷ (ihom ((canonFunctor C).obj m)).obj ((canonFunctor C).obj n)) ≫
                (ihom.ev ((canonFunctor C).obj m)).app ((canonFunctor C).obj n) := by
              dsimp only [Functor.comp_obj]
              rw [← MonoidalCategory.whisker_exchange, Category.assoc]
          _ = (λ_ ((ihom ((canonFunctor C).obj m)).obj ((canonFunctor C).obj n))).hom ≫
                einv ≫ ((expComparison (canonFunctor C) m).natTrans.app n) ≫
                (λ_ ((ihom ((canonFunctor C).obj m)).obj ((canonFunctor C).obj n))).inv ≫
                (canonIn C m i ▷ (ihom ((canonFunctor C).obj m)).obj ((canonFunctor C).obj n)) ≫
                (ihom.ev ((canonFunctor C).obj m)).app ((canonFunctor C).obj n) := by
              rw [← hnat, Category.assoc, Category.assoc, Category.assoc]
      dsimp only [Functor.comp_obj]
      rw [h2, h1]
      refine (congrArg ((λ_ ((ihom ((canonFunctor C).obj m)).obj ((canonFunctor C).obj n))).hom ≫ ·) hfac).trans ?_
      change (λ_ ((ihom ((canonFunctor C).obj m)).obj ((canonFunctor C).obj n))).hom ≫
          (λ_ ((ihom ((canonFunctor C).obj m)).obj ((canonFunctor C).obj n))).inv ≫
          (canonIn C m i ▷ (ihom ((canonFunctor C).obj m)).obj ((canonFunctor C).obj n)) ≫
          (ihom.ev ((canonFunctor C).obj m)).app ((canonFunctor C).obj n) = _
      rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  exact NatIso.isIso_of_isIso_app _

private lemma isBiinitial_finSkel : IsBiinitialBCCC FinSkel := by
  intro C _ _ _ _
  refine ⟨⟨canonFunctor C, isBCCCFunctor_canonFunctor C⟩, ?_⟩
  have huniq : ∀ (G : FinSkel ⥤ C), IsBCCCFunctor G → Nonempty (G ≅ canonFunctor C) := by
    intro G hG
    have : PreservesFiniteProducts G := hG.preservesFiniteProducts
    have : PreservesFiniteCoproducts G := hG.preservesFiniteCoproducts
    have hlimG1 : IsLimit (G.mapCone finSkelTerminalLimitCone.cone) :=
      isLimitOfPreserves G finSkelTerminalLimitCone.isLimit
    have hG1 : IsTerminal (G.obj ⟨1⟩) :=
      IsTerminal.ofUniqueHom
        (fun Y => hlimG1.lift ⟨Y, { app := fun j => j.as.elim }⟩)
        (fun Y m => hlimG1.uniq ⟨Y, { app := fun j => j.as.elim }⟩ m (fun j => j.as.elim))
    let e1 : G.obj ⟨1⟩ ≅ 𝟙_ C :=
      hG1.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
    let eObj : ∀ n : FinSkel, G.obj n ≅ (canonFunctor C).obj n := fun n =>
      let hcG : IsColimit (G.mapCocone (finUnitColimitCocone n).cocone) :=
        isColimitOfPreserves G (finUnitColimitCocone n).isColimit
      let targetCocone : Cocone (Discrete.functor (fun _ : Fin n.val => (⟨1⟩ : FinSkel)) ⋙ G) :=
        { pt := (canonFunctor C).obj n
          ι := Discrete.natTrans (fun ⟨i⟩ => e1.hom ≫ canonIn C n i) }
      let homN : G.obj n ⟶ (canonFunctor C).obj n := hcG.desc targetCocone
      let invN : (canonFunctor C).obj n ⟶ G.obj n :=
        canonDesc (fun i => e1.inv ≫ G.map (fun _ : Fin 1 => i))
      { hom := homN
        inv := invN
        hom_inv_id := by
          apply hcG.hom_ext
          intro ⟨i⟩
          have hfac : G.map (fun _ : Fin 1 => i) ≫ homN = e1.hom ≫ canonIn C n i :=
            hcG.fac targetCocone ⟨i⟩
          have hstep : (G.map (fun _ : Fin 1 => i) ≫ homN) ≫ invN =
              G.map (fun _ : Fin 1 => i) ≫ 𝟙 (G.obj n) := by
            rw [hfac, Category.assoc, canonIn_desc,
              ← Category.assoc, Iso.hom_inv_id, Category.id_comp, Category.comp_id]
          simpa [Category.assoc, finUnitColimitCocone] using hstep
        inv_hom_id := by
          apply canon_hom_ext
          intro i
          have hfac : G.map (fun _ : Fin 1 => i) ≫ homN = e1.hom ≫ canonIn C n i :=
            hcG.fac targetCocone ⟨i⟩
          rw [← Category.assoc, canonIn_desc, Category.assoc, hfac,
            ← Category.assoc, Iso.inv_hom_id, Category.id_comp, Category.comp_id] }
    refine ⟨NatIso.ofComponents eObj ?_⟩
    intro m n f
    let hcG : IsColimit (G.mapCocone (finUnitColimitCocone m).cocone) :=
      isColimitOfPreserves G (finUnitColimitCocone m).isColimit
    apply hcG.hom_ext
    intro ⟨i⟩
    have hfacm : G.map (fun _ : Fin 1 => i) ≫ (eObj m).hom = e1.hom ≫ canonIn C m i :=
      hcG.fac _ ⟨i⟩
    let hcGn : IsColimit (G.mapCocone (finUnitColimitCocone n).cocone) :=
      isColimitOfPreserves G (finUnitColimitCocone n).isColimit
    have hfacn : G.map (fun _ : Fin 1 => f i) ≫ (eObj n).hom = e1.hom ≫ canonIn C n (f i) :=
      hcGn.fac _ ⟨f i⟩
    have hcomp : ((fun _ : Fin 1 => i) : (⟨1⟩ : FinSkel) ⟶ m) ≫ f =
        ((fun _ : Fin 1 => f i) : (⟨1⟩ : FinSkel) ⟶ n) := rfl
    have hstep : (G.map (fun _ : Fin 1 => i) ≫ G.map f) ≫ (eObj n).hom =
        (G.map (fun _ : Fin 1 => i) ≫ (eObj m).hom) ≫ (canonFunctor C).map f := by
      rw [← G.map_comp, hcomp, hfacn, hfacm, Category.assoc, canonIn_map]
    simpa [Category.assoc, finUnitColimitCocone] using hstep
  intro F₁ F₂ hF₁ hF₂
  rcases huniq F₁ hF₁ with ⟨e₁⟩
  rcases huniq F₂ hF₂ with ⟨e₂⟩
  exact ⟨e₁.trans e₂.symm⟩

private lemma isBCCCFunctor_id (C : Type) [SmallCategory C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] [HasFiniteCoproducts C] :
    IsBCCCFunctor (𝟭 C) := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  refine ⟨fun A => ?_⟩
  have : ∀ B : C, IsIso ((expComparison (𝟭 C) A).natTrans.app B) := by
    intro B
    have h1 : (expComparison (𝟭 C) A).natTrans.app B = 𝟙 ((ihom A).obj B) := by
      apply MonoidalClosed.uncurry_injective
      rw [uncurry_expComparison, MonoidalClosed.uncurry_eq]
      have hpc : CartesianMonoidalCategory.prodComparison (𝟭 C) A ((ihom A).obj B) =
          𝟙 (A ⊗ (ihom A).obj B) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [CartesianMonoidalCategory.prodComparison]
      simp [hpc]
    rw [h1]
    exact IsIso.id _
  exact NatIso.isIso_of_isIso_app _

private lemma isBCCCFunctor_comp {C D E : Type*} [Category.{0} C] [Category.{0} D] [Category.{0} E]
    [CartesianMonoidalCategory C] [MonoidalClosed C] [HasFiniteCoproducts C]
    [CartesianMonoidalCategory D] [MonoidalClosed D] [HasFiniteCoproducts D]
    [CartesianMonoidalCategory E] [MonoidalClosed E] [HasFiniteCoproducts E]
    {F : C ⥤ D} {G : D ⥤ E} (hF : IsBCCCFunctor F) (hG : IsBCCCFunctor G) :
    IsBCCCFunctor (F ⋙ G) := by
  have : PreservesFiniteProducts F := hF.preservesFiniteProducts
  have : PreservesFiniteProducts G := hG.preservesFiniteProducts
  have : PreservesFiniteCoproducts F := hF.preservesFiniteCoproducts
  have : PreservesFiniteCoproducts G := hG.preservesFiniteCoproducts
  have : MonoidalClosedFunctor F := hF.monoidalClosedFunctor
  have : MonoidalClosedFunctor G := hG.monoidalClosedFunctor
  refine ⟨inferInstance, inferInstance, ?_⟩
  refine ⟨fun A => ?_⟩
  have : ∀ B : C, IsIso ((expComparison (F ⋙ G) A).natTrans.app B) := by
    intro B
    have hcomp : (expComparison (F ⋙ G) A).natTrans.app B =
        G.map ((expComparison F A).natTrans.app B) ≫
          (expComparison G (F.obj A)).natTrans.app (F.obj B) := by
      apply MonoidalClosed.uncurry_injective
      rw [uncurry_expComparison, MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp,
        Category.assoc]
      dsimp only [Functor.comp_obj, Functor.comp_map]
      rw [expComparison_ev, ← Category.assoc]
      have hnat : (G.obj (F.obj A) ◁ G.map ((expComparison F A).natTrans.app B)) ≫
          inv (CartesianMonoidalCategory.prodComparison G (F.obj A) ((ihom (F.obj A)).obj (F.obj B))) =
          inv (CartesianMonoidalCategory.prodComparison G (F.obj A) (F.obj ((ihom A).obj B))) ≫
            G.map (F.obj A ◁ ((expComparison F A).natTrans.app B)) := by
        rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
        apply CartesianMonoidalCategory.hom_ext
        · dsimp only [Functor.comp_obj]
          rw [Category.assoc, whiskerLeft_fst, CartesianMonoidalCategory.prodComparison_fst,
            Category.assoc, CartesianMonoidalCategory.prodComparison_fst, ← G.map_comp,
            whiskerLeft_fst]
        · dsimp only [Functor.comp_obj]
          rw [Category.assoc, whiskerLeft_snd, ← Category.assoc,
            CartesianMonoidalCategory.prodComparison_snd, Category.assoc,
            CartesianMonoidalCategory.prodComparison_snd, ← G.map_comp, ← G.map_comp,
            whiskerLeft_snd]
      rw [hnat, Category.assoc, ← G.map_comp, expComparison_ev, G.map_comp, ← Category.assoc]
      congr 1
      have hpc : CartesianMonoidalCategory.prodComparison (F ⋙ G) A ((ihom A).obj B) =
          G.map (CartesianMonoidalCategory.prodComparison F A ((ihom A).obj B)) ≫
            CartesianMonoidalCategory.prodComparison G (F.obj A) (F.obj ((ihom A).obj B)) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [CartesianMonoidalCategory.prodComparison_fst, Category.assoc]
          dsimp only [Functor.comp_obj]
          rw [CartesianMonoidalCategory.prodComparison_fst, ← G.map_comp,
            CartesianMonoidalCategory.prodComparison_fst]
          rfl
        · rw [CartesianMonoidalCategory.prodComparison_snd, Category.assoc]
          dsimp only [Functor.comp_obj]
          rw [CartesianMonoidalCategory.prodComparison_snd, ← G.map_comp,
            CartesianMonoidalCategory.prodComparison_snd]
          rfl
      apply IsIso.inv_eq_of_hom_inv_id
      rw [hpc, Category.assoc, IsIso.hom_inv_id_assoc, ← G.map_comp,
        IsIso.hom_inv_id, G.map_id]
    rw [hcomp]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

theorem OMA.solution : type_of% @OMA.S_mo_457246.main := by
  refine ⟨⟨FinSkel, inferInstance, inferInstance, inferInstance, inferInstance, isBiinitial_finSkel⟩, ?_⟩
  intro B _ _ _ _ hB
  rcases (hB FinSkel).1 with ⟨H, hH⟩
  rcases (isBiinitial_finSkel B).1 with ⟨K, hK⟩
  rcases (hB B).2 (H ⋙ K) (𝟭 B) (isBCCCFunctor_comp hH hK) (isBCCCFunctor_id B) with ⟨e1⟩
  rcases (isBiinitial_finSkel FinSkel).2 (K ⋙ H) (𝟭 FinSkel)
    (isBCCCFunctor_comp hK hH) (isBCCCFunctor_id FinSkel) with ⟨e2⟩
  let eqv : B ≌ FinSkel := CategoryTheory.Equivalence.mk H K e1.symm e2
  have : H.Full := eqv.full_functor
  have : H.Faithful := eqv.faithful_functor
  exact ⟨H ⋙ toType, isBCCCFunctor_comp hH isBCCCFunctor_toType, inferInstance, inferInstance⟩
