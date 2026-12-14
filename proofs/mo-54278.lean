import OMAStatements.S_mo_54278

/- Crux:
For every A B X Y : TopCat.{u}, every f : A ⟶ X, g : A ⟶ Y, and i : B ⟶ Y,
and every k : ℕ, if f and i are injective, then for every a b : Chain B k,
pushChain (i ≫ pushout.inr f g) k a = pushChain (i ≫ pushout.inr f g) k b
implies a = b.
-/

open AlgebraicTopology CategoryTheory CategoryTheory.Limits OMA.S_mo_54278

universe u

private theorem pushChain_injective {X Y : TopCat.{u}} (f : X ⟶ Y)
    (hf : Function.Injective f) (k : ℕ) : Function.Injective (pushChain f k) := by
  letI : Mono f := (TopCat.mono_iff_injective f).mpr hf
  change Function.Injective ((singularChains.map f).f k)
  apply (ModuleCat.mono_iff_injective _).mp
  exact Functor.map_mono (HomologicalComplex.eval _ _ k) (singularChains.map f)

private theorem pushChain_inr_injective {A B X Y : TopCat.{u}}
    (f : A ⟶ X) (g : A ⟶ Y) (i : B ⟶ Y)
    (hf : Function.Injective f) (hi : Function.Injective i) (k : ℕ) :
    Function.Injective (pushChain (i ≫ pushout.inr f g) k) := by
  have hj : Function.Injective (pushout.inr f g) :=
    Types.pushoutCocone_inr_injective_of_isColimit
      (isColimitOfHasPushoutOfPreservesColimit (forget TopCat) f g) hf
  apply pushChain_injective _ _ k
  intro a b hab
  exact hi (hj hab)

private theorem chainBoundary_push {X Y : TopCat.{u}} (f : X ⟶ Y)
    (k : ℕ) (a : Chain X (k + 1)) :
    chainBoundary Y k (pushChain f (k + 1) a) =
      pushChain f k (chainBoundary X k a) :=
  ConcreteCategory.congr_hom ((singularChains.map f).comm (k + 1) k) a

private theorem pushChain_comp_apply {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (k : ℕ) (a : Chain X k) :
    pushChain (f ≫ g) k a = pushChain g k (pushChain f k a) :=
  ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (singularChains.map_comp f g) k) a

private theorem chainBoundary_twice (X : TopCat.{u}) (k : ℕ) (a : Chain X (k + 2)) :
    chainBoundary X k (chainBoundary X (k + 1) a) = 0 :=
  ConcreteCategory.congr_hom ((singularChains.obj X).d_comp_d (k + 2) (k + 1) k) a

theorem OMA.solution : type_of% @OMA.S_mo_54278.main := by
  intro k M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ iM iN f jM jN
    c m n bM bN hc hm hn _ _ _ hrel
  obtain ⟨w, a, h⟩ := hrel
  have hglue : iM ≫ jM = f ≫ (iN ≫ jN) := by
    rw [← Category.assoc]
    exact pushout.condition
  -- Apply the differential to the relative-class equality.
  have hd := congrArg (chainBoundary (Glued φ) k) h
  simp only [map_sub, map_add, hc, zero_sub, chainBoundary_push, hm, hn,
    chainBoundary_twice, zero_add] at hd
  rw [← pushChain_comp_apply, ← pushChain_comp_apply, hglue,
    pushChain_comp_apply, ← map_add] at hd
  refine ⟨-a, ?_⟩
  have hinj : Function.Injective (pushChain (iN ≫ jN) k) :=
    pushChain_inr_injective iM (f ≫ iN) iN Subtype.val_injective Subtype.val_injective k
  apply hinj
  rw [map_neg, map_neg, ← hd, neg_neg]
