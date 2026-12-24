import OMAStatements.S_mo_453835
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_453835

universe v

theorem w97_of_surj {C : LocSmallCat.{v}} (F : Presheaf C) (Idx : Type 0) (gen : Idx → C.Obj)
    (φ : ∀ {X : C.Obj}, (Σ j : Idx, C.Hom X (gen j)) → F.obj X)
    (hs : ∀ {X : C.Obj} (x : F.obj X), ∃ a, φ a = x)
    (hn : ∀ {X Y : C.Obj} (f : C.Hom X Y) (a : Σ j : Idx, C.Hom Y (gen j)),
      F.map f (φ a) = φ ⟨a.1, C.comp f a.2⟩) :
    IsSmallPresheaf F := by
  classical
  refine ⟨{
    Idx := Idx
    gen := gen
    rel := fun a b => φ a = φ b
    rel_nat := ?_
    toObj := fun q => Quot.lift (fun a => φ a) (fun a b h => h) q
    invObj := fun x => Quot.mk _ (Classical.choose (hs x))
    left_inv := ?_
    right_inv := ?_
    toObj_nat := ?_ }⟩
  · intro X Y f a b h
    show φ _ = φ _
    rw [← hn, ← hn]
    exact congrArg (F.map f) h
  · intro X q
    induction q using Quot.ind with
    | mk a =>
      apply Quot.sound
      exact Classical.choose_spec (hs _)
  · intro X x
    exact Classical.choose_spec (hs x)
  · intro X Y f a
    exact hn f a

theorem w97_to_surj {C : LocSmallCat.{v}} (F : Presheaf C) (h : IsSmallPresheaf F) :
    ∃ (Idx : Type 0) (gen : Idx → C.Obj)
      (φ : ∀ {X : C.Obj}, (Σ j : Idx, C.Hom X (gen j)) → F.obj X),
      (∀ {X : C.Obj} (x : F.obj X), ∃ a, φ a = x) ∧
      (∀ {X Y : C.Obj} (f : C.Hom X Y) (a : Σ j : Idx, C.Hom Y (gen j)),
        F.map f (φ a) = φ ⟨a.1, C.comp f a.2⟩) := by
  obtain ⟨P⟩ := h
  refine ⟨P.Idx, P.gen, fun a => P.toObj (Quot.mk _ a), ?_, ?_⟩
  · intro X x
    obtain ⟨a, ha⟩ := Quot.exists_rep (P.invObj x)
    exact ⟨a, by simp only; rw [ha, P.right_inv]⟩
  · intro X Y f a
    exact P.toObj_nat f a

theorem w97_inj {I : Type 0} {J : I → Type 0} {A : ∀ i, J i → Type 0} :
    Function.Injective (@distribMap I J A) := by
  rintro ⟨f, g⟩ ⟨f', g'⟩ h
  have hf : f = f' := funext fun i => congrArg (·.1) (congrFun h i)
  subst hf
  have hg : g = g' := funext fun i => by
    have := congrFun h i
    exact eq_of_heq (Sigma.mk.inj this).2
  subst hg
  rfl

theorem w97_surj (I : Type 0) (J : I → Type 0) (A : ∀ i, J i → Type 0) :
    Function.Surjective (@distribMap I J A) := by
  intro g
  exact ⟨⟨fun i => (g i).1, fun i => (g i).2⟩, rfl⟩

theorem w97_all :
    (∀ (C : LocSmallCat.{v}), HasFinProds C →
      IsSmallPresheaf (termPsh C) ∧
      ∀ (F G : Presheaf C), IsSmallPresheaf F → IsSmallPresheaf G →
        IsSmallPresheaf (binProdPsh F G)) ∧
    ((∀ {I : Type 0} {J : I → Type 0} {A : ∀ i, J i → Type 0},
        Function.Injective (@distribMap I J A)) ∧
     ((∀ (I : Type 0) (J : I → Type 0) (A : ∀ i, J i → Type 0),
        Function.Surjective (@distribMap I J A)) ↔ AxiomOfChoice0)) ∧
    (∀ (C : LocSmallCat.{v}) (I : Type 0), HasIdxProds C I →
      ∀ (F : I → Presheaf C), (∀ i : I, IsSmallPresheaf (F i)) →
        IsSmallPresheaf (piPsh F)) := by
  refine ⟨?_, ⟨fun {_ _ _} => w97_inj, ⟨fun _ => ?_, fun _ => w97_surj⟩⟩, ?_⟩
  · intro C H
    refine ⟨?_, ?_⟩
    · refine w97_of_surj (termPsh C) Unit (fun _ => H.one) (fun _ => PUnit.unit) ?_ ?_
      · intro X x
        exact ⟨⟨(), H.toOne X⟩, rfl⟩
      · intro X Y f a
        rfl
    · intro F G hF hG
      obtain ⟨I1, g1, φ1, s1, n1⟩ := w97_to_surj F hF
      obtain ⟨I2, g2, φ2, s2, n2⟩ := w97_to_surj G hG
      refine w97_of_surj (binProdPsh F G) (I1 × I2) (fun p => H.prod (g1 p.1) (g2 p.2))
        (fun a => (φ1 ⟨a.1.1, C.comp a.2 (H.fst _ _)⟩, φ2 ⟨a.1.2, C.comp a.2 (H.snd _ _)⟩))
        ?_ ?_
      · intro X x
        obtain ⟨⟨j, u⟩, hu⟩ := s1 x.1
        obtain ⟨⟨k, w⟩, hw⟩ := s2 x.2
        refine ⟨⟨(j, k), H.pair u w⟩, ?_⟩
        simp only [H.pair_fst, H.pair_snd]
        rw [hu, hw]
        rfl
      · intro X Y f a
        simp only [binProdPsh, n1, n2, C.assoc]
  · intro I J H
    exact ⟨fun i => Classical.choice (H i)⟩
  · intro C I H F hF
    have hc := fun i => w97_to_surj (F i) (hF i)
    choose Ix g φ s n using hc
    refine w97_of_surj (piPsh F) (∀ i, Ix i) (fun ψ => H.pi (fun i => g i (ψ i)))
      (fun a => fun i => φ i ⟨a.1 i, C.comp a.2 (H.proj _ i)⟩) ?_ ?_
    · intro X x
      have hx := fun i => s i (x i)
      choose a ha using hx
      refine ⟨⟨fun i => (a i).1, H.tuple (fun i => (a i).2)⟩, ?_⟩
      funext i
      simp only [H.tuple_proj]
      exact ha i
    · intro X Y f a
      funext i
      simp only [piPsh, n, C.assoc]

end OMA.S_mo_453835

theorem OMA.solution : type_of% @OMA.S_mo_453835.main := OMA.S_mo_453835.w97_all
