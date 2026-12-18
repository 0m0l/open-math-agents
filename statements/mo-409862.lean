import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.CategoryTheory.Localization.Construction

namespace OMA.S_mo_409862

open CategoryTheory Limits HomotopicalAlgebra

/-- A morphism in the span category of a model category `C` is represented by a span
`x ← y → z` whose left leg is an acyclic fibration and whose right leg is a fibration. -/
structure FibSpan (C : Type) [SmallCategory C] [ModelCategory C] (x z : C) : Type where
  apex : C
  left : apex ⟶ x
  right : apex ⟶ z
  left_trivFib : trivialFibrations C left
  right_fib : fibrations C right

/-- Two fibrant spans between the same endpoints are equivalent if they are isomorphic over
their endpoints. -/
def FibSpan.Equiv {C : Type} [SmallCategory C] [ModelCategory C] {x z : C}
    (s t : FibSpan C x z) : Prop :=
  ∃ e : s.apex ≅ t.apex, e.hom ≫ t.left = s.left ∧ e.hom ≫ t.right = s.right

/-- Span isomorphism is an equivalence relation on `FibSpan C x z`. -/
def fibSpanSetoid (C : Type) [SmallCategory C] [ModelCategory C] (x z : C) :
    Setoid (FibSpan C x z) where
  r := FibSpan.Equiv
  iseqv :=
    { refl := fun s => ⟨Iso.refl s.apex, by simp, by simp⟩
      symm := fun {s t} ⟨e, hl, hr⟩ =>
        ⟨e.symm, by simp [← hl], by simp [← hr]⟩
      trans := fun {s t u} ⟨e₁, hl₁, hr₁⟩ ⟨e₂, hl₂, hr₂⟩ =>
        ⟨e₁ ≪≫ e₂, by simp [hl₂, hl₁], by simp [hr₂, hr₁]⟩ }

/-- The identity span on an object `x`. -/
def FibSpan.id {C : Type} [SmallCategory C] [ModelCategory C] (x : C) : FibSpan C x x where
  apex := x
  left := 𝟙 x
  right := 𝟙 x
  left_trivFib := (trivialFibrations C).id_mem x
  right_fib := (fibrations C).id_mem x

/-- Composition of two fibrant spans via pullback. -/
noncomputable def FibSpan.comp {C : Type} [SmallCategory C] [ModelCategory C]
    {x y z : C} (s : FibSpan C x y) (t : FibSpan C y z) : FibSpan C x z where
  apex := pullback s.right t.left
  left := pullback.fst s.right t.left ≫ s.left
  right := pullback.snd s.right t.left ≫ t.right
  left_trivFib :=
    (trivialFibrations C).comp_mem _ _
      (MorphismProperty.of_isPullback (IsPullback.of_hasPullback s.right t.left).flip t.left_trivFib)
      s.left_trivFib
  right_fib :=
    (fibrations C).comp_mem _ _
      (MorphismProperty.of_isPullback (IsPullback.of_hasPullback s.right t.left) s.right_fib)
      t.right_fib

/-- The span category `C_span` of a model category `C`, with the same objects as `C` and
isomorphism classes of fibrant spans `x ←~ y → z` as morphisms. -/
structure SpanCat (C : Type) : Type where
  obj : C

noncomputable instance spanCatCategory (C : Type) [SmallCategory C] [ModelCategory C] :
    Category.{0, 0} (SpanCat C) where
  Hom x z := Quotient (fibSpanSetoid C x.obj z.obj)
  id x := Quotient.mk (fibSpanSetoid C x.obj x.obj) (FibSpan.id x.obj)
  comp {x y z} f g :=
    Quotient.lift₂ (fun s t => Quotient.mk (fibSpanSetoid C x.obj z.obj) (s.comp t))
      (fun s₁ t₁ s₂ t₂ hs ht => Quotient.sound (by
        rcases hs with ⟨es, hsl, hsr⟩
        rcases ht with ⟨et, htl, htr⟩
        let f' : pullback s₁.right t₁.left ⟶ pullback s₂.right t₂.left :=
          pullback.lift (pullback.fst _ _ ≫ es.hom) (pullback.snd _ _ ≫ et.hom)
            (by rw [Category.assoc, hsr, Category.assoc, htl, pullback.condition])
        let g' : pullback s₂.right t₂.left ⟶ pullback s₁.right t₁.left :=
          pullback.lift (pullback.fst _ _ ≫ es.inv) (pullback.snd _ _ ≫ et.inv)
            (by
              have hsr' : es.inv ≫ s₁.right = s₂.right := by simp [← hsr]
              have htl' : et.inv ≫ t₁.left = t₂.left := by simp [← htl]
              rw [Category.assoc, hsr', Category.assoc, htl', pullback.condition])
        refine ⟨⟨f', g', ?_, ?_⟩, ?_, ?_⟩
        · dsimp only [FibSpan.comp]
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
              es.hom_inv_id, Category.comp_id, Category.id_comp]
          · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc,
              et.hom_inv_id, Category.comp_id, Category.id_comp]
        · dsimp only [FibSpan.comp]
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
              es.inv_hom_id, Category.comp_id, Category.id_comp]
          · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc,
              et.inv_hom_id, Category.comp_id, Category.id_comp]
        · dsimp only [FibSpan.comp]
          rw [pullback.lift_fst_assoc, Category.assoc, hsl]
        · dsimp only [FibSpan.comp]
          rw [pullback.lift_snd_assoc, Category.assoc, htr])) f g
  id_comp {x y} f := by
    refine Quotient.inductionOn f (fun s => Quotient.sound ?_)
    let f' : pullback (𝟙 x.obj) s.left ⟶ s.apex := pullback.snd (𝟙 x.obj) s.left
    let g' : s.apex ⟶ pullback (𝟙 x.obj) s.left :=
      pullback.lift s.left (𝟙 s.apex) (by simp)
    refine ⟨⟨f', g', ?_, ?_⟩, ?_, ?_⟩
    · dsimp only [FibSpan.comp, FibSpan.id]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
        simpa using (pullback.condition (f := 𝟙 x.obj) (g := s.left)).symm
      · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
    · dsimp only [FibSpan.comp, FibSpan.id, f', g']
      exact pullback.lift_snd _ _ _
    · dsimp only [FibSpan.comp, FibSpan.id, f']
      rw [Category.comp_id]
      simpa using (pullback.condition (f := 𝟙 x.obj) (g := s.left)).symm
    · dsimp only [FibSpan.comp, FibSpan.id, f']
  comp_id {x y} f := by
    refine Quotient.inductionOn f (fun s => Quotient.sound ?_)
    let f' : pullback s.right (𝟙 y.obj) ⟶ s.apex := pullback.fst s.right (𝟙 y.obj)
    let g' : s.apex ⟶ pullback s.right (𝟙 y.obj) :=
      pullback.lift (𝟙 s.apex) s.right (by simp)
    refine ⟨⟨f', g', ?_, ?_⟩, ?_, ?_⟩
    · dsimp only [FibSpan.comp, FibSpan.id]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
      · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
        simpa using pullback.condition (f := s.right) (g := 𝟙 y.obj)
    · dsimp only [FibSpan.comp, FibSpan.id, f', g']
      exact pullback.lift_fst _ _ _
    · dsimp only [FibSpan.comp, FibSpan.id, f']
    · dsimp only [FibSpan.comp, FibSpan.id, f']
      rw [Category.comp_id]
      simpa using pullback.condition (f := s.right) (g := 𝟙 y.obj)
  assoc {w x y z} f g h := by
    refine Quotient.inductionOn₃ f g h (fun r s t => Quotient.sound ?_)
    let p₁ := pullback (pullback.snd r.right s.left ≫ s.right) t.left
    let p₂ := pullback r.right (pullback.fst s.right t.left ≫ s.left)
    let f' : p₁ ⟶ p₂ :=
      pullback.lift
        (pullback.fst _ _ ≫ pullback.fst _ _)
        (pullback.lift (pullback.fst _ _ ≫ pullback.snd _ _) (pullback.snd _ _)
          (by
            rw [Category.assoc]
            exact pullback.condition (f := pullback.snd r.right s.left ≫ s.right) (g := t.left)))
        (by
          rw [Category.assoc, pullback.condition, pullback.lift_fst_assoc, Category.assoc])
    let g' : p₂ ⟶ p₁ :=
      pullback.lift
        (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _)
          (by
            rw [Category.assoc]
            exact pullback.condition (f := r.right) (g := pullback.fst s.right t.left ≫ s.left)))
        (pullback.snd _ _ ≫ pullback.snd _ _)
        (by
          rw [pullback.lift_snd_assoc, Category.assoc, pullback.condition, Category.assoc])
    refine ⟨⟨f', g', ?_, ?_⟩, ?_, ?_⟩
    · dsimp only [FibSpan.comp]
      apply pullback.hom_ext
      · apply pullback.hom_ext
        · simp only [Category.assoc, f', g', pullback.lift_fst, Category.id_comp]
        · simp only [Category.assoc, f', g', pullback.lift_fst,
            pullback.lift_snd, pullback.lift_snd_assoc, Category.id_comp]
      · simp only [Category.assoc, f', g', pullback.lift_snd, pullback.lift_snd_assoc,
          Category.id_comp]
    · dsimp only [FibSpan.comp]
      apply pullback.hom_ext
      · simp only [Category.assoc, f', g', pullback.lift_fst, pullback.lift_fst_assoc,
          Category.id_comp]
      · apply pullback.hom_ext
        · simp only [Category.assoc, f', g', pullback.lift_fst, pullback.lift_fst_assoc,
            pullback.lift_snd, Category.id_comp]
        · simp only [Category.assoc, f', g', pullback.lift_snd, Category.id_comp]
    · dsimp only [FibSpan.comp, f']
      rw [pullback.lift_fst_assoc, Category.assoc]
    · dsimp only [FibSpan.comp, f']
      rw [pullback.lift_snd_assoc, pullback.lift_snd_assoc]

/-- The class `W_span` of weak equivalences in `SpanCat C`, consisting of spans whose two legs
are both acyclic fibrations. -/
def spanWeakEquivalences (C : Type) [SmallCategory C] [ModelCategory C] :
    MorphismProperty (SpanCat C) :=
  fun _ _ f =>
    Quotient.liftOn f (fun s => trivialFibrations C s.right) (by
      intro s t ⟨e, _, hr⟩
      apply propext
      have hcomp : trivialFibrations C (e.hom ≫ t.right) ↔ trivialFibrations C t.right :=
        (trivialFibrations C).cancel_left_of_respectsIso e.hom t.right
      rw [hr] at hcomp
      exact hcomp)

/-- For every small model category `C`, is the localization of `(C, W)` equivalent to the
localization of `(C_span, W_span)`? (A necessary condition for their Hammock localizations to be
Dwyer-Kan equivalent.) -/
theorem main :
    ∀ (C : Type) [SmallCategory C] [ModelCategory C],
      Nonempty ((weakEquivalences C).Localization ≌ (spanWeakEquivalences C).Localization) := by
  sorry

end OMA.S_mo_409862
