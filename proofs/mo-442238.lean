import OMAStatements.S_mo_442238

namespace OMA.S_mo_442238

/-! ### Part 1: Diaconescu Flatness / Cofiltered Comma Criterion -/

private def CoendEq {A B : SmallCat} (u : Functor A B) (X : PSh A) (b : B.Obj)
    (e₁ e₂ : CoendElem u X b) : Prop :=
  ∃ (a₃ : A.Obj) (α₃ : B.Hom b (u.obj a₃))
    (g₁ : A.Hom a₃ e₁.obj) (g₂ : A.Hom a₃ e₂.obj),
    B.comp α₃ (u.map g₁) = e₁.mor ∧
    B.comp α₃ (u.map g₂) = e₂.mor ∧
    X.map g₁ e₁.val = X.map g₂ e₂.val

private lemma coendEq_refl {A B : SmallCat} (u : Functor A B) (X : PSh A) (b : B.Obj)
    (e : CoendElem u X b) : CoendEq u X b e e :=
  ⟨e.obj, e.mor, A.id e.obj, A.id e.obj,
   by rw [u.map_id, B.comp_id], by rw [u.map_id, B.comp_id], rfl⟩

private lemma coendEq_symm {A B : SmallCat} {u : Functor A B} {X : PSh A} {b : B.Obj}
    {e₁ e₂ : CoendElem u X b} (h : CoendEq u X b e₁ e₂) : CoendEq u X b e₂ e₁ := by
  rcases h with ⟨a₃, α₃, g₁, g₂, h1, h2, hval⟩
  exact ⟨a₃, α₃, g₂, g₁, h2, h1, hval.symm⟩

private lemma coendEq_trans {A B : SmallCat} {u : Functor A B} {X : PSh A} {b : B.Obj}
    (hcof : CofilteredComma u b) {e₁ e₂ e₃ : CoendElem u X b}
    (h12 : CoendEq u X b e₁ e₂) (h23 : CoendEq u X b e₂ e₃) : CoendEq u X b e₁ e₃ := by
  rcases h12 with ⟨a₃, α₃, g₁, g₂, hg1, hg2, hval12⟩
  rcases h23 with ⟨a₄, α₄, h₁, h₂, hh1, hh2, hval23⟩
  rcases hcof.2.1 a₃ a₄ α₃ α₄ with ⟨a₅, α₅, k₁, k₂, hk1, hk2⟩
  have heq : B.comp α₅ (u.map (A.comp k₁ g₂)) = B.comp α₅ (u.map (A.comp k₂ h₁)) := by
    rw [u.map_comp, u.map_comp, ← B.assoc, ← B.assoc, hk1, hk2, hg2, hh1]
  rcases hcof.2.2 a₅ e₂.obj α₅ (A.comp k₁ g₂) (A.comp k₂ h₁) heq with ⟨a₀, α₀, r, hr, hα0⟩
  refine ⟨a₀, α₀, A.comp r (A.comp k₁ g₁), A.comp r (A.comp k₂ h₂), ?_, ?_, ?_⟩
  · rw [u.map_comp, u.map_comp, ← B.assoc, hα0, ← B.assoc, hk1, hg1]
  · rw [u.map_comp, u.map_comp, ← B.assoc, hα0, ← B.assoc, hk2, hh2]
  · rw [X.map_comp, X.map_comp, X.map_comp, X.map_comp, hval12, ← hval23,
        ← X.map_comp, ← X.map_comp, ← X.map_comp, ← X.map_comp, A.assoc, A.assoc, hr]

private lemma coendRel_to_coendEq {A B : SmallCat} {u : Functor A B} {X : PSh A} {b : B.Obj}
    {e₁ e₂ : CoendElem u X b} (h : CoendRel u X b e₁ e₂) : CoendEq u X b e₁ e₂ := by
  cases h with
  | step g x α =>
    exact ⟨_, α, g, A.id _, rfl, by rw [u.map_id, B.comp_id], by rw [X.map_id]⟩

private lemma coendEq_to_quot {A B : SmallCat} {u : Functor A B} {X : PSh A} {b : B.Obj}
    {e₁ e₂ : CoendElem u X b} (h : CoendEq u X b e₁ e₂) :
    Quot.mk (CoendRel u X b) e₁ = Quot.mk (CoendRel u X b) e₂ := by
  rcases h with ⟨a₃, α₃, g₁, g₂, h1, h2, hval⟩
  have q1 : Quot.mk (CoendRel u X b) e₁ = Quot.mk (CoendRel u X b) ⟨a₃, X.map g₁ e₁.val, α₃⟩ := by
    have hs := Quot.sound (CoendRel.step (u := u) (X := X) (b := b) g₁ e₁.val α₃)
    rw [h1] at hs
    exact hs
  have q2 : Quot.mk (CoendRel u X b) e₂ = Quot.mk (CoendRel u X b) ⟨a₃, X.map g₂ e₂.val, α₃⟩ := by
    have hs := Quot.sound (CoendRel.step (u := u) (X := X) (b := b) g₂ e₂.val α₃)
    rw [h2] at hs
    exact hs
  rw [q1, q2, hval]

private lemma cofiltered_quot_eq_iff {A B : SmallCat} {u : Functor A B} {X : PSh A} {b : B.Obj}
    (hcof : CofilteredComma u b) (e₁ e₂ : CoendElem u X b) :
    Quot.mk (CoendRel u X b) e₁ = Quot.mk (CoendRel u X b) e₂ ↔ CoendEq u X b e₁ e₂ := by
  constructor
  · intro h
    let P : Quot (CoendRel u X b) → Prop :=
      Quot.lift (fun e => CoendEq u X b e₁ e) (by
        intro x y hxy
        exact propext ⟨fun hx => coendEq_trans hcof hx (coendRel_to_coendEq hxy),
                       fun hy => coendEq_trans hcof hy (coendEq_symm (coendRel_to_coendEq hxy))⟩)
    have hP : P (Quot.mk (CoendRel u X b) e₁) := coendEq_refl u X b e₁
    rw [h] at hP
    exact hP
  · exact coendEq_to_quot

private lemma cofiltered_preserves_terminal {A B : SmallCat} (u : Functor A B)
    (hcof : ∀ b : B.Obj, CofilteredComma u b) : PreservesTerminal u := by
  intro b
  constructor
  · rcases (hcof b).1 with ⟨a, ⟨α⟩⟩
    exact ⟨Quot.mk (CoendRel u (termPSh A) b) ⟨a, PUnit.unit, α⟩⟩
  · intro q₁ q₂
    induction q₁ using Quot.ind with
    | _ e₁ =>
      induction q₂ using Quot.ind with
      | _ e₂ =>
        apply coendEq_to_quot
        rcases (hcof b).2.1 e₁.obj e₂.obj e₁.mor e₂.mor with ⟨a₃, α₃, g₁, g₂, h1, h2⟩
        exact ⟨a₃, α₃, g₁, g₂, h1, h2, rfl⟩

private lemma cofiltered_preserves_pullbacks {A B : SmallCat} (u : Functor A B)
    (hcof : ∀ b : B.Obj, CofilteredComma u b) : PreservesPullbacks u := by
  intro X Y Z f k b
  constructor
  · -- Injectivity
    intro q₁ q₂ hEq
    induction q₁ using Quot.ind with
    | _ e₁ =>
      induction q₂ using Quot.ind with
      | _ e₂ =>
        have hFst : Quot.mk (CoendRel u X b) ⟨e₁.obj, e₁.val.val.1, e₁.mor⟩ =
            Quot.mk (CoendRel u X b) ⟨e₂.obj, e₂.val.val.1, e₂.mor⟩ :=
          congrArg (fun p => p.val.1) hEq
        have hSnd : Quot.mk (CoendRel u Y b) ⟨e₁.obj, e₁.val.val.2, e₁.mor⟩ =
            Quot.mk (CoendRel u Y b) ⟨e₂.obj, e₂.val.val.2, e₂.mor⟩ :=
          congrArg (fun p => p.val.2) hEq
        rcases (cofiltered_quot_eq_iff (hcof b) _ _).mp hFst with ⟨a₃, α₃, g₁, g₂, hg1, hg2, hx⟩
        rcases (cofiltered_quot_eq_iff (hcof b) _ _).mp hSnd with ⟨a₄, α₄, h₁, h₂, hh1, hh2, hy⟩
        rcases (hcof b).2.1 a₃ a₄ α₃ α₄ with ⟨a₅, α₅, k₁, k₂, hk1, hk2⟩
        have heq1 : B.comp α₅ (u.map (A.comp k₁ g₁)) = B.comp α₅ (u.map (A.comp k₂ h₁)) := by
          rw [u.map_comp, u.map_comp, ← B.assoc, ← B.assoc, hk1, hk2, hg1, hh1]
        rcases (hcof b).2.2 a₅ e₁.obj α₅ (A.comp k₁ g₁) (A.comp k₂ h₁) heq1 with ⟨a₆, α₆, r₁, hr1, hα6⟩
        have heq2 : B.comp α₆ (u.map (A.comp r₁ (A.comp k₁ g₂))) =
            B.comp α₆ (u.map (A.comp r₁ (A.comp k₂ h₂))) := by
          rw [u.map_comp, u.map_comp, u.map_comp, u.map_comp,
              ← B.assoc, hα6, ← B.assoc, hk1, hg2, ← B.assoc, hα6, ← B.assoc, hk2, hh2]
        rcases (hcof b).2.2 a₆ e₂.obj α₆ (A.comp r₁ (A.comp k₁ g₂)) (A.comp r₁ (A.comp k₂ h₂)) heq2 with
          ⟨a₀, α₀, r₂, hr2, hα0⟩
        apply coendEq_to_quot
        refine ⟨a₀, α₀, A.comp r₂ (A.comp r₁ (A.comp k₁ g₁)),
          A.comp r₂ (A.comp r₁ (A.comp k₁ g₂)), ?_, ?_, ?_⟩
        · rw [u.map_comp, ← B.assoc, hα0, u.map_comp, ← B.assoc, hα6, u.map_comp, ← B.assoc, hk1, hg1]
        · rw [u.map_comp, ← B.assoc, hα0, u.map_comp, ← B.assoc, hα6, u.map_comp, ← B.assoc, hk1, hg2]
        · apply Subtype.ext
          apply Prod.ext
          · dsimp only [pullbackPSh]
            rw [X.map_comp, X.map_comp, X.map_comp, X.map_comp, X.map_comp, X.map_comp, hx]
          · dsimp only [pullbackPSh]
            rw [hr1, hr2]
            rw [Y.map_comp, Y.map_comp, Y.map_comp, Y.map_comp, Y.map_comp, Y.map_comp, hy]
  · -- Surjectivity
    rintro ⟨⟨q₁, q₂⟩, hEq⟩
    induction q₁ using Quot.ind with
    | _ e₁ =>
      induction q₂ using Quot.ind with
      | _ e₂ =>
        rcases (cofiltered_quot_eq_iff (hcof b) _ _).mp hEq with ⟨a₃, α₃, g₁, g₂, hg1, hg2, hz⟩
        dsimp only at hz
        have hprop : f.app a₃ (X.map g₁ e₁.val) = k.app a₃ (Y.map g₂ e₂.val) := by
          rw [f.naturality, k.naturality, hz]
        refine ⟨Quot.mk (CoendRel u (pullbackPSh f k) b)
          ⟨a₃, ⟨(X.map g₁ e₁.val, Y.map g₂ e₂.val), hprop⟩, α₃⟩, ?_⟩
        apply Subtype.ext
        apply Prod.ext
        · dsimp only [lanPbComparison, lanMap, pbFst]
          exact (coendEq_to_quot (u := u) (X := X) (b := b) (e₁ := e₁)
            (e₂ := ⟨a₃, X.map g₁ e₁.val, α₃⟩)
            ⟨a₃, α₃, g₁, A.id a₃, hg1, by rw [u.map_id, B.comp_id], by rw [X.map_id]⟩).symm
        · dsimp only [lanPbComparison, lanMap, pbSnd]
          exact (coendEq_to_quot (u := u) (X := Y) (b := b) (e₁ := e₂)
            (e₂ := ⟨a₃, Y.map g₂ e₂.val, α₃⟩)
            ⟨a₃, α₃, g₂, A.id a₃, hg2, by rw [u.map_id, B.comp_id], by rw [Y.map_id]⟩).symm

private lemma cofiltered_preserves_monos {A B : SmallCat} (u : Functor A B)
    (hcof : ∀ b : B.Obj, CofilteredComma u b) : PreservesMonos u := by
  intro X Y m hm b q₁ q₂ hEq
  induction q₁ using Quot.ind with
  | _ e₁ =>
    induction q₂ using Quot.ind with
    | _ e₂ =>
      rcases (cofiltered_quot_eq_iff (hcof b) _ _).mp hEq with ⟨a₃, α₃, g₁, g₂, hg1, hg2, hmy⟩
      dsimp only at hmy
      rw [← m.naturality, ← m.naturality] at hmy
      exact coendEq_to_quot ⟨a₃, α₃, g₁, g₂, hg1, hg2, hm a₃ _ _ hmy⟩

/-- Representable presheaf `y(a)`. -/
private def yoneda {A : SmallCat} (a : A.Obj) : PSh A where
  obj x := A.Hom x a
  map g f := A.comp g f
  map_id _ f := A.id_comp f
  map_comp g₁ g₂ f := A.assoc g₁ g₂ f

private def yonedaMap {A : SmallCat} {a₁ a₂ : A.Obj} (g : A.Hom a₁ a₂) :
    PShHom (yoneda a₁) (yoneda a₂) where
  app _ f := A.comp f g
  naturality _ _ := A.assoc _ _ g

private def toTermPSh {A : SmallCat} (X : PSh A) : PShHom X (termPSh A) where
  app _ _ := PUnit.unit
  naturality _ _ := rfl

private def lanYonedaToHom {A B : SmallCat} (u : Functor A B) (a : A.Obj) (b : B.Obj) :
    (lanPSh u (yoneda a)).obj b → B.Hom b (u.obj a) :=
  Quot.lift (fun e => B.comp e.mor (u.map e.val)) (by
    intro e₁ e₂ h
    cases h with
    | step g f α =>
      dsimp only [yoneda]
      rw [u.map_comp g f, B.assoc])

private def lanYonedaOfHom {A B : SmallCat} (u : Functor A B) (a : A.Obj) (b : B.Obj)
    (α : B.Hom b (u.obj a)) : (lanPSh u (yoneda a)).obj b :=
  Quot.mk (CoendRel u (yoneda a) b) ⟨a, A.id a, α⟩

private lemma lanYoneda_to_of {A B : SmallCat} (u : Functor A B) (a : A.Obj) (b : B.Obj)
    (α : B.Hom b (u.obj a)) :
    lanYonedaToHom u a b (lanYonedaOfHom u a b α) = α := by
  dsimp only [lanYonedaToHom, lanYonedaOfHom]
  rw [u.map_id, B.comp_id]

private lemma lanYoneda_of_to {A B : SmallCat} (u : Functor A B) (a : A.Obj) (b : B.Obj)
    (q : (lanPSh u (yoneda a)).obj b) :
    lanYonedaOfHom u a b (lanYonedaToHom u a b q) = q := by
  induction q using Quot.ind with
  | _ e =>
    dsimp only [lanYonedaOfHom, lanYonedaToHom]
    have hstep := Quot.sound (CoendRel.step (u := u) (X := yoneda a) (b := b) e.val (A.id a) e.mor)
    dsimp only [yoneda] at hstep
    rw [A.comp_id] at hstep
    exact hstep

private lemma finite_limits_to_cofiltered_comma {A B : SmallCat} (u : Functor A B)
    (hTerm : PreservesTerminal u) (hPb : PreservesPullbacks u) :
    ∀ b : B.Obj, CofilteredComma u b := by
  intro b
  refine ⟨?_, ?_, ?_⟩
  · -- Axiom 1: nonempty
    rcases (hTerm b).1 with ⟨q⟩
    induction q using Quot.ind with
    | _ e => exact ⟨e.obj, ⟨e.mor⟩⟩
  · -- Axiom 2: jointly lower-bounded
    intro a₁ a₂ α₁ α₂
    let f := toTermPSh (yoneda a₁)
    let k := toTermPSh (yoneda a₂)
    have hEq : (lanMap u f).app b (lanYonedaOfHom u a₁ b α₁) =
        (lanMap u k).app b (lanYonedaOfHom u a₂ b α₂) :=
      (hTerm b).2 _ _
    rcases (hPb (yoneda a₁) (yoneda a₂) (termPSh A) f k b).2
      ⟨(lanYonedaOfHom u a₁ b α₁, lanYonedaOfHom u a₂ b α₂), hEq⟩ with ⟨q, hq⟩
    induction q using Quot.ind with
    | _ e =>
      have h1 : B.comp e.mor (u.map e.val.val.1) = α₁ := by
        have hp := congrArg (fun p => lanYonedaToHom u a₁ b p.val.1) hq
        dsimp only [lanPbComparison, lanMap, pbFst, lanYonedaToHom, lanYonedaOfHom] at hp
        rw [u.map_id, B.comp_id] at hp
        exact hp
      have h2 : B.comp e.mor (u.map e.val.val.2) = α₂ := by
        have hp := congrArg (fun p => lanYonedaToHom u a₂ b p.val.2) hq
        dsimp only [lanPbComparison, lanMap, pbSnd, lanYonedaToHom, lanYonedaOfHom] at hp
        rw [u.map_id, B.comp_id] at hp
        exact hp
      exact ⟨e.obj, e.mor, e.val.val.1, e.val.val.2, h1, h2⟩
  · -- Axiom 3: equalizer
    intro a₁ a₂ α₁ g₁ g₂ hEqB
    let t2 := toTermPSh (yoneda a₂)
    let P2 := pullbackPSh t2 t2
    let fPair : PShHom (yoneda a₁) P2 :=
      { app := fun _ h => ⟨(A.comp h g₁, A.comp h g₂), rfl⟩
        naturality := fun r h => by
          apply Subtype.ext; apply Prod.ext <;> exact A.assoc r h _ }
    let diag2 : PShHom (yoneda a₂) P2 :=
      { app := fun _ h => ⟨(h, h), rfl⟩
        naturality := fun _ _ => rfl }
    let q₁ := lanYonedaOfHom u a₁ b α₁
    let q₂ := lanYonedaOfHom u a₂ b (B.comp α₁ (u.map g₁))
    have hPairEq : (lanMap u fPair).app b q₁ = (lanMap u diag2).app b q₂ := by
      apply (hPb (yoneda a₂) (yoneda a₂) (termPSh A) t2 t2 b).1
      apply Subtype.ext
      apply Prod.ext
      · dsimp only [lanPbComparison]
        have hL : lanYonedaToHom u a₂ b ((lanMap u (pbFst t2 t2)).app b ((lanMap u fPair).app b q₁)) =
            B.comp α₁ (u.map g₁) := by
          dsimp only [lanYonedaToHom, lanMap, pbFst, fPair, q₁, lanYonedaOfHom]
          rw [A.id_comp]
        have hR : lanYonedaToHom u a₂ b ((lanMap u (pbFst t2 t2)).app b ((lanMap u diag2).app b q₂)) =
            B.comp α₁ (u.map g₁) := by
          dsimp only [lanYonedaToHom, lanMap, pbFst, diag2, q₂, lanYonedaOfHom]
          rw [u.map_id, B.comp_id]
        rw [← lanYoneda_of_to u a₂ b ((lanMap u (pbFst t2 t2)).app b ((lanMap u fPair).app b q₁)),
            ← lanYoneda_of_to u a₂ b ((lanMap u (pbFst t2 t2)).app b ((lanMap u diag2).app b q₂)),
            hL, hR]
      · dsimp only [lanPbComparison]
        have hL : lanYonedaToHom u a₂ b ((lanMap u (pbSnd t2 t2)).app b ((lanMap u fPair).app b q₁)) =
            B.comp α₁ (u.map g₂) := by
          dsimp only [lanYonedaToHom, lanMap, pbSnd, fPair, q₁, lanYonedaOfHom]
          rw [A.id_comp]
        have hR : lanYonedaToHom u a₂ b ((lanMap u (pbSnd t2 t2)).app b ((lanMap u diag2).app b q₂)) =
            B.comp α₁ (u.map g₁) := by
          dsimp only [lanYonedaToHom, lanMap, pbSnd, diag2, q₂, lanYonedaOfHom]
          rw [u.map_id, B.comp_id]
        rw [← lanYoneda_of_to u a₂ b ((lanMap u (pbSnd t2 t2)).app b ((lanMap u fPair).app b q₁)),
            ← lanYoneda_of_to u a₂ b ((lanMap u (pbSnd t2 t2)).app b ((lanMap u diag2).app b q₂)),
            hL, hR, hEqB]
    rcases (hPb (yoneda a₁) (yoneda a₂) P2 fPair diag2 b).2 ⟨(q₁, q₂), hPairEq⟩ with ⟨q, hq⟩
    induction q using Quot.ind with
    | _ e =>
      have hα0 : B.comp e.mor (u.map e.val.val.1) = α₁ := by
        have h1 := congrArg (fun p => lanYonedaToHom u a₁ b p.val.1) hq
        dsimp only [lanPbComparison, lanMap, pbFst, lanYonedaToHom, q₁, lanYonedaOfHom] at h1
        rw [u.map_id, B.comp_id] at h1
        exact h1
      have hprop := e.val.property
      dsimp only [fPair, diag2] at hprop
      have h1 := congrArg (fun p => p.val.1) hprop
      have h2 := congrArg (fun p => p.val.2) hprop
      exact ⟨e.obj, e.mor, e.val.val.1, h1.trans h2.symm, hα0⟩

private lemma part1 (A B : SmallCat) (u : Functor A B) :
    ((PreservesTerminal u ∧ PreservesPullbacks u) ↔ (∀ b : B.Obj, CofilteredComma u b)) ∧
    ((∀ b : B.Obj, CofilteredComma u b) → PreservesMonos u) :=
  ⟨⟨fun ⟨ht, hp⟩ => finite_limits_to_cofiltered_comma u ht hp,
    fun hcof => ⟨cofiltered_preserves_terminal u hcof, cofiltered_preserves_pullbacks u hcof⟩⟩,
   cofiltered_preserves_monos u⟩

/-! ### Part 2: Weakly 1-Localic Sufficient Condition -/

private lemma part2 (A B : SmallCat) (hA : HasFiniteLimits A) (u : Functor A B)
    (hPres : PreservesFiniteLimits hA u) :
    (∀ b : B.Obj, CofilteredComma u b) ∧
    PreservesTerminal u ∧ PreservesPullbacks u ∧ PreservesMonos u := by
  have hcof : ∀ b : B.Obj, CofilteredComma u b := fun b =>
    ⟨⟨hA.term, (hPres.1 b).1⟩,
     fun a₁ a₂ α₁ α₂ =>
      let ⟨β, h1, h2⟩ := hPres.2.1 b a₁ a₂ α₁ α₂
      ⟨hA.prod a₁ a₂, β, hA.fst a₁ a₂, hA.snd a₁ a₂, h1, h2⟩,
     fun a₁ a₂ α₁ g₁ g₂ heq =>
      let ⟨β, hβ⟩ := hPres.2.2 b a₁ a₂ g₁ g₂ α₁ heq
      ⟨hA.eqObj g₁ g₂, β, hA.eqMor g₁ g₂, hA.eqCond g₁ g₂, hβ⟩⟩
  exact ⟨hcof,
    cofiltered_preserves_terminal u hcof,
    cofiltered_preserves_pullbacks u hcof,
    cofiltered_preserves_monos u hcof⟩

/-! ### Part 3: Simplicial Lift, Pullback-Preserving ⇒ Mono-Preserving, Bousfield Descent -/

private def constSimpPSh {A : SmallCat} (X : PSh A) : SimpPSh A where
  level _ := X
  smap _ := pshId X
  smap_id _ _ _ := rfl
  smap_comp _ _ _ _ := rfl

private def constSimpHom {A : SmallCat} {X Y : PSh A} (f : PShHom X Y) :
    SimpPShHom (constSimpPSh X) (constSimpPSh Y) where
  lvl _ := f
  comm _ _ _ := rfl

private lemma part3a (A B : SmallCat) (u : Functor A B) :
    ((PreservesSimpTerminal u ∧ PreservesSimpPullbacks u) ↔
      (∀ b : B.Obj, CofilteredComma u b)) ∧
    ((∀ b : B.Obj, CofilteredComma u b) → PreservesSimpMonos u) := by
  constructor
  · constructor
    · rintro ⟨hST, hSP⟩
      have hT : PreservesTerminal u := fun b => hST 0 b
      have hP : PreservesPullbacks u := fun X Y Z f k b =>
        hSP (constSimpPSh X) (constSimpPSh Y) (constSimpPSh Z)
          (constSimpHom f) (constSimpHom k) 0 b
      exact finite_limits_to_cofiltered_comma u hT hP
    · intro hcof
      exact ⟨fun _ b => cofiltered_preserves_terminal u hcof b,
             fun X Y Z f k n b => cofiltered_preserves_pullbacks u hcof
               (X.level n) (Y.level n) (Z.level n) (f.lvl n) (k.lvl n) b⟩
  · intro hcof X Y m hm n
    exact cofiltered_preserves_monos u hcof (X.level n) (Y.level n) (m.lvl n) (hm n)

private lemma part3b (C D : SmallCat) (F : Functor C D)
    (hPb : PreservesCatPullbacks F) : PreservesCatMonos F := by
  intro x y m hm
  have hsq : IsCatPullback (C.id x) (C.id x) m m := by
    refine ⟨rfl, fun {w} h₁ h₂ heq => ?_⟩
    have h12 : h₁ = h₂ := hm h₁ h₂ heq
    subst h12
    exact ⟨h₁, C.comp_id h₁, C.comp_id h₁, fun v hv _ => by rw [C.comp_id] at hv; exact hv⟩
  have hFsq := hPb (C.id x) (C.id x) m m hsq
  rw [F.map_id] at hFsq
  intro w f g hfg
  rcases hFsq.2 f g hfg with ⟨u, hu1, hu2, _⟩
  rw [D.comp_id] at hu1 hu2
  exact hu1.symm.trans hu2

private lemma bousfield_bijective_iff (M : BousfieldAdjunctionData)
    {x y : M.C.Obj} (f : M.C.Hom x y) (z : M.D.Obj) :
    IsBijective (fun h : M.D.Hom (M.L.obj y) z => M.D.comp (M.L.map f) h) ↔
    IsBijective (fun g : M.C.Hom y (M.R.obj z) => M.C.comp f g) := by
  constructor
  · rintro ⟨hInj, hSurj⟩
    constructor
    · intro g₁ g₂ hEq
      dsimp only at hEq
      have h1 : M.D.comp (M.L.map f) (M.adjFrom g₁) = M.D.comp (M.L.map f) (M.adjFrom g₂) := by
        have h2 := congrArg M.adjFrom hEq
        rw [← M.right_inv g₁, ← M.right_inv g₂] at h2
        rw [← M.nat_left, ← M.nat_left, M.left_inv, M.left_inv] at h2
        exact h2
      have h3 := hInj _ _ h1
      have h4 := congrArg M.adjTo h3
      rw [M.right_inv, M.right_inv] at h4
      exact h4
    · intro k
      rcases hSurj (M.adjFrom k) with ⟨h, hh⟩
      dsimp only at hh
      refine ⟨M.adjTo h, ?_⟩
      dsimp only
      rw [← M.nat_left, hh, M.right_inv]
  · rintro ⟨hInj, hSurj⟩
    constructor
    · intro h₁ h₂ hEq
      dsimp only at hEq
      have h1 : M.C.comp f (M.adjTo h₁) = M.C.comp f (M.adjTo h₂) := by
        rw [← M.nat_left, ← M.nat_left, hEq]
      have h2 := hInj _ _ h1
      have h3 := congrArg M.adjFrom h2
      rw [M.left_inv, M.left_inv] at h3
      exact h3
    · intro k
      rcases hSurj (M.adjTo k) with ⟨g, hg⟩
      dsimp only at hg
      refine ⟨M.adjFrom g, ?_⟩
      dsimp only
      have h1 : M.adjTo (M.D.comp (M.L.map f) (M.adjFrom g)) = M.adjTo k := by
        rw [M.nat_left, M.right_inv, hg]
      have h2 := congrArg M.adjFrom h1
      rw [M.left_inv, M.left_inv] at h2
      exact h2

private lemma part3c (M : BousfieldAdjunctionData) :
    ((∀ {x y : M.C.Obj} (f : M.C.Hom x y),
        IsLocalEquiv (@M.S₁) f → IsLocalEquiv (@M.S₂) (M.L.map f)) ↔
      (∀ {x y : M.C.Obj} (s : M.C.Hom x y),
        M.S₁ s → IsLocalEquiv (@M.S₂) (M.L.map s))) ∧
    ((∀ {x y : M.C.Obj} (s : M.C.Hom x y),
        M.S₁ s → IsLocalEquiv (@M.S₂) (M.L.map s)) ↔
      (∀ z : M.D.Obj, IsLocalObj (@M.S₂) z → IsLocalObj (@M.S₁) (M.R.obj z))) := by
  have h23 :
      (∀ {x y : M.C.Obj} (s : M.C.Hom x y), M.S₁ s → IsLocalEquiv (@M.S₂) (M.L.map s)) ↔
      (∀ z : M.D.Obj, IsLocalObj (@M.S₂) z → IsLocalObj (@M.S₁) (M.R.obj z)) := by
    constructor
    · intro h z hz x y s hs
      exact (bousfield_bijective_iff M s z).mp (h s hs z hz)
    · intro h x y s hs z hz
      exact (bousfield_bijective_iff M s z).mpr (h z hz s hs)
  refine ⟨⟨fun h x y s hs => h s (fun z hz => hz s hs), fun h x y f hf z hz => ?_⟩, h23⟩
  exact (bousfield_bijective_iff M f z).mpr (hf (M.R.obj z) (h23.mp h z hz))

/-! ### Part 4: Concrete Positive and Negative Benchmarks -/

private def walkArrowLimits : HasFiniteLimits walkArrowCat where
  term := true
  toTerm _ := ⟨Or.inr rfl⟩
  toTerm_uniq _ _ := rfl
  prod x y := x && y
  fst x y := ⟨by cases x <;> cases y <;> simp⟩
  snd x y := ⟨by cases x <;> cases y <;> simp⟩
  pair {w x y} f g := ⟨by
    rcases f with ⟨hf⟩; rcases g with ⟨hg⟩
    cases w <;> cases x <;> cases y <;> simp_all⟩
  pair_fst _ _ := rfl
  pair_snd _ _ := rfl
  pair_uniq _ := rfl
  eqObj {x _} _ _ := x
  eqMor {x _} _ _ := walkArrowCat.id x
  eqCond _ _ := rfl
  eqLift h _ := h
  eqLift_fac _ _ := rfl
  eqLift_uniq _ _ _ h := h

private lemma part4 :
    (∃ hW : HasFiniteLimits walkArrowCat,
      PreservesFiniteLimits hW walkArrowToTerm ∧
      PreservesSimpTerminal walkArrowToTerm ∧
      PreservesSimpPullbacks walkArrowToTerm ∧
      PreservesSimpMonos walkArrowToTerm) ∧
    (¬ CofilteredComma discTwoToTerm PUnit.unit ∧
      ¬ PreservesTerminal discTwoToTerm ∧
      ¬ PreservesSimpTerminal discTwoToTerm) := by
  have hPresW : PreservesFiniteLimits walkArrowLimits walkArrowToTerm :=
    ⟨fun _ => ⟨⟨PUnit.unit⟩, fun _ _ => rfl⟩,
     fun _ _ _ _ _ => ⟨PUnit.unit, rfl, rfl⟩,
     fun _ _ _ _ _ _ _ => ⟨PUnit.unit, rfl⟩⟩
  have hcofW : ∀ b : termCat.Obj, CofilteredComma walkArrowToTerm b :=
    (part2 walkArrowCat termCat walkArrowLimits walkArrowToTerm hPresW).1
  have hSimpW := part3a walkArrowCat termCat walkArrowToTerm
  have hNotCof : ¬ CofilteredComma discTwoToTerm PUnit.unit := by
    intro hcof
    rcases hcof.2.1 false true PUnit.unit PUnit.unit with ⟨a₃, _, g₁, g₂, _, _⟩
    have hft : false = true := g₁.down.symm.trans g₂.down
    exact Bool.noConfusion hft
  have hNotTerm : ¬ PreservesTerminal discTwoToTerm := by
    intro hT
    let toBool : (lanPSh discTwoToTerm (termPSh discTwoCat)).obj PUnit.unit → Bool :=
      Quot.lift (fun e => e.obj) (by
        intro e₁ e₂ h
        cases h with
        | step g _ _ => exact g.down.symm)
    have hEq := (hT PUnit.unit).2
      (Quot.mk (CoendRel discTwoToTerm (termPSh discTwoCat) PUnit.unit) ⟨false, PUnit.unit, PUnit.unit⟩)
      (Quot.mk (CoendRel discTwoToTerm (termPSh discTwoCat) PUnit.unit) ⟨true, PUnit.unit, PUnit.unit⟩)
    have hft : false = true := congrArg toBool hEq
    exact Bool.noConfusion hft
  have hNotSimpTerm : ¬ PreservesSimpTerminal discTwoToTerm := fun hST =>
    hNotTerm (fun b => hST 0 b)
  exact ⟨⟨walkArrowLimits, hPresW, (hSimpW.1.mpr hcofW).1, (hSimpW.1.mpr hcofW).2, hSimpW.2 hcofW⟩,
         ⟨hNotCof, hNotTerm, hNotSimpTerm⟩⟩

end OMA.S_mo_442238

/-! ### Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_442238.main :=
  ⟨OMA.S_mo_442238.part1,
   OMA.S_mo_442238.part2,
   ⟨OMA.S_mo_442238.part3a, OMA.S_mo_442238.part3b, OMA.S_mo_442238.part3c⟩,
   OMA.S_mo_442238.part4⟩
