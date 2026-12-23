import OMAStatements.S_mo_454496

namespace OMA.S_mo_454496

/-! ## Helpers -/

private lemma ssetHom_ext {X Y : SimplicialSet} {f g : SSetHom X Y}
    (h : ∀ n x, f.app n x = g.app n x) : f = g := by
  rcases f with ⟨af, _⟩; rcases g with ⟨ag, _⟩
  have ha : af = ag := funext fun n => funext (h n)
  subst ha; rfl

private lemma markedHom_ext {X Y : MarkedSSet} {f g : MarkedHom X Y}
    (h : ∀ n x, f.toSSetHom.app n x = g.toSSetHom.app n x) : f = g := by
  rcases f with ⟨tf, _⟩; rcases g with ⟨tg, _⟩
  have ht : tf = tg := ssetHom_ext h
  subst ht; rfl

private lemma ssetHom_comp_assoc {W X Y Z : SimplicialSet}
    (h : SSetHom Y Z) (g : SSetHom X Y) (f : SSetHom W X) :
    SSetHom.comp (SSetHom.comp h g) f = SSetHom.comp h (SSetHom.comp g f) :=
  ssetHom_ext fun _ _ => rfl

/-! ## Part A: Descent from `lurieX K B` to `altJoin K B` -/

private lemma partA1 (K B M : SimplicialSet) (kbar : SSetHom (lurieX K B) M) (g : SSetHom B M) :
    (∃ k : SSetHom (altJoin K B) M,
      (SSetHom.comp k (altJoinQuot K B) = kbar ∧ SSetHom.comp k (altJoinInr K B) = g) ∧
      ∀ k' : SSetHom (altJoin K B) M,
        (SSetHom.comp k' (altJoinQuot K B) = kbar ∧ SSetHom.comp k' (altJoinInr K B) = g) → k' = k) ↔
    SSetHom.comp kbar (sliceOneIncl K B) = SSetHom.comp g (sliceOneProjB K B) := by
  constructor
  · rintro ⟨k, ⟨hk1, hk2⟩, _⟩
    apply ssetHom_ext; intro n p
    have h1 := congrArg (fun φ : SSetHom (lurieX K B) M => φ.app n ((sliceOneIncl K B).app n p)) hk1
    have h2 := congrArg (fun φ : SSetHom B M => φ.app n ((sliceOneProjB K B).app n p)) hk2
    dsimp [SSetHom.comp, altJoinQuot, altJoinInr, ssetPushoutInl, ssetPushoutInr] at h1 h2 ⊢
    rw [← h1, ← h2]
    exact congrArg (k.app n) (Quot.sound (SSetPushoutRel.glue p))
  · intro hcomm
    let k : SSetHom (altJoin K B) M :=
      { app := fun n => Quot.lift
          (fun s => match s with | Sum.inl x => kbar.app n x | Sum.inr b => g.app n b)
          (fun s1 s2 hr => by
            cases hr with | glue a =>
            exact congrArg (fun φ : SSetHom _ M => φ.app n a) hcomm)
        natural := fun α q => by
          induction q using Quot.ind with | _ s =>
          cases s with
          | inl x => exact kbar.natural α x
          | inr b => exact g.natural α b }
    refine ⟨k, ⟨ssetHom_ext fun _ _ => rfl, ssetHom_ext fun _ _ => rfl⟩, fun k' ⟨hk1', hk2'⟩ => ?_⟩
    apply ssetHom_ext; intro n q
    induction q using Quot.ind with | _ s =>
    cases s with
    | inl x => exact congrArg (fun φ : SSetHom _ M => φ.app n x) hk1'
    | inr b => exact congrArg (fun φ : SSetHom _ M => φ.app n b) hk2'

private lemma partA2 (K B X₀ M : SimplicialSet)
    (j₀ : SSetHom X₀ (lurieX K B))
    (ι₁_tilde : SSetHom (ssetProd (ssetProd K (stdSimplex 1)) B) X₀)
    (hj₀ : SSetHom.comp j₀ ι₁_tilde = sliceOneIncl K B)
    (kbar₀ : SSetHom X₀ M)
    (g : SSetHom B M)
    (hk₀ : SSetHom.comp kbar₀ ι₁_tilde = SSetHom.comp g (sliceOneProjB K B))
    (kbar : SSetHom (lurieX K B) M)
    (hkbar : SSetHom.comp kbar j₀ = kbar₀) :
    ∃ k : SSetHom (altJoin K B) M,
      (SSetHom.comp k (altJoinQuot K B) = kbar ∧ SSetHom.comp k (altJoinInr K B) = g) ∧
      ∀ k' : SSetHom (altJoin K B) M,
        (SSetHom.comp k' (altJoinQuot K B) = kbar ∧ SSetHom.comp k' (altJoinInr K B) = g) → k' = k := by
  apply (partA1 K B M kbar g).mpr
  rw [← hj₀, ← ssetHom_comp_assoc, hkbar, hk₀]

private lemma partA3 :
    ∃ (K B M : SimplicialSet) (f : SSetHom (lurieX K B) M),
      ¬ ∃ k : SSetHom (altJoin K B) M, SSetHom.comp k (altJoinQuot K B) = f := by
  let K := stdSimplex 0
  let B := stdSimplex 0
  let M := stdSimplex 1
  let f : SSetHom (lurieX K B) M :=
    { app := fun n => Quot.lift
        (fun s => match s with
          | Sum.inl (_, t) => t
          | Sum.inr (((_, t), _), _) => t)
        (fun s1 s2 hr => by cases hr with | glue a => rfl)
      natural := fun α q => by
        induction q using Quot.ind with | _ s =>
        cases s with
        | inl p => rfl
        | inr p => rfl }
  refine ⟨K, B, M, f, ?_⟩
  rintro ⟨k, hk⟩
  let pt0 : K.obj 0 := ⟨fun _ => ⟨0, by decide⟩, fun _ => Nat.le_refl 0⟩
  let v0 : (stdSimplex 1).obj 0 := delta1Const ⟨0, by decide⟩ 0
  let v1 : (stdSimplex 1).obj 0 := delta1Const ⟨1, by decide⟩ 0
  have h1 : (altJoinQuot K B).app 0 ((sliceOneIncl K B).app 0 ((pt0, v0), pt0)) =
      (altJoinInr K B).app 0 pt0 :=
    Quot.sound (SSetPushoutRel.glue (f := sliceOneIncl K B) (g := sliceOneProjB K B) ((pt0, v0), pt0))
  have h2 : (altJoinQuot K B).app 0 ((sliceOneIncl K B).app 0 ((pt0, v1), pt0)) =
      (altJoinInr K B).app 0 pt0 :=
    Quot.sound (SSetPushoutRel.glue (f := sliceOneIncl K B) (g := sliceOneProjB K B) ((pt0, v1), pt0))
  have heq : f.app 0 ((sliceOneIncl K B).app 0 ((pt0, v0), pt0)) =
      f.app 0 ((sliceOneIncl K B).app 0 ((pt0, v1), pt0)) := by
    have ha := congrArg (fun φ : SSetHom _ M => φ.app 0 ((sliceOneIncl K B).app 0 ((pt0, v0), pt0))) hk
    have hb := congrArg (fun φ : SSetHom _ M => φ.app 0 ((sliceOneIncl K B).app 0 ((pt0, v1), pt0))) hk
    dsimp [SSetHom.comp] at ha hb
    rw [← ha, ← hb, h1, h2]
  have hv : (v0.toFun ⟨0, by decide⟩).val = (v1.toFun ⟨0, by decide⟩).val :=
    congrArg (fun α : SimplexHom 0 1 => (α.toFun ⟨0, by decide⟩).val) heq
  cases hv

/-! ## Part B: Marked Pushout-Join Stability -/

private def stdSimplexMap {m n : Nat} (f : SimplexHom m n) :
    SSetHom (stdSimplex m) (stdSimplex n) where
  app := fun _ α => SimplexHom.comp f α
  natural := fun _ _ => rfl

/-- Right-slice mapping space `Hom_R(D, E)` with `n`-simplices `Δⁿ♭ ⋆ D → E`. -/
private def homRight (D E : MarkedSSet) : MarkedSSet where
  toSSet :=
    { obj := fun n => MarkedHom (markedJoin (MarkedSSet.flat (stdSimplex n)) D) E
      map := fun f φ => MarkedHom.comp φ (markedJoinMap (MarkedHom.flatMap (stdSimplexMap f)) (MarkedHom.id D))
      map_id := fun φ => markedHom_ext fun _ s => by
        cases s with
        | left α => exact congrArg (φ.toSSetHom.app _) (congrArg JoinSimplex.left (by cases α; rfl))
        | right d => rfl
        | mid p q h α d => exact congrArg (φ.toSSetHom.app _) (congrArg (fun u => JoinSimplex.mid p q h u d) (by cases α; rfl))
      map_comp := fun f g φ => markedHom_ext fun _ s => by
        cases s with
        | left α => rfl
        | right d => rfl
        | mid p q h α d => rfl }
  isMarked := fun φ => E.isMarked (φ.toSSetHom.app 1 (.left (SimplexHom.id 1)))
  marked_deg := fun φ => by
    have hdeg : (stdSimplex 0).map deg0Hom (SimplexHom.id 0) = SimplexHom.comp deg0Hom (SimplexHom.id 1) := rfl
    exact φ.map_marked (show (markedJoin (MarkedSSet.flat (stdSimplex 0)) D).isMarked
      (JoinSimplex.left (SimplexHom.comp deg0Hom (SimplexHom.id 1))) from ⟨SimplexHom.id 0, hdeg⟩)

/-- Left-slice mapping space `Hom_L(A, E)` with `n`-simplices `A ⋆ Δⁿ♭ → E`. -/
private def homLeft (A E : MarkedSSet) : MarkedSSet where
  toSSet :=
    { obj := fun n => MarkedHom (markedJoin A (MarkedSSet.flat (stdSimplex n))) E
      map := fun f φ => MarkedHom.comp φ (markedJoinMap (MarkedHom.id A) (MarkedHom.flatMap (stdSimplexMap f)))
      map_id := fun φ => markedHom_ext fun _ s => by
        cases s with
        | left a => rfl
        | right α => exact congrArg (φ.toSSetHom.app _) (congrArg JoinSimplex.right (by cases α; rfl))
        | mid p q h a α => exact congrArg (φ.toSSetHom.app _) (congrArg (fun u => JoinSimplex.mid p q h a u) (by cases α; rfl))
      map_comp := fun f g φ => markedHom_ext fun _ s => by
        cases s with
        | left a => rfl
        | right α => rfl
        | mid p q h a α => rfl }
  isMarked := fun φ => E.isMarked (φ.toSSetHom.app 1 (.right (SimplexHom.id 1)))
  marked_deg := fun φ => by
    have hdeg : (stdSimplex 0).map deg0Hom (SimplexHom.id 0) = SimplexHom.comp deg0Hom (SimplexHom.id 1) := rfl
    exact φ.map_marked (show (markedJoin A (MarkedSSet.flat (stdSimplex 0))).isMarked
      (JoinSimplex.right (SimplexHom.comp deg0Hom (SimplexHom.id 1))) from ⟨SimplexHom.id 0, hdeg⟩)


abbrev SliceOverObj (D E : MarkedSSet) (uD : MarkedHom D E) (n : Nat) :=
  { φ : MarkedHom (markedJoin (MarkedSSet.flat (stdSimplex n)) D) E //
    ∀ m (d : D.toSSet.obj m), φ.toSSetHom.app m (.right d) = uD.toSSetHom.app m d }

/-- Sub-object of `homRight D E` whose restriction to `D` equals `uD`. -/
def sliceOver (D E : MarkedSSet) (uD : MarkedHom D E) : MarkedSSet where
  toSSet := {
    obj := SliceOverObj D E uD
    map := fun f φ => ⟨(homRight D E).toSSet.map f φ.val, fun m d => φ.property m d⟩
    map_id := fun x => Subtype.ext ((homRight D E).toSSet.map_id x.val)
    map_comp := fun f g x => Subtype.ext ((homRight D E).toSSet.map_comp f g x.val)
  }
  isMarked := fun φ => (homRight D E).isMarked φ.val
  marked_deg := fun v => (homRight D E).marked_deg v.val

abbrev SliceUnderObj (B E : MarkedSSet) (uB : MarkedHom B E) (n : Nat) :=
  { φ : MarkedHom (markedJoin B (MarkedSSet.flat (stdSimplex n))) E //
    ∀ m (b : B.toSSet.obj m), φ.toSSetHom.app m (.left b) = uB.toSSetHom.app m b }

/-- Sub-object of `homLeft B E` whose restriction to `B` equals `uB`. -/
def sliceUnder (B E : MarkedSSet) (uB : MarkedHom B E) : MarkedSSet where
  toSSet := {
    obj := SliceUnderObj B E uB
    map := fun f φ => ⟨(homLeft B E).toSSet.map f φ.val, fun m b => φ.property m b⟩
    map_id := fun x => Subtype.ext ((homLeft B E).toSSet.map_id x.val)
    map_comp := fun f g x => Subtype.ext ((homLeft B E).toSSet.map_comp f g x.val)
  }
  isMarked := fun φ => (homLeft B E).isMarked φ.val
  marked_deg := fun v => (homLeft B E).marked_deg v.val

abbrev PullbackSliceRightObj {C D E S : MarkedSSet} (j : MarkedHom C D) (p : MarkedHom E S)
    (uD : MarkedHom D E) (n : Nat) :=
  { pair : SliceOverObj C E (MarkedHom.comp uD j) n ×
           SliceOverObj D S (MarkedHom.comp p uD) n //
    MarkedHom.comp p pair.1.val =
      MarkedHom.comp pair.2.val (markedJoinMap (MarkedHom.id (MarkedSSet.flat (stdSimplex n))) j) }

/-- Pullback of `sliceOver C E (uD ∘ j)` and `sliceOver D S (p ∘ uD)` over `sliceOver C S (p ∘ uD ∘ j)`. -/
def pullbackSliceRight {C D E S : MarkedSSet} (j : MarkedHom C D) (p : MarkedHom E S)
    (uD : MarkedHom D E) : MarkedSSet where
  toSSet := {
    obj := PullbackSliceRightObj j p uD
    map := fun f x =>
      ⟨((sliceOver C E (MarkedHom.comp uD j)).toSSet.map f x.val.1,
        (sliceOver D S (MarkedHom.comp p uD)).toSSet.map f x.val.2), by
        apply markedHom_ext; intro m s
        have hcomm := congrArg (fun φ => φ.toSSetHom.app m
          ((ssetJoinMap (stdSimplexMap f) (SSetHom.id C.toSSet)).app m s)) x.property
        cases s <;> exact hcomm⟩
    map_id := fun x => Subtype.ext (Prod.ext
      ((sliceOver C E (MarkedHom.comp uD j)).toSSet.map_id x.val.1)
      ((sliceOver D S (MarkedHom.comp p uD)).toSSet.map_id x.val.2))
    map_comp := fun f g x => Subtype.ext (Prod.ext
      ((sliceOver C E (MarkedHom.comp uD j)).toSSet.map_comp f g x.val.1)
      ((sliceOver D S (MarkedHom.comp p uD)).toSSet.map_comp f g x.val.2))
  }
  isMarked := fun x =>
    (sliceOver C E (MarkedHom.comp uD j)).isMarked x.val.1 ∧
    (sliceOver D S (MarkedHom.comp p uD)).isMarked x.val.2
  marked_deg := fun v =>
    ⟨(sliceOver C E (MarkedHom.comp uD j)).marked_deg v.val.1,
     (sliceOver D S (MarkedHom.comp p uD)).marked_deg v.val.2⟩

/-- Canonical map `sliceOver D E uD → pullbackSliceRight j p uD`. -/
def pullbackSliceRightMap {C D E S : MarkedSSet} (j : MarkedHom C D) (p : MarkedHom E S)
    (uD : MarkedHom D E) :
    MarkedHom (sliceOver D E uD) (pullbackSliceRight j p uD) where
  toSSetHom := {
    app := fun n φ =>
      ⟨(⟨MarkedHom.comp φ.val (markedJoinMap (MarkedHom.id (MarkedSSet.flat (stdSimplex n))) j),
          fun m c => φ.property m (j.toSSetHom.app m c)⟩,
        ⟨MarkedHom.comp p φ.val, fun m d => congrArg (p.toSSetHom.app m) (φ.property m d)⟩), by
        apply markedHom_ext; intro m s; rfl⟩
    natural := fun f φ => by
      apply Subtype.ext; apply Prod.ext
      · apply Subtype.ext; apply markedHom_ext; intro m s
        cases s <;> rfl
      · apply Subtype.ext; apply markedHom_ext; intro m s
        rfl
  }
  map_marked := fun {φ} hφ => ⟨hφ, p.map_marked hφ⟩

abbrev PullbackSliceLeftObj {A B E S : MarkedSSet} (i : MarkedHom A B) (p : MarkedHom E S)
    (uB : MarkedHom B E) (n : Nat) :=
  { pair : SliceUnderObj A E (MarkedHom.comp uB i) n ×
           SliceUnderObj B S (MarkedHom.comp p uB) n //
    MarkedHom.comp p pair.1.val =
      MarkedHom.comp pair.2.val (markedJoinMap i (MarkedHom.id (MarkedSSet.flat (stdSimplex n)))) }

/-- Pullback of `sliceUnder A E (uB ∘ i)` and `sliceUnder B S (p ∘ uB)` over `sliceUnder A S (p ∘ uB ∘ i)`. -/
def pullbackSliceLeft {A B E S : MarkedSSet} (i : MarkedHom A B) (p : MarkedHom E S)
    (uB : MarkedHom B E) : MarkedSSet where
  toSSet := {
    obj := PullbackSliceLeftObj i p uB
    map := fun f x =>
      ⟨((sliceUnder A E (MarkedHom.comp uB i)).toSSet.map f x.val.1,
        (sliceUnder B S (MarkedHom.comp p uB)).toSSet.map f x.val.2), by
        apply markedHom_ext; intro m s
        have hcomm := congrArg (fun φ => φ.toSSetHom.app m
          ((ssetJoinMap (SSetHom.id A.toSSet) (stdSimplexMap f)).app m s)) x.property
        cases s <;> exact hcomm⟩
    map_id := fun x => Subtype.ext (Prod.ext
      ((sliceUnder A E (MarkedHom.comp uB i)).toSSet.map_id x.val.1)
      ((sliceUnder B S (MarkedHom.comp p uB)).toSSet.map_id x.val.2))
    map_comp := fun f g x => Subtype.ext (Prod.ext
      ((sliceUnder A E (MarkedHom.comp uB i)).toSSet.map_comp f g x.val.1)
      ((sliceUnder B S (MarkedHom.comp p uB)).toSSet.map_comp f g x.val.2))
  }
  isMarked := fun x =>
    (sliceUnder A E (MarkedHom.comp uB i)).isMarked x.val.1 ∧
    (sliceUnder B S (MarkedHom.comp p uB)).isMarked x.val.2
  marked_deg := fun v =>
    ⟨(sliceUnder A E (MarkedHom.comp uB i)).marked_deg v.val.1,
     (sliceUnder B S (MarkedHom.comp p uB)).marked_deg v.val.2⟩

/-- Canonical map `sliceUnder B E uB → pullbackSliceLeft i p uB`. -/
def pullbackSliceLeftMap {A B E S : MarkedSSet} (i : MarkedHom A B) (p : MarkedHom E S)
    (uB : MarkedHom B E) :
    MarkedHom (sliceUnder B E uB) (pullbackSliceLeft i p uB) where
  toSSetHom := {
    app := fun n φ =>
      ⟨(⟨MarkedHom.comp φ.val (markedJoinMap i (MarkedHom.id (MarkedSSet.flat (stdSimplex n)))),
          fun m a => φ.property m (i.toSSetHom.app m a)⟩,
        ⟨MarkedHom.comp p φ.val, fun m b => congrArg (p.toSSetHom.app m) (φ.property m b)⟩), by
        apply markedHom_ext; intro m s; rfl⟩
    natural := fun f φ => by
      apply Subtype.ext; apply Prod.ext
      · apply Subtype.ext; apply markedHom_ext; intro m s
        cases s <;> rfl
      · apply Subtype.ext; apply markedHom_ext; intro m s
        rfl
  }
  map_marked := fun {φ} hφ => ⟨hφ, p.map_marked hφ⟩

/-- Evaluation map `Δⁿ♭ → X` corresponding to an `n`-simplex `x ∈ X_n`. -/
def simplexEval {X : MarkedSSet} {n : Nat} (x : X.toSSet.obj n) :
    MarkedHom (MarkedSSet.flat (stdSimplex n)) X where
  toSSetHom := {
    app := fun _ f => X.toSSet.map f x
    natural := fun g f => X.toSSet.map_comp g f x
  }
  map_marked := fun {e} he => by
    obtain ⟨v, hv⟩ := he
    rw [← hv]
    have h : X.toSSet.map (SimplexHom.comp v deg0Hom) x = X.toSSet.map deg0Hom (X.toSSet.map v x) :=
      X.toSSet.map_comp deg0Hom v x
    change X.isMarked (X.toSSet.map (SimplexHom.comp v deg0Hom) x)
    rw [h]
    exact X.marked_deg (X.toSSet.map v x)

/-- Uncurrying `h' : X → sliceOver D E uD` into `X ⋆ D → E`. -/
def uncurrySliceOver {X D E : MarkedSSet} {uD : MarkedHom D E}
    (h' : MarkedHom X (sliceOver D E uD)) : MarkedHom (markedJoin X D) E where
  toSSetHom := {
    app := fun n s =>
      match s with
      | .left x => (h'.toSSetHom.app n x).val.toSSetHom.app n (.left (SimplexHom.id n))
      | .right d => uD.toSSetHom.app n d
      | .mid p q hlen x d =>
        (h'.toSSetHom.app p x).val.toSSetHom.app n (.mid p q hlen (SimplexHom.id p) d)
    natural := fun {m n} f s => by
      cases s with
      | left x =>
        change (h'.toSSetHom.app m (X.toSSet.map f x)).val.toSSetHom.app m (.left (SimplexHom.id m)) =
          E.toSSet.map f ((h'.toSSetHom.app n x).val.toSSetHom.app n (.left (SimplexHom.id n)))
        rw [h'.toSSetHom.natural f x]
        exact (h'.toSSetHom.app n x).val.toSSetHom.natural f (.left (SimplexHom.id n))
      | right d =>
        exact uD.toSSetHom.natural f d
      | mid p q hlen x d =>
        have hnat := (h'.toSSetHom.app p x).val.toSSetHom.natural f
          (.mid p q hlen (SimplexHom.id p) d)
        dsimp only [markedJoin, ssetJoin, joinMap] at hnat ⊢
        by_cases h0 : (computeCut f (p + 1)).val = 0
        · simp only [dif_pos h0] at hnat ⊢
          rw [← (h'.toSSetHom.app p x).property m _]
          exact hnat
        · by_cases hm : (computeCut f (p + 1)).val = m + 1
          · simp only [dif_neg h0, dif_pos hm] at hnat ⊢
            rw [h'.toSSetHom.natural _ x]
            exact hnat
          · simp only [dif_neg h0, dif_neg hm] at hnat ⊢
            rw [h'.toSSetHom.natural _ x]
            exact hnat
  }
  map_marked := fun {e} he => by
    cases e with
    | left x => exact h'.map_marked he
    | right d => exact uD.map_marked he
    | mid p q hlen x d => exact False.elim he

/-- Currying `u : X ⋆ D → E` (with `u|_D = uD`) into `X → sliceOver D E uD`. -/
def currySliceOver {X D E : MarkedSSet} {uD : MarkedHom D E}
    (u : MarkedHom (markedJoin X D) E)
    (huD : ∀ m (d : D.toSSet.obj m), u.toSSetHom.app m (.right d) = uD.toSSetHom.app m d) :
    MarkedHom X (sliceOver D E uD) where
  toSSetHom := {
    app := fun n x =>
      ⟨MarkedHom.comp u (markedJoinMap (simplexEval x) (MarkedHom.id D)), fun m d => huD m d⟩
    natural := fun f x => by
      apply Subtype.ext; apply markedHom_ext; intro m s
      cases s with
      | left a =>
        exact congrArg (fun z => u.toSSetHom.app m (.left z)) (X.toSSet.map_comp a f x).symm
      | right d => rfl
      | mid p q hlen a d =>
        exact congrArg (fun z => u.toSSetHom.app m (.mid p q hlen z d)) (X.toSSet.map_comp a f x).symm
  }
  map_marked := fun {x} hx => by
    change E.isMarked (u.toSSetHom.app 1 (.left (X.toSSet.map (SimplexHom.id 1) x)))
    rw [X.toSSet.map_id]
    exact u.map_marked hx

/-- Uncurrying `h' : Y → sliceUnder B E uB` into `B ⋆ Y → E`. -/
def uncurrySliceUnder {B Y E : MarkedSSet} {uB : MarkedHom B E}
    (h' : MarkedHom Y (sliceUnder B E uB)) : MarkedHom (markedJoin B Y) E where
  toSSetHom := {
    app := fun n s =>
      match s with
      | .left b => uB.toSSetHom.app n b
      | .right y => (h'.toSSetHom.app n y).val.toSSetHom.app n (.right (SimplexHom.id n))
      | .mid p q hlen b y =>
        (h'.toSSetHom.app q y).val.toSSetHom.app n (.mid p q hlen b (SimplexHom.id q))
    natural := fun {m n} f s => by
      cases s with
      | left b => exact uB.toSSetHom.natural f b
      | right y =>
        change (h'.toSSetHom.app m (Y.toSSet.map f y)).val.toSSetHom.app m (.right (SimplexHom.id m)) =
          E.toSSet.map f ((h'.toSSetHom.app n y).val.toSSetHom.app n (.right (SimplexHom.id n)))
        rw [h'.toSSetHom.natural f y]
        exact (h'.toSSetHom.app n y).val.toSSetHom.natural f (.right (SimplexHom.id n))
      | mid p q hlen b y =>
        have hnat := (h'.toSSetHom.app q y).val.toSSetHom.natural f
          (.mid p q hlen b (SimplexHom.id q))
        dsimp only [markedJoin, ssetJoin, joinMap] at hnat ⊢
        by_cases h0 : (computeCut f (p + 1)).val = 0
        · simp only [dif_pos h0] at hnat ⊢
          rw [h'.toSSetHom.natural _ y]
          exact hnat
        · by_cases hm : (computeCut f (p + 1)).val = m + 1
          · simp only [dif_neg h0, dif_pos hm] at hnat ⊢
            rw [← (h'.toSSetHom.app q y).property m _]
            exact hnat
          · simp only [dif_neg h0, dif_neg hm] at hnat ⊢
            rw [h'.toSSetHom.natural _ y]
            exact hnat
  }
  map_marked := fun {e} he => by
    cases e with
    | left b => exact uB.map_marked he
    | right y => exact h'.map_marked he
    | mid p q hlen b y => exact False.elim he

/-- Currying `u : B ⋆ Y → E` (with `u|_B = uB`) into `Y → sliceUnder B E uB`. -/
def currySliceUnder {B Y E : MarkedSSet} {uB : MarkedHom B E}
    (u : MarkedHom (markedJoin B Y) E)
    (huB : ∀ m (b : B.toSSet.obj m), u.toSSetHom.app m (.left b) = uB.toSSetHom.app m b) :
    MarkedHom Y (sliceUnder B E uB) where
  toSSetHom := {
    app := fun n y =>
      ⟨MarkedHom.comp u (markedJoinMap (MarkedHom.id B) (simplexEval y)), fun m b => huB m b⟩
    natural := fun f y => by
      apply Subtype.ext; apply markedHom_ext; intro m s
      cases s with
      | left b => rfl
      | right a =>
        exact congrArg (fun z => u.toSSetHom.app m (.right z)) (Y.toSSet.map_comp a f y).symm
      | mid p q hlen b a =>
        exact congrArg (fun z => u.toSSetHom.app m (.mid p q hlen b z)) (Y.toSSet.map_comp a f y).symm
  }
  map_marked := fun {y} hy => by
    change E.isMarked (u.toSSetHom.app 1 (.right (Y.toSSet.map (SimplexHom.id 1) y)))
    rw [Y.toSSet.map_id]
    exact u.map_marked hy

def markedJoinInl (X Y : MarkedSSet) : MarkedHom X (markedJoin X Y) where
  toSSetHom := {
    app := fun _ x => .left x
    natural := fun _ _ => rfl
  }
  map_marked := fun h => h

def markedJoinInr (X Y : MarkedSSet) : MarkedHom Y (markedJoin X Y) where
  toSSetHom := {
    app := fun _ y => .right y
    natural := fun _ _ => rfl
  }
  map_marked := fun h => h

def markedPushoutInl {A B C : MarkedSSet} (f : MarkedHom A B) (g : MarkedHom A C) :
    MarkedHom B (markedPushout f g) where
  toSSetHom := ssetPushoutInl f.toSSetHom g.toSSetHom
  map_marked := fun {b} hb => Or.inl ⟨b, hb, rfl⟩

def markedPushoutInr {A B C : MarkedSSet} (f : MarkedHom A B) (g : MarkedHom A C) :
    MarkedHom C (markedPushout f g) where
  toSSetHom := ssetPushoutInr f.toSSetHom g.toSSetHom
  map_marked := fun {c} hc => Or.inr ⟨c, hc, rfl⟩

/-- Lifting adjunction on the right: `MarkedHasLLP i (pullbackSliceRightMap j p uD)` implies
solving any lifting problem `(u, v)` for `(pushoutJoin i j, p)` with `u|_D = uD`. -/
lemma llp_pushoutJoin_of_right {A B C D E S : MarkedSSet}
    (i : MarkedHom A B) (j : MarkedHom C D) (p : MarkedHom E S)
    (u : MarkedHom (markedPushout (markedJoinMap (MarkedHom.id A) j) (markedJoinMap i (MarkedHom.id C))) E)
    (v : MarkedHom (markedJoin B D) S)
    (hcomm : MarkedHom.comp p u = MarkedHom.comp v (pushoutJoin i j))
    (hllp : MarkedHasLLP i (pullbackSliceRightMap j p
      (MarkedHom.comp (MarkedHom.comp u (markedPushoutInl (markedJoinMap (MarkedHom.id A) j) (markedJoinMap i (MarkedHom.id C)))) (markedJoinInr A D)))) :
    ∃ h : MarkedHom (markedJoin B D) E,
      MarkedHom.comp h (pushoutJoin i j) = u ∧ MarkedHom.comp p h = v := by
  let uAD : MarkedHom (markedJoin A D) E :=
    MarkedHom.comp u (markedPushoutInl (markedJoinMap (MarkedHom.id A) j) (markedJoinMap i (MarkedHom.id C)))
  let uBC : MarkedHom (markedJoin B C) E :=
    MarkedHom.comp u (markedPushoutInr (markedJoinMap (MarkedHom.id A) j) (markedJoinMap i (MarkedHom.id C)))
  let uD : MarkedHom D E := MarkedHom.comp uAD (markedJoinInr A D)
  have huD_AD : ∀ m (d : D.toSSet.obj m), uAD.toSSetHom.app m (.right d) = uD.toSSetHom.app m d := fun _ _ => rfl
  have huD_BC : ∀ m (c : C.toSSet.obj m), uBC.toSSetHom.app m (.right c) = uD.toSSetHom.app m (j.toSSetHom.app m c) := fun m c => by
    change u.toSSetHom.app m (Quot.mk _ (Sum.inr (.right c))) = u.toSSetHom.app m (Quot.mk _ (Sum.inl (.right (j.toSSetHom.app m c))))
    exact (congrArg (u.toSSetHom.app m) (Quot.sound (SSetPushoutRel.glue
      (f := (markedJoinMap (MarkedHom.id A) j).toSSetHom)
      (g := (markedJoinMap i (MarkedHom.id C)).toSSetHom) (.right c)))).symm
  have hvD : ∀ m (d : D.toSSet.obj m), v.toSSetHom.app m (.right d) = p.toSSetHom.app m (uD.toSSetHom.app m d) := fun m d => by
    have h := congrArg (fun φ => φ.toSSetHom.app m (Quot.mk _ (Sum.inl (.right d)))) hcomm
    exact h.symm
  let u' : MarkedHom A (sliceOver D E uD) := currySliceOver uAD huD_AD
  let v' : MarkedHom B (pullbackSliceRight j p uD) := {
    toSSetHom := {
      app := fun n b =>
        ⟨((currySliceOver uBC huD_BC).toSSetHom.app n b, (currySliceOver v hvD).toSSetHom.app n b), by
          apply markedHom_ext; intro m s
          have h := congrArg (fun φ => φ.toSSetHom.app m (Quot.mk _ (Sum.inr
            ((markedJoinMap (simplexEval b) (MarkedHom.id C)).toSSetHom.app m s)))) hcomm
          cases s <;> exact h⟩
      natural := fun f b => by
        apply Subtype.ext; apply Prod.ext
        · exact (currySliceOver uBC huD_BC).toSSetHom.natural f b
        · exact (currySliceOver v hvD).toSSetHom.natural f b
    }
    map_marked := fun {b} hb =>
      ⟨(currySliceOver uBC huD_BC).map_marked hb, (currySliceOver v hvD).map_marked hb⟩
  }
  have hcomm' : MarkedHom.comp (pullbackSliceRightMap j p uD) u' = MarkedHom.comp v' i := by
    apply markedHom_ext; intro n a
    apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext; apply markedHom_ext; intro m s
      have h := congrArg (u.toSSetHom.app m) (Quot.sound (SSetPushoutRel.glue
        (f := (markedJoinMap (MarkedHom.id A) j).toSSetHom)
        (g := (markedJoinMap i (MarkedHom.id C)).toSSetHom)
        ((markedJoinMap (simplexEval a) (MarkedHom.id C)).toSSetHom.app m s)))
      cases s with
      | left x =>
        change u.toSSetHom.app m (Quot.mk _ (Sum.inl (.left (A.toSSet.map x a)))) =
          u.toSSetHom.app m (Quot.mk _ (Sum.inr (.left (B.toSSet.map x (i.toSSetHom.app n a)))))
        rw [← i.toSSetHom.natural x a]; exact h
      | right c => exact h
      | mid p' q' hlen x c =>
        change u.toSSetHom.app m (Quot.mk _ (Sum.inl (.mid p' q' hlen (A.toSSet.map x a) (j.toSSetHom.app q' c)))) =
          u.toSSetHom.app m (Quot.mk _ (Sum.inr (.mid p' q' hlen (B.toSSet.map x (i.toSSetHom.app n a)) c)))
        rw [← i.toSSetHom.natural x a]; exact h
    · apply Subtype.ext; apply markedHom_ext; intro m s
      have h := congrArg (fun φ => φ.toSSetHom.app m (Quot.mk _ (Sum.inl
        ((markedJoinMap (simplexEval a) (MarkedHom.id D)).toSSetHom.app m s)))) hcomm
      cases s with
      | left x =>
        change p.toSSetHom.app m (uAD.toSSetHom.app m (.left (A.toSSet.map x a))) =
          v.toSSetHom.app m (.left (B.toSSet.map x (i.toSSetHom.app n a)))
        rw [← i.toSSetHom.natural x a]; exact h
      | right d => exact h
      | mid p' q' hlen x d =>
        change p.toSSetHom.app m (uAD.toSSetHom.app m (.mid p' q' hlen (A.toSSet.map x a) d)) =
          v.toSSetHom.app m (.mid p' q' hlen (B.toSSet.map x (i.toSSetHom.app n a)) d)
        rw [← i.toSSetHom.natural x a]; exact h
  obtain ⟨h', hh'1, hh'2⟩ := hllp u' v' hcomm'
  refine ⟨uncurrySliceOver h', ?_, ?_⟩
  · apply markedHom_ext; intro n q
    refine Quot.inductionOn q (fun s => ?_)
    cases s with
    | inl x =>
      cases x with
      | left a =>
        have h1 := congrArg (fun φ => (φ.toSSetHom.app n a).val.toSSetHom.app n (.left (SimplexHom.id n))) hh'1
        change (h'.toSSetHom.app n (i.toSSetHom.app n a)).val.toSSetHom.app n (.left (SimplexHom.id n)) = uAD.toSSetHom.app n (.left a)
        exact h1.trans (congrArg (fun z => uAD.toSSetHom.app n (.left z)) (A.toSSet.map_id a))
      | right d => rfl
      | mid p' q' hlen a d =>
        have h1 := congrArg (fun φ => (φ.toSSetHom.app p' a).val.toSSetHom.app n (.mid p' q' hlen (SimplexHom.id p') d)) hh'1
        change (h'.toSSetHom.app p' (i.toSSetHom.app p' a)).val.toSSetHom.app n (.mid p' q' hlen (SimplexHom.id p') d) =
          uAD.toSSetHom.app n (.mid p' q' hlen a d)
        exact h1.trans (congrArg (fun z => uAD.toSSetHom.app n (.mid p' q' hlen z d)) (A.toSSet.map_id a))
    | inr y =>
      cases y with
      | left b =>
        have h2 := congrArg (fun φ => (φ.toSSetHom.app n b).val.1.val.toSSetHom.app n (.left (SimplexHom.id n))) hh'2
        change (h'.toSSetHom.app n b).val.toSSetHom.app n (.left (SimplexHom.id n)) = uBC.toSSetHom.app n (.left b)
        exact h2.trans (congrArg (fun z => uBC.toSSetHom.app n (.left z)) (B.toSSet.map_id b))
      | right c => exact (huD_BC n c).symm
      | mid p' q' hlen b c =>
        have h2 := congrArg (fun φ => (φ.toSSetHom.app p' b).val.1.val.toSSetHom.app n (.mid p' q' hlen (SimplexHom.id p') c)) hh'2
        change (h'.toSSetHom.app p' b).val.toSSetHom.app n (.mid p' q' hlen (SimplexHom.id p') (j.toSSetHom.app q' c)) =
          uBC.toSSetHom.app n (.mid p' q' hlen b c)
        exact h2.trans (congrArg (fun z => uBC.toSSetHom.app n (.mid p' q' hlen z c)) (B.toSSet.map_id b))
  · apply markedHom_ext; intro n s
    cases s with
    | left b =>
      have h2 := congrArg (fun φ => (φ.toSSetHom.app n b).val.2.val.toSSetHom.app n (.left (SimplexHom.id n))) hh'2
      change p.toSSetHom.app n ((h'.toSSetHom.app n b).val.toSSetHom.app n (.left (SimplexHom.id n))) = v.toSSetHom.app n (.left b)
      exact h2.trans (congrArg (fun z => v.toSSetHom.app n (.left z)) (B.toSSet.map_id b))
    | right d => exact (hvD n d).symm
    | mid p' q' hlen b d =>
      have h2 := congrArg (fun φ => (φ.toSSetHom.app p' b).val.2.val.toSSetHom.app n (.mid p' q' hlen (SimplexHom.id p') d)) hh'2
      change p.toSSetHom.app n ((h'.toSSetHom.app p' b).val.toSSetHom.app n (.mid p' q' hlen (SimplexHom.id p') d)) =
        v.toSSetHom.app n (.mid p' q' hlen b d)
      exact h2.trans (congrArg (fun z => v.toSSetHom.app n (.mid p' q' hlen z d)) (B.toSSet.map_id b))

/-- Converse direction on the right: `MarkedHasLLP (pushoutJoin k j) p` implies
`MarkedHasLLP k (pullbackSliceRightMap j p uD)`. -/
lemma llp_right_of_pushoutJoin {X Y C D E S : MarkedSSet}
    (k : MarkedHom X Y) (j : MarkedHom C D) (p : MarkedHom E S) (uD : MarkedHom D E)
    (hllp : MarkedHasLLP (pushoutJoin k j) p) :
    MarkedHasLLP k (pullbackSliceRightMap j p uD) := by
  intro u' v' hcomm'
  let uXD : MarkedHom (markedJoin X D) E := uncurrySliceOver u'
  let v1' : MarkedHom Y (sliceOver C E (MarkedHom.comp uD j)) := {
    toSSetHom := {
      app := fun n y => (v'.toSSetHom.app n y).val.1
      natural := fun f y => congrArg (fun z => z.val.1) (v'.toSSetHom.natural f y)
    }
    map_marked := fun {y} hy => (v'.map_marked hy).1
  }
  let v2' : MarkedHom Y (sliceOver D S (MarkedHom.comp p uD)) := {
    toSSetHom := {
      app := fun n y => (v'.toSSetHom.app n y).val.2
      natural := fun f y => congrArg (fun z => z.val.2) (v'.toSSetHom.natural f y)
    }
    map_marked := fun {y} hy => (v'.map_marked hy).2
  }
  let uYC : MarkedHom (markedJoin Y C) E := uncurrySliceOver v1'
  let vYD : MarkedHom (markedJoin Y D) S := uncurrySliceOver v2'
  have hglue : MarkedHom.comp uXD (markedJoinMap (MarkedHom.id X) j) =
      MarkedHom.comp uYC (markedJoinMap k (MarkedHom.id C)) := by
    apply markedHom_ext; intro n s
    cases s with
    | left x =>
      exact congrArg (fun φ => (φ.toSSetHom.app n x).val.1.val.toSSetHom.app n (.left (SimplexHom.id n))) hcomm'
    | right c => rfl
    | mid p' q' hlen x c =>
      exact congrArg (fun φ => (φ.toSSetHom.app p' x).val.1.val.toSSetHom.app n (.mid p' q' hlen (SimplexHom.id p') c)) hcomm'
  let u : MarkedHom (markedPushout (markedJoinMap (MarkedHom.id X) j) (markedJoinMap k (MarkedHom.id C))) E :=
    markedPushoutDesc uXD uYC hglue
  have hcomm : MarkedHom.comp p u = MarkedHom.comp vYD (pushoutJoin k j) := by
    apply markedHom_ext; intro n q
    refine Quot.inductionOn q (fun s => ?_)
    cases s with
    | inl x =>
      cases x with
      | left a =>
        exact congrArg (fun φ => (φ.toSSetHom.app n a).val.2.val.toSSetHom.app n (.left (SimplexHom.id n))) hcomm'
      | right d => rfl
      | mid p' q' hlen a d =>
        exact congrArg (fun φ => (φ.toSSetHom.app p' a).val.2.val.toSSetHom.app n (.mid p' q' hlen (SimplexHom.id p') d)) hcomm'
    | inr y =>
      cases y with
      | left b =>
        exact congrArg (fun φ => φ.toSSetHom.app n (.left (SimplexHom.id n))) (v'.toSSetHom.app n b).property
      | right c => rfl
      | mid p' q' hlen b c =>
        exact congrArg (fun φ => φ.toSSetHom.app n (.mid p' q' hlen (SimplexHom.id p') c)) (v'.toSSetHom.app p' b).property
  obtain ⟨h, hh1, hh2⟩ := hllp u vYD hcomm
  have hhD : ∀ m (d : D.toSSet.obj m), h.toSSetHom.app m (.right d) = uD.toSSetHom.app m d := fun m d =>
    congrArg (fun φ => φ.toSSetHom.app m (Quot.mk _ (Sum.inl (.right d)))) hh1
  refine ⟨currySliceOver h hhD, ?_, ?_⟩
  · apply markedHom_ext; intro n x
    apply Subtype.ext; apply markedHom_ext; intro m s
    have h1 := congrArg (fun φ => φ.toSSetHom.app m (Quot.mk _ (Sum.inl
      ((markedJoinMap (simplexEval x) (MarkedHom.id D)).toSSetHom.app m s)))) hh1
    cases s with
    | left a =>
      change h.toSSetHom.app m (.left (Y.toSSet.map a (k.toSSetHom.app n x))) = (u'.toSSetHom.app n x).val.toSSetHom.app m (.left a)
      rw [← k.toSSetHom.natural a x]; refine Eq.trans h1 ?_
      change (u'.toSSetHom.app m (X.toSSet.map a x)).val.toSSetHom.app m (.left (SimplexHom.id m)) = _
      rw [u'.toSSetHom.natural a x]
      exact rfl
    | right d =>
      exact (hhD m d).trans ((u'.toSSetHom.app n x).property m d).symm
    | mid p' q' hlen a d =>
      change h.toSSetHom.app m (.mid p' q' hlen (Y.toSSet.map a (k.toSSetHom.app n x)) d) =
        (u'.toSSetHom.app n x).val.toSSetHom.app m (.mid p' q' hlen a d)
      rw [← k.toSSetHom.natural a x]; refine Eq.trans h1 ?_
      change (u'.toSSetHom.app p' (X.toSSet.map a x)).val.toSSetHom.app m (.mid p' q' hlen (SimplexHom.id p') d) = _
      rw [u'.toSSetHom.natural a x]
      rfl
  · apply markedHom_ext; intro n y
    apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext; apply markedHom_ext; intro m s
      have h1 := congrArg (fun φ => φ.toSSetHom.app m (Quot.mk _ (Sum.inr
        ((markedJoinMap (simplexEval y) (MarkedHom.id C)).toSSetHom.app m s)))) hh1
      cases s with
      | left a =>
        change h.toSSetHom.app m (.left (Y.toSSet.map a y)) = (v'.toSSetHom.app n y).val.1.val.toSSetHom.app m (.left a)
        refine Eq.trans h1 ?_
        change (v'.toSSetHom.app m (Y.toSSet.map a y)).val.1.val.toSSetHom.app m (.left (SimplexHom.id m)) = _
        rw [v'.toSSetHom.natural a y]
        exact rfl
      | right c =>
        exact (hhD m (j.toSSetHom.app m c)).trans ((v'.toSSetHom.app n y).val.1.property m c).symm
      | mid p' q' hlen a c =>
        change h.toSSetHom.app m (.mid p' q' hlen (Y.toSSet.map a y) (j.toSSetHom.app q' c)) =
          (v'.toSSetHom.app n y).val.1.val.toSSetHom.app m (.mid p' q' hlen a c)
        refine Eq.trans h1 ?_
        change (v'.toSSetHom.app p' (Y.toSSet.map a y)).val.1.val.toSSetHom.app m (.mid p' q' hlen (SimplexHom.id p') c) = _
        rw [v'.toSSetHom.natural a y]
        rfl
    · apply Subtype.ext; apply markedHom_ext; intro m s
      have h2 := congrArg (fun φ => φ.toSSetHom.app m
        ((markedJoinMap (simplexEval y) (MarkedHom.id D)).toSSetHom.app m s)) hh2
      cases s with
      | left a =>
        change p.toSSetHom.app m (h.toSSetHom.app m (.left (Y.toSSet.map a y))) =
          (v'.toSSetHom.app n y).val.2.val.toSSetHom.app m (.left a)
        refine Eq.trans h2 ?_
        change (v'.toSSetHom.app m (Y.toSSet.map a y)).val.2.val.toSSetHom.app m (.left (SimplexHom.id m)) = _
        rw [v'.toSSetHom.natural a y]
        exact rfl
      | right d =>
        change p.toSSetHom.app m (h.toSSetHom.app m (.right d)) = (v'.toSSetHom.app n y).val.2.val.toSSetHom.app m (.right d)
        exact (congrArg (p.toSSetHom.app m) (hhD m d)).trans ((v'.toSSetHom.app n y).val.2.property m d).symm
      | mid p' q' hlen a d =>
        change p.toSSetHom.app m (h.toSSetHom.app m (.mid p' q' hlen (Y.toSSet.map a y) d)) =
          (v'.toSSetHom.app n y).val.2.val.toSSetHom.app m (.mid p' q' hlen a d)
        refine Eq.trans h2 ?_
        change (v'.toSSetHom.app p' (Y.toSSet.map a y)).val.2.val.toSSetHom.app m (.mid p' q' hlen (SimplexHom.id p') d) = _
        rw [v'.toSSetHom.natural a y]
        rfl

/-- Lifting adjunction on the left: `MarkedHasLLP j (pullbackSliceLeftMap i p uB)` implies
solving any lifting problem `(u, v)` for `(pushoutJoin i j, p)` with `u|_B = uB`. -/
lemma llp_pushoutJoin_of_left {A B C D E S : MarkedSSet}
    (i : MarkedHom A B) (j : MarkedHom C D) (p : MarkedHom E S)
    (u : MarkedHom (markedPushout (markedJoinMap (MarkedHom.id A) j) (markedJoinMap i (MarkedHom.id C))) E)
    (v : MarkedHom (markedJoin B D) S)
    (hcomm : MarkedHom.comp p u = MarkedHom.comp v (pushoutJoin i j))
    (hllp : MarkedHasLLP j (pullbackSliceLeftMap i p
      (MarkedHom.comp (MarkedHom.comp u (markedPushoutInr (markedJoinMap (MarkedHom.id A) j) (markedJoinMap i (MarkedHom.id C)))) (markedJoinInl B C)))) :
    ∃ h : MarkedHom (markedJoin B D) E,
      MarkedHom.comp h (pushoutJoin i j) = u ∧ MarkedHom.comp p h = v := by
  let uAD : MarkedHom (markedJoin A D) E :=
    MarkedHom.comp u (markedPushoutInl (markedJoinMap (MarkedHom.id A) j) (markedJoinMap i (MarkedHom.id C)))
  let uBC : MarkedHom (markedJoin B C) E :=
    MarkedHom.comp u (markedPushoutInr (markedJoinMap (MarkedHom.id A) j) (markedJoinMap i (MarkedHom.id C)))
  let uB : MarkedHom B E := MarkedHom.comp uBC (markedJoinInl B C)
  have huB_BC : ∀ m (b : B.toSSet.obj m), uBC.toSSetHom.app m (.left b) = uB.toSSetHom.app m b := fun _ _ => rfl
  have huB_AD : ∀ m (a : A.toSSet.obj m), uAD.toSSetHom.app m (.left a) = uB.toSSetHom.app m (i.toSSetHom.app m a) := fun m a => by
    change u.toSSetHom.app m (Quot.mk _ (Sum.inl (.left a))) = u.toSSetHom.app m (Quot.mk _ (Sum.inr (.left (i.toSSetHom.app m a))))
    exact congrArg (u.toSSetHom.app m) (Quot.sound (SSetPushoutRel.glue
      (f := (markedJoinMap (MarkedHom.id A) j).toSSetHom)
      (g := (markedJoinMap i (MarkedHom.id C)).toSSetHom) (.left a)))
  have hvB : ∀ m (b : B.toSSet.obj m), v.toSSetHom.app m (.left b) = p.toSSetHom.app m (uB.toSSetHom.app m b) := fun m b => by
    have h := congrArg (fun φ => φ.toSSetHom.app m (Quot.mk _ (Sum.inr (.left b)))) hcomm
    exact h.symm
  let u' : MarkedHom C (sliceUnder B E uB) := currySliceUnder uBC huB_BC
  let v' : MarkedHom D (pullbackSliceLeft i p uB) := {
    toSSetHom := {
      app := fun n d =>
        ⟨((currySliceUnder uAD huB_AD).toSSetHom.app n d, (currySliceUnder v hvB).toSSetHom.app n d), by
          apply markedHom_ext; intro m s
          have h := congrArg (fun φ => φ.toSSetHom.app m (Quot.mk _ (Sum.inl
            ((markedJoinMap (MarkedHom.id A) (simplexEval d)).toSSetHom.app m s)))) hcomm
          cases s <;> exact h⟩
      natural := fun f d => by
        apply Subtype.ext; apply Prod.ext
        · exact (currySliceUnder uAD huB_AD).toSSetHom.natural f d
        · exact (currySliceUnder v hvB).toSSetHom.natural f d
    }
    map_marked := fun {d} hd =>
      ⟨(currySliceUnder uAD huB_AD).map_marked hd, (currySliceUnder v hvB).map_marked hd⟩
  }
  have hcomm' : MarkedHom.comp (pullbackSliceLeftMap i p uB) u' = MarkedHom.comp v' j := by
    apply markedHom_ext; intro n c
    apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext; apply markedHom_ext; intro m s
      have h := congrArg (u.toSSetHom.app m) (Quot.sound (SSetPushoutRel.glue
        (f := (markedJoinMap (MarkedHom.id A) j).toSSetHom)
        (g := (markedJoinMap i (MarkedHom.id C)).toSSetHom)
        ((markedJoinMap (MarkedHom.id A) (simplexEval c)).toSSetHom.app m s)))
      cases s with
      | left a => exact h.symm
      | right x =>
        change u.toSSetHom.app m (Quot.mk _ (Sum.inr (.right (C.toSSet.map x c)))) =
          u.toSSetHom.app m (Quot.mk _ (Sum.inl (.right (D.toSSet.map x (j.toSSetHom.app n c)))))
        rw [← j.toSSetHom.natural x c]; exact h.symm
      | mid p' q' hlen a x =>
        change u.toSSetHom.app m (Quot.mk _ (Sum.inr (.mid p' q' hlen (i.toSSetHom.app p' a) (C.toSSet.map x c)))) =
          u.toSSetHom.app m (Quot.mk _ (Sum.inl (.mid p' q' hlen a (D.toSSet.map x (j.toSSetHom.app n c)))))
        rw [← j.toSSetHom.natural x c]; exact h.symm
    · apply Subtype.ext; apply markedHom_ext; intro m s
      have h := congrArg (fun φ => φ.toSSetHom.app m (Quot.mk _ (Sum.inr
        ((markedJoinMap (MarkedHom.id B) (simplexEval c)).toSSetHom.app m s)))) hcomm
      cases s with
      | left b => exact h
      | right x =>
        change p.toSSetHom.app m (uBC.toSSetHom.app m (.right (C.toSSet.map x c))) =
          v.toSSetHom.app m (.right (D.toSSet.map x (j.toSSetHom.app n c)))
        rw [← j.toSSetHom.natural x c]; exact h
      | mid p' q' hlen b x =>
        change p.toSSetHom.app m (uBC.toSSetHom.app m (.mid p' q' hlen b (C.toSSet.map x c))) =
          v.toSSetHom.app m (.mid p' q' hlen b (D.toSSet.map x (j.toSSetHom.app n c)))
        rw [← j.toSSetHom.natural x c]; exact h
  obtain ⟨h', hh'1, hh'2⟩ := hllp u' v' hcomm'
  refine ⟨uncurrySliceUnder h', ?_, ?_⟩
  · apply markedHom_ext; intro n q
    refine Quot.inductionOn q (fun s => ?_)
    cases s with
    | inl x =>
      cases x with
      | left a => exact (huB_AD n a).symm
      | right d =>
        have h2 := congrArg (fun φ => (φ.toSSetHom.app n d).val.1.val.toSSetHom.app n (.right (SimplexHom.id n))) hh'2
        change (h'.toSSetHom.app n d).val.toSSetHom.app n (.right (SimplexHom.id n)) = uAD.toSSetHom.app n (.right d)
        exact h2.trans (congrArg (fun z => uAD.toSSetHom.app n (.right z)) (D.toSSet.map_id d))
      | mid p' q' hlen a d =>
        have h2 := congrArg (fun φ => (φ.toSSetHom.app q' d).val.1.val.toSSetHom.app n (.mid p' q' hlen a (SimplexHom.id q'))) hh'2
        change (h'.toSSetHom.app q' d).val.toSSetHom.app n (.mid p' q' hlen (i.toSSetHom.app p' a) (SimplexHom.id q')) =
          uAD.toSSetHom.app n (.mid p' q' hlen a d)
        exact h2.trans (congrArg (fun z => uAD.toSSetHom.app n (.mid p' q' hlen a z)) (D.toSSet.map_id d))
    | inr y =>
      cases y with
      | left b => rfl
      | right c =>
        have h1 := congrArg (fun φ => (φ.toSSetHom.app n c).val.toSSetHom.app n (.right (SimplexHom.id n))) hh'1
        change (h'.toSSetHom.app n (j.toSSetHom.app n c)).val.toSSetHom.app n (.right (SimplexHom.id n)) = uBC.toSSetHom.app n (.right c)
        exact h1.trans (congrArg (fun z => uBC.toSSetHom.app n (.right z)) (C.toSSet.map_id c))
      | mid p' q' hlen b c =>
        have h1 := congrArg (fun φ => (φ.toSSetHom.app q' c).val.toSSetHom.app n (.mid p' q' hlen b (SimplexHom.id q'))) hh'1
        change (h'.toSSetHom.app q' (j.toSSetHom.app q' c)).val.toSSetHom.app n (.mid p' q' hlen b (SimplexHom.id q')) =
          uBC.toSSetHom.app n (.mid p' q' hlen b c)
        exact h1.trans (congrArg (fun z => uBC.toSSetHom.app n (.mid p' q' hlen b z)) (C.toSSet.map_id c))
  · apply markedHom_ext; intro n s
    cases s with
    | left b => exact (hvB n b).symm
    | right d =>
      have h2 := congrArg (fun φ => (φ.toSSetHom.app n d).val.2.val.toSSetHom.app n (.right (SimplexHom.id n))) hh'2
      change p.toSSetHom.app n ((h'.toSSetHom.app n d).val.toSSetHom.app n (.right (SimplexHom.id n))) = v.toSSetHom.app n (.right d)
      exact h2.trans (congrArg (fun z => v.toSSetHom.app n (.right z)) (D.toSSet.map_id d))
    | mid p' q' hlen b d =>
      have h2 := congrArg (fun φ => (φ.toSSetHom.app q' d).val.2.val.toSSetHom.app n (.mid p' q' hlen b (SimplexHom.id q'))) hh'2
      change p.toSSetHom.app n ((h'.toSSetHom.app q' d).val.toSSetHom.app n (.mid p' q' hlen b (SimplexHom.id q'))) =
        v.toSSetHom.app n (.mid p' q' hlen b d)
      exact h2.trans (congrArg (fun z => v.toSSetHom.app n (.mid p' q' hlen b z)) (D.toSSet.map_id d))

/-- Converse direction on the left: `MarkedHasLLP (pushoutJoin i l) p` implies
`MarkedHasLLP l (pullbackSliceLeftMap i p uB)`. -/
lemma llp_left_of_pushoutJoin {A B X Y E S : MarkedSSet}
    (i : MarkedHom A B) (l : MarkedHom X Y) (p : MarkedHom E S) (uB : MarkedHom B E)
    (hllp : MarkedHasLLP (pushoutJoin i l) p) :
    MarkedHasLLP l (pullbackSliceLeftMap i p uB) := by
  intro u' v' hcomm'
  let uBX : MarkedHom (markedJoin B X) E := uncurrySliceUnder u'
  let v1' : MarkedHom Y (sliceUnder A E (MarkedHom.comp uB i)) := {
    toSSetHom := {
      app := fun n y => (v'.toSSetHom.app n y).val.1
      natural := fun f y => congrArg (fun z => z.val.1) (v'.toSSetHom.natural f y)
    }
    map_marked := fun {y} hy => (v'.map_marked hy).1
  }
  let v2' : MarkedHom Y (sliceUnder B S (MarkedHom.comp p uB)) := {
    toSSetHom := {
      app := fun n y => (v'.toSSetHom.app n y).val.2
      natural := fun f y => congrArg (fun z => z.val.2) (v'.toSSetHom.natural f y)
    }
    map_marked := fun {y} hy => (v'.map_marked hy).2
  }
  let uAY : MarkedHom (markedJoin A Y) E := uncurrySliceUnder v1'
  let vBY : MarkedHom (markedJoin B Y) S := uncurrySliceUnder v2'
  have hglue : MarkedHom.comp uAY (markedJoinMap (MarkedHom.id A) l) =
      MarkedHom.comp uBX (markedJoinMap i (MarkedHom.id X)) := by
    apply markedHom_ext; intro n s
    cases s with
    | left a => rfl
    | right x =>
      exact (congrArg (fun φ => (φ.toSSetHom.app n x).val.1.val.toSSetHom.app n (.right (SimplexHom.id n))) hcomm').symm
    | mid p' q' hlen a x =>
      exact (congrArg (fun φ => (φ.toSSetHom.app q' x).val.1.val.toSSetHom.app n (.mid p' q' hlen a (SimplexHom.id q'))) hcomm').symm
  let u : MarkedHom (markedPushout (markedJoinMap (MarkedHom.id A) l) (markedJoinMap i (MarkedHom.id X))) E :=
    markedPushoutDesc uAY uBX hglue
  have hcomm : MarkedHom.comp p u = MarkedHom.comp vBY (pushoutJoin i l) := by
    apply markedHom_ext; intro n q
    refine Quot.inductionOn q (fun s => ?_)
    cases s with
    | inl x =>
      cases x with
      | left a => rfl
      | right y =>
        exact congrArg (fun φ => φ.toSSetHom.app n (.right (SimplexHom.id n))) (v'.toSSetHom.app n y).property
      | mid p' q' hlen a y =>
        exact congrArg (fun φ => φ.toSSetHom.app n (.mid p' q' hlen a (SimplexHom.id q'))) (v'.toSSetHom.app q' y).property
    | inr y =>
      cases y with
      | left b => rfl
      | right x =>
        exact congrArg (fun φ => (φ.toSSetHom.app n x).val.2.val.toSSetHom.app n (.right (SimplexHom.id n))) hcomm'
      | mid p' q' hlen b x =>
        exact congrArg (fun φ => (φ.toSSetHom.app q' x).val.2.val.toSSetHom.app n (.mid p' q' hlen b (SimplexHom.id q'))) hcomm'
  obtain ⟨h, hh1, hh2⟩ := hllp u vBY hcomm
  have hhB : ∀ m (b : B.toSSet.obj m), h.toSSetHom.app m (.left b) = uB.toSSetHom.app m b := fun m b =>
    congrArg (fun φ => φ.toSSetHom.app m (Quot.mk _ (Sum.inr (.left b)))) hh1
  refine ⟨currySliceUnder h hhB, ?_, ?_⟩
  · apply markedHom_ext; intro n x
    apply Subtype.ext; apply markedHom_ext; intro m s
    have h1 := congrArg (fun φ => φ.toSSetHom.app m (Quot.mk _ (Sum.inr
      ((markedJoinMap (MarkedHom.id B) (simplexEval x)).toSSetHom.app m s)))) hh1
    cases s with
    | left b => exact (hhB m b).trans ((u'.toSSetHom.app n x).property m b).symm
    | right a =>
      change h.toSSetHom.app m (.right (Y.toSSet.map a (l.toSSetHom.app n x))) = (u'.toSSetHom.app n x).val.toSSetHom.app m (.right a)
      rw [← l.toSSetHom.natural a x]; refine Eq.trans h1 ?_
      change (u'.toSSetHom.app m (X.toSSet.map a x)).val.toSSetHom.app m (.right (SimplexHom.id m)) = _
      rw [u'.toSSetHom.natural a x]
      exact rfl
    | mid p' q' hlen b a =>
      change h.toSSetHom.app m (.mid p' q' hlen b (Y.toSSet.map a (l.toSSetHom.app n x))) =
        (u'.toSSetHom.app n x).val.toSSetHom.app m (.mid p' q' hlen b a)
      rw [← l.toSSetHom.natural a x]; refine Eq.trans h1 ?_
      change (u'.toSSetHom.app q' (X.toSSet.map a x)).val.toSSetHom.app m (.mid p' q' hlen b (SimplexHom.id q')) = _
      rw [u'.toSSetHom.natural a x]
      rfl
  · apply markedHom_ext; intro n y
    apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext; apply markedHom_ext; intro m s
      have h1 := congrArg (fun φ => φ.toSSetHom.app m (Quot.mk _ (Sum.inl
        ((markedJoinMap (MarkedHom.id A) (simplexEval y)).toSSetHom.app m s)))) hh1
      cases s with
      | left a =>
        exact (hhB m (i.toSSetHom.app m a)).trans ((v'.toSSetHom.app n y).val.1.property m a).symm
      | right a =>
        change h.toSSetHom.app m (.right (Y.toSSet.map a y)) = (v'.toSSetHom.app n y).val.1.val.toSSetHom.app m (.right a)
        refine Eq.trans h1 ?_
        change (v'.toSSetHom.app m (Y.toSSet.map a y)).val.1.val.toSSetHom.app m (.right (SimplexHom.id m)) = _
        rw [v'.toSSetHom.natural a y]
        exact rfl
      | mid p' q' hlen a c =>
        change h.toSSetHom.app m (.mid p' q' hlen (i.toSSetHom.app p' a) (Y.toSSet.map c y)) =
          (v'.toSSetHom.app n y).val.1.val.toSSetHom.app m (.mid p' q' hlen a c)
        refine Eq.trans h1 ?_
        change (v'.toSSetHom.app q' (Y.toSSet.map c y)).val.1.val.toSSetHom.app m (.mid p' q' hlen a (SimplexHom.id q')) = _
        rw [v'.toSSetHom.natural c y]
        rfl
    · apply Subtype.ext; apply markedHom_ext; intro m s
      have h2 := congrArg (fun φ => φ.toSSetHom.app m
        ((markedJoinMap (MarkedHom.id B) (simplexEval y)).toSSetHom.app m s)) hh2
      cases s with
      | left b =>
        change p.toSSetHom.app m (h.toSSetHom.app m (.left b)) = (v'.toSSetHom.app n y).val.2.val.toSSetHom.app m (.left b)
        exact (congrArg (p.toSSetHom.app m) (hhB m b)).trans ((v'.toSSetHom.app n y).val.2.property m b).symm
      | right a =>
        change p.toSSetHom.app m (h.toSSetHom.app m (.right (Y.toSSet.map a y))) =
          (v'.toSSetHom.app n y).val.2.val.toSSetHom.app m (.right a)
        refine Eq.trans h2 ?_
        change (v'.toSSetHom.app m (Y.toSSet.map a y)).val.2.val.toSSetHom.app m (.right (SimplexHom.id m)) = _
        rw [v'.toSSetHom.natural a y]
        exact rfl
      | mid p' q' hlen b a =>
        change p.toSSetHom.app m (h.toSSetHom.app m (.mid p' q' hlen b (Y.toSSet.map a y))) =
          (v'.toSSetHom.app n y).val.2.val.toSSetHom.app m (.mid p' q' hlen b a)
        refine Eq.trans h2 ?_
        change (v'.toSSetHom.app q' (Y.toSSet.map a y)).val.2.val.toSSetHom.app m (.mid p' q' hlen b (SimplexHom.id q')) = _
        rw [v'.toSSetHom.natural a y]
        rfl

/-- If `i : A → B` is the identity on underlying simplicial sets, then `pushoutJoin i j` is an
isomorphism in `MarkedSSet`, hence has the LLP against every `p`. -/
lemma llp_pushoutJoin_of_id_left {A B C D E S : MarkedSSet}
    (i : MarkedHom A B) (j : MarkedHom C D) (p : MarkedHom E S)
    (hss : A.toSSet = B.toSSet)
    (hid : ∀ n (a : A.toSSet.obj n), i.toSSetHom.app n a = cast (congrArg (fun X => X.obj n) hss) a) :
    MarkedHasLLP (pushoutJoin i j) p := by
  cases A with
  | mk A_s A_m A_d =>
  cases B with
  | mk B_s B_m B_d =>
  dsimp only at hss
  subst hss
  have hid' : ∀ n a, i.toSSetHom.app n a = a := fun n a => hid n a
  intro u v hcomm
  let inv : MarkedHom (markedJoin ⟨A_s, B_m, B_d⟩ D)
      (markedPushout (markedJoinMap (MarkedHom.id ⟨A_s, A_m, A_d⟩) j) (markedJoinMap i (MarkedHom.id C))) := {
    toSSetHom := ssetPushoutInl
      (markedJoinMap (MarkedHom.id ⟨A_s, A_m, A_d⟩) j).toSSetHom
      (markedJoinMap i (MarkedHom.id C)).toSSetHom
    map_marked := fun {e} he => by
      cases e with
      | left b =>
        refine Or.inr ⟨.left b, he, ?_⟩
        have hglue := Quot.sound (SSetPushoutRel.glue
          (f := (markedJoinMap (MarkedHom.id ⟨A_s, A_m, A_d⟩) j).toSSetHom)
          (g := (markedJoinMap i (MarkedHom.id C)).toSSetHom) (.left b))
        change Quot.mk _ (Sum.inr (JoinSimplex.left b)) = Quot.mk _ (Sum.inl (JoinSimplex.left b))
        dsimp only [markedJoinMap, ssetJoinMap, MarkedHom.id, SSetHom.id] at hglue
        rw [hid' 1 b] at hglue
        exact hglue.symm
      | right d => exact Or.inl ⟨.right d, he, rfl⟩
      | mid _ _ _ _ _ => exact False.elim he
  }
  have hinv_r : MarkedHom.comp (pushoutJoin i j) inv = MarkedHom.id (markedJoin ⟨A_s, B_m, B_d⟩ D) := by
    apply markedHom_ext; intro n s
    cases s with
    | left b => exact congrArg JoinSimplex.left (hid' n b)
    | right d => rfl
    | mid p' q' hlen b d => exact congrArg (fun z => JoinSimplex.mid p' q' hlen z d) (hid' p' b)
  have hinv_l : MarkedHom.comp inv (pushoutJoin i j) =
      MarkedHom.id (markedPushout (markedJoinMap (MarkedHom.id ⟨A_s, A_m, A_d⟩) j) (markedJoinMap i (MarkedHom.id C))) := by
    apply markedHom_ext; intro n q
    refine Quot.inductionOn q (fun s => ?_)
    cases s with
    | inl x =>
      cases x with
      | left a => exact congrArg (fun z => Quot.mk _ (Sum.inl (JoinSimplex.left z))) (hid' n a)
      | right d => rfl
      | mid p' q' hlen a d =>
        exact congrArg (fun z => Quot.mk _ (Sum.inl (JoinSimplex.mid p' q' hlen z d))) (hid' p' a)
    | inr y =>
      have hglue := Quot.sound (SSetPushoutRel.glue
        (f := (markedJoinMap (MarkedHom.id ⟨A_s, A_m, A_d⟩) j).toSSetHom)
        (g := (markedJoinMap i (MarkedHom.id C)).toSSetHom) y)
      cases y with
      | left b =>
        change Quot.mk _ (Sum.inl (JoinSimplex.left b)) = Quot.mk _ (Sum.inr (JoinSimplex.left b))
        dsimp only [markedJoinMap, ssetJoinMap, MarkedHom.id, SSetHom.id] at hglue
        rw [hid' n b] at hglue; exact hglue
      | right c => exact hglue
      | mid p' q' hlen b c =>
        change Quot.mk _ (Sum.inl (JoinSimplex.mid p' q' hlen b (j.toSSetHom.app q' c))) =
          Quot.mk _ (Sum.inr (JoinSimplex.mid p' q' hlen b c))
        dsimp only [markedJoinMap, ssetJoinMap, MarkedHom.id, SSetHom.id] at hglue
        rw [hid' p' b] at hglue; exact hglue
  refine ⟨MarkedHom.comp u inv, ?_, ?_⟩
  · apply markedHom_ext; intro n q
    exact congrArg (u.toSSetHom.app n) (congrArg (fun φ => φ.toSSetHom.app n q) hinv_l)
  · apply markedHom_ext; intro n s
    have h1 := congrArg (fun φ => φ.toSSetHom.app n (inv.toSSetHom.app n s)) hcomm
    have h2 := congrArg (v.toSSetHom.app n) (congrArg (fun φ => φ.toSSetHom.app n s) hinv_r)
    exact h1.trans h2

/-- If `j : C → D` is the identity on underlying simplicial sets, then `pushoutJoin i j` is an
isomorphism in `MarkedSSet`, hence has the LLP against every `p`. -/
lemma llp_pushoutJoin_of_id_right {A B C D E S : MarkedSSet}
    (i : MarkedHom A B) (j : MarkedHom C D) (p : MarkedHom E S)
    (hss : C.toSSet = D.toSSet)
    (hid : ∀ n (c : C.toSSet.obj n), j.toSSetHom.app n c = cast (congrArg (fun X => X.obj n) hss) c) :
    MarkedHasLLP (pushoutJoin i j) p := by
  cases C with
  | mk C_s C_m C_d =>
  cases D with
  | mk D_s D_m D_d =>
  dsimp only at hss
  subst hss
  have hid' : ∀ n c, j.toSSetHom.app n c = c := fun n c => hid n c
  intro u v hcomm
  let inv : MarkedHom (markedJoin B ⟨C_s, D_m, D_d⟩)
      (markedPushout (markedJoinMap (MarkedHom.id A) j) (markedJoinMap i (MarkedHom.id ⟨C_s, C_m, C_d⟩))) := {
    toSSetHom := ssetPushoutInr
      (markedJoinMap (MarkedHom.id A) j).toSSetHom
      (markedJoinMap i (MarkedHom.id ⟨C_s, C_m, C_d⟩)).toSSetHom
    map_marked := fun {e} he => by
      cases e with
      | left b => exact Or.inr ⟨.left b, he, rfl⟩
      | right d =>
        refine Or.inl ⟨.right d, he, ?_⟩
        have hglue := Quot.sound (SSetPushoutRel.glue
          (f := (markedJoinMap (MarkedHom.id A) j).toSSetHom)
          (g := (markedJoinMap i (MarkedHom.id ⟨C_s, C_m, C_d⟩)).toSSetHom) (.right d))
        change Quot.mk _ (Sum.inl (JoinSimplex.right d)) = Quot.mk _ (Sum.inr (JoinSimplex.right d))
        dsimp only [markedJoinMap, ssetJoinMap, MarkedHom.id, SSetHom.id] at hglue
        rw [hid' 1 d] at hglue
        exact hglue
      | mid _ _ _ _ _ => exact False.elim he
  }
  have hinv_r : MarkedHom.comp (pushoutJoin i j) inv = MarkedHom.id (markedJoin B ⟨C_s, D_m, D_d⟩) := by
    apply markedHom_ext; intro n s
    cases s with
    | left b => rfl
    | right d => exact congrArg JoinSimplex.right (hid' n d)
    | mid p' q' hlen b d => exact congrArg (fun z => JoinSimplex.mid p' q' hlen b z) (hid' q' d)
  have hinv_l : MarkedHom.comp inv (pushoutJoin i j) =
      MarkedHom.id (markedPushout (markedJoinMap (MarkedHom.id A) j) (markedJoinMap i (MarkedHom.id ⟨C_s, C_m, C_d⟩))) := by
    apply markedHom_ext; intro n q
    refine Quot.inductionOn q (fun s => ?_)
    cases s with
    | inl x =>
      have hglue := Quot.sound (SSetPushoutRel.glue
        (f := (markedJoinMap (MarkedHom.id A) j).toSSetHom)
        (g := (markedJoinMap i (MarkedHom.id ⟨C_s, C_m, C_d⟩)).toSSetHom) x)
      cases x with
      | left a => exact hglue.symm
      | right d =>
        change Quot.mk _ (Sum.inr (JoinSimplex.right d)) = Quot.mk _ (Sum.inl (JoinSimplex.right d))
        dsimp only [markedJoinMap, ssetJoinMap, MarkedHom.id, SSetHom.id] at hglue
        rw [hid' n d] at hglue; exact hglue.symm
      | mid p' q' hlen a d =>
        change Quot.mk _ (Sum.inr (JoinSimplex.mid p' q' hlen (i.toSSetHom.app p' a) d)) =
          Quot.mk _ (Sum.inl (JoinSimplex.mid p' q' hlen a d))
        dsimp only [markedJoinMap, ssetJoinMap, MarkedHom.id, SSetHom.id] at hglue
        rw [hid' q' d] at hglue; exact hglue.symm
    | inr y =>
      cases y with
      | left b => rfl
      | right c => exact congrArg (fun z => Quot.mk _ (Sum.inr (JoinSimplex.right z))) (hid' n c)
      | mid p' q' hlen b c =>
        exact congrArg (fun z => Quot.mk _ (Sum.inr (JoinSimplex.mid p' q' hlen b z))) (hid' q' c)
  refine ⟨MarkedHom.comp u inv, ?_, ?_⟩
  · apply markedHom_ext; intro n q
    exact congrArg (u.toSSetHom.app n) (congrArg (fun φ => φ.toSSetHom.app n q) hinv_l)
  · apply markedHom_ext; intro n s
    have h1 := congrArg (fun φ => φ.toSSetHom.app n (inv.toSSetHom.app n s)) hcomm
    have h2 := congrArg (v.toSSetHom.app n) (congrArg (fun φ => φ.toSSetHom.app n s) hinv_r)
    exact h1.trans h2

private lemma simplexHom_ext {m n : Nat} {f g : SimplexHom m n}
    (h : ∀ i, (f.toFun i).val = (g.toFun i).val) : f = g := by
  cases f; cases g; congr; funext i; exact Fin.ext (h i)

/-- Forward isomorphism `Δⁿ ⋆ Δᵐ → Δ^{n+m+1}`. -/
def joinStdTo (n m : Nat) :
    SSetHom (ssetJoin (stdSimplex n) (stdSimplex m)) (stdSimplex (n + m + 1)) where
  app := fun r s =>
    match s with
    | .left α =>
      { toFun := fun t => ⟨(α.toFun t).val, by omega⟩
        monotone := fun hij => α.monotone hij }
    | .right β =>
      { toFun := fun t => ⟨n + 1 + (β.toFun t).val, by omega⟩
        monotone := fun hij => by have := β.monotone hij; dsimp only; omega }
    | .mid p q hlen α β =>
      { toFun := fun t =>
          if ht : t.val ≤ p then
            ⟨(α.toFun ⟨t.val, by omega⟩).val, by omega⟩
          else
            ⟨n + 1 + (β.toFun ⟨t.val - (p + 1), by omega⟩).val, by omega⟩
        monotone := fun {i j} hij => by
          by_cases hi : i.val ≤ p
          · by_cases hj : j.val ≤ p
            · simp only [dif_pos hi, dif_pos hj]
              exact α.monotone (i := ⟨i.val, by omega⟩) (j := ⟨j.val, by omega⟩) hij
            · simp only [dif_pos hi, dif_neg hj]
              have := (α.toFun ⟨i.val, by omega⟩).isLt; omega
          · have hj : ¬ j.val ≤ p := by omega
            simp only [dif_neg hi, dif_neg hj]
            have hβ := β.monotone (i := ⟨i.val - (p + 1), by omega⟩) (j := ⟨j.val - (p + 1), by omega⟩) (show i.val - (p + 1) ≤ j.val - (p + 1) by omega)
            exact Nat.add_le_add_left hβ (n + 1) }
  natural := fun {r' r} f s => by
    apply simplexHom_ext; intro t
    cases s with
    | left α => rfl
    | right β => rfl
    | mid p q hlen α β =>
      dsimp only [ssetJoin, joinMap, stdSimplex]
      by_cases h0 : (computeCut f (p + 1)).val = 0
      · simp only [dif_pos h0]
        have hf : ¬ (f.toFun t).val ≤ p := by
          intro hle
          have := ((computeCut f (p + 1)).lt_iff t).mp (by omega)
          omega
        simp only [SimplexHom.comp, dif_neg hf, restrictRight]
        have hft : (⟨0 + t.val, by omega⟩ : Fin (r' + 1)) = t := Fin.ext (Nat.zero_add t.val)
        exact congrArg (fun x : Fin (q + 1) => n + 1 + (β.toFun x).val) (Fin.ext (by dsimp only; rw [hft]))
      · by_cases hm : (computeCut f (p + 1)).val = r' + 1
        · simp only [dif_neg h0, dif_pos hm]
          have hf : (f.toFun t).val ≤ p := by
            have := ((computeCut f (p + 1)).lt_iff t).mpr (by omega)
            omega
          simp only [SimplexHom.comp, dif_pos hf, restrictLeft]
        · simp only [dif_neg h0, dif_neg hm]
          by_cases ht : t.val ≤ (computeCut f (p + 1)).val - 1
          · have hf : (f.toFun t).val ≤ p := by
              have := ((computeCut f (p + 1)).lt_iff t).mpr (by omega)
              omega
            simp only [SimplexHom.comp, dif_pos ht, dif_pos hf, restrictLeft]
          · have hf : ¬ (f.toFun t).val ≤ p := by
              intro hle
              have := ((computeCut f (p + 1)).lt_iff t).mp (by omega)
              omega
            simp only [SimplexHom.comp, dif_neg ht, dif_neg hf, restrictRight]
            have hft : (⟨(computeCut f (p + 1)).val + (t.val - ((computeCut f (p + 1)).val - 1 + 1)), by omega⟩ : Fin (r' + 1)) = t :=
              Fin.ext (by dsimp only; omega)
            exact congrArg (fun x : Fin (q + 1) => n + 1 + (β.toFun x).val) (Fin.ext (by dsimp only; rw [hft]))

/-- Inverse isomorphism `Δ^{n+m+1} → Δⁿ ⋆ Δᵐ`. -/
def joinStdFrom (n m : Nat) :
    SSetHom (stdSimplex (n + m + 1)) (ssetJoin (stdSimplex n) (stdSimplex m)) where
  app := fun _ γ =>
    (ssetJoin (stdSimplex n) (stdSimplex m)).map γ (.mid n m rfl (SimplexHom.id n) (SimplexHom.id m))
  natural := fun f γ =>
    (ssetJoin (stdSimplex n) (stdSimplex m)).map_comp f γ
      (.mid n m rfl (SimplexHom.id n) (SimplexHom.id m))

lemma joinStdTo_from (n m r : Nat) (γ : SimplexHom r (n + m + 1)) :
    (joinStdTo n m).app r ((joinStdFrom n m).app r γ) = γ := by
  have hnat := (joinStdTo n m).natural γ (.mid n m rfl (SimplexHom.id n) (SimplexHom.id m))
  refine hnat.trans ?_
  apply simplexHom_ext; intro t
  dsimp only [stdSimplex, SimplexHom.comp, joinStdTo, SimplexHom.id]
  by_cases ht : (γ.toFun t).val ≤ n
  · simp only [dif_pos ht]
  · simp only [dif_neg ht]; omega

lemma joinStdFrom_to (n m r : Nat) (s : JoinSimplex (stdSimplex n) (stdSimplex m) r) :
    (joinStdFrom n m).app r ((joinStdTo n m).app r s) = s := by
  cases s with
  | left α =>
    dsimp only [joinStdFrom, ssetJoin, joinMap]
    have hm : (computeCut ((joinStdTo n m).app r (.left α)) (n + 1)).val = r + 1 := by
      have hle := (computeCut ((joinStdTo n m).app r (.left α)) (n + 1)).le
      exact Classical.byContradiction fun hne => by
        have hlt : (computeCut ((joinStdTo n m).app r (.left α)) (n + 1)).val < r + 1 := by omega
        let i : Fin (r + 1) := ⟨(computeCut ((joinStdTo n m).app r (.left α)) (n + 1)).val, hlt⟩
        have h1 : (((joinStdTo n m).app r (.left α)).toFun i).val < n + 1 := (α.toFun i).isLt
        have h2 := ((computeCut ((joinStdTo n m).app r (.left α)) (n + 1)).lt_iff i).mp h1
        dsimp only [i] at h2; omega
    have h0 : (computeCut ((joinStdTo n m).app r (.left α)) (n + 1)).val ≠ 0 := by omega
    simp only [dif_neg h0, dif_pos hm]
    congr 1
  | right β =>
    dsimp only [joinStdFrom, ssetJoin, joinMap]
    have h0 : (computeCut ((joinStdTo n m).app r (.right β)) (n + 1)).val = 0 := by
      exact Classical.byContradiction fun hne => by
        let i : Fin (r + 1) := ⟨0, Nat.zero_lt_succ r⟩
        have h1 := ((computeCut ((joinStdTo n m).app r (.right β)) (n + 1)).lt_iff i).mpr (by dsimp only [i]; omega)
        dsimp only [joinStdTo] at h1; omega
    simp only [dif_pos h0]
    congr 1; apply simplexHom_ext; intro t
    dsimp only [stdSimplex, SimplexHom.comp, SimplexHom.id, restrictRight, joinStdTo]
    have hft : (⟨0 + t.val, by omega⟩ : Fin (r + 1)) = t := Fin.ext (Nat.zero_add t.val)
    rw [hft]; omega
  | mid p q hlen α β =>
    dsimp only [joinStdFrom, ssetJoin, joinMap]
    have hc : (computeCut ((joinStdTo n m).app r (.mid p q hlen α β)) (n + 1)).val = p + 1 := by
      apply Nat.le_antisymm
      · exact Classical.byContradiction fun hgt => by
          let i : Fin (r + 1) := ⟨p + 1, by omega⟩
          have h1 := ((computeCut ((joinStdTo n m).app r (.mid p q hlen α β)) (n + 1)).lt_iff i).mpr (by dsimp only [i]; omega)
          dsimp only [joinStdTo, i] at h1
          have hnp : ¬ p + 1 ≤ p := by omega
          simp only [dif_neg hnp] at h1; omega
      · exact Classical.byContradiction fun hlt => by
          let i : Fin (r + 1) := ⟨p, by omega⟩
          have h1 : (((joinStdTo n m).app r (.mid p q hlen α β)).toFun i).val < n + 1 := by
            dsimp only [joinStdTo, i]
            have hp : p ≤ p := Nat.le_refl p
            simp only [dif_pos hp]
            exact (α.toFun ⟨p, by omega⟩).isLt
          have h2 := ((computeCut ((joinStdTo n m).app r (.mid p q hlen α β)) (n + 1)).lt_iff i).mp h1
          dsimp only [i] at h2; omega
    have h0 : (computeCut ((joinStdTo n m).app r (.mid p q hlen α β)) (n + 1)).val ≠ 0 := by omega
    have hm : (computeCut ((joinStdTo n m).app r (.mid p q hlen α β)) (n + 1)).val ≠ r + 1 := by omega
    simp only [dif_neg h0, dif_neg hm]
    have hp_eq : (computeCut ((joinStdTo n m).app r (.mid p q hlen α β)) (n + 1)).val - 1 = p := by omega
    have hq_eq : r - (computeCut ((joinStdTo n m).app r (.mid p q hlen α β)) (n + 1)).val = q := by omega
    have hmid : ∀ {p1 q1 : Nat} {h1 : p1 + q1 + 1 = r} {x1 : (stdSimplex n).obj p1} {y1 : (stdSimplex m).obj q1}
        (hp : p1 = p) (hq : q1 = q),
        (∀ t : Fin (p1 + 1), (x1.toFun t).val = (α.toFun ⟨t.val, by omega⟩).val) →
        (∀ t : Fin (q1 + 1), (y1.toFun t).val = (β.toFun ⟨t.val, by omega⟩).val) →
        JoinSimplex.mid p1 q1 h1 x1 y1 = JoinSimplex.mid p q hlen α β := by
      intro p1 q1 h1 x1 y1 hp hq hx hy
      subst hp; subst hq
      have hx' : x1 = α := simplexHom_ext hx
      have hy' : y1 = β := simplexHom_ext hy
      subst hx'; subst hy'; rfl
    apply hmid hp_eq hq_eq
    · intro t
      have ht_le : t.val ≤ p := by have := t.isLt; omega
      dsimp only [stdSimplex, SimplexHom.comp, SimplexHom.id, restrictLeft, joinStdTo]
      split
      · rfl
      · rename_i hnt; exact False.elim (hnt ht_le)
    · intro t
      have ht_gt : ¬ (computeCut ((joinStdTo n m).app r (.mid p q hlen α β)) (n + 1)).val + t.val ≤ p := by omega
      have hsub : (computeCut ((joinStdTo n m).app r (.mid p q hlen α β)) (n + 1)).val + t.val - (p + 1) = t.val := by omega
      dsimp only [stdSimplex, SimplexHom.comp, SimplexHom.id, restrictRight, joinStdTo]
      split
      · rename_i hlt; exact False.elim (ht_gt hlt)
      · exact (congrArg (fun x : Fin (q + 1) => n + 1 + (β.toFun x).val - (n + 1)) (Fin.ext hsub)).trans (Nat.add_sub_cancel_left (n + 1) _)

/-- Transferring `MarkedHasLLP` across an isomorphism of morphisms in `MarkedSSet`. -/
lemma llp_of_iso {A B A' B' E S : MarkedSSet}
    {f : MarkedHom A B} {f' : MarkedHom A' B'} {p : MarkedHom E S}
    (eA_to : MarkedHom A A') (eA_from : MarkedHom A' A)
    (eB_to : MarkedHom B B') (eB_from : MarkedHom B' B)
    (hA_lr : MarkedHom.comp eA_from eA_to = MarkedHom.id A)
    (hB_lr : MarkedHom.comp eB_from eB_to = MarkedHom.id B)
    (hsq : MarkedHom.comp f' eA_to = MarkedHom.comp eB_to f)
    (hsq' : MarkedHom.comp f eA_from = MarkedHom.comp eB_from f')
    (hllp : MarkedHasLLP f' p) :
    MarkedHasLLP f p := by
  intro u v hcomm
  let u' : MarkedHom A' E := MarkedHom.comp u eA_from
  let v' : MarkedHom B' S := MarkedHom.comp v eB_from
  have hcomm' : MarkedHom.comp p u' = MarkedHom.comp v' f' := by
    apply markedHom_ext; intro n a'
    have h1 := congrArg (fun φ => φ.toSSetHom.app n (eA_from.toSSetHom.app n a')) hcomm
    have h2 := congrArg (fun φ => v.toSSetHom.app n (φ.toSSetHom.app n a')) hsq'
    exact h1.trans h2
  obtain ⟨h', hh'1, hh'2⟩ := hllp u' v' hcomm'
  refine ⟨MarkedHom.comp h' eB_to, ?_, ?_⟩
  · apply markedHom_ext; intro n a
    have h1 := congrArg (fun φ => h'.toSSetHom.app n (φ.toSSetHom.app n a)) hsq.symm
    have h2 := congrArg (fun φ => φ.toSSetHom.app n (eA_to.toSSetHom.app n a)) hh'1
    have h3 := congrArg (u.toSSetHom.app n) (congrArg (fun φ => φ.toSSetHom.app n a) hA_lr)
    exact (h1.trans h2).trans h3
  · apply markedHom_ext; intro n b
    have h1 := congrArg (fun φ => φ.toSSetHom.app n (eB_to.toSSetHom.app n b)) hh'2
    have h2 := congrArg (v.toSSetHom.app n) (congrArg (fun φ => φ.toSSetHom.app n b) hB_lr)
    exact h1.trans h2

/-- Simplicial-set isomorphism `(Λⁿ_k ⋆ Δᵐ) ⨿_{Λⁿ_k ⋆ ∂Δᵐ} (Δⁿ ⋆ ∂Δᵐ) ≅ Λ^{n+m+1}_k` for `1 ≤ n`. -/
lemma joinStdTo_inHorn_inl (n m : Nat) (hn : 1 ≤ n) (k : Fin (n + 1)) (r : Nat)
    (s : (ssetJoin (hornSimplex n k) (stdSimplex m)).obj r) :
    inHorn (n + m + 1) ⟨k.val, by omega⟩
      ((joinStdTo n m).app r ((ssetJoinMap (hornIncl n k) (SSetHom.id (stdSimplex m))).app r s)) := by
  cases s with
  | left α =>
    obtain ⟨v, hvk, hv⟩ := α.2
    refine ⟨⟨v.val, by omega⟩, fun heq => hvk (Fin.ext (congrArg (fun x : Fin (n + m + 2) => x.val) heq)), fun t heq => ?_⟩
    exact hv t (Fin.ext (congrArg (fun x : Fin (n + m + 2) => x.val) heq))
  | right β =>
    by_cases hk0 : k.val = 0
    · refine ⟨⟨1, by omega⟩, fun heq => by have := congrArg (fun x : Fin (n + m + 2) => x.val) heq; dsimp only at this; omega, fun t heq => ?_⟩
      have := congrArg (fun x : Fin (n + m + 2) => x.val) heq; dsimp only [ssetJoinMap, SSetHom.id, hornIncl, joinStdTo] at this; omega
    · refine ⟨⟨0, by omega⟩, fun heq => by have := congrArg (fun x : Fin (n + m + 2) => x.val) heq; dsimp only at this; omega, fun t heq => ?_⟩
      have := congrArg (fun x : Fin (n + m + 2) => x.val) heq; dsimp only [ssetJoinMap, SSetHom.id, hornIncl, joinStdTo] at this; omega
  | mid p q hlen α β =>
    obtain ⟨v, hvk, hv⟩ := α.2
    refine ⟨⟨v.val, by omega⟩, fun heq => hvk (Fin.ext (congrArg (fun x : Fin (n + m + 2) => x.val) heq)), fun t heq => ?_⟩
    have hval := congrArg (fun x : Fin (n + m + 2) => x.val) heq
    dsimp only [ssetJoinMap, hornIncl, joinStdTo] at hval
    by_cases ht : t.val ≤ p
    · simp only [dif_pos ht] at hval
      exact hv ⟨t.val, by omega⟩ (Fin.ext hval)
    · simp only [dif_neg ht] at hval
      have := v.isLt; omega

lemma joinStdTo_inHorn_inr (n m : Nat) (k : Fin (n + 1)) (r : Nat)
    (s : (ssetJoin (stdSimplex n) (boundarySimplex m)).obj r) :
    inHorn (n + m + 1) ⟨k.val, by omega⟩
      ((joinStdTo n m).app r ((ssetJoinMap (SSetHom.id (stdSimplex n)) (boundaryIncl m)).app r s)) := by
  cases s with
  | left α =>
    refine ⟨⟨n + 1, by omega⟩, fun heq => by have := congrArg (fun x : Fin (n + m + 2) => x.val) heq; dsimp only at this; omega, fun t heq => ?_⟩
    have := congrArg (fun x : Fin (n + m + 2) => x.val) heq; dsimp only [ssetJoinMap, SSetHom.id, boundaryIncl, joinStdTo] at this; have := (α.toFun t).isLt; omega
  | right β =>
    obtain ⟨v, hv⟩ := β.2
    refine ⟨⟨n + 1 + v.val, by omega⟩, fun heq => by have := congrArg (fun x : Fin (n + m + 2) => x.val) heq; dsimp only at this; omega, fun t heq => ?_⟩
    have := congrArg (fun x : Fin (n + m + 2) => x.val) heq; dsimp only [ssetJoinMap, boundaryIncl, joinStdTo] at this
    exact hv t (Fin.ext (by omega))
  | mid p q hlen α β =>
    obtain ⟨v, hv⟩ := β.2
    refine ⟨⟨n + 1 + v.val, by omega⟩, fun heq => by have := congrArg (fun x : Fin (n + m + 2) => x.val) heq; dsimp only at this; omega, fun t heq => ?_⟩
    have hval := congrArg (fun x : Fin (n + m + 2) => x.val) heq
    dsimp only [ssetJoinMap, boundaryIncl, joinStdTo] at hval
    by_cases ht : t.val ≤ p
    · simp only [dif_pos ht] at hval
      have := (α.toFun ⟨t.val, by omega⟩).isLt; omega
    · simp only [dif_neg ht] at hval
      exact hv ⟨t.val - (p + 1), by omega⟩ (Fin.ext (by omega))

/-- Lifting `joinStdFrom n m γ` into `Λⁿ_k ⋆ Δᵐ` when `γ` misses a vertex `v ≤ n` (`v ≠ k`). -/
def liftHornLeft (n m : Nat) (k : Fin (n + 1)) (r : Nat) (γ : SimplexHom r (n + m + 1))
    (hL : ∃ v : Fin (n + 1), v ≠ k ∧ ∀ t : Fin (r + 1), (γ.toFun t).val ≠ v.val) :
    (ssetJoin (hornSimplex n k) (stdSimplex m)).obj r :=
  match hs : (joinStdFrom n m).app r γ with
  | .left α =>
    .left ⟨α, by
      obtain ⟨v, hvk, hv⟩ := hL
      refine ⟨v, hvk, fun t heq => ?_⟩
      have htf := joinStdTo_from n m r γ
      rw [hs] at htf
      have hval := congrArg (fun φ : SimplexHom r (n + m + 1) => (φ.toFun t).val) htf
      dsimp only [joinStdTo] at hval
      exact hv t (hval.symm.trans (congrArg Fin.val heq))⟩
  | .right β => .right β
  | .mid p q hlen α β =>
    .mid p q hlen ⟨α, by
      obtain ⟨v, hvk, hv⟩ := hL
      refine ⟨v, hvk, fun t heq => ?_⟩
      have htf := joinStdTo_from n m r γ
      rw [hs] at htf
      have hval := congrArg (fun φ : SimplexHom r (n + m + 1) => (φ.toFun ⟨t.val, by omega⟩).val) htf
      dsimp only [joinStdTo] at hval
      have ht : t.val ≤ p := by omega
      simp only [dif_pos ht] at hval
      exact hv ⟨t.val, by omega⟩ (hval.symm.trans (congrArg Fin.val heq))⟩ β

lemma liftHornLeft_incl (n m : Nat) (k : Fin (n + 1)) (r : Nat) (γ : SimplexHom r (n + m + 1))
    (hL : ∃ v : Fin (n + 1), v ≠ k ∧ ∀ t : Fin (r + 1), (γ.toFun t).val ≠ v.val) :
    (ssetJoinMap (hornIncl n k) (SSetHom.id (stdSimplex m))).app r (liftHornLeft n m k r γ hL) =
      (joinStdFrom n m).app r γ := by
  unfold liftHornLeft
  split <;> (rename_i heq; exact heq.symm)

/-- Lifting `joinStdFrom n m γ` into `Δⁿ ⋆ ∂Δᵐ` when `γ` misses a vertex `n + 1 + v`. -/
def liftBoundaryRight (n m : Nat) (r : Nat) (γ : SimplexHom r (n + m + 1))
    (hR : ∃ v : Fin (m + 1), ∀ t : Fin (r + 1), (γ.toFun t).val ≠ n + 1 + v.val) :
    (ssetJoin (stdSimplex n) (boundarySimplex m)).obj r :=
  match hs : (joinStdFrom n m).app r γ with
  | .left α => .left α
  | .right β =>
    .right ⟨β, by
      obtain ⟨v, hv⟩ := hR
      refine ⟨v, fun t heq => ?_⟩
      have htf := joinStdTo_from n m r γ
      rw [hs] at htf
      have hval := congrArg (fun φ : SimplexHom r (n + m + 1) => (φ.toFun t).val) htf
      dsimp only [joinStdTo] at hval
      exact hv t (hval.symm.trans (congrArg (fun x : Fin (m + 1) => n + 1 + x.val) heq))⟩
  | .mid p q hlen α β =>
    .mid p q hlen α ⟨β, by
      obtain ⟨v, hv⟩ := hR
      refine ⟨v, fun t heq => ?_⟩
      have htf := joinStdTo_from n m r γ
      rw [hs] at htf
      have hval := congrArg (fun φ : SimplexHom r (n + m + 1) => (φ.toFun ⟨p + 1 + t.val, by omega⟩).val) htf
      dsimp only [joinStdTo] at hval
      have ht : ¬ p + 1 + t.val ≤ p := by omega
      simp only [dif_neg ht] at hval
      have hsub : (⟨p + 1 + t.val - (p + 1), by omega⟩ : Fin (q + 1)) = t := Fin.ext (by dsimp only; omega)
      rw [hsub] at hval
      exact hv ⟨p + 1 + t.val, by omega⟩ (hval.symm.trans (congrArg (fun x : Fin (m + 1) => n + 1 + x.val) heq))⟩

lemma liftBoundaryRight_incl (n m : Nat) (r : Nat) (γ : SimplexHom r (n + m + 1))
    (hR : ∃ v : Fin (m + 1), ∀ t : Fin (r + 1), (γ.toFun t).val ≠ n + 1 + v.val) :
    (ssetJoinMap (SSetHom.id (stdSimplex n)) (boundaryIncl m)).app r (liftBoundaryRight n m r γ hR) =
      (joinStdFrom n m).app r γ := by
  unfold liftBoundaryRight
  split <;> (rename_i heq; exact heq.symm)

/-- Lifting `joinStdFrom n m γ` into `Λⁿ_k ⋆ ∂Δᵐ` when both `hL` and `hR` hold. -/
def liftBoth (n m : Nat) (k : Fin (n + 1)) (r : Nat) (γ : SimplexHom r (n + m + 1))
    (hL : ∃ v : Fin (n + 1), v ≠ k ∧ ∀ t : Fin (r + 1), (γ.toFun t).val ≠ v.val)
    (hR : ∃ v : Fin (m + 1), ∀ t : Fin (r + 1), (γ.toFun t).val ≠ n + 1 + v.val) :
    (ssetJoin (hornSimplex n k) (boundarySimplex m)).obj r :=
  match hs : (joinStdFrom n m).app r γ with
  | .left α =>
    .left ⟨α, by
      obtain ⟨v, hvk, hv⟩ := hL
      refine ⟨v, hvk, fun t heq => ?_⟩
      have htf := joinStdTo_from n m r γ
      rw [hs] at htf
      have hval := congrArg (fun φ : SimplexHom r (n + m + 1) => (φ.toFun t).val) htf
      dsimp only [joinStdTo] at hval
      exact hv t (hval.symm.trans (congrArg Fin.val heq))⟩
  | .right β =>
    .right ⟨β, by
      obtain ⟨v, hv⟩ := hR
      refine ⟨v, fun t heq => ?_⟩
      have htf := joinStdTo_from n m r γ
      rw [hs] at htf
      have hval := congrArg (fun φ : SimplexHom r (n + m + 1) => (φ.toFun t).val) htf
      dsimp only [joinStdTo] at hval
      exact hv t (hval.symm.trans (congrArg (fun x : Fin (m + 1) => n + 1 + x.val) heq))⟩
  | .mid p q hlen α β =>
    .mid p q hlen
      ⟨α, by
        obtain ⟨v, hvk, hv⟩ := hL
        refine ⟨v, hvk, fun t heq => ?_⟩
        have htf := joinStdTo_from n m r γ
        rw [hs] at htf
        have hval := congrArg (fun φ : SimplexHom r (n + m + 1) => (φ.toFun ⟨t.val, by omega⟩).val) htf
        dsimp only [joinStdTo] at hval
        have ht : t.val ≤ p := by omega
        simp only [dif_pos ht] at hval
        exact hv ⟨t.val, by omega⟩ (hval.symm.trans (congrArg Fin.val heq))⟩
      ⟨β, by
        obtain ⟨v, hv⟩ := hR
        refine ⟨v, fun t heq => ?_⟩
        have htf := joinStdTo_from n m r γ
        rw [hs] at htf
        have hval := congrArg (fun φ : SimplexHom r (n + m + 1) => (φ.toFun ⟨p + 1 + t.val, by omega⟩).val) htf
        dsimp only [joinStdTo] at hval
        have ht : ¬ p + 1 + t.val ≤ p := by omega
        simp only [dif_neg ht] at hval
        have hsub : (⟨p + 1 + t.val - (p + 1), by omega⟩ : Fin (q + 1)) = t := Fin.ext (by dsimp only; omega)
        rw [hsub] at hval
        exact hv ⟨p + 1 + t.val, by omega⟩ (hval.symm.trans (congrArg (fun x : Fin (m + 1) => n + 1 + x.val) heq))⟩

lemma ssetJoinMap_horn_inj (n m : Nat) (k : Fin (n + 1)) (r : Nat)
    {s1 s2 : (ssetJoin (hornSimplex n k) (stdSimplex m)).obj r}
    (h : (ssetJoinMap (hornIncl n k) (SSetHom.id (stdSimplex m))).app r s1 =
         (ssetJoinMap (hornIncl n k) (SSetHom.id (stdSimplex m))).app r s2) :
    s1 = s2 := by
  cases s1 with
  | left a1 =>
    cases s2 with
    | left a2 => cases a1; cases a2; cases h; rfl
    | right _ => cases h
    | mid _ _ _ _ _ => cases h
  | right b1 =>
    cases s2 with
    | left _ => cases h
    | right b2 => cases h; rfl
    | mid _ _ _ _ _ => cases h
  | mid p1 q1 h1 a1 b1 =>
    cases s2 with
    | left _ => cases h
    | right _ => cases h
    | mid p2 q2 h2 a2 b2 =>
      dsimp only [ssetJoinMap, hornIncl, SSetHom.id] at h
      injection h with hp hq ha hb
      subst hp; subst hq; cases a1; cases a2; cases ha; cases hb; rfl

lemma ssetJoinMap_boundary_inj (n m : Nat) (r : Nat)
    {s1 s2 : (ssetJoin (stdSimplex n) (boundarySimplex m)).obj r}
    (h : (ssetJoinMap (SSetHom.id (stdSimplex n)) (boundaryIncl m)).app r s1 =
         (ssetJoinMap (SSetHom.id (stdSimplex n)) (boundaryIncl m)).app r s2) :
    s1 = s2 := by
  cases s1 with
  | left a1 =>
    cases s2 with
    | left a2 => cases h; rfl
    | right _ => cases h
    | mid _ _ _ _ _ => cases h
  | right b1 =>
    cases s2 with
    | left _ => cases h
    | right b2 => cases b1; cases b2; cases h; rfl
    | mid _ _ _ _ _ => cases h
  | mid p1 q1 h1 a1 b1 =>
    cases s2 with
    | left _ => cases h
    | right _ => cases h
    | mid p2 q2 h2 a2 b2 =>
      dsimp only [ssetJoinMap, boundaryIncl, SSetHom.id] at h
      injection h with hp hq ha hb
      subst hp; subst hq; cases b1; cases b2; cases ha; cases hb; rfl

/-- Underlying pushout-to-horn isomorphism on `ssetPushout`. -/
def joinHornPushoutTo (n m : Nat) (hn : 1 ≤ n) (k : Fin (n + 1)) :
    SSetHom
      (ssetPushout
        (ssetJoinMap (SSetHom.id (hornSimplex n k)) (boundaryIncl m))
        (ssetJoinMap (hornIncl n k) (SSetHom.id (boundarySimplex m))))
      (hornSimplex (n + m + 1) ⟨k.val, by omega⟩) where
  app := fun r =>
    Quot.lift
      (fun s =>
        match s with
        | Sum.inl sL =>
          ⟨(joinStdTo n m).app r ((ssetJoinMap (hornIncl n k) (SSetHom.id (stdSimplex m))).app r sL),
            joinStdTo_inHorn_inl n m hn k r sL⟩
        | Sum.inr sR =>
          ⟨(joinStdTo n m).app r ((ssetJoinMap (SSetHom.id (stdSimplex n)) (boundaryIncl m)).app r sR),
            joinStdTo_inHorn_inr n m k r sR⟩)
      (by
        intro s1 s2 hrel
        cases hrel with
        | glue a =>
          apply Subtype.ext
          cases a <;> rfl)
  natural := fun f q =>
    Quot.inductionOn q (fun s => by
      apply Subtype.ext
      cases s with
      | inl sL =>
        have h1 := (ssetJoinMap (hornIncl n k) (SSetHom.id (stdSimplex m))).natural f sL
        have h2 := (joinStdTo n m).natural f ((ssetJoinMap (hornIncl n k) (SSetHom.id (stdSimplex m))).app _ sL)
        exact (congrArg ((joinStdTo n m).app _) h1).trans h2
      | inr sR =>
        have h1 := (ssetJoinMap (SSetHom.id (stdSimplex n)) (boundaryIncl m)).natural f sR
        have h2 := (joinStdTo n m).natural f ((ssetJoinMap (SSetHom.id (stdSimplex n)) (boundaryIncl m)).app _ sR)
        exact (congrArg ((joinStdTo n m).app _) h1).trans h2)

open Classical

/-- Helper for `joinHornPushoutFrom` taking an explicit `SimplexHom`. -/
noncomputable def joinHornPushoutFromApp (n m : Nat) (k : Fin (n + 1)) (r : Nat)
    (γ : SimplexHom r (n + m + 1)) (hγ : inHorn (n + m + 1) ⟨k.val, by omega⟩ γ) :
    (ssetPushout
      (ssetJoinMap (SSetHom.id (hornSimplex n k)) (boundaryIncl m))
      (ssetJoinMap (hornIncl n k) (SSetHom.id (boundarySimplex m)))).obj r :=
  if hL : ∃ v : Fin (n + 1), v ≠ k ∧ ∀ t : Fin (r + 1), (γ.toFun t).val ≠ v.val then
    Quot.mk _ (Sum.inl (liftHornLeft n m k r γ hL))
  else
    have hR : ∃ v : Fin (m + 1), ∀ t : Fin (r + 1), (γ.toFun t).val ≠ n + 1 + v.val := by
      obtain ⟨v, hvk, hv⟩ := hγ
      by_cases hvn : v.val ≤ n
      · exfalso; apply hL
        refine ⟨⟨v.val, by omega⟩, fun heq => hvk (Fin.ext (congrArg (fun x : Fin (n + 1) => x.val) heq)), fun t heq => ?_⟩
        exact hv t (Fin.ext heq)
      · refine ⟨⟨v.val - (n + 1), by omega⟩, fun t heq => ?_⟩
        exact hv t (Fin.ext (by dsimp only at heq; omega))
    Quot.mk _ (Sum.inr (liftBoundaryRight n m r γ hR))

lemma joinHornPushoutFromApp_pos (n m : Nat) (k : Fin (n + 1)) (r : Nat)
    (γ : SimplexHom r (n + m + 1)) (hγ : inHorn (n + m + 1) ⟨k.val, by omega⟩ γ)
    (hL : ∃ v : Fin (n + 1), v ≠ k ∧ ∀ t : Fin (r + 1), (γ.toFun t).val ≠ v.val) :
    joinHornPushoutFromApp n m k r γ hγ = Quot.mk _ (Sum.inl (liftHornLeft n m k r γ hL)) :=
  dif_pos hL

lemma joinHornPushoutFromApp_neg (n m : Nat) (k : Fin (n + 1)) (r : Nat)
    (γ : SimplexHom r (n + m + 1)) (hγ : inHorn (n + m + 1) ⟨k.val, by omega⟩ γ)
    (hL : ¬ ∃ v : Fin (n + 1), v ≠ k ∧ ∀ t : Fin (r + 1), (γ.toFun t).val ≠ v.val)
    (hR : ∃ v : Fin (m + 1), ∀ t : Fin (r + 1), (γ.toFun t).val ≠ n + 1 + v.val) :
    joinHornPushoutFromApp n m k r γ hγ = Quot.mk _ (Sum.inr (liftBoundaryRight n m r γ hR)) :=
  dif_neg hL

/-- Underlying horn-to-pushout inverse isomorphism on `ssetPushout`. -/
noncomputable def joinHornPushoutFrom (n m : Nat) (k : Fin (n + 1)) :
    SSetHom
      (hornSimplex (n + m + 1) ⟨k.val, by omega⟩)
      (ssetPushout
        (ssetJoinMap (SSetHom.id (hornSimplex n k)) (boundaryIncl m))
        (ssetJoinMap (hornIncl n k) (SSetHom.id (boundarySimplex m)))) where
  app := fun r γ => joinHornPushoutFromApp n m k r γ.1 γ.2
  natural := fun {r' r} f γ => by
    cases γ with
    | mk γ0 hγ0 =>
    have hglue_both : ∀ (δ : SimplexHom r' (n + m + 1))
        (hL : ∃ v : Fin (n + 1), v ≠ k ∧ ∀ t, (δ.toFun t).val ≠ v.val)
        (hR : ∃ v : Fin (m + 1), ∀ t, (δ.toFun t).val ≠ n + 1 + v.val),
        Quot.mk (SSetPushoutRel
          (ssetJoinMap (SSetHom.id (hornSimplex n k)) (boundaryIncl m))
          (ssetJoinMap (hornIncl n k) (SSetHom.id (boundarySimplex m))) r')
          (Sum.inl (liftHornLeft n m k r' δ hL)) =
        Quot.mk _ (Sum.inr (liftBoundaryRight n m r' δ hR)) := by
      intro δ hL hR
      have hg := Quot.sound (SSetPushoutRel.glue
        (f := ssetJoinMap (SSetHom.id (hornSimplex n k)) (boundaryIncl m))
        (g := ssetJoinMap (hornIncl n k) (SSetHom.id (boundarySimplex m)))
        (liftBoth n m k r' δ hL hR))
      have h1 : (ssetJoinMap (SSetHom.id (hornSimplex n k)) (boundaryIncl m)).app r' (liftBoth n m k r' δ hL hR) =
          liftHornLeft n m k r' δ hL := by
        apply ssetJoinMap_horn_inj n m k r'
        rw [liftHornLeft_incl]
        unfold liftBoth; split <;> (rename_i heq; exact heq.symm)
      have h2 : (ssetJoinMap (hornIncl n k) (SSetHom.id (boundarySimplex m))).app r' (liftBoth n m k r' δ hL hR) =
          liftBoundaryRight n m r' δ hR := by
        apply ssetJoinMap_boundary_inj n m r'
        rw [liftBoundaryRight_incl]
        unfold liftBoth; split <;> (rename_i heq; exact heq.symm)
      rw [h1, h2] at hg; exact hg
    change joinHornPushoutFromApp n m k r' (SimplexHom.comp γ0 f) _ =
      (ssetPushout _ _).map f (joinHornPushoutFromApp n m k r γ0 hγ0)
    by_cases hL : ∃ v : Fin (n + 1), v ≠ k ∧ ∀ t : Fin (r + 1), (γ0.toFun t).val ≠ v.val
    · have hL' : ∃ v : Fin (n + 1), v ≠ k ∧ ∀ t : Fin (r' + 1), ((SimplexHom.comp γ0 f).toFun t).val ≠ v.val := by
        obtain ⟨v, hvk, hv⟩ := hL; exact ⟨v, hvk, fun t => hv (f.toFun t)⟩
      refine (joinHornPushoutFromApp_pos n m k r' _ _ hL').trans
        (Eq.trans ?_ (congrArg ((ssetPushout _ _).map f) (joinHornPushoutFromApp_pos n m k r _ _ hL)).symm)
      congr 1; congr 1
      apply ssetJoinMap_horn_inj n m k r'
      rw [liftHornLeft_incl, (ssetJoinMap (hornIncl n k) (SSetHom.id (stdSimplex m))).natural f, liftHornLeft_incl]
      exact (joinStdFrom n m).natural f γ0
    · have hR : ∃ v : Fin (m + 1), ∀ t : Fin (r + 1), (γ0.toFun t).val ≠ n + 1 + v.val := by
        obtain ⟨v, hvk, hv⟩ := hγ0
        by_cases hvn : v.val ≤ n
        · exfalso; apply hL
          exact ⟨⟨v.val, by omega⟩, fun heq => hvk (Fin.ext (congrArg (fun x : Fin (n + 1) => x.val) heq)), fun t heq => hv t (Fin.ext heq)⟩
        · exact ⟨⟨v.val - (n + 1), by omega⟩, fun t heq => hv t (Fin.ext (by dsimp only at heq; omega))⟩
      have hR' : ∃ v : Fin (m + 1), ∀ t : Fin (r' + 1), ((SimplexHom.comp γ0 f).toFun t).val ≠ n + 1 + v.val := by
        obtain ⟨v, hv⟩ := hR; exact ⟨v, fun t => hv (f.toFun t)⟩
      have hmapR : (ssetJoin (stdSimplex n) (boundarySimplex m)).map f (liftBoundaryRight n m r γ0 hR) =
          liftBoundaryRight n m r' (SimplexHom.comp γ0 f) hR' := by
        apply ssetJoinMap_boundary_inj n m r'
        rw [liftBoundaryRight_incl, (ssetJoinMap (SSetHom.id (stdSimplex n)) (boundaryIncl m)).natural f, liftBoundaryRight_incl]
        exact ((joinStdFrom n m).natural f γ0).symm
      by_cases hL' : ∃ v : Fin (n + 1), v ≠ k ∧ ∀ t : Fin (r' + 1), ((SimplexHom.comp γ0 f).toFun t).val ≠ v.val
      · refine (joinHornPushoutFromApp_pos n m k r' _ _ hL').trans
          (Eq.trans ?_ (congrArg ((ssetPushout _ _).map f) (joinHornPushoutFromApp_neg n m k r _ _ hL hR)).symm)
        exact (hglue_both (SimplexHom.comp γ0 f) hL' hR').trans (congrArg (fun x => Quot.mk _ (Sum.inr x)) hmapR.symm)
      · refine (joinHornPushoutFromApp_neg n m k r' _ _ hL' hR').trans
          (Eq.trans ?_ (congrArg ((ssetPushout _ _).map f) (joinHornPushoutFromApp_neg n m k r _ _ hL hR)).symm)
        exact congrArg (fun x => Quot.mk _ (Sum.inr x)) hmapR.symm

lemma joinHornPushoutFrom_to (n m : Nat) (hn : 1 ≤ n) (k : Fin (n + 1)) (r : Nat)
    (q : (ssetPushout
      (ssetJoinMap (SSetHom.id (hornSimplex n k)) (boundaryIncl m))
      (ssetJoinMap (hornIncl n k) (SSetHom.id (boundarySimplex m)))).obj r) :
    (joinHornPushoutFrom n m k).app r ((joinHornPushoutTo n m hn k).app r q) = q := by
  refine Quot.inductionOn q (fun s => ?_)
  cases s with
  | inl sL =>
    let γ : SimplexHom r (n + m + 1) := (joinStdTo n m).app r ((ssetJoinMap (hornIncl n k) (SSetHom.id (stdSimplex m))).app r sL)
    have hL : ∃ v : Fin (n + 1), v ≠ k ∧ ∀ t : Fin (r + 1), (γ.toFun t).val ≠ v.val := by
      cases sL with
      | left α =>
        obtain ⟨v, hvk, hv⟩ := α.2
        exact ⟨v, hvk, fun t heq => hv t (Fin.ext heq)⟩
      | right β =>
        by_cases hk0 : k.val = 0
        · refine ⟨⟨1, by omega⟩, fun heq => by have := congrArg (fun x : Fin (n + 1) => x.val) heq; dsimp only at this; omega, fun t heq => ?_⟩
          dsimp only [γ, ssetJoinMap, SSetHom.id, hornIncl, joinStdTo] at heq; omega
        · refine ⟨⟨0, by omega⟩, fun heq => by have := congrArg (fun x : Fin (n + 1) => x.val) heq; dsimp only at this; omega, fun t heq => ?_⟩
          dsimp only [γ, ssetJoinMap, SSetHom.id, hornIncl, joinStdTo] at heq; omega
      | mid p q hlen α β =>
        obtain ⟨v, hvk, hv⟩ := α.2
        refine ⟨v, hvk, fun t heq => ?_⟩
        dsimp only [γ, ssetJoinMap, hornIncl, joinStdTo] at heq
        by_cases ht : t.val ≤ p
        · simp only [dif_pos ht] at heq; exact hv ⟨t.val, by omega⟩ (Fin.ext heq)
        · simp only [dif_neg ht] at heq; have := v.isLt; omega
    refine (joinHornPushoutFromApp_pos n m k r γ (joinStdTo_inHorn_inl n m hn k r sL) hL).trans ?_
    congr 1; congr 1
    apply ssetJoinMap_horn_inj n m k r
    exact (liftHornLeft_incl n m k r γ hL).trans (joinStdFrom_to n m r _)
  | inr sR =>
    let γ : SimplexHom r (n + m + 1) := (joinStdTo n m).app r ((ssetJoinMap (SSetHom.id (stdSimplex n)) (boundaryIncl m)).app r sR)
    have hR : ∃ v : Fin (m + 1), ∀ t : Fin (r + 1), (γ.toFun t).val ≠ n + 1 + v.val := by
      cases sR with
      | left α =>
        exact ⟨⟨0, Nat.zero_lt_succ m⟩, fun t heq => by dsimp only [γ, ssetJoinMap, SSetHom.id, boundaryIncl, joinStdTo] at heq; have := (α.toFun t).isLt; omega⟩
      | right β =>
        obtain ⟨v, hv⟩ := β.2
        exact ⟨v, fun t heq => by dsimp only [γ, ssetJoinMap, boundaryIncl, joinStdTo] at heq; exact hv t (Fin.ext (by omega))⟩
      | mid p q hlen α β =>
        obtain ⟨v, hv⟩ := β.2
        refine ⟨v, fun t heq => ?_⟩
        dsimp only [γ, ssetJoinMap, boundaryIncl, joinStdTo] at heq
        by_cases ht : t.val ≤ p
        · simp only [dif_pos ht] at heq; have := (α.toFun ⟨t.val, by omega⟩).isLt; omega
        · simp only [dif_neg ht] at heq; exact hv ⟨t.val - (p + 1), by omega⟩ (Fin.ext (by omega))
    by_cases hL : ∃ v : Fin (n + 1), v ≠ k ∧ ∀ t : Fin (r + 1), (γ.toFun t).val ≠ v.val
    · refine (joinHornPushoutFromApp_pos n m k r γ (joinStdTo_inHorn_inr n m k r sR) hL).trans ?_
      have hg := Quot.sound (SSetPushoutRel.glue
        (f := ssetJoinMap (SSetHom.id (hornSimplex n k)) (boundaryIncl m))
        (g := ssetJoinMap (hornIncl n k) (SSetHom.id (boundarySimplex m)))
        (liftBoth n m k r γ hL hR))
      have h1 : (ssetJoinMap (SSetHom.id (hornSimplex n k)) (boundaryIncl m)).app r (liftBoth n m k r γ hL hR) =
          liftHornLeft n m k r γ hL := by
        apply ssetJoinMap_horn_inj n m k r
        rw [liftHornLeft_incl]; unfold liftBoth; split <;> (rename_i heq; exact heq.symm)
      have h2 : (ssetJoinMap (hornIncl n k) (SSetHom.id (boundarySimplex m))).app r (liftBoth n m k r γ hL hR) = sR := by
        apply ssetJoinMap_boundary_inj n m r
        have hb : (ssetJoinMap (SSetHom.id (stdSimplex n)) (boundaryIncl m)).app r
            ((ssetJoinMap (hornIncl n k) (SSetHom.id (boundarySimplex m))).app r (liftBoth n m k r γ hL hR)) =
            (joinStdFrom n m).app r γ := by
          unfold liftBoth; split <;> (rename_i heq; exact heq.symm)
        exact hb.trans (joinStdFrom_to n m r _)
      rw [h1, h2] at hg; exact hg
    · refine (joinHornPushoutFromApp_neg n m k r γ (joinStdTo_inHorn_inr n m k r sR) hL hR).trans ?_
      congr 1; congr 1
      apply ssetJoinMap_boundary_inj n m r
      exact (liftBoundaryRight_incl n m r γ hR).trans (joinStdFrom_to n m r _)

/-- Case 1: `(Λⁿ_k)♭ ⋆̂ (∂Δᵐ)♭` (`0 < k < n`) has LLP against any `p` with `HasRLPMarkedAnodyneGen p`. -/
lemma llp_pushoutJoin_innerHorn_boundary {E S : MarkedSSet} (p : MarkedHom E S)
    (hp : HasRLPMarkedAnodyneGen p) (n m : Nat) (k : Fin (n + 1)) (hk0 : 0 < k.val) (hkn : k.val < n) :
    MarkedHasLLP (pushoutJoin (MarkedHom.flatMap (hornIncl n k)) (MarkedHom.flatMap (boundaryIncl m))) p := by
  have hn : 1 ≤ n := by omega
  let eB_to : MarkedHom (markedJoin (MarkedSSet.flat (stdSimplex n)) (MarkedSSet.flat (stdSimplex m)))
      (MarkedSSet.flat (stdSimplex (n + m + 1))) := {
    toSSetHom := joinStdTo n m
    map_marked := fun {s} hs => by
      cases s with
      | left α =>
        obtain ⟨x, hx⟩ := hs
        exact ⟨(joinStdTo n m).app 0 (.left x), by rw [← (joinStdTo n m).natural deg0Hom (.left x), ← hx]; rfl⟩
      | right β =>
        obtain ⟨y, hy⟩ := hs
        exact ⟨(joinStdTo n m).app 0 (.right y), by rw [← (joinStdTo n m).natural deg0Hom (.right y), ← hy]; rfl⟩
      | mid _ _ _ _ _ => exact False.elim hs
  }
  let eB_from : MarkedHom (MarkedSSet.flat (stdSimplex (n + m + 1)))
      (markedJoin (MarkedSSet.flat (stdSimplex n)) (MarkedSSet.flat (stdSimplex m))) := {
    toSSetHom := joinStdFrom n m
    map_marked := fun {γ} hγ => by
      obtain ⟨v, hv⟩ := hγ
      rw [← hv, (joinStdFrom n m).natural deg0Hom v]
      exact (markedJoin (MarkedSSet.flat (stdSimplex n)) (MarkedSSet.flat (stdSimplex m))).marked_deg _
  }
  let eA_to : MarkedHom
      (markedPushout
        (markedJoinMap (MarkedHom.id (MarkedSSet.flat (hornSimplex n k))) (MarkedHom.flatMap (boundaryIncl m)))
        (markedJoinMap (MarkedHom.flatMap (hornIncl n k)) (MarkedHom.id (MarkedSSet.flat (boundarySimplex m)))))
      (MarkedSSet.flat (hornSimplex (n + m + 1) ⟨k.val, by omega⟩)) := {
    toSSetHom := joinHornPushoutTo n m hn k
    map_marked := fun {q} hq => by
      rcases hq with ⟨sL, hsL, rfl⟩ | ⟨sR, hsR, rfl⟩
      · cases sL with
        | left α =>
          obtain ⟨x, hx⟩ := hsL
          exact ⟨(joinHornPushoutTo n m hn k).app 0 (Quot.mk _ (Sum.inl (.left x))),
            by rw [← (joinHornPushoutTo n m hn k).natural deg0Hom (Quot.mk _ (Sum.inl (.left x))), ← hx]; rfl⟩
        | right β =>
          obtain ⟨y, hy⟩ := hsL
          exact ⟨(joinHornPushoutTo n m hn k).app 0 (Quot.mk _ (Sum.inl (.right y))),
            by rw [← (joinHornPushoutTo n m hn k).natural deg0Hom (Quot.mk _ (Sum.inl (.right y))), ← hy]; rfl⟩
        | mid _ _ _ _ _ => exact False.elim hsL
      · cases sR with
        | left α =>
          obtain ⟨x, hx⟩ := hsR
          exact ⟨(joinHornPushoutTo n m hn k).app 0 (Quot.mk _ (Sum.inr (.left x))),
            by rw [← (joinHornPushoutTo n m hn k).natural deg0Hom (Quot.mk _ (Sum.inr (.left x))), ← hx]; rfl⟩
        | right β =>
          obtain ⟨y, hy⟩ := hsR
          exact ⟨(joinHornPushoutTo n m hn k).app 0 (Quot.mk _ (Sum.inr (.right y))),
            by rw [← (joinHornPushoutTo n m hn k).natural deg0Hom (Quot.mk _ (Sum.inr (.right y))), ← hy]; rfl⟩
        | mid _ _ _ _ _ => exact False.elim hsR
  }
  let eA_from : MarkedHom
      (MarkedSSet.flat (hornSimplex (n + m + 1) ⟨k.val, by omega⟩))
      (markedPushout
        (markedJoinMap (MarkedHom.id (MarkedSSet.flat (hornSimplex n k))) (MarkedHom.flatMap (boundaryIncl m)))
        (markedJoinMap (MarkedHom.flatMap (hornIncl n k)) (MarkedHom.id (MarkedSSet.flat (boundarySimplex m))))) := {
    toSSetHom := joinHornPushoutFrom n m k
    map_marked := fun {γ} hγ => by
      obtain ⟨v, hv⟩ := hγ
      rw [← hv, (joinHornPushoutFrom n m k).natural deg0Hom v]
      exact (markedPushout _ _).marked_deg _
  }
  exact llp_of_iso eA_to eA_from eB_to eB_from
    (markedHom_ext fun r q => joinHornPushoutFrom_to n m hn k r q)
    (markedHom_ext fun r s => joinStdFrom_to n m r s)
    (markedHom_ext fun r q => Quot.inductionOn q fun s => by cases s <;> rfl)
    (markedHom_ext fun r γ => by
      cases γ with
      | mk γ0 hγ0 =>
      by_cases hL : ∃ v : Fin (n + 1), v ≠ k ∧ ∀ t : Fin (r + 1), (γ0.toFun t).val ≠ v.val
      · have h := joinHornPushoutFromApp_pos n m k r γ0 hγ0 hL
        exact (congrArg ((pushoutJoin (MarkedHom.flatMap (hornIncl n k)) (MarkedHom.flatMap (boundaryIncl m))).toSSetHom.app r) h).trans
          (liftHornLeft_incl n m k r γ0 hL)
      · have hR : ∃ v : Fin (m + 1), ∀ t : Fin (r + 1), (γ0.toFun t).val ≠ n + 1 + v.val := by
          obtain ⟨v, hvk, hv⟩ := hγ0
          by_cases hvn : v.val ≤ n
          · exfalso; apply hL
            exact ⟨⟨v.val, by omega⟩, fun heq => hvk (Fin.ext (congrArg (fun x : Fin (n + 1) => x.val) heq)), fun t heq => hv t (Fin.ext heq)⟩
          · exact ⟨⟨v.val - (n + 1), by omega⟩, fun t heq => hv t (Fin.ext (by dsimp only at heq; omega))⟩
        have h := joinHornPushoutFromApp_neg n m k r γ0 hγ0 hL hR
        exact (congrArg ((pushoutJoin (MarkedHom.flatMap (hornIncl n k)) (MarkedHom.flatMap (boundaryIncl m))).toSSetHom.app r) h).trans
          (liftBoundaryRight_incl n m r γ0 hR))
    (hp.1 (n + m + 1) ⟨k.val, by omega⟩ hk0 (by dsimp only; omega))

/-- Case 2: `(Λⁿ_0, {01}) ⋆̂ (∂Δᵐ)♭` (`1 ≤ n`) has LLP against any `p` with `HasRLPMarkedAnodyneGen p`. -/
lemma llp_pushoutJoin_leftHorn_boundary {E S : MarkedSSet} (p : MarkedHom E S)
    (hp : HasRLPMarkedAnodyneGen p) (n m : Nat) (hn : 1 ≤ n) :
    MarkedHasLLP (pushoutJoin (markedLeftHornIncl n hn) (MarkedHom.flatMap (boundaryIncl m))) p := by
  let k0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  have hnm : 1 ≤ n + m + 1 := by omega
  have h01_to : (joinStdTo n m).app 1 (.left (edge01 n hn)) = edge01 (n + m + 1) hnm := by
    apply simplexHom_ext; intro t; rfl
  have h01_from : (joinStdFrom n m).app 1 (edge01 (n + m + 1) hnm) = .left (edge01 n hn) := by
    rw [← h01_to, joinStdFrom_to]
  let eB_to : MarkedHom (markedJoin (deltaMarked01 n hn) (MarkedSSet.flat (stdSimplex m)))
      (deltaMarked01 (n + m + 1) hnm) := {
    toSSetHom := joinStdTo n m
    map_marked := fun {s} hs => by
      cases s with
      | left α =>
        rcases hs with ⟨x, hx⟩ | h01
        · exact Or.inl ⟨(joinStdTo n m).app 0 (.left x), by rw [← (joinStdTo n m).natural deg0Hom (.left x), ← hx]; rfl⟩
        · exact Or.inr (by rw [h01]; exact h01_to)
      | right β =>
        obtain ⟨y, hy⟩ := hs
        exact Or.inl ⟨(joinStdTo n m).app 0 (.right y), by rw [← (joinStdTo n m).natural deg0Hom (.right y), ← hy]; rfl⟩
      | mid _ _ _ _ _ => exact False.elim hs
  }
  let eB_from : MarkedHom (deltaMarked01 (n + m + 1) hnm)
      (markedJoin (deltaMarked01 n hn) (MarkedSSet.flat (stdSimplex m))) := {
    toSSetHom := joinStdFrom n m
    map_marked := fun {γ} hγ => by
      rcases hγ with ⟨v, hv⟩ | h01
      · rw [← hv, (joinStdFrom n m).natural deg0Hom v]
        exact (markedJoin (deltaMarked01 n hn) (MarkedSSet.flat (stdSimplex m))).marked_deg _
      · rw [h01, h01_from]
        exact Or.inr rfl
  }
  let eA_to : MarkedHom
      (markedPushout
        (markedJoinMap (MarkedHom.id (horn0Marked01 n hn)) (MarkedHom.flatMap (boundaryIncl m)))
        (markedJoinMap (markedLeftHornIncl n hn) (MarkedHom.id (MarkedSSet.flat (boundarySimplex m)))))
      (horn0Marked01 (n + m + 1) hnm) := {
    toSSetHom := joinHornPushoutTo n m hn k0
    map_marked := fun {q} hq => by
      rcases hq with ⟨sL, hsL, rfl⟩ | ⟨sR, hsR, rfl⟩
      · cases sL with
        | left α =>
          rcases hsL with ⟨x, hx⟩ | h01
          · exact Or.inl ⟨(joinHornPushoutTo n m hn k0).app 0 (Quot.mk _ (Sum.inl (.left x))),
              by rw [← (joinHornPushoutTo n m hn k0).natural deg0Hom (Quot.mk _ (Sum.inl (.left x))), ← hx]; rfl⟩
          · exact Or.inr (by change (joinStdTo n m).app 1 (.left α.1) = _; rw [h01]; exact h01_to)
        | right β =>
          obtain ⟨y, hy⟩ := hsL
          exact Or.inl ⟨(joinHornPushoutTo n m hn k0).app 0 (Quot.mk _ (Sum.inl (.right y))),
            by rw [← (joinHornPushoutTo n m hn k0).natural deg0Hom (Quot.mk _ (Sum.inl (.right y))), ← hy]; rfl⟩
        | mid _ _ _ _ _ => exact False.elim hsL
      · cases sR with
        | left α =>
          rcases hsR with ⟨x, hx⟩ | h01
          · exact Or.inl ⟨(joinHornPushoutTo n m hn k0).app 0 (Quot.mk _ (Sum.inr (.left x))),
              by rw [← (joinHornPushoutTo n m hn k0).natural deg0Hom (Quot.mk _ (Sum.inr (.left x))), ← hx]; rfl⟩
          · exact Or.inr (by change (joinStdTo n m).app 1 (.left α) = _; rw [h01]; exact h01_to)
        | right β =>
          obtain ⟨y, hy⟩ := hsR
          exact Or.inl ⟨(joinHornPushoutTo n m hn k0).app 0 (Quot.mk _ (Sum.inr (.right y))),
            by rw [← (joinHornPushoutTo n m hn k0).natural deg0Hom (Quot.mk _ (Sum.inr (.right y))), ← hy]; rfl⟩
        | mid _ _ _ _ _ => exact False.elim hsR
  }
  let eA_from : MarkedHom
      (horn0Marked01 (n + m + 1) hnm)
      (markedPushout
        (markedJoinMap (MarkedHom.id (horn0Marked01 n hn)) (MarkedHom.flatMap (boundaryIncl m)))
        (markedJoinMap (markedLeftHornIncl n hn) (MarkedHom.id (MarkedSSet.flat (boundarySimplex m))))) := {
    toSSetHom := joinHornPushoutFrom n m k0
    map_marked := fun {γ} hγ => by
      rcases hγ with ⟨v, hv⟩ | h01
      · rw [← hv, (joinHornPushoutFrom n m k0).natural deg0Hom v]
        exact (markedPushout _ _).marked_deg _
      · cases γ with
        | mk γ0 hγ0 =>
        dsimp only at h01
        by_cases hL : ∃ v : Fin (n + 1), v ≠ k0 ∧ ∀ t : Fin 2, (γ0.toFun t).val ≠ v.val
        · refine Or.inl ⟨liftHornLeft n m k0 1 γ0 hL, ?_, (joinHornPushoutFromApp_pos n m k0 1 γ0 hγ0 hL).symm⟩
          have hincl := (liftHornLeft_incl n m k0 1 γ0 hL).trans ((congrArg ((joinStdFrom n m).app 1) h01).trans h01_from)
          cases hres : liftHornLeft n m k0 1 γ0 hL with
          | left α =>
            rw [hres] at hincl
            exact Or.inr (by dsimp only [ssetJoinMap, hornIncl] at hincl; injection hincl)
          | right β => rw [hres] at hincl; cases hincl
          | mid _ _ _ _ _ => rw [hres] at hincl; cases hincl
        · have hR : ∃ v : Fin (m + 1), ∀ t : Fin 2, (γ0.toFun t).val ≠ n + 1 + v.val := by
            obtain ⟨v, hvk, hv⟩ := hγ0
            by_cases hvn : v.val ≤ n
            · exfalso; apply hL
              exact ⟨⟨v.val, by omega⟩, fun heq => hvk (Fin.ext (congrArg (fun x : Fin (n + 1) => x.val) heq)), fun t heq => hv t (Fin.ext heq)⟩
            · exact ⟨⟨v.val - (n + 1), by omega⟩, fun t heq => hv t (Fin.ext (by dsimp only at heq; omega))⟩
          refine Or.inr ⟨liftBoundaryRight n m 1 γ0 hR, ?_, (joinHornPushoutFromApp_neg n m k0 1 γ0 hγ0 hL hR).symm⟩
          have hincl := (liftBoundaryRight_incl n m 1 γ0 hR).trans ((congrArg ((joinStdFrom n m).app 1) h01).trans h01_from)
          cases hres : liftBoundaryRight n m 1 γ0 hR with
          | left α =>
            rw [hres] at hincl
            exact Or.inr (by dsimp only [ssetJoinMap, hornIncl] at hincl; injection hincl)
          | right β => rw [hres] at hincl; cases hincl
          | mid _ _ _ _ _ => rw [hres] at hincl; cases hincl
  }
  exact llp_of_iso eA_to eA_from eB_to eB_from
    (markedHom_ext fun r q => joinHornPushoutFrom_to n m hn k0 r q)
    (markedHom_ext fun r s => joinStdFrom_to n m r s)
    (markedHom_ext fun r q => Quot.inductionOn q fun s => by cases s <;> rfl)
    (markedHom_ext fun r γ => by
      cases γ with
      | mk γ0 hγ0 =>
      by_cases hL : ∃ v : Fin (n + 1), v ≠ k0 ∧ ∀ t : Fin (r + 1), (γ0.toFun t).val ≠ v.val
      · have h := joinHornPushoutFromApp_pos n m k0 r γ0 hγ0 hL
        exact (congrArg ((pushoutJoin (markedLeftHornIncl n hn) (MarkedHom.flatMap (boundaryIncl m))).toSSetHom.app r) h).trans
          (liftHornLeft_incl n m k0 r γ0 hL)
      · have hR : ∃ v : Fin (m + 1), ∀ t : Fin (r + 1), (γ0.toFun t).val ≠ n + 1 + v.val := by
          obtain ⟨v, hvk, hv⟩ := hγ0
          by_cases hvn : v.val ≤ n
          · exfalso; apply hL
            exact ⟨⟨v.val, by omega⟩, fun heq => hvk (Fin.ext (congrArg (fun x : Fin (n + 1) => x.val) heq)), fun t heq => hv t (Fin.ext heq)⟩
          · exact ⟨⟨v.val - (n + 1), by omega⟩, fun t heq => hv t (Fin.ext (by dsimp only at heq; omega))⟩
        have h := joinHornPushoutFromApp_neg n m k0 r γ0 hγ0 hL hR
        exact (congrArg ((pushoutJoin (markedLeftHornIncl n hn) (MarkedHom.flatMap (boundaryIncl m))).toSSetHom.app r) h).trans
          (liftBoundaryRight_incl n m r γ0 hR))
    (hp.2.1 (n + m + 1) hnm)

/-- Part B: If `i` is marked anodyne and `j` is a marked cofibration, then `i ⋆̂ j` is marked anodyne. -/
lemma partB {A B C D : MarkedSSet} (i : MarkedHom A B) (j : MarkedHom C D)
    (hi : IsMarkedAnodyne i) (hj : IsMarkedCofibration j) :
    IsMarkedAnodyne (pushoutJoin i j) := by
  intro E S p hp u v hcomm
  refine llp_pushoutJoin_of_right i j p u v hcomm (hi _ _ _ ?_)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n k hk0 hkn
    refine llp_right_of_pushoutJoin _ j p _ (fun u1 v1 hc1 =>
      llp_pushoutJoin_of_left _ j p u1 v1 hc1 (hj _ _ _ ⟨?_, ?_⟩))
    · intro m
      exact llp_left_of_pushoutJoin _ _ p _ (llp_pushoutJoin_innerHorn_boundary p hp n m k hk0 hkn)
    · exact llp_left_of_pushoutJoin _ _ p _ (llp_pushoutJoin_of_id_right _ (flatToSharp (stdSimplex 1)) p rfl fun _ _ => rfl)
  · intro n hn
    refine llp_right_of_pushoutJoin _ j p _ (fun u1 v1 hc1 =>
      llp_pushoutJoin_of_left _ j p u1 v1 hc1 (hj _ _ _ ⟨?_, ?_⟩))
    · intro m
      exact llp_left_of_pushoutJoin _ _ p _ (llp_pushoutJoin_leftHorn_boundary p hp n m hn)
    · exact llp_left_of_pushoutJoin _ _ p _ (llp_pushoutJoin_of_id_right _ (flatToSharp (stdSimplex 1)) p rfl fun _ _ => rfl)
  · exact llp_right_of_pushoutJoin twoOfThreeIncl j p _
      (llp_pushoutJoin_of_id_left twoOfThreeIncl j p rfl fun _ _ => rfl)
  · intro K _
    exact llp_right_of_pushoutJoin (flatToSharp K) j p _
      (llp_pushoutJoin_of_id_left (flatToSharp K) j p rfl fun _ _ => rfl)

end OMA.S_mo_454496

theorem OMA.solution : type_of% @OMA.S_mo_454496.main :=
  ⟨OMA.S_mo_454496.partA1, OMA.S_mo_454496.partA2, OMA.S_mo_454496.partA3,
    fun {_ _ _ _} i j hi hj => OMA.S_mo_454496.partB i j hi hj⟩
