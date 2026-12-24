import OMAStatements.S_mo_384060

open OMA.S_mo_384060

namespace SmashingProof

variable {T : TriCat} {S : T.Obj → Prop} {s : SubTStructure T S}
  {t : TStructure T}

private lemma moveShift (T : TriCat) (X Y : T.Obj) :
    T.HomZero (T.shift X) Y ↔ T.HomZero X (T.unshift Y) := by
  have h := T.hom_shift X (T.unshift Y)
  rw [T.shift_unshift] at h
  exact h

private lemma leftEq {A X B : T.Obj} (d : T.DistTri A X (T.unshift B))
    (h : T.HomZero (T.shift A) (T.unshift B))
    (k : T.HomZero X (T.unshift B)) : A = X :=
  T.tri_eq_of_zero_right _ _ _ d
    (T.tri_hom_left _ _ _ _ (T.tri_rot _ _ _ d) k h)

private lemma rightEq {A Y B : T.Obj} (d : T.DistTri A (T.unshift Y) (T.unshift B))
    (h : T.HomZero A (T.unshift (T.unshift B)))
    (k : T.HomZero A (T.unshift Y)) : Y = B := by
  have e := T.tri_eq_of_zero_left _ _ _ d
    (T.tri_hom_right _ _ _ _ (T.tri_rot_inv _ _ _ d) h k)
  simpa only [T.shift_unshift] using congrArg T.shift e

private lemma aisle (t : TStructure T) (X : T.Obj) :
    t.U X ↔ ∀ Y, t.V Y → T.HomZero X (T.unshift Y) := by
  refine ⟨fun hx Y hy => t.orth X Y hx hy, fun h => ?_⟩
  obtain ⟨A, B, ha, hb, d⟩ := t.trunc X
  exact leftEq d (t.orth _ _ (t.U_shift A ha) hb) (h B hb) ▸ ha

private lemma coaisle (t : TStructure T) (Y : T.Obj) :
    t.V Y ↔ ∀ X, t.U X → T.HomZero (T.shift X) Y := by
  refine ⟨fun hy X hx => (moveShift T X Y).mpr (t.orth X Y hx hy), fun h => ?_⟩
  obtain ⟨A, B, ha, hb, d⟩ := t.trunc (T.unshift Y)
  have e := rightEq d (t.orth _ _ ha (t.V_unshift B hb)) ((moveShift T A Y).mp (h A ha))
  exact e.symm ▸ hb

private lemma compatibility (t : TStructure T) (s : SubTStructure T S)
    (hs : ∀ C, S C → S (T.unshift C)) :
    Extends t s ↔ ∀ C, S C → ∀ A B, s.U₀ A → s.V₀ B →
      T.DistTri A C (T.unshift B) → t.U A ∧ t.V B := by
  constructor
  · intro e C _ A B ha hb _
    exact ⟨(e.1 A (s.U₀_sub A ha)).mpr ha, (e.2 B (s.V₀_sub B hb)).mpr hb⟩
  intro h
  constructor
  · intro C hc
    obtain ⟨A, B, ha, hb, d⟩ := s.trunc₀ C hc
    obtain ⟨ua, vb⟩ := h C hc A B ha hb d
    have eq := leftEq d (t.orth _ _ (t.U_shift A ua) vb)
    exact ⟨fun u => eq (t.orth _ _ u vb) ▸ ha, fun u => eq (s.orth₀ _ _ u hb) ▸ ua⟩
  · intro C hc
    obtain ⟨A, B, ha, hb, d⟩ := s.trunc₀ _ (hs C hc)
    obtain ⟨ua, vb⟩ := h _ (hs C hc) A B ha hb d
    have eq := rightEq d (t.orth _ _ ua (t.V_unshift B vb))
    exact ⟨fun v => (eq (t.orth _ _ ua v)).symm ▸ hb,
      fun v => (eq (s.orth₀ _ _ ha v)).symm ▸ vb⟩

private lemma upper (e : Extends t s) (Y : T.Obj) (hy : t.V Y) : Vcg s Y :=
  fun C hc => (coaisle t Y).mp hy C ((e.1 C (s.U₀_sub C hc)).mpr hc)

private lemma lower (m : IsSmashing t) (e : Extends t s) (Y : T.Obj)
    (hy : Vmin s Y) : t.V Y := by
  induction hy with
  | of_base h => exact (e.2 _ (s.V₀_sub _ h)).mpr h
  | of_unshift _ ih => exact t.V_unshift _ ih
  | of_ext d _ _ ha hc =>
    exact (coaisle t _).mpr fun X hx => T.tri_hom_right _ _ _ _ d
      ((coaisle t _).mp ha X hx) ((coaisle t _).mp hc X hx)
  | of_coprod _ ih => exact m _ _ ih

private lemma uniqueness (h : ∀ Y, Vcg s Y → Vmin s Y)
    (a b : TStructure T) (ma : IsSmashing a) (ea : Extends a s)
    (mb : IsSmashing b) (eb : Extends b s) : TStructEq a b := by
  have v : ∀ Y, a.V Y ↔ b.V Y := fun Y =>
    ⟨fun hy => lower mb eb Y (h Y (upper ea Y hy)),
     fun hy => lower ma ea Y (h Y (upper eb Y hy))⟩
  refine ⟨fun X => ?_, v⟩
  rw [aisle, aisle]
  exact ⟨fun p Y hy => p Y ((v Y).mpr hy), fun p Y hy => p Y ((v Y).mp hy)⟩

private def orthogonal (X Y : Bool → Prop) : Prop :=
  ∀ a b, X a → Y b → a = false ∧ b = true

private lemma emptyOfSelf {X : Bool → Prop} (h : orthogonal X X) (i : Bool) : ¬ X i := by
  intro hi
  obtain ⟨hf, ht⟩ := h i i hi hi
  exact Bool.false_ne_true (hf.symm.trans ht)

private def triangle (A B C : Bool → Prop) : Prop :=
  ∀ i, (A i → B i ∨ C i) ∧ (B i → C i ∨ A i) ∧ (C i → A i ∨ B i)

private def model : TriCat where
  Obj := Bool → Prop
  zero _ := False
  shift := id
  unshift := id
  HomZero := orthogonal
  DistTri := triangle
  Coprod _ f b := ∃ i, f i b
  shift_unshift _ := rfl
  unshift_shift _ := rfl
  shift_zero := rfl
  hom_zero_left _ _ _ h := False.elim h
  hom_zero_right _ _ _ _ h := False.elim h
  hom_shift _ _ := Iff.rfl
  tri_rot _ _ _ d i := ⟨(d i).2.1, (d i).2.2, (d i).1⟩
  tri_rot_inv _ _ _ d i := ⟨(d i).2.2, (d i).1, (d i).2.1⟩
  tri_triv_l _ _ := ⟨Or.inl, Or.inr, False.elim⟩
  tri_triv_r _ _ := ⟨False.elim, Or.inl, Or.inr⟩
  tri_hom_left _ _ _ _ d ha hc i j hi hj :=
    ((d i).2.1 hi).elim (fun h => hc i j h hj) (fun h => ha i j h hj)
  tri_hom_right _ _ _ _ d ha hc i j hi hj :=
    ((d j).2.1 hj).elim (hc i j hi) (ha i j hi)
  tri_eq_of_zero_right _ _ _ d h := by
    funext i
    exact propext ⟨fun a => ((d i).1 a).resolve_right (emptyOfSelf h i),
      fun b => ((d i).2.1 b).resolve_left (emptyOfSelf h i)⟩
  tri_eq_of_zero_left _ _ _ d h := by
    funext i
    exact propext ⟨fun b => ((d i).2.1 b).resolve_right (emptyOfSelf h i),
      fun c => ((d i).2.2 c).resolve_left (emptyOfSelf h i)⟩
  hom_coprod_left _ _ _ :=
    ⟨fun h k i j hi hj => h i j ⟨k, hi⟩ hj,
     fun h i j ⟨k, hi⟩ hj => h k i j hi hj⟩

private def small (X : model.Obj) : Prop := ¬ X false

private lemma generated (P : model.Obj → Prop) (hp : P (fun b => b = true)) :
    IsCompactlyGenerated model P := by
  refine ⟨fun _ _ _ _ => ⟨fun h k i j hi hj => h i j hi ⟨k, hj⟩,
    fun h i j hi ⟨k, hj⟩ => h k i j hi hj⟩, ?_⟩
  intro Y h i j hi hj
  have bad : true = false := (h _ hp true i rfl hi).1
  cases bad

private def base (P : model.Obj → Prop) (hp : P model.zero) : SubTStructure model P where
  U₀ X := X = model.zero
  V₀ := P
  U₀_sub _ h := h.symm ▸ hp
  V₀_sub _ h := h
  U₀_shift _ h := h
  V₀_unshift _ h := h
  orth₀ _ Y h _ := h.symm ▸ model.hom_zero_left Y
  trunc₀ X h := ⟨model.zero, X, rfl, h, model.tri_triv_r X⟩

private def first : TStructure model where
  U X := X = model.zero
  V _ := True
  U_shift _ h := h
  V_unshift _ h := h
  orth _ Y h _ := h.symm ▸ model.hom_zero_left Y
  trunc X := ⟨model.zero, X, rfl, trivial, model.tri_triv_r X⟩

private lemma extendsFirst (P : model.Obj → Prop) (hp : P model.zero) :
    Extends first (base P hp) :=
  ⟨fun _ _ => Iff.rfl, fun _ h => ⟨fun _ => h, fun _ => trivial⟩⟩

private def second : TStructure model where
  U X := ¬ X true
  V := small
  U_shift _ h := h
  V_unshift _ h := h
  orth X Y hx hy a b ha hb := by
    cases a
    · cases b
      · exact False.elim (hy hb)
      · exact ⟨rfl, rfl⟩
    · exact False.elim (hx ha)
  trunc X := by
    refine ⟨fun b => b = false ∧ X b, fun b => b = true ∧ X b,
      fun h => Bool.false_ne_true h.1.symm, fun h => Bool.false_ne_true h.1, ?_⟩
    intro i
    refine ⟨fun h => Or.inl h.2, ?_, fun h => Or.inr h.2⟩
    intro hi
    cases i
    · exact Or.inr ⟨rfl, hi⟩
    · exact Or.inl ⟨rfl, hi⟩

private lemma extendsSecond : Extends second (base small (fun h => h)) := by
  refine ⟨fun C hc => ?_, fun _ _ => Iff.rfl⟩
  change (¬ C true) ↔ C = model.zero
  constructor
  · intro ht
    funext b
    apply propext
    cases b
    · exact ⟨hc, False.elim⟩
    · exact ⟨ht, False.elim⟩
  · intro e
    rw [e]
    exact fun h => h

end SmashingProof

open SmashingProof

theorem OMA.solution : type_of% @OMA.S_mo_384060.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T t
    refine ⟨aisle t, coaisle t, ?_, fun _ s hs => compatibility t s hs⟩
    intro I f hf
    exact (aisle t _).mpr fun Y hy =>
      (T.hom_coprod_left I f _).mpr fun i => t.orth _ Y (hf i) hy
  · intro T S s compact _
    constructor
    · intro I f hf C hc
      exact (compact _ (s.U₀_sub _ (s.U₀_shift C hc)) I f).mpr fun i => hf i C hc
    · intro t m e
      exact ⟨fun X hx => (aisle t X).mpr fun Y hy => hx Y (upper e Y hy),
        fun X hx Y hy => t.orth X Y hx (lower m e Y hy), lower m e, upper e⟩
  · intro T S s
    refine ⟨fun h => uniqueness h, ?_⟩
    intro a b ha hb ma ea mb eb
    constructor
    · intro h Y
      exact (ha Y).symm.trans (((h a b ma ea mb eb).2 Y).trans (hb Y))
    · intro h
      exact uniqueness (fun Y => (h Y).mp)
  · refine ⟨model, fun _ => True, base _ trivial, first, generated _ trivial,
      fun _ _ _ => trivial, extendsFirst _ trivial, ?_⟩
    intro t _ e
    exact ⟨fun X => e.1 X trivial, fun Y => e.2 Y trivial⟩
  · refine ⟨model, small, base small (fun h => h), first, second,
      generated small (fun h => Bool.false_ne_true h), fun _ _ _ => trivial,
      extendsFirst _ _, ?_, extendsSecond, ?_⟩
    · intro I f hf ⟨i, hi⟩
      exact hf i hi
    · intro e
      have h := (e.2 (fun b => b = false)).mp trivial
      exact h rfl
