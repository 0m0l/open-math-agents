import OMAStatements.S_mo_496393

namespace OMA.S_mo_496393.Proof

private abbrev le := gameLE
private abbrev add := addGames
private abbrev neg := negGame

private abbrev L : PGame → Type
  | .cut A _ _ _ => A

private abbrev R : PGame → Type
  | .cut _ B _ _ => B

private abbrev lo : (x : PGame) → L x → PGame
  | .cut _ _ l _, i => l i

private abbrev hi : (x : PGame) → R x → PGame
  | .cut _ _ _ r, j => r j

private theorem cmp (x y : PGame) :
    ((compareGames x y).2 ↔ le y x) ∧ ((compareGames y x).2 ↔ le x y) := by
  induction x generalizing y with
  | cut A B l r il ir =>
    induction y with
    | cut C D m s im is =>
      change
        (((∀ i : C, ¬ le (.cut A B l r) (m i)) ∧
          ∀ j : B, ¬ le (r j) (.cut C D m s)) ↔
         ((∀ i : C, ¬ (compareGames (m i) (.cut A B l r)).2) ∧
          ∀ j : B, ¬ (compareGames (.cut C D m s) (r j)).2)) ∧
        (((∀ i : A, ¬ le (.cut C D m s) (l i)) ∧
          ∀ j : D, ¬ le (s j) (.cut A B l r)) ↔
         ((∀ i : A, ¬ (compareGames (l i) (.cut C D m s)).2) ∧
          ∀ j : D, ¬ (compareGames (.cut A B l r) (s j)).2))
      simp [fun i => (im i).2, fun j => (ir j (.cut C D m s)).2,
        fun i => (il i (.cut C D m s)).1, fun j => (is j).1]

private theorem le_iff (x y : PGame) :
    le x y ↔ (∀ i : L x, ¬ le y (lo x i)) ∧ (∀ j : R y, ¬ le (hi y j) x) := by
  cases x with
  | cut A B l r =>
    cases y with
    | cut C D m s =>
      change ((∀ i : A, ¬ (compareGames (l i) (.cut C D m s)).2) ∧
        ∀ j : D, ¬ (compareGames (.cut A B l r) (s j)).2) ↔ _
      simp only [fun x y => (cmp x y).1, L, R, lo, hi]

private theorem refl (x : PGame) : le x x := by
  induction x with
  | cut A B l r il ir =>
    exact (le_iff _ _).2 ⟨fun i h => ((le_iff _ _).1 h).1 i (il i),
      fun j h => ((le_iff _ _).1 h).2 j (ir j)⟩

private theorem left_not (x : PGame) (i : L x) : ¬ le x (lo x i) :=
  ((le_iff x x).1 (refl x)).1 i

private theorem right_not (x : PGame) (j : R x) : ¬ le (hi x j) x :=
  ((le_iff x x).1 (refl x)).2 j

private theorem trans_step (x y z : PGame)
    (il : ∀ i : L x, le y z → le z (lo x i) → le y (lo x i))
    (ir : ∀ j : R z, le (hi z j) x → le x y → le (hi z j) y)
    (h : le x y) (k : le y z) : le x z :=
  (le_iff x z).2 ⟨fun i p => ((le_iff x y).1 h).1 i (il i k p),
    fun j p => ((le_iff y z).1 k).2 j (ir j p h)⟩

private theorem trans_cycle (x y z : PGame) :
    (le x y → le y z → le x z) ∧ (le y z → le z x → le y x) ∧
      (le z x → le x y → le z y) := by
  induction x generalizing y z with
  | cut A B l r il ir =>
    induction y generalizing z with
    | cut C D m s im is =>
      induction z with
      | cut E F n t inl inr =>
        exact ⟨trans_step _ _ _ (fun i => (il i _ _).2.1) (fun j => (inr j).2.2),
          trans_step _ _ _ (fun i => (im i _).2.2) (fun j => (ir j _ _).1),
          trans_step _ _ _ (fun i => (inl i).1) (fun j => (is j _).2.1)⟩

private theorem trans {x y z : PGame} : le x y → le y z → le x z :=
  (trans_cycle x y z).1

private def eqv (x y : PGame) : Prop := le x y ∧ le y x

private theorem eqv_refl (x : PGame) : eqv x x := ⟨refl x, refl x⟩
private theorem eqv_symm {x y : PGame} (h : eqv x y) : eqv y x := ⟨h.2, h.1⟩
private theorem eqv_trans {x y z : PGame} (h : eqv x y) (k : eqv y z) : eqv x z :=
  ⟨trans h.1 k.1, trans k.2 h.2⟩

private def leftSet (x : PGame) (u : PGame) : Prop := ∃ i : L x, eqv u (lo x i)
private def rightSet (x : PGame) (u : PGame) : Prop := ∃ j : R x, eqv u (hi x j)

private theorem le_sets (x y : PGame) :
    le x y ↔ (∀ u, leftSet x u → ¬ le y u) ∧ (∀ u, rightSet y u → ¬ le u x) := by
  rw [le_iff]
  exact ⟨fun ⟨h, k⟩ => ⟨fun _ ⟨i, e⟩ p => h i (trans p e.1),
      fun _ ⟨j, e⟩ p => k j (trans e.2 p)⟩,
    fun ⟨h, k⟩ => ⟨fun i => h _ ⟨i, eqv_refl _⟩, fun j => k _ ⟨j, eqv_refl _⟩⟩⟩

private theorem options_congr {x y : PGame}
    (hl : ∀ u, leftSet x u ↔ leftSet y u)
    (hr : ∀ u, rightSet x u ↔ rightSet y u) : eqv x y := by
  constructor
  · rw [le_sets]
    exact ⟨fun u h => ((le_sets y y).1 (refl y)).1 u ((hl u).1 h),
      fun u h => ((le_sets x x).1 (refl x)).2 u ((hr u).2 h)⟩
  · rw [le_sets]
    exact ⟨fun u h => ((le_sets x x).1 (refl x)).1 u ((hl u).2 h),
      fun u h => ((le_sets y y).1 (refl y)).2 u ((hr u).1 h)⟩

private def addL (x y : PGame) : L x ⊕ L y → PGame :=
  Sum.elim (fun i => add (lo x i) y) (fun i => add x (lo y i))

private def addR (x y : PGame) : R x ⊕ R y → PGame :=
  Sum.elim (fun j => add (hi x j) y) (fun j => add x (hi y j))

private theorem add_cut (x y : PGame) :
    add x y = .cut (L x ⊕ L y) (R x ⊕ R y) (addL x y) (addR x y) := by
  cases x
  cases y
  rfl

private theorem add_leftSet (x y u : PGame) :
    leftSet (add x y) u ↔ (∃ i : L x, eqv u (add (lo x i) y)) ∨
      (∃ i : L y, eqv u (add x (lo y i))) := by
  rw [add_cut]
  change (∃ i, eqv u (addL x y i)) ↔ _
  simp [addL, Sum.exists]

private theorem add_rightSet (x y u : PGame) :
    rightSet (add x y) u ↔ (∃ j : R x, eqv u (add (hi x j) y)) ∨
      (∃ j : R y, eqv u (add x (hi y j))) := by
  rw [add_cut]
  change (∃ j, eqv u (addR x y j)) ↔ _
  simp [addR, Sum.exists]

private theorem add_le_add_iff (x y z t : PGame) :
    le (add x y) (add z t) ↔
      (∀ i : L x, ¬ le (add z t) (add (lo x i) y)) ∧
      (∀ i : L y, ¬ le (add z t) (add x (lo y i))) ∧
      (∀ j : R z, ¬ le (add (hi z j) t) (add x y)) ∧
      (∀ j : R t, ¬ le (add z (hi t j)) (add x y)) := by
  conv_lhs => rw [add_cut x y, add_cut z t, le_iff]
  change ((∀ i, ¬ le (.cut _ _ (addL z t) (addR z t)) (addL x y i)) ∧
    (∀ j, ¬ le (addR z t j) (.cut _ _ (addL x y) (addR x y)))) ↔ _
  rw [← add_cut x y, ← add_cut z t]
  simp only [Sum.forall, addL, addR, Sum.elim_inl, Sum.elim_inr, and_assoc]

private theorem left_add₁ (x y : PGame) (i : L x) : ¬ le (add x y) (add (lo x i) y) :=
  ((le_sets (add x y) (add x y)).1 (refl _)).1 _
    ((add_leftSet x y _).2 (Or.inl ⟨i, eqv_refl _⟩))

private theorem left_add₂ (x y : PGame) (i : L y) : ¬ le (add x y) (add x (lo y i)) :=
  ((le_sets (add x y) (add x y)).1 (refl _)).1 _
    ((add_leftSet x y _).2 (Or.inr ⟨i, eqv_refl _⟩))

private theorem right_add₁ (x y : PGame) (j : R x) : ¬ le (add (hi x j) y) (add x y) :=
  ((le_sets (add x y) (add x y)).1 (refl _)).2 _
    ((add_rightSet x y _).2 (Or.inl ⟨j, eqv_refl _⟩))

private theorem right_add₂ (x y : PGame) (j : R y) : ¬ le (add x (hi y j)) (add x y) :=
  ((le_sets (add x y) (add x y)).1 (refl _)).2 _
    ((add_rightSet x y _).2 (Or.inr ⟨j, eqv_refl _⟩))

private theorem add_order_step (x y z : PGame)
    (il : ∀ i : L x, le (add y z) (add (lo x i) z) → le y (lo x i))
    (ir : ∀ j : R y, le (add (hi y j) z) (add x z) → le (hi y j) x)
    (jl : ∀ i : L z, le x y → le (add x (lo z i)) (add y (lo z i)))
    (jr : ∀ j : R z, le x y → le (add x (hi z j)) (add y (hi z j)))
    (h : le x y) : le (add x z) (add y z) := by
  refine (add_le_add_iff x z y z).2 ⟨?_, ?_, ?_, ?_⟩
  · exact fun i k => ((le_iff x y).1 h).1 i (il i k)
  · exact fun i k => left_add₂ y z i (trans k (jl i h))
  · exact fun j k => ((le_iff x y).1 h).2 j (ir j k)
  · exact fun j k => right_add₂ x z j (trans (jr j h) k)

private theorem add_cancel_step (x y z : PGame)
    (il : ∀ i : L x, le y (lo x i) → le (add y z) (add (lo x i) z))
    (ir : ∀ j : R y, le (hi y j) x → le (add (hi y j) z) (add x z))
    (h : le (add x z) (add y z)) : le x y :=
  (le_iff x y).2 ⟨fun i p => ((add_le_add_iff x z y z).1 h).1 i (il i p),
    fun j p => ((add_le_add_iff x z y z).1 h).2.2.1 j (ir j p)⟩

private theorem add_order_both (x y z : PGame) :
    (le (add x z) (add y z) ↔ le x y) ∧ (le (add y z) (add x z) ↔ le y x) := by
  induction x generalizing y z with
  | cut A B l r il ir =>
    induction y generalizing z with
    | cut C D m s im is =>
      induction z with
      | cut E F n t inl inr =>
        exact ⟨⟨add_cancel_step _ _ _ (fun i => (il i _ _).2.2) (fun j => (is j _).2.2),
            add_order_step _ _ _ (fun i => (il i _ _).2.1) (fun j => (is j _).2.1)
              (fun i => (inl i).1.2) (fun j => (inr j).1.2)⟩,
          ⟨add_cancel_step _ _ _ (fun i => (im i _).1.2) (fun j => (ir j _ _).1.2),
            add_order_step _ _ _ (fun i => (im i _).1.1) (fun j => (ir j _ _).1.1)
              (fun i => (inl i).2.2) (fun j => (inr j).2.2)⟩⟩

private theorem add_order (x y z : PGame) : le (add x z) (add y z) ↔ le x y :=
  (add_order_both x y z).1

private theorem exists_addL (x y : PGame) (p : PGame → Prop) :
    (∃ i : L (add x y), p (lo (add x y) i)) ↔
      (∃ i : L x, p (add (lo x i) y)) ∨ (∃ i : L y, p (add x (lo y i))) := by
  rw [add_cut]
  change (∃ i, p (addL x y i)) ↔ _
  simp [addL, Sum.exists]

private theorem exists_addR (x y : PGame) (p : PGame → Prop) :
    (∃ j : R (add x y), p (hi (add x y) j)) ↔
      (∃ j : R x, p (add (hi x j) y)) ∨ (∃ j : R y, p (add x (hi y j))) := by
  rw [add_cut]
  change (∃ i, p (addR x y i)) ↔ _
  simp [addR, Sum.exists]

private theorem eqv_right {a b : PGame} (h : eqv a b) (u : PGame) :
    eqv u a ↔ eqv u b :=
  ⟨fun k => eqv_trans k h, fun k => eqv_trans k (eqv_symm h)⟩

private theorem add_comm (x y : PGame) : eqv (add x y) (add y x) := by
  induction x generalizing y with
  | cut A B l r il ir =>
    induction y with
    | cut C D m s im is =>
      apply options_congr
      · intro u
        simp only [leftSet, exists_addL, lo]
        simp only [ fun i => eqv_right (il i (.cut C D m s)) u, fun i => eqv_right (eqv_symm (im i)) u]
        exact or_comm
      · intro u
        simp only [rightSet, exists_addR, hi]
        simp only [ fun j => eqv_right (ir j (.cut C D m s)) u, fun j => eqv_right (eqv_symm (is j)) u]
        exact or_comm

private theorem add_assoc (x y z : PGame) : eqv (add (add x y) z) (add x (add y z)) := by
  induction x generalizing y z with
  | cut A B l r il ir =>
    induction y generalizing z with
    | cut C D m s im is =>
      induction z with
      | cut E F n t inl inr =>
        apply options_congr
        · intro u
          simp only [leftSet, exists_addL]
          rw [exists_addL _ _ (fun v => eqv u (add v (.cut E F n t))),
            exists_addL _ _ (fun v => eqv u (add (.cut A B l r) v))]
          simp only [lo]
          rw [or_assoc]
          exact or_congr (exists_congr fun i => eqv_right (il i _ _) u)
            (or_congr (exists_congr fun i => eqv_right (im i _) u)
              (exists_congr fun i => eqv_right (inl i) u))
        · intro u
          simp only [rightSet, exists_addR]
          rw [exists_addR _ _ (fun v => eqv u (add v (.cut E F n t))),
            exists_addR _ _ (fun v => eqv u (add (.cut A B l r) v))]
          simp only [hi]
          rw [or_assoc]
          exact or_congr (exists_congr fun j => eqv_right (ir j _ _) u)
            (or_congr (exists_congr fun j => eqv_right (is j _) u)
              (exists_congr fun j => eqv_right (inr j) u))

private theorem add_zero (x : PGame) : eqv (add x zeroGame) x := by
  induction x with
  | cut A B l r il ir =>
    apply options_congr
    · intro u
      simp only [leftSet, exists_addL, zeroGame]
      simp [lo]
      exact exists_congr fun i => eqv_right (il i) u
    · intro u
      simp only [rightSet, exists_addR, zeroGame]
      simp [hi]
      exact exists_congr fun j => eqv_right (ir j) u

private theorem add_congr {x y z t : PGame} (h : eqv x y) (k : eqv z t) :
    eqv (add x z) (add y t) := by
  apply eqv_trans (show eqv (add x z) (add y z) from
    ⟨(add_order x y z).2 h.1, (add_order y x z).2 h.2⟩)
  apply eqv_trans (add_comm y z)
  exact eqv_trans ⟨(add_order z t y).2 k.1, (add_order t z y).2 k.2⟩ (add_comm t y)

private theorem neg_step (x y : PGame)
    (il : ∀ i : L x, le (neg (lo x i)) (neg y) ↔ le y (lo x i))
    (ir : ∀ j : R y, le (neg x) (neg (hi y j)) ↔ le (hi y j) x) :
    le (neg y) (neg x) ↔ le x y := by
  cases x with
  | cut A B l r =>
    cases y with
    | cut C D m s =>
      rw [le_iff (neg _) (neg _), le_iff (.cut A B l r) (.cut C D m s)]
      change ((∀ j : D, ¬ le (neg (.cut A B l r)) (neg (s j))) ∧
        (∀ i : A, ¬ le (neg (l i)) (neg (.cut C D m s)))) ↔
        (∀ i : A, ¬ le (.cut C D m s) (l i)) ∧ (∀ j : D, ¬ le (s j) (.cut A B l r))
      exact (and_congr (forall_congr' fun j => not_congr (ir j))
        (forall_congr' fun i => not_congr (il i))).trans and_comm

private theorem neg_both (x y : PGame) :
    (le (neg y) (neg x) ↔ le x y) ∧ (le (neg x) (neg y) ↔ le y x) := by
  induction x generalizing y with
  | cut A B l r il ir =>
    induction y with
    | cut C D m s im is =>
      exact ⟨neg_step _ _ (fun i => (il i _).2) (fun j => (is j).2),
        neg_step _ _ (fun i => (im i).1) (fun j => (ir j _).1)⟩

private theorem neg_order (x y : PGame) : le (neg y) (neg x) ↔ le x y := (neg_both x y).1

private theorem le_zero (x : PGame) : le x zeroGame ↔ ∀ u, leftSet x u → ¬ le zeroGame u := by
  rw [le_sets]
  simp [rightSet, zeroGame]

private theorem zero_le (x : PGame) : le zeroGame x ↔ ∀ u, rightSet x u → ¬ le u zeroGame := by
  rw [le_sets]
  simp [leftSet, zeroGame]

private theorem neg_add (x : PGame) : eqv (add (neg x) x) zeroGame := by
  induction x with
  | cut A B l r il ir =>
    let x := PGame.cut A B l r
    change eqv (add (neg x) x) zeroGame
    refine ⟨(le_zero _).2 ?_, (zero_le _).2 ?_⟩
    · intro u hu h
      rcases (add_leftSet (neg x) x u).1 hu with ⟨j, e⟩ | ⟨i, e⟩
      · have k : le zeroGame (add (neg (r j)) x) := trans h e.1
        exact ((zero_le _).1 k) _ ((add_rightSet _ _ _).2 (Or.inr ⟨j, eqv_refl _⟩)) (ir j).1
      · have k : le zeroGame (add (neg x) (l i)) := trans h e.1
        exact ((zero_le _).1 k) _ ((add_rightSet _ _ _).2 (Or.inl ⟨i, eqv_refl _⟩)) (il i).1
    · intro u hu h
      rcases (add_rightSet (neg x) x u).1 hu with ⟨i, e⟩ | ⟨j, e⟩
      · have k : le (add (neg (l i)) x) zeroGame := trans e.2 h
        exact ((le_zero _).1 k) _ ((add_leftSet _ _ _).2 (Or.inr ⟨i, eqv_refl _⟩)) (il i).2
      · have k : le (add (neg x) (r j)) zeroGame := trans e.2 h
        exact ((le_zero _).1 k) _ ((add_leftSet _ _ _).2 (Or.inl ⟨j, eqv_refl _⟩)) (ir j).2

private def gameSetoid : Setoid PGame :=
  ⟨eqv, eqv_refl, eqv_symm, eqv_trans⟩

private abbrev Q := Quotient gameSetoid

private def val (x : PGame) : Q := Quotient.mk gameSetoid x

private instance : Zero Q := ⟨val zeroGame⟩
private instance : Add Q := ⟨Quotient.map₂ add fun _ _ h _ _ k => add_congr h k⟩
private instance : Neg Q :=
  ⟨Quotient.map neg fun x y h => ⟨(neg_order y x).2 h.2, (neg_order x y).2 h.1⟩⟩

private instance : AddCommGroup Q where
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by
    induction a, b, c using Quotient.inductionOn₃ with
    | _ x y z => exact Quotient.sound (add_assoc x y z)
  zero_add a := by
    induction a using Quotient.inductionOn with
    | _ x => exact Quotient.sound (eqv_trans (add_comm zeroGame x) (add_zero x))
  add_zero a := by
    induction a using Quotient.inductionOn with
    | _ x => exact Quotient.sound (add_zero x)
  neg_add_cancel a := by
    induction a using Quotient.inductionOn with
    | _ x => exact Quotient.sound (neg_add x)
  add_comm a b := by
    induction a, b using Quotient.inductionOn₂ with
    | _ x y => exact Quotient.sound (add_comm x y)

private def qLE : Q → Q → Prop :=
  Quotient.lift₂ le fun _ _ _ _ h k => propext
    ⟨fun p => trans h.2 (trans p k.1), fun p => trans h.1 (trans p k.2)⟩

private instance : PartialOrder Q where
  le := qLE
  le_refl a := by
    induction a using Quotient.inductionOn with
    | _ x => exact refl x
  le_trans a b c := by
    induction a, b, c using Quotient.inductionOn₃ with
    | _ x y z => exact trans (x := x) (y := y) (z := z)
  le_antisymm a b := by
    induction a, b using Quotient.inductionOn₂ with
    | _ x y => exact fun h k => Quotient.sound (show eqv x y from ⟨h, k⟩)

private instance : IsOrderedAddMonoid Q where
  add_le_add_left a b h c := by
    induction a, b, c using Quotient.inductionOn₃ with
    | _ x y z =>
      exact (add_order x y z).2 h

private theorem val_add (x y : PGame) : val (add x y) = val x + val y := rfl
private theorem val_zero : val zeroGame = 0 := rfl
private theorem val_sub (x y : PGame) : val (subGames x y) = val x - val y := rfl

private theorem val_le (x y : PGame) :
    val x ≤ val y ↔ (∀ i : L x, ¬ val y ≤ val (lo x i)) ∧
      (∀ j : R y, ¬ val (hi y j) ≤ val x) :=
  le_iff x y

private theorem val_left_not (x : PGame) (i : L x) : ¬ val x ≤ val (lo x i) :=
  left_not x i

private theorem val_right_not (x : PGame) (j : R x) : ¬ val (hi x j) ≤ val x :=
  right_not x j

private theorem num_iff (x : PGame) :
    isNumber x ↔ (∀ (i : L x) (j : R x), val (lo x i) < val (hi x j)) ∧
      (∀ i : L x, isNumber (lo x i)) ∧ (∀ j : R x, isNumber (hi x j)) := by
  cases x
  rfl

private theorem num_bounds (x : PGame) (h : isNumber x) :
    (∀ i : L x, val (lo x i) < val x) ∧ (∀ j : R x, val x < val (hi x j)) := by
  induction x with
  | cut A B l r il ir =>
    let x := PGame.cut A B l r
    obtain ⟨sep, hl, hr⟩ := (num_iff x).1 h
    constructor
    · intro i
      refine lt_of_le_not_ge ((val_le (l i) x).2 ⟨?_, fun j => (sep i j).not_ge⟩)
        (val_left_not x i)
      intro k p
      exact ((val_le x (lo (l i) k)).1 p).1 i ((il i (hl i)).1 k).le
    · intro j
      refine lt_of_le_not_ge ((val_le x (r j)).2 ⟨fun i => (sep i j).not_ge, ?_⟩)
        (val_right_not x j)
      intro k p
      exact ((val_le (hi (r j) k) x).1 p).2 j ((ir j (hr j)).2 k).le

private theorem num_total {x y : PGame} (hx : isNumber x) (hy : isNumber y) :
    val x ≤ val y ∨ val y ≤ val x := by
  by_cases h : val y ≤ val x
  · exact Or.inr h
  · refine Or.inl ((val_le x y).2 ⟨?_, ?_⟩)
    · exact fun i k => h (k.trans ((num_bounds x hx).1 i).le)
    · exact fun j k => h (((num_bounds y hy).2 j).le.trans k)

private theorem num_add (x y : PGame) (hx : isNumber x) (hy : isNumber y) :
    isNumber (add x y) := by
  induction x generalizing y with
  | cut A B l r il ir =>
    induction y with
    | cut C D m s im is =>
      let x := PGame.cut A B l r
      let y := PGame.cut C D m s
      obtain ⟨sx, lx, rx⟩ := (num_iff x).1 hx
      obtain ⟨sy, ly, ry⟩ := (num_iff y).1 hy
      have ⟨xl, xr⟩ := num_bounds x hx
      have ⟨yl, yr⟩ := num_bounds y hy
      change isNumber (add x y)
      rw [add_cut, num_iff]
      change (∀ i j, val (addL x y i) < val (addR x y j)) ∧
        (∀ i, isNumber (addL x y i)) ∧ (∀ j, isNumber (addR x y j))
      refine ⟨?_, ?_, ?_⟩
      · rintro (i | i) (j | j) <;>
          simp only [addL, addR, Sum.elim_inl, Sum.elim_inr, val_add]
        · exact add_lt_add_left (sx i j) _
        · exact add_lt_add (xl i) (yr j)
        · exact add_lt_add (xr j) (yl i)
        · exact add_lt_add_right (sy i j) _
      · rintro (i | i)
        · exact il i y (lx i) hy
        · exact im i (ly i)
      · rintro (j | j)
        · exact ir j y (rx j) hy
        · exact is j (ry j)

private theorem val_add_le (x y z : PGame) :
    val (add x y) ≤ val z ↔
      (∀ i : L x, ¬ val z ≤ val (lo x i) + val y) ∧
      (∀ i : L y, ¬ val z ≤ val x + val (lo y i)) ∧
      (∀ j : R z, ¬ val (hi z j) ≤ val x + val y) := by
  rw [val_le]
  have h : (∀ i : L (add x y), ¬ val z ≤ val (lo (add x y) i)) ↔
      (∀ i : L x, ¬ val z ≤ val (add (lo x i) y)) ∧
      (∀ i : L y, ¬ val z ≤ val (add x (lo y i))) := by
    conv_lhs => rw [add_cut]
    change (∀ i, ¬ val z ≤ val (addL x y i)) ↔ _
    simp only [Sum.forall, addL, Sum.elim_inl, Sum.elim_inr]
  rw [h]
  simp only [val_add, and_assoc]

private theorem val_le_add (x y z : PGame) :
    val z ≤ val (add x y) ↔
      (∀ i : L z, ¬ val x + val y ≤ val (lo z i)) ∧
      (∀ j : R x, ¬ val (hi x j) + val y ≤ val z) ∧
      (∀ j : R y, ¬ val x + val (hi y j) ≤ val z) := by
  rw [val_le]
  have h : (∀ j : R (add x y), ¬ val (hi (add x y) j) ≤ val z) ↔
      (∀ j : R x, ¬ val (add (hi x j) y) ≤ val z) ∧
      (∀ j : R y, ¬ val (add x (hi y j)) ≤ val z) := by
    conv_lhs => rw [add_cut]
    change (∀ j, ¬ val (addR x y j) ≤ val z) ↔ _
    simp only [Sum.forall, addR, Sum.elim_inl, Sum.elim_inr]
  rw [h]
  simp only [val_add]

private def halfL (x : PGame) : L x ⊕ R x → PGame :=
  Sum.elim (fun i => halfGame (lo x i))
    (fun j => subGames (add x (halfGame (hi x j))) (hi x j))

private def halfR (x : PGame) : L x ⊕ R x → PGame :=
  Sum.elim (fun i => subGames (add x (halfGame (lo x i))) (lo x i))
    (fun j => halfGame (hi x j))

private theorem half_cut (x : PGame) :
    halfGame x = .cut (L x ⊕ R x) (L x ⊕ R x) (halfL x) (halfR x) := by
  cases x
  rfl

private theorem num_neg (x : PGame) (hx : isNumber x) : isNumber (neg x) := by
  induction x with
  | cut A B l r il ir =>
    obtain ⟨s, hl, hr⟩ := hx
    refine ⟨fun j i => ⟨(neg_order _ _).2 (s i j).1, ?_⟩,
      fun j => ir j (hr j), fun i => il i (hl i)⟩
    exact fun h => (s i j).2 ((neg_order _ _).1 h)

private theorem num_sub (x y : PGame) (hx : isNumber x) (hy : isNumber y) :
    isNumber (subGames x y) :=
  num_add _ _ hx (num_neg _ hy)

private theorem half_step (x : PGame) (hx : isNumber x)
    (il : ∀ i : L x, isNumber (halfGame (lo x i)) ∧
      val (halfGame (lo x i)) + val (halfGame (lo x i)) = val (lo x i))
    (ir : ∀ j : R x, isNumber (halfGame (hi x j)) ∧
      val (halfGame (hi x j)) + val (halfGame (hi x j)) = val (hi x j)) :
    isNumber (halfGame x) ∧ val (halfGame x) + val (halfGame x) = val x := by
  let a (i : L x) := val (halfGame (lo x i))
  let b (j : R x) := val (halfGame (hi x j))
  obtain ⟨_, hl, hr⟩ := (num_iff x).1 hx
  obtain ⟨xl, xr⟩ := num_bounds x hx
  have al (i k : L x) : a i + a k < val x := by
    rcases num_total (il i).1 (il k).1 with h | h
    · exact (add_le_add h le_rfl).trans_lt ((il k).2.symm ▸ xl k)
    · exact (add_le_add le_rfl h).trans_lt ((il i).2.symm ▸ xl i)
  have br (j k : R x) : val x < b j + b k := by
    rcases num_total (ir j).1 (ir k).1 with h | h
    · exact ((ir j).2.symm ▸ xr j : val x < b j + b j).trans_le (add_le_add le_rfl h)
    · exact ((ir k).2.symm ▸ xr k : val x < b k + b k).trans_le (add_le_add h le_rfl)
  have ab (i : L x) (j : R x) : a i < b j := by
    have h : ¬ b j ≤ a i := by
      intro p
      have q := add_le_add p p
      change b j + b j ≤ a i + a i at q
      rw [(ir j).2, (il i).2] at q
      exact (xl i).trans (xr j) |>.not_ge q
    exact lt_of_le_not_ge ((num_total (il i).1 (ir j).1).resolve_right h) h
  have lh (i : L x) : val (halfL x (.inl i)) = a i := rfl
  have rh (j : R x) : val (halfR x (.inr j)) = b j := rfl
  have lh' (j : R x) : val (halfL x (.inr j)) = val x - b j := by
    change val (subGames (add x (halfGame (hi x j))) (hi x j)) = _
    rw [val_sub, val_add, ← (ir j).2]
    change val x + b j - (b j + b j) = val x - b j
    abel
  have rh' (i : L x) : val (halfR x (.inl i)) = val x - a i := by
    change val (subGames (add x (halfGame (lo x i))) (lo x i)) = _
    rw [val_sub, val_add, ← (il i).2]
    change val x + a i - (a i + a i) = val x - a i
    abel
  have hc : ∀ k : L x ⊕ R x, val (halfL x k) + val (halfR x k) = val x := by
    rintro (i | j)
    · rw [lh, rh']
      abel
    · rw [lh', rh]
      abel
  let u := PGame.cut (L x ⊕ R x) (L x ⊕ R x) (halfL x) (halfR x)
  have hu : isNumber u := by
    refine (num_iff u).2 ⟨?_, ?_, ?_⟩
    · change ∀ i j, val (halfL x i) < val (halfR x j)
      rintro (i | i) (j | j)
      · rw [lh, rh']
        exact lt_sub_iff_add_lt.2 (al i j)
      · rw [lh, rh]
        exact ab i j
      · rw [lh', rh']
        apply lt_sub_iff_add_lt.2
        simpa only [sub_add_cancel] using add_lt_add_right (ab j i) (val x - b i)
      · rw [lh', rh]
        exact sub_lt_iff_lt_add.2 (br j i)
    · change ∀ i, isNumber (halfL x i)
      rintro (i | j)
      · exact (il i).1
      · exact num_sub _ _ (num_add _ _ hx (ir j).1) (hr j)
    · change ∀ j, isNumber (halfR x j)
      rintro (i | j)
      · exact num_sub _ _ (num_add _ _ hx (il i).1) (hl i)
      · exact (ir j).1
  have ⟨ul, ur⟩ := num_bounds u hu
  have ul' (k : L x ⊕ R x) : val (halfL x k) < val u := ul k
  have ur' (k : L x ⊕ R x) : val u < val (halfR x k) := ur k
  have hleft (k : L x ⊕ R x) : val (halfL x k) + val u < val x :=
    (add_lt_add_right (ur' k) _).trans_eq (hc k)
  have hright (k : L x ⊕ R x) : val x < val u + val (halfR x k) :=
    (hc k).symm.trans_lt (add_lt_add_left (ul' k) _)
  have hxl (i : L x) : val (lo x i) < val u + val u := by
    rw [← (il i).2]
    exact add_lt_add (ul' (.inl i)) (ul' (.inl i))
  have hxr (j : R x) : val u + val u < val (hi x j) := by
    rw [← (ir j).2]
    exact add_lt_add (ur' (.inr j)) (ur' (.inr j))
  rw [half_cut]
  change isNumber u ∧ val u + val u = val x
  refine ⟨hu, le_antisymm ?_ ?_⟩
  · rw [← val_add]
    exact (val_add_le u u x).2 ⟨fun k => (hleft k).not_ge,
      fun k => (by rw [_root_.add_comm]; exact (hleft k).not_ge),
      fun j => (hxr j).not_ge⟩
  · rw [← val_add]
    exact (val_le_add u u x).2 ⟨fun i => (hxl i).not_ge,
      fun k => (by rw [_root_.add_comm]; exact (hright k).not_ge),
      fun k => (hright k).not_ge⟩

private theorem half_num (x : PGame) (hx : isNumber x) :
    isNumber (halfGame x) ∧ val (halfGame x) + val (halfGame x) = val x := by
  induction x with
  | cut A B l r il ir =>
    let x := PGame.cut A B l r
    obtain ⟨_, hl, hr⟩ := (num_iff x).1 hx
    exact half_step x hx (fun i => il i (hl i)) (fun j => ir j (hr j))

private theorem zero_num : isNumber zeroGame :=
  ⟨fun i => i.elim, fun i => i.elim, fun j => j.elim⟩

private theorem one_num : isNumber oneGame :=
  ⟨fun _ j => j.elim, fun _ => zero_num, fun j => j.elim⟩

private theorem one_pos : 0 < val oneGame :=
  (num_bounds oneGame one_num).1 ()

private theorem nat_num (n : ℕ) : isNumber (natGame n) := by
  induction n with
  | zero => exact zero_num
  | succ n ih => exact num_add _ _ ih one_num

private theorem val_nat_succ (n : ℕ) : val (natGame (n + 1)) = val (natGame n) + val oneGame :=
  val_add _ _

private theorem val_nat_add (m n : ℕ) :
    val (natGame (m + n)) = val (natGame m) + val (natGame n) := by
  induction n with
  | zero => simp [natGame, val_zero]
  | succ n ih =>
    rw [Nat.add_succ, val_nat_succ, val_nat_succ, ih, _root_.add_assoc]

private def large (x : PGame) : Prop := ∀ n, val (natGame n) < val x

private theorem half_large {x : PGame} (hx : isNumber x) (h : large x) :
    large (halfGame x) := by
  intro n
  obtain ⟨hn, he⟩ := half_num x hx
  have hnle : ¬ val (halfGame x) ≤ val (natGame n) := by
    intro k
    have q := add_le_add k k
    rw [he, ← val_nat_add] at q
    exact (h (n + n)).not_ge q
  exact lt_of_le_not_ge ((num_total (nat_num n) hn).resolve_right hnle) hnle

private theorem dyadic_num_large {x : PGame} (hx : isNumber x ∧ large x) (n : ℕ) :
    isNumber (dyadicScale x n) ∧ large (dyadicScale x n) := by
  induction n with
  | zero => exact hx
  | succ n ih => exact ⟨(half_num _ ih.1).1, half_large ih.1 ih.2⟩

private theorem nat_cut {T : Type} (r : T → PGame) (h : ∀ j, isNumber (r j) ∧ large (r j)) :
    isNumber (.cut ℕ T natGame r) ∧ large (.cut ℕ T natGame r) := by
  let x := PGame.cut ℕ T natGame r
  have hx : isNumber x :=
    (num_iff x).2 ⟨fun i j => (h j).2 i, nat_num, fun j => (h j).1⟩
  exact ⟨hx, (num_bounds x hx).1⟩

private theorem omega_num_large (n : ℕ) : isNumber (omegaAtDyadic n) ∧ large (omegaAtDyadic n) := by
  induction n with
  | zero => exact nat_cut _ (fun j : PEmpty => j.elim)
  | succ n ih => exact nat_cut _ (dyadic_num_large ih)

private theorem log_num_large : isNumber logOmega ∧ large logOmega :=
  nat_cut _ omega_num_large

private theorem log_lt_half (n : ℕ) : val logOmega < val (halfGame (omegaAtDyadic n)) := by
  have h : val logOmega < val (omegaAtDyadic (n + 1)) :=
    (num_bounds logOmega log_num_large.1).2 (n + 1)
  have k : val (omegaAtDyadic (n + 1)) < val (halfGame (omegaAtDyadic n)) :=
    (num_bounds (omegaAtDyadic (n + 1)) (omega_num_large (n + 1)).1).2 (1 : ℕ)
  exact h.trans k

private theorem log_add_lt (n : ℕ) : val logOmega + val oneGame < val (omegaAtDyadic n) := by
  have h := half_large (omega_num_large n).1 (omega_num_large n).2 1
  have h1 : val (natGame 1) = val oneGame := by
    rw [val_nat_succ, natGame, val_zero, zero_add]
  rw [h1] at h
  exact (add_lt_add (log_lt_half n) h).trans_eq (half_num _ (omega_num_large n).1).2

private theorem omnific : IsOmnificInteger logOmega := by
  let c := PGame.cut Unit Unit (fun _ => subGames logOmega oneGame)
    (fun _ => add logOmega oneGame)
  change isNumber logOmega ∧ val logOmega ≤ val c ∧ val c ≤ val logOmega
  have hsub : val (subGames logOmega oneGame) < val logOmega := by
    rw [val_sub]
    exact sub_lt_self _ one_pos
  have hadd : val logOmega < val (add logOmega oneGame) := by
    rw [val_add]
    exact lt_add_of_pos_right _ one_pos
  refine ⟨log_num_large.1, (val_le logOmega c).2 ⟨?_, ?_⟩, (val_le c logOmega).2 ⟨?_, ?_⟩⟩
  · intro n h
    change ℕ at n
    apply val_left_not c ()
    refine h.trans ?_
    change val (natGame n) ≤ val (subGames logOmega oneGame)
    rw [val_sub, le_sub_iff_add_le, ← val_nat_succ]
    exact (log_num_large.2 (n + 1)).le
  · intro j
    exact hadd.not_ge
  · intro i
    exact hsub.not_ge
  · intro n h
    apply val_right_not c ()
    exact (log_add_lt n).le.trans h

end OMA.S_mo_496393.Proof

theorem OMA.solution : type_of% @OMA.S_mo_496393.main :=
  OMA.S_mo_496393.Proof.omnific
