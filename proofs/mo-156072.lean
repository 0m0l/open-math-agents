import OMAStatements.S_mo_156072
import Mathlib.Computability.Halting

/-
Crux: For every nonempty finite linearly ordered type X and every E : X → X → Prop,
there exist a finite type Y with two linear orders R and S, a point c : Y, and an
embedding a : X → Y with the following properties. For every y : Y, y is in the
image of a iff c <ₛ y and there exists d <ₛ c immediately preceding y in R.
For every x z : X, x ≤ z iff a x ≤ᵣ a z, and E x z iff there exists y : Y
with c <ₛ y outside the image of a such that a x is the greatest image point
below y in R and a z is the greatest image point below y in S.
-/

namespace OMA.TwoOrders

open OMA.S_mo_156072

private def q0 (p : Formula n) : Formula n := .imp p .falsum
private def q1 (p q : Formula n) : Formula n := q0 (.imp p (q0 q))
private def q2 (p : Formula (n + 1)) : Formula n := q0 (.all (q0 p))

@[simp] private theorem realize_neg (p : Formula n) (R S : X → X → Prop) (v) :
    (q0 p).Realize R S v ↔ ¬ p.Realize R S v := Iff.rfl

@[simp] private theorem realize_and (p q : Formula n) (R S : X → X → Prop) (v) :
    (q1 p q).Realize R S v ↔ p.Realize R S v ∧ q.Realize R S v := by
  classical
  change (¬ (p.Realize R S v → ¬ q.Realize R S v)) ↔ _
  tauto

@[simp] private theorem realize_ex (p : Formula (n + 1)) (R S : X → X → Prop) (v) :
    (q2 p).Realize R S v ↔ ∃ x, p.Realize R S (Fin.cons x v) := by
  classical
  exact not_forall_not

private def q3 (s : Bool) (i j : Fin n) : Formula n :=
  if s then .relS i j else .relR i j

private def q4 (s : Bool) (i j : Fin n) : Formula n :=
  q1 (q3 s i j) (q0 (.equal i j))

private def q5 (i j : Fin n) : Formula n :=
  q1 (q4 false i j)
    (.all (q0 (q1 (q4 false i.succ 0) (q4 false 0 j.succ))))

private def q6 (c y : Fin n) : Formula n :=
  q1 (q4 true c y)
    (q2 (q1 (q4 true 0 c.succ) (q5 0 y.succ)))

private def q7 (s : Bool) (c x y : Fin n) : Formula n :=
  q1 (q4 s x y)
    (.all (q0 (q1 (q6 c.succ 0)
      (q1 (q4 s x.succ 0) (q4 s 0 y.succ)))))

private def q8 (c x z : Fin n) : Formula n :=
  q2 (q1 (q4 true c.succ 0)
    (q1 (q0 (q6 c.succ 0))
      (q1 (q7 false c.succ x.succ 0) (q7 true c.succ z.succ 0))))

private def q9 (R : X → X → Prop) (x y : X) : Prop := R x y ∧ x ≠ y

private def q10 (R S : X → X → Prop) (c y : X) : Prop :=
  q9 S c y ∧ ∃ d, q9 S d c ∧ q9 R d y ∧
    ∀ u, ¬ (q9 R d u ∧ q9 R u y)

private def q11 (A : X → Prop) (R : X → X → Prop) (x y : X) : Prop :=
  q9 R x y ∧ ∀ u, ¬ (A u ∧ q9 R x u ∧ q9 R u y)

private def q12 (R S : X → X → Prop) (c x z : X) : Prop :=
  ∃ y, q9 S c y ∧ ¬ q10 R S c y ∧
    q11 (q10 R S c) R x y ∧ q11 (q10 R S c) S z y

@[simp] private theorem realize_strict (R S : X → X → Prop) (s : Bool)
    (i j : Fin n) (v : Fin n → X) :
    (q4 s i j).Realize R S v ↔ q9 (if s then S else R) (v i) (v j) := by
  cases s <;> simp [q4, q3, q9, Formula.Realize]

@[simp] private theorem realize_immediate (R S : X → X → Prop) (i j : Fin n)
    (v : Fin n → X) :
    (q5 i j).Realize R S v ↔
      q9 R (v i) (v j) ∧ ∀ u, ¬ (q9 R (v i) u ∧ q9 R u (v j)) := by
  simp [q5, Formula.Realize.eq_6]

@[simp] private theorem realize_anchor (R S : X → X → Prop) (c y : Fin n)
    (v : Fin n → X) :
    (q6 c y).Realize R S v ↔ q10 R S (v c) (v y) := by
  simp [q6, q10, and_assoc]

@[simp] private theorem realize_last (R S : X → X → Prop) (s : Bool)
    (c x y : Fin n) (v : Fin n → X) :
    (q7 s c x y).Realize R S v ↔
      q11 (q10 R S (v c)) (if s then S else R) (v x) (v y) := by
  simp [q7, q11, Formula.Realize.eq_6]

@[simp] private theorem realize_edge (R S : X → X → Prop) (c x z : Fin n)
    (v : Fin n → X) :
    (q8 c x z).Realize R S v ↔ q12 R S (v c) (v x) (v z) := by
  simp [q8, q12]

private def q13 : {n m : ℕ} → Formula n → Fin m → (Fin n → Fin m) → Formula m
  | _, _, .falsum, _, _ => .falsum
  | _, _, .equal i j, _, f => .equal (f i) (f j)
  | _, _, .relR i j, _, f => .relR (f i) (f j)
  | _, _, .relS i j, c, f => q8 c (f i) (f j)
  | _, _, .imp p q, c, f => .imp (q13 p c f) (q13 q c f)
  | _, _, .all p, c, f =>
    .all (.imp (q6 c.succ 0) (q13 p c.succ (Fin.cons 0 (Fin.succ ∘ f))))

private theorem q14 (R S : X → X → Prop) (p : Formula n)
    (c : Fin m) (f : Fin n → Fin m) (v : Fin m → X)
    (w : Fin n → {x // q10 R S (v c) x}) (hw : ∀ i, (w i).val = v (f i)) :
    (q13 p c f).Realize R S v ↔
      p.Realize (fun x y => R x.val y.val) (fun x y => q12 R S (v c) x.val y.val) w := by
  induction p generalizing m with
  | falsum => rfl
  | equal i j => simp [q13, Formula.Realize, ← hw, Subtype.ext_iff]
  | relR i j => simp [q13, Formula.Realize, hw]
  | relS i j => simp [q13, Formula.Realize, hw, realize_edge]
  | imp p q hp hq =>
    exact imp_congr (hp c f v w hw) (hq c f v w hw)
  | all p hp =>
    change (∀ x, (q6 c.succ 0).Realize R S (Fin.cons x v) →
      (q13 p c.succ (Fin.cons 0 (Fin.succ ∘ f))).Realize R S (Fin.cons x v)) ↔ _
    simp only [realize_anchor, Fin.cons_succ, Fin.cons_zero, Formula.Realize.eq_6]
    have aux (x : X) (hx : q10 R S (v c) x) :
        (q13 p c.succ (Fin.cons 0 (Fin.succ ∘ f))).Realize R S (Fin.cons x v) ↔
        p.Realize (fun x y => R x.val y.val) (fun x y => q12 R S (v c) x.val y.val)
          (Fin.cons ⟨x, hx⟩ w) := by
      apply hp
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simpa using hw j
    exact ⟨fun h x => (aux x.val x.property).mp (h x.val x.property),
      fun h x hx => (aux x hx).mpr (h ⟨x, hx⟩)⟩

private inductive Point {X : Type} (E : X → X → Prop)
  | cut
  | mark (x : X)
  | node (x : X)
  | edge (x y : X) (h : E x y)

private def q15 {X : Type} {E : X → X → Prop} :
    Point E → (WithBot X ×ₗ (Fin 3 ×ₗ WithBot X))
  | .cut => toLex (⊥, toLex (0, ⊥))
  | .mark x => toLex (x, toLex (0, ⊥))
  | .node x => toLex (x, toLex (1, ⊥))
  | .edge x y _ => toLex (x, toLex (2, y))

private def q16 {X : Type} {E : X → X → Prop} :
    Point E → (Fin 3 ×ₗ (WithBot X ×ₗ (Fin 2 ×ₗ WithBot X)))
  | .cut => toLex (1, toLex (⊥, toLex (0, ⊥)))
  | .mark x => toLex (0, toLex (x, toLex (0, ⊥)))
  | .node x => toLex (2, toLex (x, toLex (0, ⊥)))
  | .edge x y _ => toLex (2, toLex (y, toLex (1, x)))

private theorem q17 {E : X → X → Prop} : Function.Injective (@q15 X E) := by
  intro a b h
  cases a <;> cases b <;> simpa [q15] using h

private theorem q18 {E : X → X → Prop} : Function.Injective (@q16 X E) := by
  intro a b h
  cases a <;> cases b <;> simp_all [q16, and_comm]

private def q19 [LinearOrder X] {E : X → X → Prop} (a b : Point E) : Prop :=
  q15 a ≤ q15 b

private def q20 [LinearOrder X] {E : X → X → Prop} (a b : Point E) : Prop :=
  q16 a ≤ q16 b

private theorem q21 [LinearOrder Y] {f : X → Y} (hf : Function.Injective f) :
    IsOrder (fun x y => f x ≤ f y) :=
  ⟨fun _ _ => le_total _ _, fun _ _ h₁ h₂ => hf (le_antisymm h₁ h₂),
    fun _ _ _ => le_trans⟩

private theorem q22 [LinearOrder Y] {f : X → Y} (hf : Function.Injective f)
    (x y : X) : q9 (fun u v => f u ≤ f v) x y ↔ f x < f y := by
  rw [lt_iff_le_and_ne]
  exact and_congr_right' hf.ne_iff.symm

@[simp] private theorem ltOf_modelR [LinearOrder X] {E : X → X → Prop} (a b : Point E) :
    q9 q19 a b ↔ q15 a < q15 b :=
  q22 q17 a b

@[simp] private theorem ltOf_modelS [LinearOrder X] {E : X → X → Prop} (a b : Point E) :
    q9 q20 a b ↔ q16 a < q16 b :=
  q22 q18 a b

private theorem q23 [LinearOrder X] {E : X → X → Prop} (a : Point E) :
    q10 q19 q20 .cut a ↔ ∃ x, a = .node x := by
  cases a with
  | cut => simp [q10]
  | mark x => simp [q10, q16, Prod.Lex.lt_iff]
  | node x =>
    simp only [Point.node.injEq, exists_eq', iff_true]
    refine ⟨?_, .mark x, ?_, ?_, ?_⟩
    · simp [q16, Prod.Lex.lt_iff]
    · simp [q16, Prod.Lex.lt_iff]
    · simp [q15, Prod.Lex.lt_iff]
    · intro u h
      cases u <;> simp [q15, Prod.Lex.lt_iff] at h
      all_goals grind
  | edge x y h =>
    have hn (z : X) : (Point.edge x y h : Point E) ≠ .node z := by
      intro he
      cases he
    simp only [hn, exists_false, iff_false]
    rintro ⟨_, d, hd, hdr, hi⟩
    cases d with
    | cut => simpa using hd
    | mark z =>
      have hzx : z ≤ x := by
        simpa [q15, Prod.Lex.lt_iff, le_iff_lt_or_eq] using hdr
      apply hi (.node x)
      constructor
      · simpa [q15, Prod.Lex.lt_iff, le_iff_lt_or_eq] using hzx
      · simp [q15, Prod.Lex.lt_iff]
    | node z => simpa [q16, Prod.Lex.lt_iff] using hd
    | edge u v hv => simpa [q16, Prod.Lex.lt_iff] using hd

private theorem q24 [LinearOrder X] {E : X → X → Prop} (x y : X) :
    q12 q19 q20 (Point.cut : Point E) (.node x) (.node y) ↔ E x y := by
  have lastR (u v : X) (h : E u v) :
      q11 (q10 q19 q20 Point.cut) q19 (.node x) (.edge u v h) ↔ x = u := by
    simp only [q11, q23, ltOf_modelR]
    constructor
    · rintro ⟨hu, hn⟩
      have hxu : x ≤ u := by simpa [q15, Prod.Lex.lt_iff, le_iff_lt_or_eq] using hu
      by_contra hne
      apply hn (.node u)
      exact ⟨⟨u, rfl⟩, by simpa [q15, Prod.Lex.lt_iff] using lt_of_le_of_ne hxu hne,
        by simp [q15, Prod.Lex.lt_iff]⟩
    · rintro rfl
      refine ⟨by simp [q15, Prod.Lex.lt_iff], ?_⟩
      rintro _ ⟨⟨z, rfl⟩, hz, hz'⟩
      simp [q15, Prod.Lex.lt_iff] at hz hz'
      grind
  have lastS (u v : X) (h : E u v) :
      q11 (q10 q19 q20 Point.cut) q20 (.node y) (.edge u v h) ↔ y = v := by
    simp only [q11, q23, ltOf_modelS]
    constructor
    · rintro ⟨hv, hn⟩
      have hyv : y ≤ v := by simpa [q16, Prod.Lex.lt_iff, le_iff_lt_or_eq] using hv
      by_contra hne
      apply hn (.node v)
      exact ⟨⟨v, rfl⟩, by simpa [q16, Prod.Lex.lt_iff] using lt_of_le_of_ne hyv hne,
        by simp [q16, Prod.Lex.lt_iff]⟩
    · rintro rfl
      refine ⟨by simp [q16, Prod.Lex.lt_iff], ?_⟩
      rintro _ ⟨⟨z, rfl⟩, hz, hz'⟩
      simp [q16, Prod.Lex.lt_iff] at hz hz'
      grind
  constructor
  · rintro ⟨p, hp, hnp, hR, hS⟩
    cases p with
    | cut => simpa using hp
    | mark z => simpa [q16, Prod.Lex.lt_iff] using hp
    | node z => exact (hnp ((q23 _).mpr ⟨z, rfl⟩)).elim
    | edge u v h =>
      rw [lastR u v h] at hR
      rw [lastS u v h] at hS
      rwa [hR, hS]
  · intro h
    exact ⟨.edge x y h, by simp [q16, Prod.Lex.lt_iff],
      by simp [q23], (lastR x y h).mpr rfl, (lastS x y h).mpr rfl⟩

private theorem q25 [LinearOrder X] {E : X → X → Prop} (x y : X) :
    q19 (Point.node x : Point E) (.node y) ↔ x ≤ y := by
  simp [q19, le_iff_lt_or_eq, q15, Prod.Lex.lt_iff]

private theorem q26 (p : Formula n) (R S : X → X → Prop) (R' S' : Y → Y → Prop)
    (f : X → Y) (hi : Function.Injective f) (hs : Function.Surjective f)
    (hR : ∀ x y, R' (f x) (f y) ↔ R x y) (hS : ∀ x y, S' (f x) (f y) ↔ S x y)
    (v : Fin n → X) : p.Realize R' S' (f ∘ v) ↔ p.Realize R S v := by
  induction p with
  | falsum => rfl
  | equal i j => exact hi.eq_iff
  | relR i j => exact hR _ _
  | relS i j => exact hS _ _
  | imp p q hp hq => exact imp_congr (hp v) (hq v)
  | all p hp =>
    change (∀ y, p.Realize R' S' (Fin.cons y (f ∘ v))) ↔
      (∀ x, p.Realize R S (Fin.cons x v))
    have he (x : X) : Fin.cons (f x) (f ∘ v) = f ∘ Fin.cons x v := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    constructor
    · intro h x
      apply (hp _).mp
      rw [← he]
      exact h _
    · intro h y
      obtain ⟨x, rfl⟩ := hs y
      rw [he]
      exact (hp _).mpr (h x)

private def q27 (p : Formula 0) : Prop :=
  ∃ (X : Type) (_ : Finite X) (_ : Nonempty X) (R S : X → X → Prop),
    IsOrder R ∧ p.Realize R S Fin.elim0

private def q28 (p : Formula 0) : Formula 0 :=
  q2 (q1 (q2 (q6 (1 : Fin 2) 0)) (q13 p 0 Fin.elim0))

private theorem q29 (p : Formula 0) :
    ¬ Valid (q0 (q28 p)) ↔ q27 p := by
  classical
  constructor
  · intro h
    unfold Valid at h
    push_neg at h
    obtain ⟨X, hfin, hnon, R, S, hR, _, v, hv⟩ := h
    have hp : (q28 p).Realize R S v := by simpa using hv
    obtain ⟨c, hc, ht⟩ := (realize_ex _ _ _ _).mp hp
      |>.imp fun _ h => (realize_and _ _ _ _ _).mp h
    simp only [realize_ex, realize_anchor, Fin.cons_zero,
      show (1 : Fin 2) = (0 : Fin 1).succ from rfl, Fin.cons_succ] at hc
    let Y := {x // q10 R S c x}
    haveI : Nonempty Y := ⟨⟨hc.choose, hc.choose_spec⟩⟩
    refine ⟨Y, inferInstance, inferInstance, fun x y => R x.val y.val,
      fun x y => q12 R S c x.val y.val, ?_, ?_⟩
    · exact ⟨fun x y => hR.1 x.val y.val,
        fun x y h₁ h₂ => Subtype.ext (hR.2.1 x.val y.val h₁ h₂),
        fun x y z => hR.2.2 x.val y.val z.val⟩
    · exact (q14 R S p 0 Fin.elim0 (Fin.cons c v) Fin.elim0
        (fun i => i.elim0)).mp ht
  · rintro ⟨X, hfin, hnon, R, E, hR, hp⟩ h
    letI : LinearOrder X :=
      { le := R
        le_refl := fun x => (hR.1 x x).elim id id
        le_trans := fun _ _ _ => hR.2.2 _ _ _
        le_antisymm := fun _ _ => hR.2.1 _ _
        le_total := hR.1
        toDecidableLE := Classical.decRel _ }
    haveI : Finite (WithBot X ×ₗ (Fin 3 ×ₗ WithBot X)) := by
      change Finite (Option X × (Fin 3 × Option X))
      infer_instance
    haveI : Finite (Point E) := Finite.of_injective q15 q17
    haveI : Nonempty (Point E) := ⟨.cut⟩
    have hreal := h (Point E) q19 q20 (q21 q17)
      (q21 q18) Fin.elim0
    apply (realize_neg _ _ _ _).mp hreal
    apply (realize_ex _ _ _ _).mpr
    refine ⟨.cut, (realize_and _ _ _ _ _).mpr ⟨?_, ?_⟩⟩
    · obtain ⟨x⟩ := hnon
      exact (realize_ex _ _ _ _).mpr
        ⟨.node x, (realize_anchor _ _ _ _ _).mpr ((q23 _).mpr ⟨x, rfl⟩)⟩
    · apply (q14 q19 q20 p 0 Fin.elim0
        (Fin.cons (Point.cut : Point E) Fin.elim0) Fin.elim0 (fun i => i.elim0)).mpr
      let f (x : X) : {a : Point E // q10 q19 q20 .cut a} :=
        ⟨.node x, (q23 _).mpr ⟨x, rfl⟩⟩
      have hi : Function.Injective f := fun _ _ he => Point.node.inj (congrArg Subtype.val he)
      have hs : Function.Surjective f := by
        intro a
        obtain ⟨x, hx⟩ := (q23 a.val).mp a.property
        exact ⟨x, Subtype.ext hx.symm⟩
      have H := (q26 p R E (fun x y => q19 x.val y.val)
        (fun x y => q12 q19 q20 (Point.cut : Point E) x.val y.val)
        f hi hs (q25 (E := E)) (q24 (E := E)) Fin.elim0).mpr hp
      have hv : f ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → {a : Point E //
          q10 q19 q20 .cut a}) := funext fun i => i.elim0
      rwa [hv] at H

private theorem q30 (p q : Formula n) (h : p.code = q.code) : p = q := by
  induction p with
  | falsum =>
    cases q <;> simp_all [Formula.code]
  | equal i j =>
    cases q <;> simp_all [Formula.code, Nat.pair_eq_pair, Fin.ext_iff]
  | relR i j =>
    cases q <;> simp_all [Formula.code, Nat.pair_eq_pair, Fin.ext_iff]
  | relS i j =>
    cases q <;> simp_all [Formula.code, Nat.pair_eq_pair, Fin.ext_iff]
  | imp p r hp hr =>
    cases q <;> simp only [Formula.code, Nat.succ.injEq, Nat.pair_eq_pair,
      Formula.imp.injEq] at h ⊢ <;> aesop
  | all p hp =>
    cases q <;> simp only [Formula.code, Nat.succ.injEq, Nat.pair_eq_pair,
      Formula.all.injEq] at h ⊢ <;> aesop

private theorem q31 (p : Formula n) : theory (Nat.pair n p.code) ↔ Valid p := by
  constructor
  · rintro ⟨m, q, h, hq⟩
    obtain ⟨rfl, he⟩ := Nat.pair_eq_pair.mp h
    rwa [q30 p q he] at *
  · intro h
    exact ⟨n, p, rfl, h⟩

private def q32 (i : Fin n) : Formula n :=
  .all (.relR i.succ 0)

private def q33 (i : Fin n) : Formula n :=
  q2 (q1 (q32 0) (q6 0 i.succ))

private def q34 (m : ℕ) : Formula (m + 1) :=
  .all (q0 (q1 (q33 0) (q4 false 0 (0 : Fin (m + 1)).succ)))

private def q35 (m : ℕ) : Formula (m + 2) :=
  q1 (q33 0) (q1 (q4 false 0 (0 : Fin (m + 1)).succ)
    (.all (q0 (q1 (q33 0)
      (q1 (q4 false (0 : Fin (m + 2)).succ 0)
        (q4 false 0 (0 : Fin (m + 1)).succ.succ))))))

private def q36 : ℕ → (m : ℕ) → Formula (m + 1)
  | 0, m => q34 m
  | k + 1, m => q2 (q1 (q35 m) (q36 k (m + 1)))

private def q37 (p : Formula 1) : Formula 1 :=
  q2 (q1 (q32 0)
    (q1 (q6 0 (1 : Fin 2)) (q13 p 0 (fun _ => 1))))

private def q38 (p : Formula 1) (k : ℕ) : Formula 0 :=
  q0 (q2 (q1 (q36 k 0) (q37 p)))

private def q39 (a b : ℕ) : ℕ := Nat.pair 3 (Nat.pair a b) + 1
private def q40 (a : ℕ) : ℕ := q39 a 0
private def q41 (a b : ℕ) : ℕ := q40 (q39 a (q40 b))
private def q42 (a : ℕ) : ℕ := Nat.pair 4 a + 1
private def q43 (a : ℕ) : ℕ := q40 (q42 (q40 a))

private theorem q44 : Primrec₂ q39 :=
  Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 3) Primrec₂.natPair)

private theorem q45 : Primrec q40 :=
  q44.comp Primrec.id (Primrec.const 0)

private theorem q46 : Primrec q42 :=
  Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 4) Primrec.id)

private theorem q47 : Primrec₂ q41 :=
  q45.comp (q44.comp Primrec.fst (q45.comp Primrec.snd))

private theorem q48 : Primrec q43 := q45.comp (q46.comp q45)

@[simp] private theorem code_neg (p : Formula n) : (q0 p).code = q40 p.code := rfl
@[simp] private theorem code_and (p q : Formula n) :
    (q1 p q).code = q41 p.code q.code := rfl
@[simp] private theorem code_ex (p : Formula (n + 1)) : (q2 p).code = q43 p.code := rfl

private def q49 (k : ℕ) : ℕ :=
  Nat.rec (q34 0).code (fun _ h => q43 (q41 (q35 0).code h)) k

private theorem q50 (k m : ℕ) : (q36 k m).code = q49 k := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    simp only [q36, q49, code_ex, code_and, ih]
    rfl

private theorem q51 (p : Formula 1) :
    Computable (fun k => Nat.pair 0 (q38 p k).code) := by
  have hc : Computable q49 := by
    refine Computable.nat_rec (f := id) (g := fun _ => (q34 0).code)
      (h := fun _ b => q43 (q41 (q35 0).code b.2))
      Computable.id (Computable.const _) ?_
    exact (q48.comp (q47.comp (Primrec.const _) (Primrec.snd.comp Primrec.snd))).to_comp
  have hq := (Primrec₂.natPair.comp (Primrec.const 0)
    (q45.comp (q48.comp (q47.comp Primrec.id (Primrec.const (q37 p).code))))).to_comp
  exact (hq.comp hc).of_eq (fun k => by simp [q38, q50])

private def q52 (R : X → X → Prop) : ℕ → X → Prop
  | 0, x => ∀ y, ¬ q9 R y x
  | k + 1, x => ∃ y, q11 (fun _ => True) R y x ∧ q52 R k y

@[simp] private theorem realize_least (R S : X → X → Prop) (i : Fin n) (v : Fin n → X) :
    (q32 i).Realize R S v ↔ ∀ x, R (v i) x := by
  simp [q32, Formula.Realize.eq_6, Formula.Realize.eq_3]

private theorem q53 (R S : X → X → Prop) (hR : IsOrder R)
    (c : X) (hc : ∀ x, R c x) (i : Fin n) (v : Fin n → X) :
    (q33 i).Realize R S v ↔ q10 R S c (v i) := by
  simp only [q33, realize_ex, realize_and, realize_least, realize_anchor,
    Fin.cons_zero, Fin.cons_succ]
  constructor
  · rintro ⟨d, hd, ha⟩
    have he := hR.2.1 _ _ (hd c) (hc d)
    rwa [he] at ha
  · exact fun ha => ⟨c, hc, ha⟩

private theorem q54 (R S : X → X → Prop) (hR : IsOrder R)
    (c : X) (hc : ∀ x, R c x) (k m : ℕ) (v : Fin (m + 1) → X)
    (hx : q10 R S c (v 0)) :
    (q36 k m).Realize R S v ↔
      q52 (fun x y : {x // q10 R S c x} => R x.val y.val) k ⟨v 0, hx⟩ := by
  have he (x y : {x // q10 R S c x}) : q9 (fun u w => R u.val w.val) x y ↔
      q9 R x.val y.val := and_congr_right' (not_congr Subtype.ext_iff)
  induction k generalizing m with
  | zero =>
    simp only [q36, q34, Formula.Realize.eq_6, realize_neg,
      realize_and, q53 R S hR c hc, realize_strict, Bool.false_eq_true,
      if_false, Fin.cons_zero, Fin.cons_succ, q52, he, Subtype.forall]
    tauto
  | succ k ih =>
    simp only [q36, realize_ex, realize_and, q35, q53 R S hR c hc,
      realize_strict, Formula.Realize.eq_6, realize_neg, Bool.false_eq_true,
      if_false, Fin.cons_zero, Fin.cons_succ]
    constructor
    · rintro ⟨y, ⟨hy, hyx, hlast⟩, hr⟩
      refine ⟨⟨y, hy⟩, ⟨(he _ _).mpr hyx, ?_⟩, (ih _ _ hy).mp hr⟩
      rintro z ⟨_, h₁, h₂⟩
      exact hlast z.val ⟨z.property, (he _ _).mp h₁, (he _ _).mp h₂⟩
    · rintro ⟨y, ⟨hyx, hlast⟩, hr⟩
      refine ⟨y.val, ⟨y.property, (he _ _).mp hyx, ?_⟩, (ih _ _ y.property).mpr hr⟩
      rintro z ⟨hz, h₁, h₂⟩
      exact hlast ⟨z, hz⟩ ⟨trivial, (he _ _).mpr h₁, (he _ _).mpr h₂⟩

private theorem q55 (R : X → X → Prop) (R' : Y → Y → Prop) (f : X → Y)
    (hi : Function.Injective f) (hs : Function.Surjective f)
    (hR : ∀ x y, R' (f x) (f y) ↔ R x y) (k : ℕ) (x : X) :
    q52 R' k (f x) ↔ q52 R k x := by
  have hlt (u v) : q9 R' (f u) (f v) ↔ q9 R u v :=
    and_congr (hR _ _) (not_congr hi.eq_iff)
  have hlast (u v) : q11 (fun _ => True) R' (f u) (f v) ↔
      q11 (fun _ => True) R u v := by
    simp only [q11, hlt, true_and]
    constructor
    · exact fun ⟨h, hh⟩ => ⟨h, fun z hz => hh (f z) ⟨(hlt _ _).mpr hz.1, (hlt _ _).mpr hz.2⟩⟩
    · rintro ⟨h, hh⟩
      refine ⟨h, ?_⟩
      intro z
      obtain ⟨u, rfl⟩ := hs z
      simpa only [hlt] using hh u
  induction k generalizing x with
  | zero =>
    constructor
    · exact fun h y hy => h (f y) ((hlt _ _).mpr hy)
    · intro h y
      obtain ⟨z, rfl⟩ := hs y
      simpa only [hlt] using h z
  | succ k ih =>
    constructor
    · rintro ⟨y, hy, hh⟩
      obtain ⟨z, rfl⟩ := hs y
      exact ⟨z, (hlast _ _).mp hy, (ih _).mp hh⟩
    · rintro ⟨y, hy, hh⟩
      exact ⟨f y, (hlast _ _).mpr hy, (ih _).mpr hh⟩

private theorem q56 (x : Fin N) (k : ℕ) :
    q52 (fun a b : Fin N => a ≤ b) k x ↔ x.val = k := by
  have hlt (a b : Fin N) : q9 (fun a b : Fin N => a ≤ b) a b ↔ a.val < b.val := by
    rw [← Fin.lt_def, lt_iff_le_and_ne]
    rfl
  induction k generalizing x with
  | zero =>
    simp only [q52, hlt]
    constructor
    · intro h
      by_contra hn
      have hz : 0 < x.val := by omega
      exact h ⟨0, by omega⟩ hz
    · intro h y
      omega
  | succ k ih =>
    simp only [q52, q11, hlt, true_and, ih]
    constructor
    · rintro ⟨y, ⟨hy, hlast⟩, hk⟩
      by_contra hn
      exact hlast ⟨y.val + 1, by omega⟩ (by simp; omega)
    · intro hx
      exact ⟨⟨k, by omega⟩, ⟨by simp; omega, fun y h => by simp at h; omega⟩, rfl⟩

private def q57 (p : Formula 1) (k : ℕ) : Prop :=
  ∃ (X : Type) (_ : Finite X) (R E : X → X → Prop) (x : X),
    IsOrder R ∧ q52 R k x ∧ p.Realize R E (Fin.cons x Fin.elim0)

private theorem q58 (p : Formula 1) (k : ℕ) :
    ¬Valid (q38 p k) ↔ q57 p k := by
  classical
  constructor
  · intro h
    unfold Valid at h
    push_neg at h
    obtain ⟨X, hfin, _, R, S, hR, _, v, hv⟩ := h
    have hp : (q2 (q1 (q36 k 0) (q37 p))).Realize R S v := by
      simpa [q38] using hv
    simp only [realize_ex, realize_and, q37, realize_least, realize_anchor,
      Fin.cons_zero, show (1 : Fin 2) = (0 : Fin 1).succ from rfl, Fin.cons_succ] at hp
    obtain ⟨x, hr, c, hc, hx, ht⟩ := hp
    let Y := {y // q10 R S c y}
    let f : Fin 1 → Fin 2 := fun _ => 1
    let w : Fin 1 → Y := Fin.cons ⟨x, hx⟩ Fin.elim0
    refine ⟨Y, inferInstance, fun x y => R x.val y.val, fun x y => q12 R S c x.val y.val,
      ⟨x, hx⟩, ?_, (q54 R S hR c hc _ _ _ hx).mp hr, ?_⟩
    · exact ⟨fun x y => hR.1 x.val y.val,
        fun x y h₁ h₂ => Subtype.ext (hR.2.1 x.val y.val h₁ h₂),
        fun x y z => hR.2.2 x.val y.val z.val⟩
    · exact (q14 R S p 0 f (Fin.cons c (Fin.cons x v)) w
        (fun i => Fin.cases rfl (fun j => j.elim0) i)).mp ht
  · rintro ⟨X, hfin, R, E, x, hR, hr, hp⟩ h
    letI : LinearOrder X :=
      { le := R
        le_refl := fun a => (hR.1 a a).elim id id
        le_trans := fun _ _ _ => hR.2.2 _ _ _
        le_antisymm := fun _ _ => hR.2.1 _ _
        le_total := hR.1
        toDecidableLE := Classical.decRel _ }
    haveI : Finite (WithBot X ×ₗ (Fin 3 ×ₗ WithBot X)) := by
      change Finite (Option X × (Fin 3 × Option X))
      infer_instance
    haveI : Finite (Point E) := Finite.of_injective q15 q17
    haveI : Nonempty (Point E) := ⟨.cut⟩
    have horderR : IsOrder (@q19 X _ E) := q21 q17
    have hcut (a : Point E) : q19 .cut a := by
      cases a <;> simp [q19, q15, le_iff_lt_or_eq, Prod.Lex.lt_iff]
    let Y := {a : Point E // q10 q19 q20 .cut a}
    let f (a : X) : Y := ⟨.node a, (q23 _).mpr ⟨a, rfl⟩⟩
    have hi : Function.Injective f := fun _ _ he => Point.node.inj (congrArg Subtype.val he)
    have hs : Function.Surjective f := by
      intro a
      obtain ⟨z, hz⟩ := (q23 a.val).mp a.property
      exact ⟨z, Subtype.ext hz.symm⟩
    have hx := (f x).property
    have hh := h (Point E) q19 q20 horderR (q21 q18) Fin.elim0
    have hn := (realize_neg _ _ _ _).mp hh
    apply hn
    simp only [realize_ex, realize_and, q37, realize_least, realize_anchor, Fin.cons_zero,
      show (1 : Fin 2) = (0 : Fin 1).succ from rfl, Fin.cons_succ]
    refine ⟨.node x, ?_, .cut, hcut, hx, ?_⟩
    · exact (q54 _ _ horderR _ hcut _ _ _ hx).mpr
        ((q55 R _ f hi hs (q25 (E := E)) k x).mpr hr)
    · apply (q14 q19 q20 p 0 (fun _ => 1)
        (Fin.cons (Point.cut : Point E) (Fin.cons (.node x) Fin.elim0))
        (f ∘ Fin.cons x Fin.elim0) (fun i => Fin.cases rfl (fun j => j.elim0) i)).mpr
      exact (q26 p R E (fun x y : Y => q19 x.val y.val)
        (fun x y : Y => q12 q19 q20 .cut x.val y.val)
        f hi hs (q25 (E := E)) (q24 (E := E)) _).mpr hp

private theorem q59 {α β : Type} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred (fun a => p (f a)) := by
  obtain ⟨d, hd⟩ := hp
  letI := d
  exact ⟨fun a => d (f a), hd.comp hf⟩

open Filter

private inductive Arith : ℕ → Type
  | eq (x y : Fin n) : Arith n
  | lt (x y : Fin n) : Arith n
  | zero (x : Fin n) : Arith n
  | succ (x y : Fin n) : Arith n
  | op (tag : Fin 4) (x y z : Fin n) : Arith n
  | conj (p q : Arith n) : Arith n
  | disj (p q : Arith n) : Arith n
  | impl (p q : Arith n) : Arith n
  | ex (p : Arith (n + 1)) : Arith n
  | all (p : Arith (n + 1)) : Arith n

private abbrev q60 := Fin 4 → ℕ → ℕ → ℕ → Prop

private def Arith.holds (N : ℕ) (A : q60) : {n : ℕ} → Arith n → (Fin n → ℕ) → Prop
  | _, .eq x y, v => v x = v y
  | _, .lt x y, v => v x < v y
  | _, .zero x, v => v x = 0
  | _, .succ x y, v => v x + 1 = v y
  | _, .op tag x y z, v => A tag (v x) (v y) (v z)
  | _, .conj p q, v => p.holds N A v ∧ q.holds N A v
  | _, .disj p q, v => p.holds N A v ∨ q.holds N A v
  | _, .impl p q, v => p.holds N A v → q.holds N A v
  | _, .ex p, v => ∃ a < N, p.holds N A (Fin.cons a v)
  | _, .all p, v => ∀ a < N, p.holds N A (Fin.cons a v)

private def q61 (c : ℕ) : ℕ → ℕ
  | 0 => c.unpair.1
  | i + 1 => q61 c.unpair.2 i

private def q62 : q60 :=
  ![fun x y z => x + y = z, fun x y z => x * y = z,
    fun x y z => Nat.pair x y = z, fun x y z => q61 x y = z]

private abbrev q63 := ∀ {n : ℕ}, Fin n → Fin n → Arith n

private def q64 (A : q60) : Prop := ∀ o x y z, A o x y z → q62 o x y z

private def q65 (p : q63) (f : ℕ → ℕ) : Prop :=
  (∀ {N n} (A : q60) (hA : q64 A) (v : Fin n → ℕ) (i j : Fin n),
    (p i j).holds N A v → f (v i) = v j) ∧
  (∀ {n} (v : Fin n → ℕ) (i j : Fin n), f (v i) = v j →
    ∀ᶠ N in atTop, (p i j).holds N q62 v)

private def q66 : q63 := fun i j => .ex (.op 2 j.succ 0 i.succ)
private def q67 : q63 := fun i j => .ex (.op 2 0 j.succ i.succ)

private def q68 (p q : q63) : q63 :=
  fun i j => .ex (.conj (q i.succ 0) (p 0 j.succ))

private def q69 (p q : q63) : q63 :=
  fun i j => .ex (.conj (p i.succ 0) (.ex (.conj (q i.succ.succ 0)
    (.op 2 (0 : Fin (_ + 1)).succ 0 j.succ.succ))))

private def q70 (p : q63) (z t : Fin n) : Arith n :=
  .ex (.conj (p z.succ 0) (.ex (.conj (.zero 0)
    (.op 3 t.succ.succ 0 (0 : Fin (_ + 1)).succ))))

private def q71 (q : q63) (z t i : Fin n) : Arith n :=
  .ex (.conj (.succ i.succ 0)
    (.ex (.conj (.op 3 t.succ.succ i.succ.succ 0)
      (.ex (.conj (.op 3 t.succ.succ.succ (0 : Fin (_ + 1)).succ.succ 0)
        (.ex (.conj (.op 2 i.succ.succ.succ.succ (0 : Fin (_ + 1)).succ.succ 0)
          (.ex (.conj (.op 2 z.succ.succ.succ.succ.succ (0 : Fin (_ + 1)).succ 0)
            (q 0 (0 : Fin (_ + 1)).succ.succ))))))))))

private def q72 (p q : q63) : q63 :=
  fun i j => .ex (.ex (.conj (.op 2 (0 : Fin (_ + 1)).succ 0 i.succ.succ)
    (.ex (.conj (q70 p (0 : Fin (_ + 1)).succ.succ 0)
      (.conj (.op 3 0 (0 : Fin (_ + 1)).succ j.succ.succ.succ)
        (.all (.impl (.lt 0 (0 : Fin (_ + 1)).succ.succ)
          (q71 q (0 : Fin (_ + 1)).succ.succ.succ (0 : Fin (_ + 1)).succ 0))))))))

private theorem q73 (p q : q63) (N : ℕ) (A : q60) (v : Fin m → ℕ)
    (i j : Fin m) :
    (q72 p q i j).holds N A v ↔
      ∃ z < N, ∃ n < N, A 2 z n (v i) ∧ ∃ t < N,
        (∃ b < N, (p (0 : Fin (m + 1)).succ.succ.succ 0).holds N A
          (Fin.cons b (Fin.cons t (Fin.cons n (Fin.cons z v)))) ∧
          ∃ a < N, a = 0 ∧ A 3 t a b) ∧
        A 3 t n (v j) ∧
        ∀ k < N, k < n → ∃ l < N, k + 1 = l ∧ ∃ a < N, A 3 t k a ∧
          ∃ b < N, A 3 t l b ∧ ∃ c < N, A 2 k a c ∧ ∃ d < N, A 2 z c d ∧
            (q 0 (0 : Fin (m + 7)).succ.succ).holds N A
              (Fin.cons d (Fin.cons c (Fin.cons b (Fin.cons a
                (Fin.cons l (Fin.cons k (Fin.cons t (Fin.cons n (Fin.cons z v))))))))) := by
  simp only [q72, q70, q71, Arith.holds, Fin.cons_succ, Fin.cons_zero]

private def q74 (f g : ℕ → ℕ) (z : ℕ) : ℕ → ℕ :=
  Nat.rec (f z) (fun k a => g (Nat.pair z (Nat.pair k a)))

private def q75 (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.pair (a 0) (q75 (fun i => a (i + 1)) n)

private theorem q76 (a : ℕ → ℕ) (n i : ℕ) (hi : i < n) :
    q61 (q75 a n) i = a i := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [q75, q61, Nat.unpair_pair]
    | succ i =>
      simp only [q75, q61, Nat.unpair_pair]
      exact ih (fun j => a (j + 1)) i (by omega)

private theorem q77 {p q : q63} {f g : ℕ → ℕ}
    (hp : q65 p f) (hq : q65 q g) :
    q65 (q72 p q) (Nat.unpaired (q74 f g)) := by
  constructor
  · intro N m A hA v i j h
    obtain ⟨z, hz, n, hn, hzn, t, ht, ⟨b, hb, hpb, a, ha, rfl, htb⟩, htj, hs⟩ :=
      (q73 p q N A v i j).mp h
    have hzn' : Nat.pair z n = v i := hA _ _ _ _ hzn
    have hbase : q61 t 0 = f z :=
      (hA _ _ _ _ htb).trans (hp.1 A hA _ _ _ hpb).symm
    have hrec (k : ℕ) (hk : k ≤ n) : q61 t k = q74 f g z k := by
      induction k with
      | zero => exact hbase
      | succ k ih =>
        obtain ⟨l, hl, rfl, a, ha, hta, b, hb, htb, c, hc, hpc, d, hd, hpd, hqb⟩ :=
          hs k (by omega) (by omega)
        have ha' : q61 t k = a := hA _ _ _ _ hta
        have hb' : q61 t (k + 1) = b := hA _ _ _ _ htb
        have hc' : Nat.pair k a = c := hA _ _ _ _ hpc
        have hd' : Nat.pair z c = d := hA _ _ _ _ hpd
        have hg' : g d = b := hq.1 A hA _ _ _ hqb
        rw [hb', ← hg', ← hd', ← hc', ← ha', ih (by omega)]
        rfl
    have he : q61 t n = v j := hA _ _ _ _ htj
    rw [← hzn', Nat.unpaired, Nat.unpair_pair]
    exact (hrec n le_rfl).symm.trans he
  · intro m v i j he
    let z := (v i).unpair.1
    let n := (v i).unpair.2
    let a := q74 f g z
    let t := q75 a (n + 1)
    have hread (k : ℕ) (hk : k ≤ n) : q61 t k = a k :=
      q76 a (n + 1) k (by omega)
    have hbase := hp.2 (Fin.cons (a 0) (Fin.cons t (Fin.cons n (Fin.cons z v))))
      (0 : Fin (m + 1)).succ.succ.succ 0 rfl
    have hstep (k : Fin n) :
        ∀ᶠ N in atTop, ∃ l < N, (k : ℕ) + 1 = l ∧ ∃ u < N, q61 t k = u ∧
          ∃ w < N, q61 t l = w ∧ ∃ c < N, Nat.pair k u = c ∧ ∃ d < N, Nat.pair z c = d ∧
            (q 0 (0 : Fin (m + 7)).succ.succ).holds N q62
              (Fin.cons d (Fin.cons c (Fin.cons w (Fin.cons u
                (Fin.cons l (Fin.cons k.val (Fin.cons t (Fin.cons n (Fin.cons z v))))))))) := by
      let l := k.val + 1
      let u := a k
      let w := a l
      let c := Nat.pair k u
      let d := Nat.pair z c
      have hq' := hq.2 (Fin.cons d (Fin.cons c (Fin.cons w (Fin.cons u
          (Fin.cons l (Fin.cons k.val (Fin.cons t (Fin.cons n (Fin.cons z v)))))))))
        0 (0 : Fin (m + 7)).succ.succ rfl
      filter_upwards [hq', eventually_gt_atTop (l + u + w + c + d)] with N hqN hN
      exact ⟨l, by omega, rfl, u, by omega, hread _ (by omega), w, by omega,
        hread _ (by have := k.isLt; omega), c, by omega, rfl, d, by omega, rfl, hqN⟩
    have hsteps := (eventually_all (ι := Fin n)).mpr hstep
    filter_upwards [hbase, hsteps, eventually_gt_atTop (z + n + t + a 0)] with N hpN hsN hN
    apply (q73 p q N q62 v i j).mpr
    refine ⟨z, by omega, n, by omega, Nat.pair_unpair _, t, by omega,
      ⟨a 0, by omega, hpN, 0, by omega, rfl, hread 0 (Nat.zero_le _)⟩,
      (hread _ le_rfl).trans he, ?_⟩
    exact fun k _ hk => hsN ⟨k, hk⟩

private theorem q78 {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    ∃ p : q63, q65 p f := by
  induction hf with
  | zero =>
    exact ⟨fun _ j => .zero j, fun _ _ _ _ _ h => (show _ = 0 from h).symm,
      fun _ _ _ h => Filter.Eventually.of_forall fun _ => h.symm⟩
  | succ =>
    exact ⟨Arith.succ, fun _ _ _ _ _ h => h,
      fun _ _ _ h => Filter.Eventually.of_forall fun _ => h⟩
  | left =>
    refine ⟨q66, ?_, ?_⟩
    · intro N m A hA v i j h
      obtain ⟨y, _, h⟩ := h
      have hh : Nat.pair (v j) y = v i := hA _ _ _ _ h
      change (v i).unpair.1 = v j
      rw [← hh, Nat.unpair_pair]
    · intro m v i j h
      filter_upwards [eventually_gt_atTop (v i).unpair.2] with N hN
      refine ⟨(v i).unpair.2, hN, ?_⟩
      change Nat.pair (v j) (v i).unpair.2 = v i
      rw [← h]
      exact Nat.pair_unpair _
  | right =>
    refine ⟨q67, ?_, ?_⟩
    · intro N m A hA v i j h
      obtain ⟨y, _, h⟩ := h
      have hh : Nat.pair y (v j) = v i := hA _ _ _ _ h
      change (v i).unpair.2 = v j
      rw [← hh, Nat.unpair_pair]
    · intro m v i j h
      filter_upwards [eventually_gt_atTop (v i).unpair.1] with N hN
      refine ⟨(v i).unpair.1, hN, ?_⟩
      change Nat.pair (v i).unpair.1 (v j) = v i
      rw [← h]
      exact Nat.pair_unpair _
  | @pair f g _ _ ih₁ ih₂ =>
    obtain ⟨p, hp⟩ := ih₁
    obtain ⟨q, hq⟩ := ih₂
    refine ⟨q69 p q, ?_, ?_⟩
    · intro N m A hA v i j h
      obtain ⟨a, _, hpa, b, _, hqb, hab⟩ := h
      have hf : f (v i) = a := hp.1 A hA _ _ _ hpa
      have hg : g (v i) = b := hq.1 A hA _ _ _ hqb
      change Nat.pair (f (v i)) (g (v i)) = v j
      rw [hf, hg]
      exact hA _ _ _ _ hab
    · intro m v i j h
      have h₁ := hp.2 (Fin.cons (f (v i)) v) i.succ 0 rfl
      have h₂ := hq.2 (Fin.cons (g (v i)) (Fin.cons (f (v i)) v)) i.succ.succ 0 rfl
      filter_upwards [h₁, h₂, eventually_gt_atTop (f (v i) + g (v i))] with N h₁ h₂ hN
      exact ⟨f (v i), by omega, h₁, g (v i), by omega, h₂, h⟩
  | @comp f g _ _ ih₁ ih₂ =>
    obtain ⟨p, hp⟩ := ih₁
    obtain ⟨q, hq⟩ := ih₂
    refine ⟨q68 p q, ?_, ?_⟩
    · intro N m A hA v i j h
      obtain ⟨a, _, hqa, hpa⟩ := h
      have hg : g (v i) = a := hq.1 A hA _ _ _ hqa
      change f (g (v i)) = v j
      rw [hg]
      exact hp.1 A hA _ _ _ hpa
    · intro m v i j h
      have h₁ := hq.2 (Fin.cons (g (v i)) v) i.succ 0 rfl
      have h₂ := hp.2 (Fin.cons (g (v i)) v) 0 j.succ h
      filter_upwards [h₁, h₂, eventually_gt_atTop (g (v i))] with N h₁ h₂ hN
      exact ⟨g (v i), hN, h₁, h₂⟩
  | prec _ _ ih₁ ih₂ =>
    obtain ⟨p, hp⟩ := ih₁
    obtain ⟨q, hq⟩ := ih₂
    exact ⟨q72 p q, q77 hp hq⟩

private def q79 (p : q63) : Arith 1 :=
  .ex (.ex (.ex (.ex (.conj (.zero 0) (.conj (.succ 0 1)
    (.conj (.op 2 3 4 2) (p 2 1)))))))

private theorem q80 (p : q63) {f : ℕ → ℕ} (hp : q65 p f)
    (N : ℕ) (A : q60) (hA : q64 A) (k : ℕ)
    (h : (q79 p).holds N A (Fin.cons k Fin.elim0)) :
    ∃ t, f (Nat.pair t k) = 1 := by
  obtain ⟨t, _, x, _, y, _, z, _, hz, hzy, htx, hp'⟩ := h
  have he : Nat.pair t k = x := hA _ _ _ _ htx
  have hf : f x = y := hp.1 A hA _ _ _ hp'
  change z = 0 at hz
  change z + 1 = y at hzy
  rw [hz, zero_add] at hzy
  exact ⟨t, by rw [he, hf, ← hzy]⟩

private theorem q81 (p : q63) {f : ℕ → ℕ} (hp : q65 p f)
    (k t : ℕ) (ht : f (Nat.pair t k) = 1) :
    ∀ᶠ N in atTop, (q79 p).holds N q62 (Fin.cons k Fin.elim0) := by
  let x := Nat.pair t k
  have hh := hp.2 (Fin.cons 0 (Fin.cons 1 (Fin.cons x (Fin.cons t (Fin.cons k Fin.elim0)))))
    (2 : Fin 5) 1 ht
  filter_upwards [hh, eventually_gt_atTop (t + x + 1)] with N hh hN
  exact ⟨t, by omega, x, by omega, 1, by omega, 0, by omega, rfl, rfl, rfl, hh⟩

private def q82 (x : ℕ) : ℕ :=
  bif (Nat.Partrec.Code.evaln x.unpair.1 (Denumerable.ofNat Nat.Partrec.Code x.unpair.2) 0).isSome
  then 1 else 0

private theorem q83 : Nat.Primrec q82 := by
  have h₁ := Primrec.nat_iff.mpr Nat.Primrec.left
  have h₂ := (Primrec.ofNat Nat.Partrec.Code).comp (Primrec.nat_iff.mpr Nat.Primrec.right)
  exact Primrec.nat_iff.mp
    (Primrec.cond (Primrec.option_isSome.comp
      (Nat.Partrec.Code.primrec_evaln.comp ((h₁.pair h₂).pair (Primrec.const 0))))
      (Primrec.const 1) (Primrec.const 0))

private theorem q84 (c : Nat.Partrec.Code) :
    (∃ t, q82 (Nat.pair t (Encodable.encode c)) = 1) ↔ (c.eval 0).Dom := by
  have hf (t : ℕ) : q82 (Nat.pair t (Encodable.encode c)) = 1 ↔
      ∃ y, y ∈ Nat.Partrec.Code.evaln t c 0 := by
    simp only [q82, Nat.unpair_pair, Denumerable.ofNat_encode]
    cases Nat.Partrec.Code.evaln t c 0 <;> simp
  simp only [hf, Part.dom_iff_mem, Nat.Partrec.Code.evaln_complete]
  exact exists_comm

private def q85 (o : Fin 4) (p : ∀ {n}, Fin n → Fin n → Fin n → Arith n) : Arith m :=
  .all (.all (.all (.impl (.op o (0 : Fin (m + 1)).succ.succ
    (0 : Fin (m + 2)).succ 0) (p (0 : Fin (m + 1)).succ.succ (0 : Fin (m + 2)).succ 0))))

private def q86 : Arith m :=
  .conj
    (q85 0 fun x y z => .disj (.conj (.zero y) (.eq x z))
      (.ex (.conj (.succ 0 y.succ) (.ex (.conj (.succ 0 z.succ.succ)
        (.op 0 x.succ.succ (0 : Fin (_ + 1)).succ 0))))))
    (.conj
      (q85 1 fun x y z => .disj (.conj (.zero y) (.zero z))
        (.ex (.conj (.succ 0 y.succ) (.ex (.conj
          (.op 1 x.succ.succ (0 : Fin (_ + 1)).succ 0)
          (.op 0 x.succ.succ 0 z.succ.succ))))))
      (.conj
        (q85 2 fun x y z => .disj
          (.conj (.lt x y) (.ex (.conj (.op 1 y.succ y.succ 0) (.op 0 0 x.succ z.succ))))
          (.conj (.disj (.lt y x) (.eq x y))
            (.ex (.conj (.op 1 x.succ x.succ 0) (.ex (.conj
              (.op 0 (0 : Fin (_ + 1)).succ x.succ.succ 0)
              (.op 0 0 y.succ.succ z.succ.succ)))))))
        (q85 3 fun x y z => .disj (.conj (.zero y) (.ex (.op 2 z.succ 0 x.succ)))
          (.ex (.conj (.succ 0 y.succ) (.ex (.ex (.conj
            (.op 2 (0 : Fin (_ + 1)).succ 0 x.succ.succ.succ)
            (.op 3 0 (0 : Fin (_ + 1)).succ.succ z.succ.succ.succ)))))))))

private def q87 (N : ℕ) (A : q60) : Prop :=
  (∀ x < N, ∀ y < N, ∀ z < N, A 0 x y z →
    (y = 0 ∧ x = z) ∨ ∃ u < N, u + 1 = y ∧ ∃ v < N, v + 1 = z ∧ A 0 x u v) ∧
  (∀ x < N, ∀ y < N, ∀ z < N, A 1 x y z →
    (y = 0 ∧ z = 0) ∨ ∃ u < N, u + 1 = y ∧ ∃ v < N, A 1 x u v ∧ A 0 x v z) ∧
  (∀ x < N, ∀ y < N, ∀ z < N, A 2 x y z →
    (x < y ∧ ∃ u < N, A 1 y y u ∧ A 0 u x z) ∨
    ((y < x ∨ x = y) ∧ ∃ u < N, A 1 x x u ∧ ∃ v < N, A 0 u x v ∧ A 0 v y z)) ∧
  (∀ x < N, ∀ y < N, ∀ z < N, A 3 x y z →
    (y = 0 ∧ ∃ u < N, A 2 z u x) ∨
      ∃ u < N, u + 1 = y ∧ ∃ v < N, ∃ w < N, A 2 v w x ∧ A 3 w u z)

private theorem q88 (N : ℕ) (A : q60) (v : Fin m → ℕ) :
    (q86 : Arith m).holds N A v ↔ q87 N A := by
  simp only [q86, q85, q87, Arith.holds, Fin.cons_zero, Fin.cons_succ]

private theorem q89 (N : ℕ) (A : q60) (h : q87 N A)
    (hb : ∀ o x y z, A o x y z → x < N ∧ y < N ∧ z < N) : q64 A := by
  obtain ⟨hadd, hmul, hpair, hlook⟩ := h
  have ha (x y z : ℕ) (h : A 0 x y z) : x + y = z := by
    induction y generalizing z with
    | zero =>
      obtain ⟨hx, hy, hz⟩ := hb _ _ _ _ h
      rcases hadd _ hx _ hy _ hz h with ⟨_, he⟩ | ⟨u, _, hu, _⟩ <;> omega
    | succ y ih =>
      obtain ⟨hx, hy, hz⟩ := hb _ _ _ _ h
      rcases hadd _ hx _ hy _ hz h with ⟨hn, _⟩ | ⟨u, _, hu, v, _, hv, hxy⟩
      · omega
      · have he : u = y := by omega
        subst u
        have := ih v hxy
        omega
  have hm (x y z : ℕ) (h : A 1 x y z) : x * y = z := by
    induction y generalizing z with
    | zero =>
      obtain ⟨hx, hy, hz⟩ := hb _ _ _ _ h
      rcases hmul _ hx _ hy _ hz h with ⟨_, he⟩ | ⟨u, _, hu, _⟩
      · simp [he]
      · omega
    | succ y ih =>
      obtain ⟨hx, hy, hz⟩ := hb _ _ _ _ h
      rcases hmul _ hx _ hy _ hz h with ⟨hn, _⟩ | ⟨u, _, hu, v, _, hxy, hxv⟩
      · omega
      · have he : u = y := by omega
        subst u
        rw [Nat.mul_succ, ih v hxy, Nat.add_comm]
        exact ha _ _ _ hxv
  have hp (x y z : ℕ) (h : A 2 x y z) : Nat.pair x y = z := by
    obtain ⟨hx, hy, hz⟩ := hb _ _ _ _ h
    rcases hpair _ hx _ hy _ hz h with ⟨hxy, u, _, hu, hz⟩ | ⟨hyx, u, _, hu, v, _, hv, hz⟩
    · simpa [Nat.pair, hxy, hm _ _ _ hu] using ha _ _ _ hz
    · have hn : ¬ x < y := by omega
      simpa [Nat.pair, hn, hm _ _ _ hu, ha _ _ _ hv] using ha _ _ _ hz
  have hl (x y z : ℕ) (h : A 3 x y z) : q61 x y = z := by
    induction y generalizing x with
    | zero =>
      obtain ⟨hx, hy, hz⟩ := hb _ _ _ _ h
      rcases hlook _ hx _ hy _ hz h with ⟨_, u, _, hu⟩ | ⟨u, _, hu, _⟩
      · rw [← hp _ _ _ hu, q61, Nat.unpair_pair]
      · omega
    | succ y ih =>
      obtain ⟨hx, hy, hz⟩ := hb _ _ _ _ h
      rcases hlook _ hx _ hy _ hz h with ⟨he, _⟩ | ⟨u, _, hu, v, _, w, _, hp', hw⟩
      · omega
      · have he : u = y := by omega
        subst u
        rw [← hp _ _ _ hp', q61, Nat.unpair_pair]
        exact ih w hw
  intro o
  refine Fin.cases ha (Fin.cases hm (Fin.cases hp (Fin.cases hl (fun i => i.elim0)))) o

private theorem q90 (N : ℕ) : q87 N q62 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx y hy z hz h
    change x + y = z at h
    cases y with
    | zero => exact Or.inl ⟨rfl, by omega⟩
    | succ y => exact Or.inr ⟨y, by omega, rfl, x + y, by omega, by omega, rfl⟩
  · intro x hx y hy z hz h
    change x * y = z at h
    cases y with
    | zero => exact Or.inl ⟨rfl, by omega⟩
    | succ y =>
      rw [Nat.mul_succ] at h
      exact Or.inr ⟨y, by omega, rfl, x * y, by omega, rfl, by change x + x * y = z; omega⟩
  · intro x hx y hy z hz h
    change Nat.pair x y = z at h
    by_cases he : x < y
    · rw [Nat.pair, if_pos he] at h
      exact Or.inl ⟨he, y * y, by omega, rfl, h⟩
    · rw [Nat.pair, if_neg he] at h
      exact Or.inr ⟨by omega, x * x, by omega, rfl, x * x + x, by omega, rfl, h⟩
  · intro x hx y hy z hz h
    have h₁ : x.unpair.1 < N := (Nat.left_le_pair ..).trans_lt (Nat.pair_unpair x ▸ hx)
    have h₂ : x.unpair.2 < N := (Nat.right_le_pair ..).trans_lt (Nat.pair_unpair x ▸ hx)
    cases y with
    | zero =>
      change x.unpair.1 = z at h
      exact Or.inl ⟨rfl, x.unpair.2, h₂, h ▸ Nat.pair_unpair x⟩
    | succ y => exact Or.inr ⟨y, by omega, rfl, x.unpair.1, h₁, x.unpair.2, h₂,
        Nat.pair_unpair _, h⟩

private def q91 (p q : Formula n) : Formula n := .imp (q0 p) q

@[simp] private theorem realize_or (p q : Formula n) (R S : X → X → Prop) (v) :
    (q91 p q).Realize R S v ↔ p.Realize R S v ∨ q.Realize R S v := by
  classical
  change (¬ p.Realize R S v → q.Realize R S v) ↔ _
  tauto

private theorem q92 (x y : Fin K) : q9 (fun a b : Fin K => a ≤ b) x y ↔ x.val < y.val := by
  rw [← Fin.lt_def, lt_iff_le_and_ne]
  rfl

private theorem q93 (i : Fin n) (v : Fin n → Fin K) (E : Fin K → Fin K → Prop) :
    (q32 i).Realize (· ≤ ·) E v ↔ (v i).val = 0 := by
  rw [realize_least]
  constructor
  · intro h
    have hh := h ⟨0, Nat.zero_lt_of_lt (v i).isLt⟩
    exact Nat.eq_zero_of_le_zero hh
  · intro h y
    change (v i).val ≤ y.val
    omega

private theorem q94 (i j : Fin n) (v : Fin n → Fin K)
    (E : Fin K → Fin K → Prop) :
    (q5 i j).Realize (· ≤ ·) E v ↔ (v i).val + 1 = (v j).val := by
  simp only [realize_immediate, q92]
  constructor
  · rintro ⟨h, hh⟩
    by_contra hn
    exact hh ⟨(v i).val + 1, by have := (v j).isLt; omega⟩ (by simp; omega)
  · intro h
    exact ⟨by omega, fun y hy => by omega⟩

private def q95 : ℕ → (q x : Fin n) → Formula n
  | 0, q, x => q5 q x
  | k + 1, q, x =>
    q2 (q1 (q95 k q.succ 0) (q5 0 x.succ))

private theorem q96 (j : ℕ) (q x : Fin n) (v : Fin n → Fin K)
    (E : Fin K → Fin K → Prop) :
    (q95 j q x).Realize (· ≤ ·) E v ↔ (v x).val = (v q).val + 1 + j := by
  induction j generalizing n with
  | zero => simp only [q95, q94]; omega
  | succ j ih =>
    simp only [q95, realize_ex, realize_and, ih, q94,
      Fin.cons_zero, Fin.cons_succ]
    constructor
    · rintro ⟨u, h₁, h₂⟩
      omega
    · intro h
      exact ⟨⟨(v q).val + 1 + j, by have := (v x).isLt; omega⟩, rfl, by simp; omega⟩

private def q97 (q t : Fin n) (j : Fin 3) (x : Fin n) : Formula n :=
  q2 (q1 (.relS t.succ 0) (q1 (.relS 0 x.succ)
    (q2 (q1 (.relS (0 : Fin (_ + 1)).succ 0) (q95 (4 + j.val) q.succ.succ 0)))))

private def q98 (q : Fin n) (o : Fin 4) (x y z : Fin n) : Formula n :=
  q2 (q1 (q2 (q1 (.relS (0 : Fin (_ + 1)).succ 0) (q95 o.val q.succ.succ 0)))
    (q1 (q97 q.succ 0 0 x.succ)
      (q1 (q97 q.succ 0 1 y.succ) (q97 q.succ 0 2 z.succ))))

private def q99 (E : Fin K → Fin K → Prop) (q t : Fin K) (j : Fin 3) (x : Fin K) : Prop :=
  ∃ s, E t s ∧ E s x ∧ ∃ b, E s b ∧ b.val = q.val + 1 + (4 + j.val)

private def q100 (E : Fin K → Fin K → Prop) (q : Fin K) (o : Fin 4) (x y z : Fin K) : Prop :=
  ∃ t, (∃ b, E t b ∧ b.val = q.val + 1 + o.val) ∧
    q99 E q t 0 x ∧ q99 E q t 1 y ∧ q99 E q t 2 z

private theorem q101 (E : Fin K → Fin K → Prop) (q : Fin n) (o : Fin 4)
    (x y z : Fin n) (v : Fin n → Fin K) :
    (q98 q o x y z).Realize (· ≤ ·) E v ↔ q100 E (v q) o (v x) (v y) (v z) := by
  simp only [q100, q99, q98, q97, realize_ex, realize_and, q96,
    Formula.Realize.eq_4, Fin.cons_succ, Fin.cons_zero]

private def q102 (E : Fin K → Fin K → Prop) (q : Fin K) : q60 :=
  fun o x y z => ∃ (hx : x < q.val + 1) (hy : y < q.val + 1) (hz : z < q.val + 1),
    q100 E q o ⟨x, hx.trans_le q.isLt⟩ ⟨y, hy.trans_le q.isLt⟩ ⟨z, hz.trans_le q.isLt⟩

private def q103 : {n m : ℕ} → Arith n → Fin m → (Fin n → Fin m) → Formula m
  | _, _, .eq x y, _, f => .equal (f x) (f y)
  | _, _, .lt x y, _, f => q4 false (f x) (f y)
  | _, _, .zero x, _, f => q32 (f x)
  | _, _, .succ x y, _, f => q5 (f x) (f y)
  | _, _, .op o x y z, q, f => q98 q o (f x) (f y) (f z)
  | _, _, .conj p s, q, f => q1 (q103 p q f) (q103 s q f)
  | _, _, .disj p s, q, f => q91 (q103 p q f) (q103 s q f)
  | _, _, .impl p s, q, f => .imp (q103 p q f) (q103 s q f)
  | _, _, .ex p, q, f => q2 (q1 (.relR 0 q.succ)
      (q103 p q.succ (Fin.cons 0 (Fin.succ ∘ f))))
  | _, _, .all p, q, f => .all (.imp (.relR 0 q.succ)
      (q103 p q.succ (Fin.cons 0 (Fin.succ ∘ f))))

private theorem q104 (E : Fin K → Fin K → Prop) (p : Arith n)
    (q : Fin m) (f : Fin n → Fin m) (v : Fin m → Fin K)
    (hv : ∀ i, (v (f i)).val < (v q).val + 1) :
    (q103 p q f).Realize (· ≤ ·) E v ↔
      p.holds ((v q).val + 1) (q102 E (v q)) (fun i => (v (f i)).val) := by
  induction p generalizing m with
  | eq x y => exact Fin.ext_iff
  | lt x y => exact (realize_strict _ _ _ _ _ _).trans (q92 _ _)
  | zero x => exact q93 _ _ _
  | succ x y => exact q94 _ _ _ _
  | op o x y z =>
    rw [q103, q101]
    exact ⟨fun h => ⟨hv x, hv y, hv z, h⟩, fun ⟨_, _, _, h⟩ => h⟩
  | conj p s hp hs => exact (realize_and _ _ _ _ _).trans (and_congr (hp q f v hv) (hs q f v hv))
  | disj p s hp hs => exact (realize_or _ _ _ _ _).trans (or_congr (hp q f v hv) (hs q f v hv))
  | impl p s hp hs => exact imp_congr (hp q f v hv) (hs q f v hv)
  | ex p hp =>
    have hh (x : Fin K) (hx : x.val < (v q).val + 1) :
        (q103 p q.succ (Fin.cons 0 (Fin.succ ∘ f))).Realize (· ≤ ·) E
          (Fin.cons x v) ↔ p.holds ((v q).val + 1) (q102 E (v q))
            (Fin.cons x.val (fun i => (v (f i)).val)) := by
      have hh := hp q.succ (Fin.cons 0 (Fin.succ ∘ f)) (Fin.cons x v)
        (fun i => Fin.cases hx hv i)
      convert hh using 2 <;> first | rfl | (funext i; exact Fin.cases rfl (fun _ => rfl) i)
    simp only [q103, realize_ex, realize_and, Formula.Realize.eq_3,
      Fin.cons_zero, Fin.cons_succ, Arith.holds]
    constructor
    · rintro ⟨x, hx, h⟩
      have hx' : x.val < (v q).val + 1 := Nat.lt_succ_of_le hx
      exact ⟨x.val, hx', (hh x hx').mp h⟩
    · rintro ⟨x, hx, h⟩
      exact ⟨⟨x, hx.trans_le (v q).isLt⟩, Nat.le_of_lt_succ hx, (hh _ hx).mpr h⟩
  | all p hp =>
    have hh (x : Fin K) (hx : x.val < (v q).val + 1) :
        (q103 p q.succ (Fin.cons 0 (Fin.succ ∘ f))).Realize (· ≤ ·) E
          (Fin.cons x v) ↔ p.holds ((v q).val + 1) (q102 E (v q))
            (Fin.cons x.val (fun i => (v (f i)).val)) := by
      have hh := hp q.succ (Fin.cons 0 (Fin.succ ∘ f)) (Fin.cons x v)
        (fun i => Fin.cases hx hv i)
      convert hh using 2 <;> first | rfl | (funext i; exact Fin.cases rfl (fun _ => rfl) i)
    simp only [q103, Formula.Realize.eq_6, Formula.Realize.eq_5,
      Formula.Realize.eq_3, Fin.cons_zero, Fin.cons_succ, Arith.holds]
    constructor
    · intro h x hx
      exact (hh ⟨x, hx.trans_le (v q).isLt⟩ hx).mp (h _ (Nat.le_of_lt_succ hx))
    · intro h x hx
      have hx' : x.val < (v q).val + 1 := Nat.lt_succ_of_le hx
      exact (hh x hx').mpr (h x.val hx')

private inductive Vertex (N : ℕ)
  | num (x : Fin N)
  | color (j : Fin 7)
  | fact (o : Fin 4) (a : Fin 3 → Fin N)
  | socket (o : Fin 4) (a : Fin 3 → Fin N) (j : Fin 3)

private def q105 : Vertex N → Vertex N → Prop
  | .fact o a, .color j => j.val = o.val ∧ q62 o (a 0).val (a 1).val (a 2).val
  | .fact o a, .socket p b _ => o = p ∧ a = b
  | .socket _ a j, .num x => a j = x
  | .socket _ _ j, .color k => k.val = 4 + j.val
  | _, _ => False

private theorem q106 (N : ℕ) (hN : 0 < N) :
    ∃ (K : ℕ) (q : Fin K) (E : Fin K → Fin K → Prop), q.val + 1 = N ∧
      ∀ o x y z, x < N → y < N → z < N →
        (q102 E q o x y z ↔ q62 o x y z) := by
  classical
  let U := Fin 4 × (Fin 3 → Fin N)
  let V := U ⊕ (U × Fin 3)
  let M := Fintype.card V
  let K := N + 7 + M
  let e : V ≃ Fin M := Fintype.equivFin V
  let key : Vertex N → Fin K
    | .num x => (x.castAdd 7).castAdd M
    | .color j => (j.natAdd N).castAdd M
    | .fact o a => (e (.inl (o, a))).natAdd (N + 7)
    | .socket o a j => (e (.inr ((o, a), j))).natAdd (N + 7)
  have kn (x : Fin N) : (key (.num x)).val = x.val := rfl
  have kc (j : Fin 7) : (key (.color j)).val = N + j.val := rfl
  have kf (o : Fin 4) (a : Fin 3 → Fin N) :
      (key (.fact o a)).val = N + 7 + (e (.inl (o, a))).val := rfl
  have ks (o : Fin 4) (a : Fin 3 → Fin N) (j : Fin 3) :
      (key (.socket o a j)).val = N + 7 + (e (.inr ((o, a), j))).val := rfl
  have ki : Function.Injective key := by
    intro x y h
    have hh := congrArg Fin.val h
    cases x <;> cases y <;> simp only [kn, kc, kf, ks] at hh
    all_goals first
      | solve | omega
      | solve | congr 1 <;> apply Fin.ext <;> omega
      | have he : _ = _ := e.injective (Fin.ext (Nat.add_left_cancel hh))
        first
        | solve | cases he
        | have h := Sum.inl.inj he
          have ho := congrArg Prod.fst h
          have ha := congrArg Prod.snd h
          cases ho
          cases ha
          rfl
        | have h := Sum.inr.inj he
          have ho := congrArg (fun a : U × Fin 3 => a.1.1) h
          have ha := congrArg (fun a : U × Fin 3 => a.1.2) h
          have hj := congrArg Prod.snd h
          cases ho
          cases ha
          cases hj
          rfl
  let E (x y : Fin K) : Prop := ∃ u v, key u = x ∧ key v = y ∧ q105 u v
  have EW (u v : Vertex N) : E (key u) (key v) ↔ q105 u v := by
    constructor
    · rintro ⟨a, b, ha, hb, h⟩
      rwa [ki ha, ki hb] at h
    · exact fun h => ⟨u, v, rfl, rfl, h⟩
  have col (u : Vertex N) (j : Fin 7) (h : (key u).val = N + j.val) :
      u = .color j := ki (Fin.ext (h.trans (kc j).symm))
  let q := key (.num ⟨N - 1, by omega⟩)
  have hq : q.val + 1 = N := by
    change (key (.num ⟨N - 1, by omega⟩)).val + 1 = N
    rw [kn]
    change N - 1 + 1 = N
    omega
  have port (o : Fin 4) (a : Fin 3 → Fin N) (j : Fin 3) (x : Fin N) :
      q99 E q (key (.fact o a)) j (key (.num x)) ↔ a j = x := by
    constructor
    · rintro ⟨s, hfs, hsx, b, hsb, hb⟩
      obtain ⟨u, v, hu, rfl, huv⟩ := hfs
      have he : u = .fact o a := @ki u (.fact o a) hu
      subst u
      obtain ⟨u', b', hu', rfl, hrole⟩ := hsb
      have he' : u' = v := @ki u' v hu'
      subst u'
      have hcolor : b' = .color ⟨4 + j.val, by have := j.isLt; omega⟩ :=
        col _ _ (by simpa only [hq] using hb)
      rw [hcolor] at hrole
      have hvx := (EW v (.num x)).mp hsx
      cases v with
      | num _ => cases huv
      | color _ => cases hvx
      | fact _ _ => cases huv
      | socket p b k =>
        change o = p ∧ a = b at huv
        change b k = x at hvx
        change 4 + j.val = 4 + k.val at hrole
        have hkj : k = j := Fin.ext (by omega)
        rw [huv.2, ← hkj]
        exact hvx
    · intro h
      let c : Fin 7 := ⟨4 + j.val, by have := j.isLt; omega⟩
      refine ⟨key (.socket o a j), (EW (.fact o a) (.socket o a j)).mpr ⟨rfl, rfl⟩,
        (EW (.socket o a j) (.num x)).mpr h,
        key (.color c), (EW (.socket o a j) (.color c)).mpr rfl, ?_⟩
      rw [kc, hq]
  have modelOp (o : Fin 4) (x y z : Fin N) :
      q100 E q o (key (.num x)) (key (.num y)) (key (.num z)) ↔
      q62 o x.val y.val z.val := by
    constructor
    · rintro ⟨t, ⟨b, htb, hb⟩, hx, hy, hz⟩
      obtain ⟨u, v, rfl, rfl, h⟩ := htb
      have hcol : v = .color (o.castAdd 3) := col v (o.castAdd 3) (by
        change (key v).val = N + o.val
        simpa only [hq] using hb)
      subst v
      cases u with
      | num _ => cases h
      | color _ => cases h
      | socket _ _ j =>
        change o.val = 4 + j.val at h
        have := o.isLt
        omega
      | fact p a =>
        change o.val = p.val ∧ q62 p (a 0).val (a 1).val (a 2).val at h
        have he : o = p := Fin.ext h.1
        have h₀ := (port p a 0 x).mp hx
        have h₁ := (port p a 1 y).mp hy
        have h₂ := (port p a 2 z).mp hz
        simpa [he, h₀, h₁, h₂] using h.2
    · intro h
      let a : Fin 3 → Fin N := ![x, y, z]
      exact ⟨key (.fact o a),
        ⟨key (.color (o.castAdd 3)), (EW (.fact o a) (.color (o.castAdd 3))).mpr ⟨rfl, h⟩,
          by rw [kc, hq]; rfl⟩,
        (port o a 0 x).mpr rfl, (port o a 1 y).mpr rfl, (port o a 2 z).mpr rfl⟩
  refine ⟨K, q, E, hq, ?_⟩
  intro o x y z hx hy hz
  have hx' : x < q.val + 1 := hq ▸ hx
  have hy' : y < q.val + 1 := hq ▸ hy
  have hz' : z < q.val + 1 := hq ▸ hz
  constructor
  · rintro ⟨_, _, _, h⟩
    exact (modelOp o ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩).mp h
  · intro h
    exact ⟨hx', hy', hz', (modelOp o ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩).mpr h⟩

private theorem q107 (p : Arith n) (N : ℕ) (A B : q60)
    (h : ∀ o x y z, x < N → y < N → z < N → (A o x y z ↔ B o x y z))
    (v : Fin n → ℕ) (hv : ∀ i, v i < N) :
    p.holds N A v ↔ p.holds N B v := by
  induction p with
  | eq | lt | zero | succ => rfl
  | op o x y z => exact h o _ _ _ (hv x) (hv y) (hv z)
  | conj p q hp hq => exact and_congr (hp v hv) (hq v hv)
  | disj p q hp hq => exact or_congr (hp v hv) (hq v hv)
  | impl p q hp hq => exact imp_congr (hp v hv) (hq v hv)
  | ex p hp =>
    exact exists_congr (fun x => and_congr_right (fun hx => hp _ (fun i => Fin.cases hx hv i)))
  | all p hp =>
    exact forall_congr' (fun x => forall_congr' (fun hx => hp _ (fun i => Fin.cases hx hv i)))

private def q108 (p : Arith 1) : Formula 1 :=
  q2 (q1 (.relR 1 0)
    (q1 (q103 q86 0 (fun _ : Fin 1 => 1))
      (q103 p 0 (fun _ => 1))))

private theorem q109 (p : Arith 1) (E : Fin K → Fin K → Prop) (x : Fin K) :
    (q108 p).Realize (· ≤ ·) E (Fin.cons x Fin.elim0) ↔
      ∃ q : Fin K, x ≤ q ∧ q87 (q.val + 1) (q102 E q) ∧
        p.holds (q.val + 1) (q102 E q) (Fin.cons x.val Fin.elim0) := by
  simp only [q108, realize_ex, realize_and, Formula.Realize.eq_3,
    show (1 : Fin 2) = (0 : Fin 1).succ from rfl, Fin.cons_zero, Fin.cons_succ]
  apply exists_congr
  intro q
  apply and_congr_right
  intro h
  have hv (i : Fin 1) : x.val < q.val + 1 := Nat.lt_succ_of_le h
  have hg := q104 E (q86 : Arith 1) 0 (fun _ => 1)
    (Fin.cons q (Fin.cons x Fin.elim0)) hv
  have hp := q104 E p 0 (fun _ => 1)
    (Fin.cons q (Fin.cons x Fin.elim0)) hv
  have he : (fun _ : Fin 1 => x.val) = Fin.cons x.val Fin.elim0 :=
    funext fun i => Fin.cases rfl (fun j => j.elim0) i
  exact and_congr (hg.trans (q88 _ _ _)) (he ▸ hp)

private theorem q110 (p : q63) {f : ℕ → ℕ} (hp : q65 p f) (k : ℕ) :
    q57 (q108 (q79 p)) k ↔ ∃ t, f (Nat.pair t k) = 1 := by
  classical
  constructor
  · rintro ⟨X, hfin, R, E, x, hR, hr, hx⟩
    letI : LinearOrder X :=
      { le := R
        le_refl := fun a => (hR.1 a a).elim id id
        le_trans := fun _ _ _ => hR.2.2 _ _ _
        le_antisymm := fun _ _ => hR.2.1 _ _
        le_total := hR.1
        toDecidableLE := Classical.decRel _ }
    letI := Fintype.ofFinite X
    let K := Fintype.card X
    let e : Fin K ≃o X := Fintype.orderIsoFinOfCardEq X rfl
    let x' : Fin K := e.symm x
    let E' (a b : Fin K) : Prop := E (e a) (e b)
    have he (a b : Fin K) : R (e a) (e b) ↔ a ≤ b := e.le_iff_le
    have he' : e x' = x := e.apply_symm_apply x
    have hval : x'.val = k := (q56 _ _).mp
      ((q55 (fun a b : Fin K => a ≤ b) R e e.injective e.surjective he k x').mp
        (he'.symm ▸ hr))
    have henv : e ∘ Fin.cons x' Fin.elim0 = Fin.cons x Fin.elim0 :=
      funext fun i => Fin.cases he' (fun j => j.elim0) i
    have h' := (q26 (q108 (q79 p)) (fun a b : Fin K => a ≤ b) E'
      R E e e.injective e.surjective he (fun _ _ => Iff.rfl) (Fin.cons x' Fin.elim0)).mp
      (henv.symm ▸ hx)
    obtain ⟨q, _, hg, hh⟩ := (q109 _ E' x').mp h'
    have hs := q89 _ _ hg (fun _ _ _ _ ⟨hx, hy, hz, _⟩ => ⟨hx, hy, hz⟩)
    rw [hval] at hh
    exact q80 p hp _ _ hs k hh
  · rintro ⟨t, ht⟩
    obtain ⟨B, hB⟩ := eventually_atTop.mp (q81 p hp k t ht)
    let N := max B (k + 1)
    have hk : k < N := (Nat.lt_succ_self k).trans_le (le_max_right _ _)
    have hN : 0 < N := Nat.zero_lt_of_lt hk
    obtain ⟨K, q, E, hq, he⟩ := q106 N hN
    let v : Fin 1 → ℕ := Fin.cons k Fin.elim0
    have hv : ∀ i, v i < N := fun i => Fin.cases hk (fun j => j.elim0) i
    have hh := (q107 (q79 p) N (q102 E q) q62 he v hv).mpr
      (hB N (le_max_left _ _))
    have hg := (q107 (q86 : Arith 1) N (q102 E q) q62 he v hv).mpr
      ((q88 N q62 v).mpr (q90 N))
    let x : Fin K := ⟨k, hk.trans_le (hq ▸ q.isLt)⟩
    have hle : x ≤ q := by
      change k ≤ q.val
      omega
    refine ⟨Fin K, inferInstance, (· ≤ ·), E, x, q21 (fun _ _ h => h),
      (q56 _ _).mpr rfl, (q109 _ _ _).mpr ⟨q, hle, ?_, ?_⟩⟩
    · rw [hq]
      exact (q88 _ _ _).mp hg
    · rw [hq]
      exact hh

private theorem q111 : ¬ ComputablePred theory := by
  intro h
  obtain ⟨p, hp⟩ := q78 q83
  let s := q108 (q79 p)
  have h₁ := q59 h (q51 s)
  have h₂ := q59 h₁.not (Primrec.encode (α := Nat.Partrec.Code)).to_comp
  apply ComputablePred.halting_problem 0
  refine h₂.of_eq (fun c => ?_)
  exact (not_congr (q31 (q38 s (Encodable.encode c)))).trans
    ((q58 s _).trans ((q110 p hp _).trans (q84 c)))

end OMA.TwoOrders

theorem OMA.solution : type_of% @OMA.S_mo_156072.main := by
  exact OMA.TwoOrders.q111
