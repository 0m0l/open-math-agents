import OMAStatements.S_mo_396351

namespace OMA.X_mo_396351

open OMA.S_mo_396351

abbrev binaryArity : Unit → ℕ := fun _ => 2

abbrev Tree := Term binaryArity

def node (left right : Tree) : Tree :=
  .app () (fun i => if i = 0 then left else right)

def model {A : Type} (op : A → A → A) : (f : Unit) → (Fin (binaryArity f) → A) → A :=
  fun _ args => op (args 0) (args 1)

def binarySignature (op : Value → Value → Value) : Signature where
  Symbol := Unit
  arity := binaryArity
  table := model op
  distinct := fun _ _ _ => Subsingleton.elim _ _

theorem app_eq_node (f : Unit) (args : Fin (binaryArity f) → Tree) :
    Term.app f args = node (args 0) (args 1) := by
  cases f
  unfold node
  congr
  funext i
  fin_cases i <;> rfl

theorem treeInduction {P : Tree → Prop} (t : Tree)
    (onVar : ∀ x, P (.var x))
    (onNode : ∀ l r, P l → P r → P (node l r)) : P t := by
  induction t with
  | var x => exact onVar x
  | app f args ih =>
    rw [app_eq_node]
    exact onNode _ _ (ih 0) (ih 1)

theorem eval_var {A : Type} (op : A → A → A) (v : ℕ → A) (x : ℕ) :
    (Term.var x : Tree).eval (model op) v = v x := rfl

theorem eval_node {A : Type} (op : A → A → A) (v : ℕ → A) (l r : Tree) :
    (node l r).eval (model op) v = op (l.eval (model op) v) (r.eval (model op) v) := rfl

theorem subst_var (s : ℕ → Tree) (x : ℕ) :
    (Term.var x : Tree).substitute s = s x := rfl

theorem subst_node (s : ℕ → Tree) (l r : Tree) :
    (node l r).substitute s = node (l.substitute s) (r.substitute s) := by
  change Term.app () _ = node _ _
  rw [app_eq_node]
  rfl

theorem node_injective {l r l' r' : Tree} (h : node l r = node l' r') :
    l = l' ∧ r = r' := by
  unfold node at h
  injection h with hUnit hArgs
  have h : (fun i : Fin 2 => if i = 0 then l else r) =
      (fun i : Fin 2 => if i = 0 then l' else r') := hArgs
  have hl := congrFun h (0 : Fin 2)
  have hr := congrFun h (1 : Fin 2)
  exact ⟨hl, hr⟩

theorem node_ne_var (l r : Tree) (x : ℕ) : node l r ≠ .var x := by
  intro h
  cases h

theorem eval_substitution {A : Type} (op : A → A → A) (t : Tree) (s : ℕ → Tree)
    (v : ℕ → A) :
    (t.substitute s).eval (model op) v =
      t.eval (model op) (fun x => (s x).eval (model op) v) := by
  refine treeInduction (P := fun t => (t.substitute s).eval (model op) v = t.eval (model op) (fun x => (s x).eval (model op) v)) t ?_ ?_
  · intro x
    rfl
  · intro l r hl hr
    simp only [subst_node, eval_node, hl, hr]

def support : Tree → Finset ℕ
  | .var x => {x}
  | .app f args => Finset.univ.biUnion fun i : Fin (binaryArity f) => support (args i)

theorem support_var (x : ℕ) : support (.var x) = {x} := rfl

theorem support_node (l r : Tree) : support (node l r) = support l ∪ support r := by
  ext x
  simp only [support, node, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

theorem eval_congr_support {A : Type} (op : A → A → A) (t : Tree) {v w : ℕ → A}
    (h : ∀ x ∈ support t, v x = w x) : t.eval (model op) v = t.eval (model op) w := by
  revert h
  refine treeInduction (P := fun t => (∀ x ∈ support t, v x = w x) → t.eval (model op) v = t.eval (model op) w) t ?_ ?_
  · intro x h
    exact h x (by simp [support_var])
  · intro l r hl hr h
    rw [eval_node, eval_node, hl, hr]
    · exact fun x hx => h x (by simp [support_node, hx])
    · exact fun x hx => h x (by simp [support_node, hx])

theorem eval_hom {A B : Type} (op : A → A → A) (p : B → B → B) (f : A → B)
    (hf : ∀ x y, f (op x y) = p (f x) (f y)) (t : Tree) (v : ℕ → A) :
    f (t.eval (model op) v) = t.eval (model p) (f ∘ v) := by
  refine treeInduction (P := fun t => f (t.eval (model op) v) = t.eval (model p) (f ∘ v)) t ?_ ?_
  · intro x
    rfl
  · intro l r hl hr
    rw [eval_node, eval_node, hf, hl, hr]


/-- Ježek’s first idempotent example, with its singleton congruence class numbered 1. -/
def jezek (x y : Value) : Value :=
  if x = 1 ∧ y = 1 then 1
  else if (x = 2 ∧ y ≠ 1) ∨ (y = 2 ∧ x ≠ 1) then 2
  else 0

theorem jezek_eval_one (t : Tree) (v : ℕ → Value) :
    t.eval (model jezek) v = 1 ↔ ∀ x ∈ support t, v x = 1 := by
  refine treeInduction (P := fun t => t.eval (model jezek) v = 1 ↔ ∀ x ∈ support t, v x = 1) t ?_ ?_
  · intro x
    simp [eval_var, support_var]
  · intro l r hl hr
    have tab : ∀ x y, jezek x y = 1 ↔ x = 1 ∧ y = 1 := by decide
    rw [eval_node, tab, hl, hr, support_node]
    simp [Finset.mem_union, or_imp, forall_and]


/-- This table makes a compound term designated exactly when both inputs are designated. -/
def conjunctionRules : List (Sequent binaryArity) :=
  [([node (.var 0) (.var 1)], .var 0),
   ([node (.var 0) (.var 1)], .var 1),
   ([.var 0, .var 1], node (.var 0) (.var 1))]

theorem conjunction_left {Γ : List Tree} {l r : Tree}
    (h : Derives conjunctionRules Γ (node l r)) : Derives conjunctionRules Γ l := by
  let s : ℕ → Tree := fun x => if x = 0 then l else r
  exact Derives.applyRule ([node (.var 0) (.var 1)], .var 0) (by simp [conjunctionRules]) s
    (by simpa [s, subst_node, subst_var] using h)

theorem conjunction_right {Γ : List Tree} {l r : Tree}
    (h : Derives conjunctionRules Γ (node l r)) : Derives conjunctionRules Γ r := by
  let s : ℕ → Tree := fun x => if x = 0 then l else r
  exact Derives.applyRule ([node (.var 0) (.var 1)], .var 1) (by simp [conjunctionRules]) s
    (by simpa [s, subst_node, subst_var] using h)

theorem conjunction_intro {Γ : List Tree} {l r : Tree}
    (hl : Derives conjunctionRules Γ l) (hr : Derives conjunctionRules Γ r) :
    Derives conjunctionRules Γ (node l r) := by
  let s : ℕ → Tree := fun x => if x = 0 then l else r
  suffices h : Derives conjunctionRules Γ ((node (.var 0) (.var 1)).substitute s) by
    simpa [s, subst_node, subst_var] using h
  refine Derives.applyRule (rules := conjunctionRules) (Γ := Γ) ([.var 0, .var 1], node (.var 0) (.var 1))
    (by exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) s ?_
  intro t ht
  simp at ht
  rcases ht with rfl | rfl
  · exact hl
  · exact hr

theorem conjunction_variable {Γ : List Tree} (t : Tree)
    (ht : Derives conjunctionRules Γ t) :
    ∀ x ∈ support t, Derives conjunctionRules Γ (.var x) := by
  revert ht
  refine treeInduction (P := fun t => Derives conjunctionRules Γ t → ∀ x ∈ support t, Derives conjunctionRules Γ (.var x)) t ?_ ?_
  · intro y ht x hx
    have hxy : x = y := Finset.mem_singleton.mp hx
    subst x
    exact ht
  · intro l r hl hr ht x hx
    rw [support_node, Finset.mem_union] at hx
    exact hx.elim (fun h => hl (conjunction_left ht) x h)
      (fun h => hr (conjunction_right ht) x h)

theorem conjunction_build {Γ : List Tree} (t : Tree)
    (ht : ∀ x ∈ support t, Derives conjunctionRules Γ (.var x)) :
    Derives conjunctionRules Γ t := by
  revert ht
  refine treeInduction (P := fun t => (∀ x ∈ support t, Derives conjunctionRules Γ (.var x)) → Derives conjunctionRules Γ t) t ?_ ?_
  · intro y h
    exact h y (by simp [support_var])
  · intro l r hl hr h
    exact conjunction_intro (hl fun x hx => h x (by simp [support_node, hx]))
      (hr fun x hx => h x (by simp [support_node, hx]))

theorem jezek_rule_basis : FiniteRuleBasis (binarySignature jezek) := by
  classical
  refine ⟨conjunctionRules, ?_, ?_⟩
  · intro rule hr
    change rule ∈ conjunctionRules at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · intro v h
      exact ((jezek_eval_one _ v).mp (h _ List.mem_cons_self)) 0 (by simp [support_node, support_var])
    rcases List.mem_cons.mp hr with rfl | hr
    · intro v h
      exact ((jezek_eval_one _ v).mp (h _ List.mem_cons_self)) 1 (by simp [support_node, support_var])
    have he := List.mem_singleton.mp hr
    subst rule
    intro v h
    apply (jezek_eval_one _ v).mpr
    intro x hx
    simp only [support_node, support_var, Finset.mem_union, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h _ List.mem_cons_self
    · exact h _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rintro ⟨Γ, t⟩ ht
    change Derives conjunctionRules Γ t
    apply conjunction_build
    intro x hx
    by_cases h : ∃ r ∈ Γ, x ∈ support r
    · obtain ⟨r, hr, hx⟩ := h
      exact conjunction_variable r (.premise hr) x hx
    · let v : ℕ → Value := fun y => if y = x then 0 else 1
      have consequence := ht v (fun r hr => (jezek_eval_one r v).mpr fun y hy => by
        by_cases hxy : y = x
        · subst y
          exact (h ⟨r, hr, hy⟩).elim
        · simp [v, hxy])
      have impossible := (jezek_eval_one t v).mp consequence x hx
      simp [v] at impossible

/-- Wroński’s matrix, with the designated value renamed to 1. -/
def wronski (x y : Value) : Value :=
  if x = 0 ∧ y = 2 then 0 else 1

structure WronskiLaws {A : Type} (op : A → A → A) : Prop where
  squares : ∀ x y, op x x = op y y
  commuteTail : ∀ x y z, op (op x y) z = op (op x z) y
  repeatTail : ∀ x y, op (op x y) y = op x y
  squareLeft : ∀ x y z, op (op x x) y = op z z
  compoundRight : ∀ x y z w, op x (op y z) = op w w

theorem wronski_laws : WronskiLaws wronski :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

def wronskiIdentities : List (Equation binaryArity) :=
  let x : Tree := .var 0
  let y : Tree := .var 1
  let z : Tree := .var 2
  let w : Tree := .var 3
  [(node x x, node y y),
   (node (node x y) z, node (node x z) y),
   (node (node x y) y, node x y),
   (node (node x x) y, node z z),
   (node x (node y z), node w w)]

theorem laws_of_wronskiIdentities {A : Type} (op : A → A → A)
    (h : ∀ e ∈ wronskiIdentities, ValidEquation (model op) e) : WronskiLaws op := by
  let x : Tree := .var 0
  let y : Tree := .var 1
  let z : Tree := .var 2
  let w : Tree := .var 3
  let v (a b c d : A) (i : ℕ) := if i = 0 then a else if i = 1 then b else if i = 2 then c else d
  constructor
  · intro a b
    exact h (node x x, node y y) (by simp [wronskiIdentities, x, y]) (v a b a a)
  · intro a b c
    exact h (node (node x y) z, node (node x z) y)
      (by simp [wronskiIdentities, x, y, z]) (v a b c a)
  · intro a b
    exact h (node (node x y) y, node x y)
      (by simp [wronskiIdentities, x, y]) (v a b a a)
  · intro a b c
    exact h (node (node x x) y, node z z)
      (by simp [wronskiIdentities, x, y, z]) (v a b c a)
  · intro a b c d
    exact h (node x (node y z), node w w)
      (by simp [wronskiIdentities, x, y, z, w]) (v a b c d)


/-- A left-associated string. The list enumerates its suffix from right to left. -/
def comb (head : ℕ) : List ℕ → Tree
  | [] => .var head
  | x :: xs => node (comb head xs) (.var x)

theorem comb_perm {A : Type} {op : A → A → A} (laws : WronskiLaws op)
    (v : ℕ → A) (head : ℕ) {xs ys : List ℕ} (p : xs.Perm ys) :
    (comb head xs).eval (model op) v = (comb head ys).eval (model op) v := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp only [comb, eval_node, ih]
  | swap x y xs => exact laws.commuteTail _ _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem comb_dedup {A : Type} {op : A → A → A} (laws : WronskiLaws op)
    (v : ℕ → A) (head : ℕ) (xs : List ℕ) :
    (comb head xs).eval (model op) v = (comb head xs.dedup).eval (model op) v := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x ∈ xs
    · rw [List.dedup_cons_of_mem hx, ← ih]
      obtain ⟨left, right, rfl⟩ := List.append_of_mem hx
      have p : (left ++ x :: right).Perm (x :: (left ++ right)) := List.perm_middle
      rw [comb_perm laws v head (p.cons x), comb_perm laws v head p]
      exact laws.repeatTail _ _
    · rw [List.dedup_cons_of_notMem hx]
      simp only [comb, eval_node, ih]

theorem comb_same_set {A : Type} {op : A → A → A} (laws : WronskiLaws op)
    (v : ℕ → A) (head : ℕ) {xs ys : List ℕ} (h : ∀ x, x ∈ xs ↔ x ∈ ys) :
    (comb head xs).eval (model op) v = (comb head ys).eval (model op) v := by
  rw [comb_dedup laws v head xs, comb_dedup laws v head ys]
  exact comb_perm laws v head ((List.perm_ext_iff_of_nodup
    (List.nodup_dedup xs) (List.nodup_dedup ys)).mpr (fun x => by simpa using h x))

theorem comb_repeat_head {A : Type} {op : A → A → A} (laws : WronskiLaws op)
    (v : ℕ → A) (head : ℕ) (xs : List ℕ) (h : head ∈ xs) :
    (comb head xs).eval (model op) v = op (v 0) (v 0) := by
  obtain ⟨left, right, rfl⟩ := List.append_of_mem h
  have p : (left ++ head :: right).Perm ((left ++ right) ++ [head]) :=
    List.perm_middle.trans (List.perm_append_comm (l₁ := [head]) (l₂ := left ++ right))
  rw [comb_perm laws v head p]
  generalize left ++ right = tail
  induction tail with
  | nil => exact laws.squares _ _
  | cons x xs ih =>
    simp only [List.cons_append, comb, eval_node, ih]
    exact laws.squareLeft _ _ _

def HasRegularShape (t : Tree) : Prop :=
  ∃ x xs, x ∉ xs ∧ t = comb x xs

def AlwaysSquare (t : Tree) : Prop :=
  ∀ (A : Type) (op : A → A → A), WronskiLaws op →
    ∀ v : ℕ → A, t.eval (model op) v = op (v 0) (v 0)


/-- Identities in the five-equation list reduce every term to a regular string or a square. -/
theorem regular_or_square (t : Tree) : HasRegularShape t ∨ AlwaysSquare t := by
  refine treeInduction (P := fun t => HasRegularShape t ∨ AlwaysSquare t) t ?_ ?_
  · intro x
    exact Or.inl ⟨x, [], by simp, rfl⟩
  · intro l r hl _
    cases r with
    | app f args =>
      right
      intro A op laws v
      rw [app_eq_node, eval_node, eval_node]
      exact laws.compoundRight _ _ _ _
    | var y =>
      rcases hl with ⟨x, xs, hx, rfl⟩ | hl
      · by_cases hxy : x = y
        · right
          intro A op laws v
          exact comb_repeat_head laws v x (y :: xs) (by simp [hxy])
        · exact Or.inl ⟨x, y :: xs, by simp [hxy, hx], rfl⟩
      · right
        intro A op laws v
        rw [eval_node, hl A op laws v, eval_var]
        exact laws.squareLeft _ _ _

theorem wronski_comb_zero (v : ℕ → Value) (x : ℕ) (xs : List ℕ) :
    (comb x xs).eval (model wronski) v = 0 ↔ v x = 0 ∧ ∀ y ∈ xs, v y = 2 := by
  induction xs with
  | nil => simp [comb, eval_var]
  | cons y ys ih =>
    have tab : ∀ a b, wronski a b = 0 ↔ a = 0 ∧ b = 2 := by decide
    simp only [comb, eval_node, eval_var, tab, ih, List.mem_cons]
    aesop

theorem wronski_comb_ne_two (v : ℕ → Value) (x y : ℕ) (ys : List ℕ) :
    (comb x (y :: ys)).eval (model wronski) v ≠ 2 := by
  rw [comb, eval_node]
  exact (show ∀ a b, wronski a b ≠ 2 by decide) _ _

def testValue (x : ℕ) (xs : List ℕ) (y : ℕ) : Value :=
  if y = x then 0 else if y ∈ xs then 2 else 1

theorem testValue_zero (x : ℕ) (xs : List ℕ) (y : ℕ) :
    testValue x xs y = 0 ↔ y = x := by
  unfold testValue
  split <;> simp_all
  split <;> decide

theorem testValue_two (x : ℕ) (xs : List ℕ) (y : ℕ) :
    testValue x xs y = 2 ↔ y ≠ x ∧ y ∈ xs := by
  by_cases h : y = x <;> simp [testValue, h]

theorem test_comb_zero {x : ℕ} {xs : List ℕ} (h : x ∉ xs) :
    (comb x xs).eval (model wronski) (testValue x xs) = 0 := by
  rw [wronski_comb_zero]
  exact ⟨(testValue_zero _ _ _).mpr rfl, fun y hy =>
    (testValue_two _ _ _).mpr ⟨fun e => h (e ▸ hy), hy⟩⟩

theorem wronski_comb_equiv (x y : ℕ) (xs ys : List ℕ) (hx : x ∉ xs) (hy : y ∉ ys)
    (h : ∀ v, (comb x xs).eval (model wronski) v = (comb y ys).eval (model wronski) v) :
    x = y ∧ ∀ z, z ∈ xs ↔ z ∈ ys := by
  have hX := (wronski_comb_zero _ _ _).mp ((h (testValue x xs)).symm.trans (test_comb_zero hx))
  have hY := (wronski_comb_zero _ _ _).mp ((h (testValue y ys)).trans (test_comb_zero hy))
  refine ⟨(testValue_zero _ _ _).mp hY.1, fun z => ⟨?_, ?_⟩⟩
  · exact fun hz => ((testValue_two _ _ _).mp (hY.2 z hz)).2
  · exact fun hz => ((testValue_two _ _ _).mp (hX.2 z hz)).2

theorem wronski_identity_basis : FiniteIdentityBasis (binarySignature wronski) := by
  refine ⟨wronskiIdentities, ?_, ?_⟩
  · intro e h
    change e ∈ wronskiIdentities at h
    change ValidEquation (model wronski) e
    rcases List.mem_cons.mp h with rfl | h
    · intro v
      exact wronski_laws.squares _ _
    rcases List.mem_cons.mp h with rfl | h
    · intro v
      exact wronski_laws.commuteTail _ _ _
    rcases List.mem_cons.mp h with rfl | h
    · intro v
      exact wronski_laws.repeatTail _ _
    rcases List.mem_cons.mp h with rfl | h
    · intro v
      exact wronski_laws.squareLeft _ _ _
    have he := List.mem_singleton.mp h
    subst e
    intro v
    exact wronski_laws.compoundRight _ _ _ _
  · rintro ⟨l, r⟩ h A alg hb v
    change (f : Unit) → (Fin (binaryArity f) → A) → A at alg
    let op (x y : A) := alg () (fun i => if i = 0 then x else y)
    have hop : model op = alg := by
      funext f args
      cases f
      unfold model op
      apply congrArg (alg ())
      funext i
      fin_cases i <;> rfl
    have laws := laws_of_wronskiIdentities op (by
      intro e he
      rw [hop]
      exact hb e he)
    change ∀ u : ℕ → Value, l.eval (model wronski) u = r.eval (model wronski) u at h
    change l.eval alg v = r.eval alg v
    rw [← hop]
    rcases regular_or_square l with ⟨x, xs, hx, rfl⟩ | hl
    · rcases regular_or_square r with ⟨y, ys, hy, rfl⟩ | hr
      · obtain ⟨rfl, same⟩ := wronski_comb_equiv x y xs ys hx hy h
        exact comb_same_set laws v x same
      · have contradiction := h (testValue x xs)
        rw [test_comb_zero hx, hr Value wronski wronski_laws] at contradiction
        have hsq : ∀ a, wronski a a = 1 := by decide
        simp [hsq] at contradiction
    · rcases regular_or_square r with ⟨y, ys, hy, rfl⟩ | hr
      · have contradiction := h (testValue y ys)
        rw [test_comb_zero hy, hl Value wronski wronski_laws] at contradiction
        have hsq : ∀ a, wronski a a = 1 := by decide
        simp [hsq] at contradiction
      · rw [hl A op laws v, hr A op laws v]
def leading : Tree → ℕ
  | .var x => x
  | .app f args => leading (args (0 : Fin (binaryArity f)))

theorem leading_var (x : ℕ) : leading (.var x) = x := rfl

theorem comb_eq_var {x y : ℕ} {xs : List ℕ} (h : comb x xs = .var y) :
    xs = [] ∧ x = y := by
  cases xs with
  | nil => exact ⟨rfl, Term.var.inj h⟩
  | cons z zs => exact (node_ne_var _ _ _ h).elim

theorem support_comb (x : ℕ) (xs : List ℕ) :
    support (comb x xs) = insert x xs.toFinset := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    ext z
    simp [comb, support_node, support_var, ih]

theorem substitution_shape (s : ℕ → Tree) (t : Tree) :
    ∀ (x : ℕ) (xs : List ℕ), t.substitute s = comb x xs →
      ∃ y ys stem, t = comb y ys ∧ s y = comb x stem ∧
        (∀ z ∈ ys, s z = .var (leading (s z))) ∧
        xs = ys.map (leading ∘ s) ++ stem := by
  refine treeInduction (P := fun t => ∀ (x : ℕ) (xs : List ℕ), t.substitute s = comb x xs →
    ∃ y ys stem, t = comb y ys ∧ s y = comb x stem ∧
      (∀ z ∈ ys, s z = .var (leading (s z))) ∧ xs = ys.map (leading ∘ s) ++ stem) t ?_ ?_
  · intro y x xs h
    exact ⟨y, [], xs, rfl, h, by simp, rfl⟩
  · intro l r hl hr x xs h
    rw [subst_node] at h
    cases xs with
    | nil => exact (node_ne_var _ _ _ h).elim
    | cons a xs =>
      obtain ⟨hleft, hright⟩ := node_injective h
      obtain ⟨y, ys, stem, rfl, hy, hv, heq⟩ := hl x xs hleft
      obtain ⟨z, zs, tail, rfl, hz, _, heq'⟩ := hr a [] hright
      have hs : zs = [] ∧ tail = [] := by
        simpa using heq'.symm
      obtain ⟨rfl, rfl⟩ := hs
      refine ⟨y, z :: ys, stem, rfl, hy, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · simp [hz, comb, leading_var]
        · exact hv w hw
      · simp [heq, hz, comb, leading_var, Function.comp_def]

theorem substitute_comb (s : ℕ → Tree) (x y : ℕ) (xs ys : List ℕ)
    (h : s y = comb x xs) (hv : ∀ z ∈ ys, s z = .var (leading (s z))) :
    (comb y ys).substitute s = comb x (ys.map (leading ∘ s) ++ xs) := by
  induction ys with
  | nil => exact h
  | cons a as ih =>
    simp only [comb, subst_node, subst_var, List.map_cons, List.cons_append]
    rw [ih (fun z hz => hv z (List.mem_cons_of_mem _ hz)), hv a List.mem_cons_self]
    rfl

theorem inference_sound (rules : List (Sequent binaryArity)) (Γ : List Tree)
    (valid : ∀ e ∈ rules, ValidRule (binarySignature wronski) e)
    {t : Tree} (h : Derives rules Γ t) :
    ValidRule (binarySignature wronski) (Γ, t) := by
  intro v hv
  induction h with
  | premise h => exact hv _ h
  | applyRule rule member s deriv ih =>
    change ((rule.2).substitute s).eval (model wronski) v = 1
    rw [eval_substitution]
    apply valid rule member
    intro c hc
    exact (eval_substitution wronski c s v) ▸ ih c hc hv

theorem w_not_two (v : ℕ → Value) (l r : Tree) :
    (node l r).eval (model wronski) v ≠ 2 := by
  rw [eval_node]
  exact (show ∀ a b, wronski a b ≠ 2 by decide) _ _

theorem no_variable_consequence (ys : List ℕ) (hne : ys ≠ []) (x : ℕ) :
    ¬ ValidRule (binarySignature wronski) ([comb 0 ys], .var x) := by
  intro valid
  obtain ⟨y, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have premise : (comb 0 (y :: rest)).eval (model wronski) (fun _ => 2) = 1 := by
    have h0 : (comb 0 (y :: rest)).eval (model wronski) (fun _ => 2) ≠ 0 := by
      intro h
      have h' := (wronski_comb_zero _ _ _).mp h
      exact (by decide : (2 : Value) ≠ 0) h'.1
    have h2 := wronski_comb_ne_two (fun _ => 2) 0 y rest
    generalize (comb 0 (y :: rest)).eval (model wronski) (fun _ => 2) = a at h0 h2 ⊢
    fin_cases a <;> simp_all
  have result := valid (fun _ => 2) (by
    intro t ht
    have h := List.mem_singleton.mp ht
    subst t
    exact premise)
  change (2 : Value) = 1 at result
  exact (by decide : (2 : Value) ≠ 1) result

theorem comb_consequence_support {orig ys : List ℕ} {x : ℕ} (hx : x ∉ ys) (hne : orig ≠ [])
    (h : ValidRule (binarySignature wronski) ([comb 0 orig], comb x ys)) :
    x = 0 ∧ ∀ z ∈ orig, z ∈ ys := by
  have hgoal := test_comb_zero hx
  have notOne : (comb 0 orig).eval (model wronski) (testValue x ys) ≠ 1 := by
    intro heq
    have res := h (testValue x ys) (by
      intro t ht
      have h := List.mem_singleton.mp ht
      subst t
      exact heq)
    have h' : (comb x ys).eval (model wronski) (testValue x ys) = 1 := res
    rw [hgoal] at h'
    exact (by decide : (0 : Value) ≠ 1) h'
  obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil hne
  have h2 := wronski_comb_ne_two (testValue x ys) 0 a as
  have h0 : (comb 0 (a :: as)).eval (model wronski) (testValue x ys) = 0 := by
    generalize (comb 0 (a :: as)).eval (model wronski) (testValue x ys) = q at notOne h2 ⊢
    fin_cases q <;> simp_all
  obtain ⟨he, wt⟩ := (wronski_comb_zero _ _ _).mp h0
  exact ⟨((testValue_zero _ _ _).mp he).symm,
    fun z hz => ((testValue_two _ _ _).mp (wt z hz)).2⟩

def conclusionWidth (rules : List (Sequent binaryArity)) : ℕ :=
  (rules.map fun rule => (support rule.2).card).sum

theorem width_bound {rules : List (Sequent binaryArity)} {rule : Sequent binaryArity}
    (member : rule ∈ rules) : (support rule.2).card ≤ conclusionWidth rules :=
  List.le_sum_of_mem (List.mem_map.mpr ⟨rule, member, rfl⟩)

theorem tail_card_bound (s : ℕ → Tree) (y : ℕ) (ys : List ℕ) :
    (ys.map (leading ∘ s)).toFinset.card ≤ (support (comb y ys)).card := by
  have h : (ys.map (leading ∘ s)).toFinset = ys.toFinset.image (leading ∘ s) := by
    ext x
    simp
  rw [h, support_comb]
  exact Finset.card_image_le.trans (Finset.card_le_card (Finset.subset_insert _ _))

theorem source_regular {s : ℕ → Tree} {x y : ℕ} {xs ys stem : List ℕ}
    (hx : x ∉ xs) (hstem : s y = comb x stem)
    (hv : ∀ z ∈ ys, s z = .var (leading (s z)))
    (ht : xs = ys.map (leading ∘ s) ++ stem) : y ∉ ys := by
  intro hy
  have eq : comb x stem = .var (leading (s y)) := hstem.symm.trans (hv y hy)
  have he := (comb_eq_var eq).2
  apply hx
  rw [ht, List.mem_append]
  exact Or.inl (List.mem_map.mpr ⟨y, hy, he.symm⟩)

theorem defective_premise {rule : Sequent binaryArity} {y : ℕ} {ys : List ℕ}
    (valid : ValidRule (binarySignature wronski) rule)
    (conclusion : rule.2 = comb y ys) (hy : y ∉ ys) :
    ∃ r ∈ rule.1, r.eval (model wronski) (testValue y ys) ≠ 1 := by
  classical
  by_contra h
  push Not at h
  have hv := valid (testValue y ys) h
  change rule.2.eval (model wronski) (testValue y ys) = 1 at hv
  rw [conclusion, test_comb_zero hy] at hv
  exact (by decide : (0 : Value) ≠ 1) hv

theorem defective_shape {r : Tree} {y : ℕ} {ys : List ℕ}
    (bad : r.eval (model wronski) (testValue y ys) ≠ 1) :
    (∃ z ∈ ys, r = .var z) ∨ (∃ rs, r = comb y rs ∧ ∀ z ∈ rs, z ∈ ys) := by
  rcases regular_or_square r with ⟨z, rs, _, rfl⟩ | h
  · cases rs with
    | nil =>
      by_cases hzy : z = y
      · exact Or.inr ⟨[], by rw [hzy], by simp⟩
      · have hz : z ∈ ys := by
          by_contra hz
          exact bad (by simp [comb, eval_var, testValue, hzy, hz])
        exact Or.inl ⟨z, hz, rfl⟩
    | cons a as =>
      right
      have h2 := wronski_comb_ne_two (testValue y ys) z a as
      have h0 : (comb z (a :: as)).eval (model wronski) (testValue y ys) = 0 := by
        generalize (comb z (a :: as)).eval (model wronski) (testValue y ys) = v at bad h2 ⊢
        fin_cases v <;> simp_all
      obtain ⟨hhead, htail⟩ := (wronski_comb_zero _ _ _).mp h0
      have hzy := (testValue_zero _ _ _).mp hhead
      exact ⟨a :: as, by rw [hzy], fun w hw => ((testValue_two _ _ _).mp (htail w hw)).2⟩
  · have hsq : ∀ a, wronski a a = 1 := by decide
    exact (bad ((h Value wronski wronski_laws _).trans (hsq _))).elim

theorem comb_equal_tails (x y : ℕ) (xs ys : List ℕ)
    (h : comb x xs = comb y ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (comb_eq_var h.symm).1.symm
  | cons z zs ih =>
    cases ys with
    | nil => exact (node_ne_var _ _ _ h).elim
    | cons a as =>
      obtain ⟨hl, hr⟩ := node_injective h
      rw [Term.var.inj hr, ih as hl]


/-- A bounded rule basis cannot change the first variable after the head in these derivations. -/
theorem preserves_first_tail (rules : List (Sequent binaryArity))
    (valid : ∀ rule ∈ rules, ValidRule (binarySignature wronski) rule)
    (initial : List ℕ) (hnonempty : initial ≠ [])
    (hsize : conclusionWidth rules < initial.toFinset.card) {t : Tree}
    (derived : Derives rules [comb 0 initial] t) :
    ∀ x xs, t = comb x xs → x ∉ xs → xs.getLast? = initial.getLast? := by
  induction derived with
  | premise h =>
    have he := List.mem_singleton.mp h
    subst he
    intro x xs he _
    rw [← comb_equal_tails 0 x initial xs he]
  | applyRule rule member s premises ih =>
    intro x xs he hx
    obtain ⟨y, ys, stem, orig, hy, vars, ht⟩ := substitution_shape s rule.2 x xs he
    have hregular := source_regular hx hy vars ht
    have stem_ne : stem ≠ [] := by
      intro hstem
      have hvalid := inference_sound rules [comb 0 initial] valid
        (.applyRule rule member s premises)
      rw [he] at hvalid
      have hsubset : initial.toFinset ⊆ xs.toFinset := by
        intro z hz
        exact List.mem_toFinset.mpr
          ((comb_consequence_support hx hnonempty hvalid).2 z (List.mem_toFinset.mp hz))
      rw [hstem, List.append_nil] at ht
      have hcard := (Finset.card_le_card hsubset).trans
        (ht ▸ tail_card_bound s y ys)
      rw [← orig] at hcard
      exact (not_le_of_gt hsize) (hcard.trans (width_bound member))
    obtain ⟨r, hr, hb⟩ := defective_premise (valid rule member) orig hregular
    rcases defective_shape hb with ⟨z, hz, rfl⟩ | ⟨rs, rfl, hsub⟩
    · have hvalid := inference_sound rules [comb 0 initial] valid (premises (.var z) hr)
      rw [subst_var, vars z hz] at hvalid
      exact (no_variable_consequence initial hnonempty _ hvalid).elim
    · let after := rs.map (leading ∘ s) ++ stem
      have hafter : (comb y rs).substitute s = comb x after :=
        substitute_comb s x y stem rs hy (fun z hz => vars z (hsub z hz))
      have hxafter : x ∉ after := by
        intro h
        apply hx
        rw [ht, List.mem_append]
        rcases List.mem_append.mp h with hm | hm
        · obtain ⟨z, hz, he⟩ := List.mem_map.mp hm
          exact Or.inl (List.mem_map.mpr ⟨z, hsub z hz, he⟩)
        · exact Or.inr hm
      have hi := ih (comb y rs) hr x after hafter hxafter
      rw [ht, List.getLast?_append_of_ne_nil _ stem_ne]
      rw [show after.getLast? = stem.getLast? from List.getLast?_append_of_ne_nil _ stem_ne] at hi
      exact hi

theorem wronski_no_rule_basis : ¬ FiniteRuleBasis (binarySignature wronski) := by
  rintro ⟨rules, sound, complete⟩
  let width := conclusionWidth rules
  let args := (List.range (width + 2)).map Nat.succ
  have hargs : 0 ∉ args := by simp [args]
  have hsize : conclusionWidth rules < args.toFinset.card := by
    have hnodup : args.Nodup := List.nodup_range.map Nat.succ_injective
    rw [List.toFinset_card_of_nodup hnodup]
    simp [args, width]
  have hne : args ≠ [] := by
    intro h
    simp [h] at hsize
  have entailment : ValidRule (binarySignature wronski) ([comb 0 args], comb 0 args.reverse) := by
    intro v h
    have hp := h (comb 0 args) List.mem_cons_self
    have hp' := comb_same_set wronski_laws v 0
      (xs := args) (ys := args.reverse) (fun x => by simp)
    exact hp'.symm.trans hp
  have derived := complete _ entailment
  have h := preserves_first_tail rules sound args hne hsize derived 0 args.reverse rfl
    (by simpa using hargs)
  have hfirst : args.reverse.getLast? = some 1 := by
    simp [args, List.head?_range]
  have hlast : args.getLast? = some (width + 2) := by
    change ((List.range ((width + 1) + 1)).map Nat.succ).getLast? = _
    rw [List.range_succ, List.map_append]
    simp
  rw [hfirst, hlast, Option.some.injEq] at h
  omega

/-- The two-generated subalgebra of the square, used to obtain the four-element quotient. -/
def sixPair : Fin 6 → Value × Value :=
  ![(1, 2), (2, 1), (0, 0), (0, 2), (2, 0), (2, 2)]

def sixIndex (p : Value × Value) : Fin 6 :=
  if p = (1, 2) then 0 else if p = (2, 1) then 1 else if p = (0, 0) then 2
  else if p = (0, 2) then 3 else if p = (2, 0) then 4 else 5

def sixMul (x y : Fin 6) : Fin 6 :=
  sixIndex (jezek (sixPair x).1 (sixPair y).1, jezek (sixPair x).2 (sixPair y).2)

def collapse (x : Fin 6) : Fin 4 :=
  if x = 0 then 1 else if x = 1 then 2 else if x = 2 then 3 else 0

def representative : Fin 4 → Fin 6 := ![3, 0, 1, 2]

def fourMul (x y : Fin 4) : Fin 4 :=
  if x = y then x else if (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) then 3 else 0

theorem four_inherits {e : Equation binaryArity} (h : ValidEquation (model jezek) e) :
    ValidEquation (model fourMul) e := by
  have fstLaw : ∀ x y, (sixPair (sixMul x y)).1 = jezek (sixPair x).1 (sixPair y).1 := by decide
  have sndLaw : ∀ x y, (sixPair (sixMul x y)).2 = jezek (sixPair x).2 (sixPair y).2 := by decide
  have quotientLaw : ∀ x y, collapse (sixMul x y) = fourMul (collapse x) (collapse y) := by decide
  have rightInv : Function.RightInverse representative collapse := by decide
  intro v
  let u : ℕ → Fin 6 := representative ∘ v
  have hl := eval_hom sixMul fourMul collapse quotientLaw e.1 u
  have hr := eval_hom sixMul fourMul collapse quotientLaw e.2 u
  have hu : collapse ∘ u = v := funext fun x => rightInv (v x)
  rw [hu] at hl hr
  rw [← hl, ← hr]
  apply congrArg collapse
  have a : (sixPair (e.1.eval (model sixMul) u)).1 = (sixPair (e.2.eval (model sixMul) u)).1 := by
    rw [eval_hom sixMul jezek (fun x => (sixPair x).1) fstLaw,
      eval_hom sixMul jezek (fun x => (sixPair x).1) fstLaw]
    exact h _
  have b : (sixPair (e.1.eval (model sixMul) u)).2 = (sixPair (e.2.eval (model sixMul) u)).2 := by
    rw [eval_hom sixMul jezek (fun x => (sixPair x).2) sndLaw,
      eval_hom sixMul jezek (fun x => (sixPair x).2) sndLaw]
    exact h _
  exact (show Function.Injective sixPair by decide) (Prod.ext a b)

theorem four_zero_left (x : Fin 4) : fourMul 0 x = 0 := by
  have h : ∀ x, fourMul 0 x = 0 := by decide
  exact h x

theorem four_zero_right (x : Fin 4) : fourMul x 0 = 0 := by
  have h : ∀ x, fourMul x 0 = 0 := by decide
  exact h x

abbrev Point := Option (Bool × ℕ)


/-- Equal residues interact, and a mixed product advances to the next position. -/
def periodicMul (period : ℕ) : Point → Point → Point
  | some (a, i), some (b, j) =>
      if i % period = j % period then
        if a = b then some (a, max i j) else some (false, max i j + 1)
      else none
  | _, _ => none

def phase (period shift i : ℕ) : ℕ := (i + shift) % period

def level (period shift i : ℕ) : ℕ := (i + shift) / period

def AllowedPoint (period shift : ℕ) : Point → Prop
  | some (true, i) => phase period shift i + 1 < period
  | _ => True

theorem phase_eq_iff (period shift i j : ℕ) :
    phase period shift i = phase period shift j ↔ i % period = j % period := by
  change Nat.ModEq period (i + shift) (j + shift) ↔ Nat.ModEq period i j
  exact ⟨Nat.ModEq.add_right_cancel' shift, fun h => h.add_right shift⟩

theorem phase_succ (period shift i : ℕ) (h : phase period shift i + 1 < period) :
    phase period shift (i + 1) = phase period shift i + 1 ∧
      level period shift (i + 1) = level period shift i := by
  have hp : 0 < period := by omega
  change (i + shift) % period + 1 < period at h
  have hn := Nat.mod_add_div (i + shift) period
  have rearrange : i + 1 + shift = (i + shift) % period + 1 + period * ((i + shift) / period) := by
    omega
  constructor
  · unfold phase
    rw [rearrange, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  · unfold level
    rw [rearrange, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h, zero_add]

theorem periodic_allowed (period shift : ℕ) (x y : Point)
    (hx : AllowedPoint period shift x) (hy : AllowedPoint period shift y) :
    AllowedPoint period shift (periodicMul period x y) := by
  cases x with
  | none => trivial
  | some x =>
    cases y with
    | none => cases x; trivial
    | some y =>
      obtain ⟨a, i⟩ := x
      obtain ⟨b, j⟩ := y
      by_cases hm : i % period = j % period
      · by_cases hab : a = b
        · subst b
          by_cases hij : i ≤ j
          · simpa [periodicMul, hm, max_eq_right hij] using hy
          · simpa [periodicMul, hm, max_eq_left (Nat.le_of_not_ge hij)] using hx
        · simp [periodicMul, hm, hab, AllowedPoint]
      · simp [periodicMul, hm, AllowedPoint]

def shape (marked : Bool) (p q : ℕ) : Fin 4 :=
  if q < p then 3
  else if marked = true ∧ q = p then 2
  else 1

def encode (period shift : ℕ) (a : Bool × ℕ) (h q : ℕ) : Fin 4 :=
  if h < level period shift a.2 then 0 else shape a.1 (phase period shift a.2) q

theorem shape_ne_zero (a : Bool) (p q : ℕ) : shape a p q ≠ 0 := by
  by_cases h : q < p <;> by_cases h' : a = true ∧ q = p <;> simp [shape, h, h']

theorem shape_mul_same (a b : Bool) (p q : ℕ) :
    fourMul (shape a p q) (shape b p q) =
      if a = b then shape a p q else shape false (p + 1) q := by
  rcases lt_trichotomy q p with h | h | h
  · have hh : q < p + 1 := by omega
    cases a <;> cases b <;> simp [shape, fourMul, h, hh]
  · subst q
    cases a <;> cases b <;> simp [shape, fourMul]
  · have hn : ¬ q < p := by omega
    have hn' : ¬ q < p + 1 := by omega
    cases a <;> cases b <;> simp [shape, fourMul, hn, hn', Nat.ne_of_gt h]

theorem shape_mul_different (a b : Bool) {p q : ℕ} (hpq : p ≠ q) :
    ∃ z, fourMul (shape a p z) (shape b q z) = 0 := by
  rcases lt_or_gt_of_ne hpq with h | h
  · refine ⟨p, ?_⟩
    cases a <;> cases b <;> simp [shape, fourMul, h]
  · refine ⟨q, ?_⟩
    cases a <;> cases b <;> simp [shape, fourMul, h]


/-- A zero has an identically zero column. A nonzero point has a step-function representation. -/
def Encodes (period shift : ℕ) (f : ℕ → ℕ → Fin 4) : Point → Prop
  | none => ∃ q, ∀ h, f h q = 0
  | some a => f = encode period shift a

theorem encodes_mul (period shift : ℕ) {x y : Point} {f g : ℕ → ℕ → Fin 4}
    (hx : AllowedPoint period shift x) (hy : AllowedPoint period shift y)
    (hf : Encodes period shift f x) (hg : Encodes period shift g y) :
    Encodes period shift (fun h q => fourMul (f h q) (g h q)) (periodicMul period x y) := by
  cases x with
  | none =>
    obtain ⟨q, hq⟩ := hf
    refine ⟨q, fun h => ?_⟩
    change fourMul (f h q) (g h q) = 0
    rw [hq, four_zero_left]
  | some x =>
    cases y with
    | none =>
      obtain ⟨q, hq⟩ := hg
      cases x
      refine ⟨q, fun h => ?_⟩
      change fourMul (f h q) (g h q) = 0
      rw [hq, four_zero_right]
    | some y =>
      change f = _ at hf
      change g = _ at hg
      subst f g
      obtain ⟨a, i⟩ := x
      obtain ⟨b, j⟩ := y
      by_cases heq : i % period = j % period
      · have hphase := (phase_eq_iff period shift i j).mpr heq
        have hmaxPhase : phase period shift (max i j) = phase period shift i := by
          rcases le_total i j with hij | hij
          · rw [max_eq_right hij, hphase]
          · rw [max_eq_left hij]
        have hmaxLevel :
            level period shift (max i j) = max (level period shift i) (level period shift j) :=
          (show Monotone (level period shift) from
            fun _ _ h => Nat.div_le_div_right (Nat.add_le_add_right h _)).map_max
        by_cases hab : a = b
        · subst b
          simp only [periodicMul, if_pos heq, Encodes]
          funext h q
          simp only [encode, hmaxPhase, hmaxLevel, ← hphase]
          by_cases hi : h < level period shift i <;> by_cases hj : h < level period shift j
          all_goals simp [hi, hj, four_zero_left, four_zero_right, shape_mul_same]
        · have hnowrap : phase period shift (max i j) + 1 < period := by
            rw [hmaxPhase]
            cases a <;> cases b
            · exact (hab rfl).elim
            · simpa only [AllowedPoint, ← hphase] using hy
            · exact hx
            · exact (hab rfl).elim
          obtain ⟨hs, hl⟩ := phase_succ period shift (max i j) hnowrap
          simp only [periodicMul, if_pos heq, if_neg hab, Encodes]
          funext h q
          simp only [encode, hs, hmaxPhase, hl, hmaxLevel, ← hphase]
          by_cases hi : h < level period shift i <;> by_cases hj : h < level period shift j
          all_goals simp [hi, hj, four_zero_left, four_zero_right, shape_mul_same, hab]
      · have hp : phase period shift i ≠ phase period shift j :=
          fun h => heq ((phase_eq_iff period shift i j).mp h)
        obtain ⟨q, hq⟩ := shape_mul_different a b hp
        simp only [periodicMul, if_neg heq, Encodes]
        refine ⟨q, fun h => ?_⟩
        by_cases hi : h < level period shift i <;> by_cases hj : h < level period shift j
        all_goals simp [encode, hi, hj, four_zero_left, four_zero_right, hq]

theorem shape_inj {a b : Bool} {p q : ℕ} (h : ∀ z, shape a p z = shape b q z) :
    a = b ∧ p = q := by
  have hpq : p = q := by
    rcases lt_trichotomy p q with hlt | heq | hlt
    · have he := h p
      cases a <;> simp [shape, hlt] at he
    · exact heq
    · have he := h q
      cases b <;> simp [shape, hlt] at he
  subst q
  have he := h p
  cases a <;> cases b <;> simp [shape] at he ⊢

theorem encodes_unique (period shift : ℕ) {f : ℕ → ℕ → Fin 4} {x y : Point}
    (hx : Encodes period shift f x) (hy : Encodes period shift f y) : x = y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some a =>
      change f = _ at hy
      rw [hy] at hx
      obtain ⟨q, hq⟩ := hx
      have he := hq (level period shift a.2)
      simp [encode, shape_ne_zero] at he
  | some a =>
    cases y with
    | none =>
      change f = _ at hx
      rw [hx] at hy
      obtain ⟨q, hq⟩ := hy
      have he := hq (level period shift a.2)
      simp [encode, shape_ne_zero] at he
    | some b =>
      change f = encode period shift a at hx
      change f = encode period shift b at hy
      have hh := hx.symm.trans hy
      have hl : level period shift a.2 = level period shift b.2 := by
        rcases lt_trichotomy (level period shift a.2) (level period shift b.2) with h | h | h
        · have he := congrFun (congrFun hh (level period shift a.2)) 0
          simp [encode, h, shape_ne_zero] at he
        · exact h
        · have he := congrFun (congrFun hh (level period shift b.2)) 0
          exact (shape_ne_zero _ _ _ (by simpa [encode, h] using he.symm)).elim
      have hh' (q : ℕ) := congrFun (congrFun hh (level period shift a.2)) q
      obtain ⟨ht, hp⟩ := shape_inj (fun q => by simpa [encode, ← hl] using hh' q)
      have ha := Nat.mod_add_div (a.2 + shift) period
      have hb := Nat.mod_add_div (b.2 + shift) period
      change (a.2 + shift) % period = (b.2 + shift) % period at hp
      change (a.2 + shift) / period = (b.2 + shift) / period at hl
      rw [hp, hl, hb] at ha
      exact congrArg some (Prod.ext ht (Nat.add_right_cancel ha.symm))

def valuationCode (period shift : ℕ) (v : ℕ → Point) (h q x : ℕ) : Fin 4 :=
  match v x with
  | none => 0
  | some a => encode period shift a h q

theorem term_representation (period shift : ℕ) (v : ℕ → Point) (t : Tree)
    (hv : ∀ x ∈ support t, AllowedPoint period shift (v x)) :
    let result := t.eval (model (periodicMul period)) v
    AllowedPoint period shift result ∧ Encodes period shift
      (fun h q => t.eval (model fourMul) (valuationCode period shift v h q)) result := by
  revert hv
  refine treeInduction (P := fun t => (∀ x ∈ support t, AllowedPoint period shift (v x)) →
    let result := t.eval (model (periodicMul period)) v
    AllowedPoint period shift result ∧ Encodes period shift
      (fun h q => t.eval (model fourMul) (valuationCode period shift v h q)) result) t ?_ ?_
  · intro x h
    rw [eval_var]
    refine ⟨h x (by simp [support_var]), ?_⟩
    simp only [eval_var]
    cases he : v x with
    | none => exact ⟨0, fun _ => by simp [valuationCode, he]⟩
    | some a => simp [Encodes, valuationCode, he]
  · intro l r hl hr h
    have a := hl (fun x hx => h x (by simp [support_node, hx]))
    have b := hr (fun x hx => h x (by simp [support_node, hx]))
    simp only [eval_node]
    exact ⟨periodic_allowed _ _ _ _ a.1 b.1, encodes_mul _ _ a.1 b.1 a.2 b.2⟩


/-- A missing residue gives a cut at which none of the marked inputs can wrap. -/
theorem periodic_small_equations (period : ℕ) {e : Equation binaryArity}
    (small : (support e.1 ∪ support e.2).card < period) (valid : ValidEquation (model jezek) e) :
    ValidEquation (model (periodicMul period)) e := by
  classical
  intro v
  let U := support e.1 ∪ support e.2
  have hpos : 0 < period := by omega
  let used := (U.filter fun x => (v x).isSome).image fun x => ((v x).getD (false, 0)).2 % period
  have hUsed : used.card < (Finset.range period).card := by
    rw [Finset.card_range]
    exact (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans_lt small
  have notAll : ¬ Finset.range period ⊆ used :=
    fun h => (not_le_of_gt hUsed) (Finset.card_le_card h)
  obtain ⟨cut, hcut, hnot⟩ := Finset.not_subset.mp notAll
  have hcutp := Finset.mem_range.mp hcut
  let shift := period - 1 - cut
  have hcutPhase : phase period shift cut = period - 1 := by
    unfold phase shift
    rw [show cut + (period - 1 - cut) = period - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  have hv : ∀ x ∈ U, AllowedPoint period shift (v x) := by
    intro x hx
    cases h : v x with
    | none => exact trivial
    | some p =>
      obtain ⟨mark, i⟩ := p
      cases mark with
      | false => exact trivial
      | true =>
        change phase period shift i + 1 < period
        have hi : phase period shift i < period := Nat.mod_lt _ hpos
        by_contra! hb
        have he : phase period shift i = phase period shift cut := by omega
        have hh := (phase_eq_iff period shift i cut).mp he
        have hh' : i % period = cut := hh.trans (Nat.mod_eq_of_lt hcutp)
        apply hnot
        apply Finset.mem_image.mpr
        exact ⟨x, by simp [h, hx], by simp [h, hh']⟩
  have ha := (term_representation period shift v e.1 (fun x hx => hv x (by simp [U, hx]))).2
  have hb := (term_representation period shift v e.2 (fun x hx => hv x (by simp [U, hx]))).2
  have he : (fun h q => e.1.eval (model fourMul) (valuationCode period shift v h q)) =
      fun h q => e.2.eval (model fourMul) (valuationCode period shift v h q) := by
    funext h q
    exact four_inherits valid _
  rw [he] at ha
  exact encodes_unique period shift ha hb


/-- Repeatedly multiplying by the same finite list of marked inputs produces distinct points. -/
def climb (period : ℕ) : ℕ → Tree
  | 0 => .var 0
  | k + 1 => node (climb period k) (.var (k % period + 1))

theorem climb_support (period : ℕ) (hp : 0 < period) (k : ℕ) :
    ∀ x ∈ support (climb period k), x < period + 1 := by
  induction k with
  | zero => simp [climb, support_var]
  | succ k ih =>
    intro x hx
    simp only [climb, support_node, support_var, Finset.mem_union, Finset.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ih x hx
    · exact Nat.succ_lt_succ (Nat.mod_lt _ hp)

def climbingValuation (x : ℕ) : Point :=
  if x = 0 then some (false, 0) else some (true, x - 1)

theorem climb_eval (period k : ℕ) :
    (climb period k).eval (model (periodicMul period)) climbingValuation = some (false, k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [climb, eval_node, eval_var, ih, climbingValuation, periodicMul,
      max_eq_left (Nat.mod_le k period)]

theorem periodic_misses_equation (period : ℕ) (hp : 0 < period) :
    ∃ e : Equation binaryArity, ValidEquation (model jezek) e ∧
      ¬ ValidEquation (model (periodicMul period)) e := by
  let fn (k : ℕ) (v : Fin (period + 1) → Value) : Value :=
    (climb period k).eval (model jezek) (fun x => v (Fin.ofNat _ x))
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite fn
  refine ⟨(climb period i, climb period j), ?_, ?_⟩
  · intro v
    let u : Fin (period + 1) → Value := fun x => v x.val
    have hv (k : ℕ) :
        (climb period k).eval (model jezek) v = fn k u := by
      apply eval_congr_support
      intro x hx
      change v x = v (x % (period + 1))
      rw [Nat.mod_eq_of_lt (climb_support period hp k x hx)]
    exact (hv i).trans ((congrFun he u).trans (hv j).symm)
  · intro h
    have hf := h climbingValuation
    change (climb period i).eval (model (periodicMul period)) climbingValuation =
      (climb period j).eval (model (periodicMul period)) climbingValuation at hf
    rw [climb_eval, climb_eval] at hf
    exact hij (congrArg Prod.snd (Option.some.inj hf))

theorem jezek_no_identity_basis : ¬ FiniteIdentityBasis (binarySignature jezek) := by
  rintro ⟨equations, valid, complete⟩
  let period := (equations.map fun e => (support e.1 ∪ support e.2).card).sum + 1
  have hp : 0 < period := by simp [period]
  obtain ⟨e, he, hbad⟩ := periodic_misses_equation period hp
  apply hbad
  exact complete e he Point (model (periodicMul period)) fun e he =>
    periodic_small_equations period
      (Nat.lt_succ_of_le (List.le_sum_of_mem (List.mem_map.mpr ⟨e, he, rfl⟩))) (valid e he)
end OMA.X_mo_396351

open OMA.S_mo_396351 OMA.X_mo_396351 in
theorem OMA.solution : type_of% @OMA.S_mo_396351.main := by
  exact ⟨⟨binarySignature jezek, jezek_rule_basis, jezek_no_identity_basis⟩,
    ⟨binarySignature wronski, wronski_identity_basis, wronski_no_rule_basis⟩⟩
