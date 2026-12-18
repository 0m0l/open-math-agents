import OMAStatements.S_mo_458084

open OMA.S_mo_458084

namespace OMA.S_mo_458084

/-- A tree node carries an ordinal label and a small indexed family of children.
Membership is immediate occurrence as a child, with equality of trees. -/
private inductive Tree : Type 1
  | node : Ordinal.{0} → (I : Type) → (I → Tree) → Tree

private def Tree.label : Tree → Ordinal.{0}
  | .node a _ _ => a

private def Tree.Index : Tree → Type
  | .node _ I _ => I

private def Tree.child : (x : Tree) → x.Index → Tree
  | .node _ _ f => f

private def memTree (x y : Tree) : Prop := ∃ i, y.child i = x

private def emptyTree (a : Ordinal.{0}) : Tree := .node a Empty Empty.elim

private noncomputable def chooseTree (x : Tree) : Tree := by
  classical
  exact if h : Nonempty x.Index then x.child (Classical.choice h) else x

private def restrictTree (a : Tree) (P : a.Index → Prop) : Tree :=
  .node 0 {i // P i} (fun i => a.child i.val)

private theorem mem_restrictTree (a : Tree) (P : a.Index → Prop) (z : Tree) :
    memTree z (restrictTree a P) ↔ ∃ i, P i ∧ a.child i = z := by
  constructor
  · rintro ⟨⟨i, hi⟩, hz⟩
    exact ⟨i, hi, hz⟩
  · rintro ⟨i, hi, hz⟩
    exact ⟨⟨i, hi⟩, hz⟩

private def successorTree (a : Tree) : Tree :=
  .node 0 (Option a.Index) (fun i => i.elim a a.child)

private theorem mem_successorTree (a z : Tree) :
    memTree z (successorTree a) ↔ memTree z a ∨ z = a := by
  constructor
  · rintro ⟨i, hi⟩
    cases i with
    | none => exact Or.inr hi.symm
    | some i => exact Or.inl ⟨i, hi⟩
  · rintro (⟨i, hi⟩ | h)
    · exact ⟨some i, hi⟩
    · exact ⟨none, h.symm⟩

private def numerals : ℕ → Tree
  | 0 => emptyTree 0
  | n + 1 => successorTree (numerals n)

private theorem memTree_wf : WellFounded memTree := by
  constructor
  intro x
  induction x with
  | node a I f ih =>
    apply Acc.intro
    rintro y ⟨i, rfl⟩
    exact ih i

private theorem treeModel : Models memTree chooseTree := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨emptyTree 0, fun z ⟨i, _⟩ => i.elim⟩
  · intro x y
    refine ⟨.node 0 Bool (fun b => if b then y else x), ?_⟩
    intro z
    constructor
    · rintro ⟨b, hb⟩
      cases b with
      | false => exact Or.inl hb.symm
      | true => exact Or.inr hb.symm
    · rintro (rfl | rfl)
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
  · intro a
    refine ⟨.node 0 (Σ i : a.Index, (a.child i).Index)
      (fun ij => (a.child ij.1).child ij.2), ?_⟩
    intro z
    constructor
    · rintro ⟨⟨i, j⟩, hz⟩
      exact ⟨a.child i, ⟨i, rfl⟩, ⟨j, hz⟩⟩
    · rintro ⟨y, ⟨i, rfl⟩, ⟨j, hz⟩⟩
      exact ⟨⟨i, j⟩, hz⟩
  · refine ⟨.node 0 ℕ numerals, ⟨numerals 0, ⟨(0 : ℕ), rfl⟩, ?_⟩, ?_⟩
    · rintro z ⟨i, _⟩
      exact i.elim
    · intro x hx
      change ∃ i : ℕ, numerals i = x at hx
      obtain ⟨i, rfl⟩ := hx
      exact ⟨numerals (i + 1), ⟨(i + 1 : ℕ), rfl⟩, mem_successorTree (numerals i)⟩
  · intro a ha
    obtain ⟨x, hx, hmin⟩ := memTree_wf.has_min {x | memTree x a} ha
    exact ⟨x, hx, fun z hzx hza => hmin z hza hzx⟩
  · intro n p v a
    let P := fun z => p.eval memTree chooseTree (Fin.cons z v)
    refine ⟨restrictTree a (fun i => P (a.child i)), fun z => ?_⟩
    rw [mem_restrictTree]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, hi⟩
    · rintro ⟨⟨i, rfl⟩, hi⟩
      exact ⟨i, hi, rfl⟩
  · intro n p v a
    let P := fun x y => p.eval memTree chooseTree (Fin.cons x (Fin.cons y v))
    change (∀ x, memTree x a → ∃ y, P x y) →
      ∃ b, ∀ x, memTree x a → ∃ y, memTree y b ∧ P x y
    intro h
    have witnesses (i : a.Index) : ∃ y, P (a.child i) y := h _ ⟨i, rfl⟩
    choose f hf using witnesses
    refine ⟨.node 0 a.Index f, ?_⟩
    rintro x ⟨i, rfl⟩
    exact ⟨f i, ⟨i, rfl⟩, hf i⟩
  · intro a
    refine ⟨.node 0 (a.Index → Prop) (restrictTree a), ?_⟩
    intro s hs
    let P : a.Index → Prop := fun i => memTree (a.child i) s
    refine ⟨restrictTree a P, ⟨P, rfl⟩, fun z => ?_⟩
    rw [mem_restrictTree]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hz
      obtain ⟨i, hi⟩ := hs z hz
      refine ⟨i, ?_, hi⟩
      change memTree (a.child i) s
      rw [hi]
      exact hz
  · rintro a ⟨x, i, _⟩
    have h : Nonempty a.Index := ⟨i⟩
    refine ⟨Classical.choice h, ?_⟩
    change a.child (Classical.choice h) = chooseTree a
    rw [chooseTree, dif_pos h]
  · intro a h
    have h' : ¬ Nonempty a.Index := fun ⟨i⟩ => h _ ⟨i, rfl⟩
    exact dif_neg h'

private def relabel (e : Ordinal.{0} ≃ Ordinal.{0}) : Tree → Tree
  | .node a I f => .node (e a) I (fun i => relabel e (f i))

private theorem relabel_inverse (e : Ordinal.{0} ≃ Ordinal.{0}) (x : Tree) :
    relabel e.symm (relabel e x) = x := by
  induction x with
  | node a I f ih =>
    simp only [relabel, Equiv.symm_apply_apply, ih]

private def treeEquiv (e : Ordinal.{0} ≃ Ordinal.{0}) : Tree ≃ Tree where
  toFun := relabel e
  invFun := relabel e.symm
  left_inv := relabel_inverse e
  right_inv := relabel_inverse e.symm

private theorem equiv_mem (e : Ordinal.{0} ≃ Ordinal.{0}) (x y : Tree) :
    memTree (treeEquiv e x) (treeEquiv e y) ↔ memTree x y := by
  cases y with
  | node a I f =>
    change (∃ i : I, treeEquiv e (f i) = treeEquiv e x) ↔ ∃ i : I, f i = x
    simp only [(treeEquiv e).injective.eq_iff]

private theorem equiv_choose (e : Ordinal.{0} ≃ Ordinal.{0}) (x : Tree) :
    chooseTree (treeEquiv e x) = treeEquiv e (chooseTree x) := by
  classical
  cases x with
  | node a I f =>
    by_cases h : Nonempty I
    · change (if h' : Nonempty I then relabel e (f (Classical.choice h'))
              else relabel e (.node a I f)) =
          relabel e (if h' : Nonempty I then f (Classical.choice h')
              else .node a I f)
      simp only [dif_pos h]
    · change (if h' : Nonempty I then relabel e (f (Classical.choice h'))
              else relabel e (.node a I f)) =
          relabel e (if h' : Nonempty I then f (Classical.choice h')
              else .node a I f)
      simp only [dif_neg h]

private theorem term_equiv (e : Ordinal.{0} ≃ Ordinal.{0}) {n : ℕ}
    (t : Term n) (v : Fin n → Tree) :
    t.eval chooseTree (treeEquiv e ∘ v) = treeEquiv e (t.eval chooseTree v) := by
  induction t with
  | var => rfl
  | choose t ih => simp only [Term.eval, ih, equiv_choose]

private theorem cons_equiv (e : Ordinal.{0} ≃ Ordinal.{0}) {n : ℕ}
    (x : Tree) (v : Fin n → Tree) :
    Fin.cons (treeEquiv e x) (treeEquiv e ∘ v) = treeEquiv e ∘ Fin.cons x v := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [Function.comp_def]

private theorem formula_equiv (e : Ordinal.{0} ≃ Ordinal.{0}) {n : ℕ}
    (p : Formula n) (v : Fin n → Tree) :
    p.eval memTree chooseTree (treeEquiv e ∘ v) ↔ p.eval memTree chooseTree v := by
  induction p with
  | falsum => rfl
  | eq s t => simp only [Formula.eval, term_equiv, (treeEquiv e).injective.eq_iff]
  | mem s t => simp only [Formula.eval, term_equiv, equiv_mem]
  | imp p q hp hq => simp only [Formula.eval, hp, hq]
  | all p ih =>
    change (∀ x, p.eval memTree chooseTree (Fin.cons x (treeEquiv e ∘ v))) ↔
      ∀ x, p.eval memTree chooseTree (Fin.cons x v)
    constructor
    · intro h x
      have hx := h (treeEquiv e x)
      rw [cons_equiv] at hx
      exact (ih (Fin.cons x v)).mp hx
    · intro h x
      obtain ⟨y, rfl⟩ := (treeEquiv e).surjective x
      rw [cons_equiv]
      exact (ih (Fin.cons y v)).mpr (h y)

/-- The tags occurring in one tree are bounded by a small ordinal supremum. -/
private noncomputable def bound : Tree → Ordinal.{0}
  | .node a I f => max a (⨆ i : I, bound (f i))

private theorem relabel_fixed (e : Ordinal.{0} ≃ Ordinal.{0}) (x : Tree)
    (h : ∀ a ≤ bound x, e a = a) : relabel e x = x := by
  induction x with
  | node a I f ih =>
    have ha : e a = a := h _ (le_max_left _ _)
    have hf (i : I) : relabel e (f i) = f i :=
      ih i fun t ht => h t (ht.trans ((Ordinal.le_iSup (fun j => bound (f j)) i).trans
        (le_max_right _ _)))
    simp only [relabel, ha, hf]

/-- Two distinct nonempty objects with one common child can be interchanged,
while all of the finitely many parameters remain fixed. -/
private theorem swap_outside_parameters {n : ℕ} (v : Fin n → Tree) :
    ∃ (e : Ordinal.{0} ≃ Ordinal.{0}) (x y : Tree),
      (∀ i, treeEquiv e (v i) = v i) ∧ x ≠ y ∧ treeEquiv e x = y ∧ treeEquiv e y = x := by
  classical
  let b := ⨆ i : Fin n, bound (v i)
  let a := Order.succ b
  let c := Order.succ a
  have ba : b < a := Order.lt_succ _
  have ac : a < c := Order.lt_succ _
  let e := Equiv.swap a c
  have fixed (t : Ordinal.{0}) (ht : t ≤ b) : e t = t :=
    Equiv.swap_apply_of_ne_of_ne (ht.trans_lt ba).ne (ht.trans_lt (ba.trans ac)).ne
  have hzero : e 0 = 0 := fixed 0 zero_le
  have hbase : relabel e (emptyTree 0) = emptyTree 0 := by
    change Tree.node (e 0) Empty (fun i => relabel e (Empty.elim i)) =
      Tree.node 0 Empty Empty.elim
    rw [hzero]
    exact congrArg (Tree.node 0 Empty) (funext (fun i => i.elim))
  let singleton := fun t => Tree.node t Unit (fun _ => emptyTree 0)
  refine ⟨e, singleton a, singleton c, ?_, ?_, ?_, ?_⟩
  · intro i
    exact relabel_fixed e _ fun t ht => fixed t (ht.trans (Ordinal.le_iSup _ i))
  · intro h
    exact ac.ne (congrArg Tree.label h)
  · change Tree.node (e a) Unit (fun _ => relabel e (emptyTree 0)) = singleton c
    have he : e a = c := Equiv.swap_apply_left _ _
    simp only [singleton, he, hbase]
  · change Tree.node (e c) Unit (fun _ => relabel e (emptyTree 0)) = singleton a
    have he : e c = a := Equiv.swap_apply_right _ _
    simp only [singleton, he, hbase]

private theorem no_definable_global_order : ¬ HasDefinableGlobalWellOrder memTree chooseTree := by
  rintro ⟨n, p, v, hirr, htrans, htotal, _⟩
  obtain ⟨e, x, y, hv, hne, hxy, hyx⟩ := swap_outside_parameters v
  have huv : treeEquiv e ∘ v = v := funext hv
  have h := formula_equiv e p (Fin.cons x (Fin.cons y v))
  rw [← cons_equiv, ← cons_equiv, hxy, hyx, huv] at h
  rcases htotal x y hne with hlt | hgt
  · exact hirr x (htrans x y x hlt (h.mpr hlt))
  · exact hirr x (htrans x y x (h.mp hgt) hgt)

end OMA.S_mo_458084

/-- The model with ordinal-labelled trees satisfies the source axioms and rules
out every parameter-definable global strict total order by an automorphism. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_458084.main) := by
  intro h
  exact no_definable_global_order (h _ memTree chooseTree treeModel)
