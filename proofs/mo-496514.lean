import OMAStatements.S_mo_496514

-- Adapted from the Apache-2.0 open batch PR #187088 by xor2k.

open Filter Function
open scoped Topology ENNReal BigOperators

namespace OMA.Mo496514

open S_mo_496514

noncomputable section

open scoped Classical

-- A finite parent map can be relabeled along an equivalence of its vertex type.
private structure Tree (V : Type) where
  root : V
  parent : V → V
  fixed : parent root = root
  connected : ∀ v, ∃ k : ℕ, (parent^[k]) v = root

private def Tree.Iso {V W : Type} (T : Tree V) (U : Tree W) :=
  {e : V ≃ W // e T.root = U.root ∧ Semiconj e T.parent U.parent}

private def Tree.Iso.symm {V W : Type} {T : Tree V} {U : Tree W} (e : T.Iso U) :
    U.Iso T :=
  ⟨e.1.symm, by simp [← e.2.1], fun w => e.1.injective (by simpa using (e.2.2 (e.1.symm w)).symm)⟩

private def Tree.Iso.trans {V W X : Type} {T : Tree V} {U : Tree W} {B : Tree X}
    (e : T.Iso U) (f : U.Iso B) : T.Iso B :=
  ⟨e.1.trans f.1, by simp [e.2.1, f.2.1], fun v => (congrArg f.1 (e.2.2 v)).trans (f.2.2 (e.1 v))⟩

private def Tree.transport {V W : Type} (T : Tree V) (e : V ≃ W) : Tree W where
  root := e T.root
  parent w := e (T.parent (e.symm w))
  fixed := by simp [T.fixed]
  connected w := by
    have hc : Semiconj e T.parent (fun w => e (T.parent (e.symm w))) := by
      intro v; simp
    obtain ⟨k, hk⟩ := T.connected (e.symm w)
    exact ⟨k, by simpa [hk] using ((hc.iterate_right k) (e.symm w)).symm⟩

private def Tree.transportIso {V W : Type} (T : Tree V) (e : V ≃ W) :
    T.Iso (T.transport e) := ⟨e, rfl, fun v => by simp [Tree.transport]⟩

private def Tree.ofRooted (T : S_mo_496514.RootedTree) : Tree (Fin T.size) :=
  ⟨T.root, T.parent, T.root_parent, T.reaches_root⟩

private def Tree.label {V : Type} [Fintype V] (T : Tree V) : S_mo_496514.RootedTree :=
  let U := T.transport (Fintype.equivFin V)
  ⟨Fintype.card V, U.root, U.parent, U.fixed, U.connected⟩

private def Tree.labelIso {V : Type} [Fintype V] (T : Tree V) :
    T.Iso (Tree.ofRooted T.label) := T.transportIso (Fintype.equivFin V)

private def Tree.shape {V : Type} [Fintype V] (T : Tree V) : Shape :=
  Quot.mk SameShape T.label

private theorem Tree.shape_eq {V W : Type} [Fintype V] [Fintype W]
    {T : Tree V} {U : Tree W} (e : T.Iso U) : T.shape = U.shape := by
  let f := T.labelIso.symm.trans (e.trans U.labelIso)
  exact Quot.sound ⟨f.1, f.2⟩

private theorem sameShape_equivalence : Equivalence SameShape where
  refl T := ⟨Equiv.refl _, rfl, fun _ => rfl⟩
  symm {T U} h := by
    obtain ⟨e, he⟩ := h
    let f := Tree.Iso.symm (T := Tree.ofRooted T) (U := Tree.ofRooted U) ⟨e, he⟩
    exact ⟨f.1, f.2⟩
  trans {T U B} h g := by
    obtain ⟨e, he⟩ := h
    obtain ⟨f, hf⟩ := g
    let i := Tree.Iso.trans (T := Tree.ofRooted T) (U := Tree.ofRooted U)
      (B := Tree.ofRooted B) ⟨e, he⟩ ⟨f, hf⟩
    exact ⟨i.1, i.2⟩

private theorem quot_eq_iff {T U : S_mo_496514.RootedTree} :
    Quot.mk SameShape T = Quot.mk SameShape U ↔ SameShape T U := by
  let s : Setoid S_mo_496514.RootedTree := ⟨SameShape, sameShape_equivalence⟩
  exact @Quotient.eq _ s T U

private theorem Tree.iso_of_shape_eq {V W : Type} [Fintype V] [Fintype W]
    {T : Tree V} {U : Tree W} (h : T.shape = U.shape) : Nonempty (T.Iso U) := by
  obtain ⟨e, he⟩ := quot_eq_iff.mp h
  exact ⟨T.labelIso.trans (Tree.Iso.trans ⟨e, he⟩ U.labelIso.symm)⟩

@[simp] private theorem Tree.ofRooted_shape (T : S_mo_496514.RootedTree) :
    (Tree.ofRooted T).shape = Quot.mk SameShape T :=
  Quot.sound ⟨(Tree.ofRooted T).labelIso.symm.1, (Tree.ofRooted T).labelIso.symm.2⟩

private def Tree.Below {V : Type} (T : Tree V) (u v : V) : Prop :=
  ∃ k : ℕ, (T.parent^[k]) u = v

private theorem Tree.below_refl {V : Type} (T : Tree V) (v : V) : T.Below v v := ⟨0, rfl⟩

private theorem Tree.Below.trans {V : Type} {T : Tree V} {u v w : V}
    (h : T.Below u v) (g : T.Below v w) : T.Below u w := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := g
  exact ⟨j + i, by rw [iterate_add_apply, hi, hj]⟩

private theorem Tree.root_below {V : Type} {T : Tree V} {v : V} :
    T.Below T.root v ↔ v = T.root := by
  constructor
  · rintro ⟨k, hk⟩
    exact hk.symm.trans (iterate_fixed T.fixed k)
  · rintro rfl
    exact T.below_refl _

private theorem Tree.below_parent {V : Type} {T : Tree V} {u v : V}
    (h : T.Below u v) (hne : u ≠ v) : T.Below (T.parent u) v := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero => exact (hne hk).elim
  | succ k => exact ⟨k, by simpa only [iterate_succ_apply] using hk⟩

private theorem Tree.iterate_restrict {V : Type} (T : Tree V) (v : V)
    (u : {u // T.Below u v}) (k : ℕ) (hk : (T.parent^[k]) u.val = v) :
    ∃ j ≤ k, ((fun w : {u // T.Below u v} =>
      if h : w.val = v then w else ⟨T.parent w.val, T.below_parent w.2 h⟩)^[j]) u =
      ⟨v, T.below_refl v⟩ := by
  classical
  induction k generalizing u with
  | zero =>
    exact ⟨0, by omega, Subtype.ext hk⟩
  | succ k ih =>
    by_cases h : u.val = v
    · exact ⟨0, by omega, Subtype.ext h⟩
    · rw [iterate_succ_apply] at hk
      obtain ⟨j, hj, hj'⟩ := ih ⟨T.parent u.val, T.below_parent u.2 h⟩ hk
      exact ⟨j+1, by omega, by simpa only [iterate_succ_apply, dif_neg h] using hj'⟩

private def Tree.subtree {V : Type} (T : Tree V) (v : V) : Tree {u // T.Below u v} where
  root := ⟨v, T.below_refl v⟩
  parent u := if h : u.val = v then u else ⟨T.parent u.val, T.below_parent u.2 h⟩
  fixed := by rw [dif_pos rfl]
  connected u := by
    obtain ⟨k, hk⟩ := u.2
    exact (T.iterate_restrict v u k hk).imp fun _ h => h.2

private theorem Tree.subtree_parent_ne {V : Type} (T : Tree V) (v : V)
    (u : {u // T.Below u v}) (h : u.val ≠ v) :
    ((T.subtree v).parent u).val = T.parent u.val := by
  change (if h : u.val = v then u else ⟨T.parent u.val, T.below_parent u.2 h⟩).val = _
  rw [dif_neg h]

private theorem Tree.Iso.below_iff {V W : Type} {T : Tree V} {U : Tree W}
    (e : T.Iso U) (u v : V) : T.Below u v ↔ U.Below (e.1 u) (e.1 v) := by
  simp only [Tree.Below, ← fun k => e.2.2.iterate_right k u, Equiv.apply_eq_iff_eq]

private def Tree.Iso.subtree {V W : Type} {T : Tree V} {U : Tree W}
    (e : T.Iso U) (v : V) : (T.subtree v).Iso (U.subtree (e.1 v)) := by
  refine ⟨e.1.subtypeEquiv (fun u => e.below_iff u v), rfl, ?_⟩
  intro u
  apply Subtype.ext
  by_cases h : u.val = v
  · simp [Tree.subtree, h]
  · have h' : e.1 u.val ≠ e.1 v := fun eq => h (e.1.injective eq)
    simp only [Tree.subtree, dif_neg h, Equiv.subtypeEquiv_apply, dif_neg h']
    exact e.2.2 u.val

private abbrev Tree.Child {V : Type} (T : Tree V) (v : V) := {u // u ≠ T.root ∧ T.parent u = v}

private def Tree.Iso.child {V W : Type} {T : Tree V} {U : Tree W}
    (e : T.Iso U) (v : V) : T.Child v ≃ U.Child (e.1 v) :=
  e.1.subtypeEquiv (by intro u; simp only [← e.2.1, ← e.2.2 u, Equiv.apply_eq_iff_eq, not_congr (e.1.injective.eq_iff)])

private theorem Tree.child_ancestor {V : Type} {T : Tree V} (u : V) (hu : u ≠ T.root) :
    ∃ c : T.Child T.root, T.Below u c.val := by
  obtain ⟨k, hk⟩ := T.connected u
  induction k generalizing u with
  | zero => exact (hu hk).elim
  | succ k ih =>
    by_cases he : T.parent u = T.root
    · exact ⟨⟨u, hu, he⟩, T.below_refl _⟩
    · obtain ⟨c, j, hj⟩ := ih _ he (by simpa only [iterate_succ_apply] using hk)
      exact ⟨c, j+1, by simpa only [iterate_succ_apply] using hj⟩

private theorem Tree.child_ancestor_unique {V : Type} {T : Tree V} {u : V}
    {a b : T.Child T.root} (ha : T.Below u a.val) (hb : T.Below u b.val) : a = b := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  have aux (a b : T.Child T.root) (i j : ℕ)
      (hi : (T.parent^[i]) u = a.val) (hj : (T.parent^[j]) u = b.val) (hij : i ≤ j) :
      a = b := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    cases d with
    | zero => exact Subtype.ext (hi.symm.trans hj)
    | succ d =>
      exfalso
      apply b.2.1
      rw [Nat.add_comm i, iterate_add_apply, hi, iterate_succ_apply, a.2.2,
        iterate_fixed T.fixed] at hj
      exact hj.symm
  exact (le_total i j).elim (aux a b i j hi hj) (fun h => (aux b a j i hj hi h).symm)

private def Tree.branch {I : Type} {V : I → Type} (T : ∀ i, Tree (V i)) :
    Tree (Option (Σ i, V i)) where
  root := none
  parent
    | none => none
    | some ⟨i, u⟩ => if u = (T i).root then none else some ⟨i, (T i).parent u⟩
  fixed := rfl
  connected x := by
    cases x with
    | none => exact ⟨0, rfl⟩
    | some x =>
      obtain ⟨i,u⟩ := x
      obtain ⟨k,hk⟩ := (T i).connected u
      induction k generalizing u with
      | zero => exact ⟨1, by change (if u = (T i).root then none else _) = none; simp [show u = (T i).root from hk]⟩
      | succ k ih =>
        by_cases h : u = (T i).root
        · exact ⟨1, by change (if u = (T i).root then none else _) = none; simp [h]⟩
        · obtain ⟨j,hj⟩ := ih ((T i).parent u) (by rwa [iterate_succ_apply] at hk)
          exact ⟨j+1, by simpa [iterate_succ_apply, h] using hj⟩

-- Each nonroot vertex lies below exactly one child of the root.
private def Tree.split {V : Type} (T : Tree V) :
    (Tree.branch (fun c : T.Child T.root => T.subtree c.val)).Iso T := by
  let f : Option (Σ c : T.Child T.root, {u // T.Below u c.val}) → V
    | none => T.root
    | some ⟨_,u⟩ => u.val
  have hn (c : T.Child T.root) (u : {u // T.Below u c.val}) : u.val ≠ T.root := by
    intro h
    exact c.2.1 (T.root_below.mp (show T.Below T.root c.val by simpa only [h] using u.2))
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, rfl, ?_⟩
  · intro a b h
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b => exact (hn b.1 b.2 h.symm).elim
    | some a =>
      cases b with
      | none => exact (hn a.1 a.2 h).elim
      | some b =>
        obtain ⟨i,u⟩ := a
        obtain ⟨j,v⟩ := b
        change u.val = v.val at h
        have hij := T.child_ancestor_unique u.2 (show T.Below u.val j.val by rw [h]; exact v.2)
        subst j
        have huv : u = v := Subtype.ext h
        subst v
        rfl
  · intro u
    by_cases h : u = T.root
    · exact ⟨none, h.symm⟩
    · obtain ⟨c,hc⟩ := T.child_ancestor u h
      exact ⟨some ⟨c,⟨u,hc⟩⟩, rfl⟩
  · intro a
    change f ((Tree.branch _).parent a) = T.parent (f a)
    cases a with
    | none => exact T.fixed.symm
    | some a =>
      obtain ⟨c,u⟩ := a
      simp only [Tree.branch]
      by_cases h : u.val = c.val
      · rw [if_pos (Subtype.ext h)]
        exact c.2.2.symm.trans (congrArg T.parent h.symm)
      · rw [if_neg (fun e => h (congrArg Subtype.val e))]
        change (if h : u.val = c.val then u else ⟨T.parent u.val, T.below_parent u.2 h⟩).val = _
        rw [dif_neg h]

private def Tree.branchIso {I J : Type} {V : I → Type} {W : J → Type}
    {T : ∀ i, Tree (V i)} {U : ∀ j, Tree (W j)} (e : I ≃ J) (es : ∀ i, (T i).Iso (U (e i))) :
    (Tree.branch T).Iso (Tree.branch U) := by
  refine ⟨Equiv.optionCongr (Equiv.sigmaCongr e (fun i => (es i).1)), rfl, ?_⟩
  rintro (_ | ⟨i,u⟩)
  · rfl
  · change (Equiv.optionCongr (Equiv.sigmaCongr e (fun i => (es i).1)))
      ((Tree.branch T).parent (some ⟨i,u⟩)) =
      (Tree.branch U).parent (some ⟨e i,(es i).1 u⟩)
    simp only [Tree.branch]
    by_cases h : u = (T i).root
    · simp [h, (es i).2.1]
    · have h' : (es i).1 u ≠ (U (e i)).root := fun eq => h ((es i).1.injective (eq.trans (es i).2.1.symm))
      rw [if_neg h, if_neg h']
      exact congrArg (fun w => some (⟨e i,w⟩ : Sigma W)) ((es i).2.2 u)

private def Tree.branchRootChild {I : Type} {V : I → Type} (T : ∀ i, Tree (V i)) :
    I ≃ (Tree.branch T).Child none := by
  refine Equiv.ofBijective (fun i => ⟨some ⟨i,(T i).root⟩, by simp [Tree.branch]⟩) ⟨?_,?_⟩
  · intro i j h
    exact congrArg Sigma.fst (Option.some.inj (congrArg Subtype.val h))
  · rintro ⟨_ | ⟨i,u⟩, hn, hp⟩
    · exact (hn rfl).elim
    · change (Tree.branch T).parent (some ⟨i,u⟩) = none at hp
      simp only [Tree.branch] at hp
      split at hp
      · rename_i h
        subst u
        exact ⟨i, rfl⟩
      · contradiction

private def Tree.branchChild {I : Type} {V : I → Type} (T : ∀ i, Tree (V i)) (i : I) (u : V i) :
    (T i).Child u ≃ (Tree.branch T).Child (some ⟨i,u⟩) := by
  refine Equiv.ofBijective (fun w => ⟨some ⟨i,w.val⟩, by simp [Tree.branch, w.2.1, w.2.2]⟩) ⟨?_,?_⟩
  · intro a b h
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp
      (Option.some.inj (congrArg Subtype.val h))).2)
  · rintro ⟨_ | ⟨j,w⟩, hn, hp⟩
    · exact (hn rfl).elim
    · change (Tree.branch T).parent (some ⟨j,w⟩) = some ⟨i,u⟩ at hp
      simp only [Tree.branch] at hp
      split at hp
      · contradiction
      · rename_i h
        have hji := Option.some.inj hp
        have he : j = i := congrArg Sigma.fst hji
        subst j
        exact ⟨⟨w,h,eq_of_heq (Sigma.mk.inj_iff.mp hji).2⟩, rfl⟩

private theorem Tree.branch_below_iff {I : Type} {V : I → Type} (T : ∀ i, Tree (V i))
    (i : I) (v : V i) (x : Option (Σ i, V i)) :
    (Tree.branch T).Below x (some ⟨i,v⟩) ↔ ∃ u, x = some ⟨i,u⟩ ∧ (T i).Below u v := by
  constructor
  · rintro ⟨k,hk⟩
    induction k generalizing x with
    | zero => exact ⟨v,hk,(T i).below_refl v⟩
    | succ k ih =>
      rw [iterate_succ_apply] at hk
      obtain ⟨u,hu,huv⟩ := ih _ hk
      cases x with
      | none => contradiction
      | some b =>
        obtain ⟨j,w⟩ := b
        simp only [Tree.branch] at hu
        split at hu
        · contradiction
        · have he := Option.some.inj hu
          have hji : j = i := congrArg Sigma.fst he
          subst j
          have hw := eq_of_heq (Sigma.mk.inj_iff.mp he).2
          exact ⟨w, rfl, (show (T i).Below w ((T i).parent w) from ⟨1,rfl⟩).trans (show (T i).Below ((T i).parent w) v by rwa [hw])⟩
  · rintro ⟨u,rfl,k,hk⟩
    induction k generalizing u with
    | zero => exact ⟨0, congrArg (fun a => some (⟨i,a⟩ : Sigma V)) (show u = v from hk)⟩
    | succ k ih =>
      by_cases h : u = (T i).root
      · have hv := (T i).root_below.mp (show (T i).Below (T i).root v by rw [← h]; exact ⟨k+1,hk⟩)
        exact ⟨0, congrArg (fun a => some (⟨i,a⟩ : Sigma V)) (h.trans hv.symm)⟩
      · rw [iterate_succ_apply] at hk
        obtain ⟨j,hj⟩ := ih ((T i).parent u) hk
        exact ⟨j+1, by rw [iterate_succ_apply]; simpa [Tree.branch,h] using hj⟩

private def Tree.branchSubtree {I : Type} {V : I → Type} (T : ∀ i, Tree (V i)) (i : I) (v : V i) :
    ((T i).subtree v).Iso ((Tree.branch T).subtree (some ⟨i,v⟩)) := by
  let f : {u // (T i).Below u v} → {x // (Tree.branch T).Below x (some ⟨i,v⟩)} :=
    fun u => ⟨some ⟨i,u.val⟩, (Tree.branch_below_iff T i v _).mpr ⟨u.val,rfl,u.2⟩⟩
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩, rfl, ?_⟩
  · intro a b h
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp
      (Option.some.inj (congrArg Subtype.val h))).2)
  · intro x
    obtain ⟨u,hu,hv⟩ := (Tree.branch_below_iff T i v _).mp x.2
    exact ⟨⟨u,hv⟩, Subtype.ext hu.symm⟩
  · intro u
    change f (((T i).subtree v).parent u) = ((Tree.branch T).subtree _).parent (f u)
    apply Subtype.ext
    by_cases h : u.val = v
    · simp [Tree.subtree, f, h]
    · have hh : u.val ≠ (T i).root := by
        intro hr
        exact h (hr.trans ((T i).root_below.mp (show (T i).Below (T i).root v by simpa only [hr] using u.2)).symm)
      have hs : some (⟨i,u.val⟩ : Sigma V) ≠ some ⟨i,v⟩ :=
        fun e => h (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj e)).2)
      simp [Tree.subtree, f, h, hh, hs, Tree.branch]

private def Tree.rootSubtree {V : Type} (T : Tree V) : (T.subtree T.root).Iso T := by
  refine ⟨⟨Subtype.val, fun u => ⟨u,T.connected u⟩, fun _ => rfl, fun _ => rfl⟩, rfl, ?_⟩
  intro u
  change ((T.subtree T.root).parent u).val = T.parent u.val
  by_cases h : u.val = T.root
  · simp [Tree.subtree, h, T.fixed]
  · simp [Tree.subtree, h]

private def Tree.degree {V : Type} (T : Tree V) (v : V) : ℕ := Nat.card (T.Child v)

private def Tree.valid {V : Type} (T : Tree V) : Prop := ∀ v, T.degree v ≠ 1

private def Tree.leaves {V : Type} (T : Tree V) : ℕ := Nat.card {v // T.degree v = 0}

private theorem Tree.Iso.degree {V W : Type} {T : Tree V} {U : Tree W}
    (e : T.Iso U) (v : V) : T.degree v = U.degree (e.1 v) := Nat.card_congr (e.child v)

private theorem Tree.Iso.valid {V W : Type} {T : Tree V} {U : Tree W}
    (e : T.Iso U) : T.valid ↔ U.valid := by
  constructor
  · intro h w
    obtain ⟨v,rfl⟩ := e.1.surjective w
    exact e.degree v ▸ h v
  · intro h v
    exact (e.degree v).symm ▸ h (e.1 v)

private theorem Tree.Iso.leaves {V W : Type} {T : Tree V} {U : Tree W}
    (e : T.Iso U) : T.leaves = U.leaves :=
  Nat.card_congr (e.1.subtypeEquiv fun v => by rw [e.degree v])

private theorem Tree.branch_valid {I : Type} {V : I → Type} (T : ∀ i, Tree (V i)) :
    (Tree.branch T).valid ↔ Nat.card I ≠ 1 ∧ ∀ i, (T i).valid := by
  have hr : (Tree.branch T).degree none = Nat.card I :=
    Nat.card_congr (Tree.branchRootChild T).symm
  have hv (i : I) (v : V i) : (Tree.branch T).degree (some ⟨i,v⟩) = (T i).degree v :=
    Nat.card_congr (Tree.branchChild T i v).symm
  constructor
  · intro h
    exact ⟨hr ▸ h none, fun i v => hv i v ▸ h (some ⟨i,v⟩)⟩
  · rintro ⟨h,hh⟩ (_ | ⟨i,v⟩)
    · exact hr.symm ▸ h
    · exact (hv i v).symm ▸ hh i v

private theorem Tree.branch_leaves {I : Type} [Fintype I] {V : I → Type} [∀ i, Fintype (V i)]
    (T : ∀ i, Tree (V i)) :
    (Tree.branch T).leaves = (if Nat.card I = 0 then 1 else 0) + ∑ i, (T i).leaves := by
  have hr : (Tree.branch T).degree none = Nat.card I :=
    Nat.card_congr (Tree.branchRootChild T).symm
  have hv (i : I) (v : V i) : (Tree.branch T).degree (some ⟨i,v⟩) = (T i).degree v :=
    Nat.card_congr (Tree.branchChild T i v).symm
  let R := Tree.branch T
  let e : {a // R.degree a = 0} ≃
      PLift (Nat.card I = 0) ⊕ Σ i, {v // (T i).degree v = 0} :=
    { toFun := fun ⟨x,h⟩ => match x with
        | none => Sum.inl ⟨hr.symm.trans h⟩
        | some ⟨i,v⟩ => Sum.inr ⟨i,⟨v,(hv i v).symm.trans h⟩⟩
      invFun := fun x => match x with
        | Sum.inl h => ⟨none,hr.trans h.down⟩
        | Sum.inr ⟨i,v⟩ => ⟨some ⟨i,v.val⟩,(hv i v.val).trans v.2⟩
      left_inv := by rintro ⟨_ | ⟨i,v⟩,h⟩ <;> rfl
      right_inv := by rintro (h | ⟨i,v⟩) <;> rfl }
  rw [Tree.leaves, Nat.card_congr e, Nat.card_sum, Nat.card_sigma]
  congr 1
  split_ifs with h
  · let : Unique (PLift (Nat.card I = 0)) := ⟨⟨⟨h⟩⟩, fun _ => Subsingleton.elim _ _⟩
    exact Nat.card_unique
  · let : IsEmpty (PLift (Nat.card I = 0)) := ⟨fun a => h a.down⟩
    exact Nat.card_eq_zero.mpr (.inl inferInstance)

private def Tree.fringe {V : Type} [Fintype V] (T : Tree V) (k : Shape) : Prop :=
  ∃ v, (T.subtree v).shape = k

private theorem Tree.Iso.fringe {V W : Type} [Fintype V] [Fintype W]
    {T : Tree V} {U : Tree W} (e : T.Iso U) (k : Shape) : T.fringe k ↔ U.fringe k := by
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨e.1 v, (Tree.shape_eq (e.subtree v)).symm.trans hv⟩
  · rintro ⟨w,hw⟩
    obtain ⟨v,rfl⟩ := e.1.surjective w
    exact ⟨v, (Tree.shape_eq (e.subtree v)).trans hw⟩

private theorem hasFringe_iff (T K : S_mo_496514.RootedTree) :
    HasFringe T K ↔ (Tree.ofRooted T).fringe (Quot.mk SameShape K) := by
  let U := Tree.ofRooted T
  let B := Tree.ofRooted K
  change HasFringe T K ↔ U.fringe _
  rw [← Tree.ofRooted_shape K]
  constructor
  · rintro ⟨v,e,hr,hp⟩
    have hr' : e K.root = (U.subtree v).root := Subtype.ext hr
    refine ⟨v, (Tree.shape_eq (T := B) (U := U.subtree v) ⟨e,hr',?_⟩).symm⟩
    intro w
    by_cases h : w = K.root
    · subst w
      change e (K.parent K.root) = (U.subtree v).parent (e K.root)
      rw [K.root_parent, hr']
      exact (U.subtree v).fixed.symm
    · apply Subtype.ext
      have hh : (e w).val ≠ v := fun eq => h (e.injective ((Subtype.ext eq).trans hr'.symm))
      change (e (K.parent w)).val = ((U.subtree v).parent (e w)).val
      exact (hp w h).trans (U.subtree_parent_ne v (e w) hh).symm
  · rintro ⟨v,hv⟩
    obtain ⟨e⟩ := Tree.iso_of_shape_eq hv.symm
    refine ⟨v,e.1,congrArg Subtype.val e.2.1,?_⟩
    intro w hw
    have hn : (e.1 w).val ≠ v := fun he => hw (e.1.injective ((Subtype.ext he).trans e.2.1.symm))
    have he := congrArg Subtype.val (e.2.2 w)
    change (e.1 (K.parent w)).val = ((U.subtree v).parent (e.1 w)).val at he
    exact he.trans (U.subtree_parent_ne v (e.1 w) hn)

private theorem Tree.branch_fringe {I : Type} [Fintype I] {V : I → Type} [∀ i, Fintype (V i)]
    (T : ∀ i, Tree (V i)) (k : Shape) :
    (Tree.branch T).fringe k ↔ (Tree.branch T).shape = k ∨ ∃ i, (T i).fringe k := by
  constructor
  · rintro ⟨_ | ⟨i,v⟩,h⟩
    · exact .inl ((Tree.shape_eq ((Tree.branch T).rootSubtree)).symm.trans h)
    · exact .inr ⟨i,v,(Tree.shape_eq (Tree.branchSubtree T i v)).trans h⟩
  · rintro (h | ⟨i,v,h⟩)
    · exact ⟨none,(Tree.shape_eq ((Tree.branch T).rootSubtree)).trans h⟩
    · exact ⟨some ⟨i,v⟩,(Tree.shape_eq (Tree.branchSubtree T i v)).symm.trans h⟩

private def family {I A : Type} [Fintype I] (f : I → A) : Multiset A :=
  Finset.univ.val.map f

private theorem family_congr {I J A : Type} [Fintype I] [Fintype J] {f : I → A} {g : J → A}
    (e : I ≃ J) (h : ∀ i, f i = g (e i)) : family f = family g := by
  unfold family
  rw [show f = g ∘ e from funext h, ← Multiset.map_map, Multiset.map_univ_val_equiv]

private theorem family_count {I A : Type} [Fintype I] (f : I → A) (a : A) :
    (family f).count a = Fintype.card {i // f i = a} := by
  rw [family, Multiset.count_map, Fintype.card_subtype]
  simp only [Finset.card, Finset.filter_val, eq_comm (a := a)]

private def familyEquiv {I J A : Type} [Fintype I] [Fintype J] {f : I → A} {g : J → A}
    (h : family f = family g) : I ≃ J :=
  Equiv.ofFiberEquiv fun a => Fintype.equivOfCardEq (by rw [← family_count, ← family_count, h])

private theorem familyEquiv_apply {I J A : Type} [Fintype I] [Fintype J] {f : I → A} {g : J → A}
    (h : family f = family g) (i : I) : g (familyEquiv h i) = f i :=
  Equiv.ofFiberEquiv_map _ _

private def Tree.forest {V : Type} [Fintype V] (T : Tree V) : Multiset Shape :=
  @family (T.Child T.root) Shape (Fintype.ofFinite _) fun c => (T.subtree c.val).shape

private theorem Tree.Iso.forest {V W : Type} [Fintype V] [Fintype W]
    {T : Tree V} {U : Tree W} (e : T.Iso U) : T.forest = U.forest := by
  let f : T.Child T.root ≃ U.Child U.root :=
    e.1.subtypeEquiv (by intro u; simp only [← e.2.1, ← e.2.2 u, Equiv.apply_eq_iff_eq,
      not_congr (e.1.injective.eq_iff)])
  exact @family_congr _ _ _ (Fintype.ofFinite _) (Fintype.ofFinite _) _ _ f
    fun c => Tree.shape_eq (e.subtree c.val)

private theorem Tree.forest_injective {V W : Type} [Fintype V] [Fintype W]
    {T : Tree V} {U : Tree W} (h : T.forest = U.forest) : T.shape = U.shape := by
  let e := @familyEquiv _ _ _ (Fintype.ofFinite _) (Fintype.ofFinite _) _ _ h
  let es (c : T.Child T.root) := Classical.choice (Tree.iso_of_shape_eq
    ((@familyEquiv_apply _ _ _ (Fintype.ofFinite _) (Fintype.ofFinite _) _ _ h c).symm))
  exact Tree.shape_eq (T.split.symm.trans ((Tree.branchIso e es).trans U.split))

private theorem Tree.branch_forest {I : Type} [Fintype I] {V : I → Type} [∀ i, Fintype (V i)]
    (T : ∀ i, Tree (V i)) : (Tree.branch T).forest = family fun i => (T i).shape := by
  symm
  refine @family_congr _ _ _ _ (Fintype.ofFinite _) _ _ (Tree.branchRootChild T) fun i => ?_
  exact Tree.shape_eq (((T i).rootSubtree).symm.trans (Tree.branchSubtree T i (T i).root))

private theorem Tree.edge_sum {V : Type} [Fintype V] (T : Tree V) :
    (∑ v, T.degree v) + 1 = Fintype.card V := by
  let e : (Σ v, T.Child v) ≃ {w // w ≠ T.root} :=
    { toFun := fun ⟨_,w⟩ => ⟨w.val,w.2.1⟩
      invFun := fun w => ⟨T.parent w.val,⟨w.val,w.2,rfl⟩⟩
      left_inv := by rintro ⟨v,w,hn,rfl⟩; rfl
      right_inv := fun _ => rfl }
  have h := Nat.card_congr e
  rw [Nat.card_sigma] at h
  have hh : Nat.card {w // w ≠ T.root} + 1 = Fintype.card V := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have : Nonempty V := ⟨T.root⟩
    have := Fintype.card_pos (α := V)
    omega
  exact h ▸ hh

private theorem Tree.leaves_pos {V : Type} [Fintype V] (T : Tree V) : 0 < T.leaves := by
  by_contra! h
  have hne v : T.degree v ≠ 0 := by
    intro he
    have : Nonempty {v // T.degree v = 0} := ⟨v,he⟩
    exact (not_lt_of_ge h) Nat.card_pos
  have hs : Fintype.card V ≤ ∑ v, T.degree v := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (f := fun _ : V => 1)
      (g := T.degree) (fun v _ => Nat.one_le_iff_ne_zero.mpr (hne v))
  have := T.edge_sum
  omega

private theorem Tree.size_le {V : Type} [Fintype V] (T : Tree V) (h : T.valid) :
    Fintype.card V + 1 ≤ 2 * T.leaves := by
  have H := T.edge_sum
  have hc : Fintype.card {v // T.degree v ≠ 0} = Fintype.card V - T.leaves := by
    rw [Fintype.card_subtype_compl]
    simp [Tree.leaves, Nat.card_eq_fintype_card]
  have hsum : 2 * Fintype.card {v // T.degree v ≠ 0} ≤ ∑ v, T.degree v := by
    rw [Fintype.card_subtype]
    have h₁ : ∑ _v ∈ Finset.univ.filter (fun v => T.degree v ≠ 0), 2 ≤
        ∑ v ∈ Finset.univ.filter (fun v => T.degree v ≠ 0), T.degree v := by
      apply Finset.sum_le_sum
      intro v hv
      have hh := (Finset.mem_filter.mp hv).2
      have := h v
      omega
    have h₂ : (∑ v ∈ Finset.univ.filter (fun v => T.degree v ≠ 0), T.degree v) ≤
        ∑ v, T.degree v := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    simpa [Nat.mul_comm] using h₁.trans h₂
  omega

private def model (s : Shape) : Tree (Fin s.out.size) := Tree.ofRooted s.out

@[simp] private theorem model_shape (s : Shape) : (model s).shape = s :=
  (Tree.ofRooted_shape _).trans (Quot.out_eq s)

private def valid (s : Shape) : Prop := (model s).valid

private def weight (s : Shape) : ℕ := (model s).leaves

private def fringe (s k : Shape) : Prop := (model s).fringe k

private def forest (s : Shape) : Multiset Shape := (model s).forest

private theorem Tree.iso_model {V : Type} [Fintype V] (T : Tree V) :
    Nonempty ((model T.shape).Iso T) := Tree.iso_of_shape_eq (model_shape T.shape)

@[simp] private theorem Tree.valid_shape {V : Type} [Fintype V] (T : Tree V) :
    Mo496514.valid T.shape ↔ T.valid := by
  obtain ⟨e⟩ := T.iso_model
  exact e.valid

@[simp] private theorem Tree.weight_shape {V : Type} [Fintype V] (T : Tree V) :
    weight T.shape = T.leaves := by
  obtain ⟨e⟩ := T.iso_model
  exact e.leaves

@[simp] private theorem Tree.fringe_shape {V : Type} [Fintype V] (T : Tree V) (k : Shape) :
    Mo496514.fringe T.shape k ↔ T.fringe k := by
  obtain ⟨e⟩ := T.iso_model
  exact e.fringe k

@[simp] private theorem Tree.forest_shape {V : Type} [Fintype V] (T : Tree V) :
    Mo496514.forest T.shape = T.forest := by
  obtain ⟨e⟩ := T.iso_model
  exact e.forest

private theorem forest_injective : Injective forest := by
  intro s t h
  simpa only [model_shape] using Tree.forest_injective h

private theorem allShapes_eq (n : ℕ) :
    allShapes n = {s | valid s ∧ weight s = n} := by
  ext s
  constructor
  · rintro ⟨T,hT,rfl⟩
    rw [← Tree.ofRooted_shape T]
    exact ⟨(Tree.valid_shape (Tree.ofRooted T)).mpr hT.1,(Tree.weight_shape (Tree.ofRooted T)).trans hT.2⟩
  · intro hs
    exact ⟨s.out, hs, Quot.out_eq s⟩

private theorem contains_eq (n : ℕ) (K : S_mo_496514.RootedTree) :
    shapesContaining n K = {s | valid s ∧ weight s = n ∧ fringe s (Quot.mk SameShape K)} := by
  ext s
  constructor
  · rintro ⟨T,hT,rfl,hK⟩
    have hs := (Set.ext_iff.mp (allShapes_eq n) (Quot.mk SameShape T)).mp
      ⟨T,hT,rfl⟩
    refine ⟨hs.1,hs.2,?_⟩
    rw [← Tree.ofRooted_shape T, Tree.fringe_shape]
    exact (hasFringe_iff _ _).mp hK
  · rintro ⟨hv,hw,hf⟩
    exact ⟨s.out, ⟨hv,hw⟩, Quot.out_eq s, (hasFringe_iff s.out K).mpr hf⟩

private abbrev Good := {s : Shape // valid s}

private def wt (a : Good) : ℕ := weight a.val

private theorem wt_pos (a : Good) : 0 < wt a := (model a.val).leaves_pos

private def treeData (T : S_mo_496514.RootedTree) : Σ n : ℕ, Fin n × (Fin n → Fin n) :=
  ⟨T.size, T.root, T.parent⟩

private theorem sameShape_of_data {T U : S_mo_496514.RootedTree} (h : treeData T = treeData U) : SameShape T U := by
  obtain ⟨n,r,p,hr,hp⟩ := T
  obtain ⟨m,s,q,hs,hq⟩ := U
  have he : n = m := congrArg Sigma.fst h
  subst m
  have hv : (r,p) = (s,q) := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hv
  exact ⟨Equiv.refl _,rfl,fun _ => rfl⟩

private instance (n : ℕ) : Finite {a : Good // wt a ≤ n} := by
  let f (a : {a : Good // wt a ≤ n}) :
      Σ d : Fin (2*n+1), Fin d.val × (Fin d.val → Fin d.val) :=
    let T := a.val.val.out
    ⟨⟨T.size, by
      have h := (model a.val.val).size_le a.val.2
      rw [Fintype.card_fin] at h
      have h' := a.2
      change (model a.val.val).leaves ≤ n at h'
      change a.val.val.out.size < 2*n+1
      omega⟩,T.root,T.parent⟩
  refine Finite.of_injective f ?_
  rintro ⟨⟨s,hs⟩,hss⟩ ⟨⟨t,ht⟩,htt⟩ h
  have he : treeData s.out = treeData t.out := congrArg
    (fun x => (⟨x.1.val, x.2⟩ : Σ d : ℕ, Fin d × (Fin d → Fin d))) h
  exact Subtype.ext (Subtype.ext ((Quot.out_eq s).symm.trans
    ((Quot.sound (sameShape_of_data he)).trans (Quot.out_eq t))))

private def fwt (F : Multiset Good) : ℕ := (F.map wt).sum

private def join (F : Multiset Good) (h : F.card ≠ 1) : Good :=
  let T := Tree.branch (fun i : F => model (i : Good).val)
  ⟨T.shape, T.valid_shape.mpr ((Tree.branch_valid _).mpr
    ⟨by simpa only [Nat.card_eq_fintype_card, Multiset.card_coe] using h,
      fun i => (i : Good).2⟩)⟩

private theorem join_forest (F : Multiset Good) (h : F.card ≠ 1) :
    forest (join F h).val = F.map Subtype.val := by
  simp [join, Tree.branch_forest, family]

private theorem join_injective {F G : Multiset Good} {hF : F.card ≠ 1} {hG : G.card ≠ 1}
    (h : join F hF = join G hG) : F = G := by
  have he := congrArg (fun a : Good => forest a.val) h
  simpa only [join_forest, Multiset.map_eq_map Subtype.val_injective] using he

private theorem join_wt (F : Multiset Good) (h : F.card ≠ 1) :
    wt (join F h) = (if F = 0 then 1 else 0) + fwt F := by
  simp only [wt, join, Tree.weight_shape, Tree.branch_leaves, Nat.card_eq_fintype_card,
    Multiset.card_coe, Multiset.card_eq_zero]
  congr 1
  change (∑ i : F, wt (i : Good)) = (F.map wt).sum
  rw [Finset.sum_eq_multiset_sum, Multiset.map_univ]

private theorem join_fringe (F : Multiset Good) (h : F.card ≠ 1) (k : Good) :
    fringe (join F h).val k.val ↔ join F h = k ∨ ∃ a ∈ F, fringe a.val k.val := by
  simp only [join, Tree.fringe_shape, Tree.branch_fringe]
  constructor
  · rintro (he | ⟨i,hi⟩)
    · exact .inl (Subtype.ext he)
    · exact .inr ⟨(i : Good), Multiset.coe_mem, hi⟩
  · rintro (he | ⟨a,ha,hh⟩)
    · exact .inl (congrArg Subtype.val he)
    · exact .inr ⟨F.mkToType a ⟨0,Multiset.count_pos.mpr ha⟩,hh⟩

private theorem join_surjective (a : Good) : ∃ (F : Multiset Good) (h : F.card ≠ 1), join F h = a := by
  let T := model a.val
  let U (c : T.Child T.root) := T.subtree c.val
  have H := (Tree.branch_valid U).mp (T.split.valid.mpr a.2)
  let F : Multiset Good := @family (T.Child T.root) Good (Fintype.ofFinite _) fun c => ⟨(U c).shape, (Tree.valid_shape _).mpr (H.2 c)⟩
  have hF : F.card ≠ 1 := by
    simpa only [F, family, Multiset.card_map, ← Finset.card_def, Finset.card_univ, ← Nat.card_eq_fintype_card] using H.1
  refine ⟨F,hF,Subtype.ext (forest_injective ?_)⟩
  rw [join_forest]
  unfold F family
  rw [Multiset.map_map]
  rfl

private def leaf : Good := join 0 (by simp)

@[simp] private theorem wt_leaf : wt leaf = 1 := by
  calc
    wt leaf = (if (0 : Multiset Good) = 0 then 1 else 0) + fwt 0 := join_wt 0 (by simp)
    _ = 1 := by simp [fwt]

private theorem exists_wt (n : ℕ) (hn : 0 < n) : ∃ a : Good, wt a = n := by
  by_cases he : n = 1
  · exact ⟨leaf, by simp [he]⟩
  · let F : Multiset Good := Multiset.replicate n leaf
    have hF : F.card ≠ 1 := by simpa [F] using he
    have h₀ : F ≠ 0 := by
      intro h
      have hc := congrArg Multiset.card h
      simp [F] at hc
      omega
    exact ⟨join F hF, by simp [join_wt, h₀, fwt, F]⟩

-- The weight of a tree is its leaf count, and forest weights add over components.
private def mass {A : Type} (w : A → ℕ) (x : ℝ≥0∞) (p : A → Prop) : ℝ≥0∞ :=
  ∑' a : Subtype p, x ^ w a.val

private theorem mass_le {A B : Type} {w : A → ℕ} {v : B → ℕ} {x : ℝ≥0∞}
    {p : A → Prop} {q : B → Prop} (f : Subtype p → Subtype q) (hf : Injective f)
    (hw : ∀ a, w a.val = v (f a).val) : mass w x p ≤ mass v x q := by
  simpa only [mass, hw] using ENNReal.tsum_comp_le_tsum_of_injective hf
    (fun b : Subtype q => x ^ v b.val)

private theorem mass_mono {A : Type} {w : A → ℕ} {x : ℝ≥0∞} {p q : A → Prop}
    (h : ∀ a, p a → q a) : mass w x p ≤ mass w x q :=
  mass_le (fun a => ⟨a.val,h a.val a.2⟩) (fun _ _ h => Subtype.ext (congrArg (fun z : Subtype q => z.val) h))
    (fun _ => rfl)

private theorem mass_part {A : Type} (w : A → ℕ) (x : ℝ≥0∞) (p q : A → Prop) :
    mass w x p = mass w x (fun a => p a ∧ q a) + mass w x (fun a => p a ∧ ¬q a) := by
  let e : Subtype p ≃ {a // p a ∧ q a} ⊕ {a // p a ∧ ¬q a} :=
    { toFun := fun a => if h : q a.val then .inl ⟨a.val,a.2,h⟩ else .inr ⟨a.val,a.2,h⟩
      invFun := fun a => a.elim (fun b => ⟨b.val,b.2.1⟩) (fun b => ⟨b.val,b.2.1⟩)
      left_inv := fun a => by by_cases h : q a.val <;> simp [h]
      right_inv := by rintro (a | a) <;> simp [a.2.2] }
  have h := e.symm.tsum_eq (fun a : Subtype p => x ^ w a.val)
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable] at h
  exact h.symm

private theorem mass_prod {A B : Type} (w : A → ℕ) (v : B → ℕ) (x : ℝ≥0∞)
    (p : A → Prop) (q : B → Prop) :
    mass (fun a : A × B => w a.1 + v a.2) x (fun a => p a.1 ∧ q a.2) =
      mass w x p * mass v x q := by
  let e : {a : A × B // p a.1 ∧ q a.2} ≃ Subtype p × Subtype q :=
    { toFun := fun a => (⟨a.val.1,a.2.1⟩,⟨a.val.2,a.2.2⟩)
      invFun := fun a => ⟨(a.1.val,a.2.val),a.1.2,a.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold mass
  rw [← e.symm.tsum_eq, ENNReal.tsum_prod']
  simp only [e, Equiv.coe_fn_symm_mk, pow_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

private theorem mass_false {A : Type} (w : A → ℕ) (x : ℝ≥0∞) (p : A → Prop)
    (h : ∀ a, ¬p a) : mass w x p = 0 := by
  have : IsEmpty (Subtype p) := ⟨fun a => h a.val a.2⟩
  exact tsum_empty

private theorem mass_single {A : Type} (w : A → ℕ) (x : ℝ≥0∞) (p : A → Prop)
    (a : A) (ha : p a) (h : ∀ b, p b → b = a) : mass w x p = x ^ w a := by
  rw [mass, tsum_eq_single (⟨a,ha⟩ : Subtype p)]
  exact fun b hne => (hne (Subtype.ext (h b.val b.2))).elim

private theorem mass_eq_of_iff {A : Type} (w : A → ℕ) (x : ℝ≥0∞) (p q : A → Prop)
    (h : ∀ a, p a ↔ q a) : mass w x p = mass w x q :=
  congrArg (mass w x) (funext fun a => propext (h a))

private theorem mass_level (p : Good → Prop) (x : ℝ≥0∞) (n : ℕ) :
    mass wt x (fun a => p a ∧ wt a = n) =
      (Nat.card {a : Good // p a ∧ wt a = n} : ℝ≥0∞) * x ^ n := by
  have : Finite {a : Good // p a ∧ wt a = n} :=
    Finite.of_injective (fun a : {a : Good // p a ∧ wt a = n} =>
      (⟨a.val,a.2.2.le⟩ : {a : Good // wt a ≤ n}))
      (fun _ _ h => Subtype.ext (congrArg (fun z : {a : Good // wt a ≤ n} => z.val) h))
  let := Fintype.ofFinite {a : Good // p a ∧ wt a = n}
  unfold mass
  rw [tsum_fintype]
  simp [Nat.card_eq_fintype_card, fun a : {a : Good // p a ∧ wt a = n} => a.2.2]

private theorem tsum_pow_sum_fin {A : Type} (w : A → ℕ) (x : ℝ≥0∞) (n : ℕ) :
    (∑' f : Fin n → A, x ^ (∑ i, w (f i))) = (∑' a : A, x ^ w a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => A)).tsum_eq, ENNReal.tsum_prod', pow_succ']
    simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      pow_add, ENNReal.tsum_mul_left, ih, ENNReal.tsum_mul_right]

private def supported {A : Type} (p : A → Prop) (F : Multiset A) : Prop :=
  ∀ a ∈ F, p a

private theorem fwt_add (F G : Multiset Good) : fwt (F + G) = fwt F + fwt G := by
  simp [fwt]

@[simp] private theorem fwt_cons (a : Good) (F : Multiset Good) :
    fwt (a ::ₘ F) = wt a + fwt F := by simp [fwt]

private theorem fwt_pos (F : Multiset Good) (h : F ≠ 0) : 0 < fwt F := by
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero h
  obtain ⟨G,rfl⟩ := Multiset.exists_cons_of_mem ha
  have := wt_pos a
  simp only [fwt_cons]
  omega

private theorem wt_le_fwt {a : Good} {F : Multiset Good} (h : a ∈ F) : wt a ≤ fwt F :=
  Multiset.le_sum_of_mem (Multiset.mem_map.mpr ⟨a,h,rfl⟩)

private theorem fwt_ge_card (F : Multiset Good) : F.card ≤ fwt F := by
  induction F using Multiset.induction with
  | empty => simp [fwt]
  | cons a F ih =>
    simp only [Multiset.card_cons, fwt_cons]
    have := wt_pos a
    omega

private def forests (x : ℝ≥0∞) (p : Good → Prop) (k : ℕ) :=
  mass fwt x (fun F => supported p F ∧ k ≤ F.card)

private theorem forests_le (x : ℝ≥0∞) (p : Good → Prop) (k : ℕ) :
    forests x p k ≤ (mass wt x p)^k * (1 - mass wt x p)⁻¹ := by
  let A := Subtype p
  let g (l : Σ n : ℕ, Fin (n + k) → A) : {F : Multiset Good // supported p F ∧ k ≤ F.card} :=
    ⟨(List.ofFn fun i => (l.2 i).val : List Good), by
      constructor
      · intro a ha
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
        exact (l.2 i).2
      · simp⟩
  have hg : Surjective g := by
    intro F
    obtain ⟨l,hl⟩ := Quot.exists_rep F.val
    have hlen : k ≤ l.length := by simpa [← hl] using F.2.2
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hlen
    let f : Fin (n+k) → A := fun i =>
      let j : Fin l.length := i.cast (by omega)
      ⟨l.get j, F.2.1 _ (hl ▸ List.get_mem l j)⟩
    refine ⟨⟨n,f⟩, Subtype.ext ?_⟩
    change ((List.ofFn (fun i => (f i).val) : List Good) : Multiset Good) = F.val
    rw [← hl]
    congr 1
    have h : n+k = l.length := by omega
    unfold f
    exact (List.ofFn_congr h.symm l.get).symm.trans (List.ofFn_get _)
  have hs := ENNReal.tsum_le_tsum_comp_of_surjective hg
    (fun a : {F : Multiset Good // supported p F ∧ k ≤ F.card} => x ^ fwt a.val)
  refine hs.trans_eq ?_
  change (∑' l, x ^ fwt (g l).val) = _
  rw [ENNReal.tsum_sigma']
  have he (n : ℕ) (f : Fin (n+k) → A) :
      fwt (g ⟨n,f⟩).val = ∑ i, wt (f i).val := by
    simp [g, fwt, List.map_ofFn, List.sum_ofFn]
  calc
    _ = ∑' n : ℕ, (mass wt x p) ^ (n+k) := by
      apply tsum_congr
      intro n
      refine (tsum_congr fun f => congrArg (fun e : ℕ => x ^ e) (he n f)).trans ?_
      exact tsum_pow_sum_fin (fun a : A => wt a.val) x (n+k)
    _ = _ := by
      simp only [pow_add, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
      exact mul_comm _ _

private theorem mass_one_forest (x : ℝ≥0∞) (p : Good → Prop) :
    mass fwt x (fun F => supported p F ∧ F.card = 1) = mass wt x p := by
  let e : Subtype p ≃ {F : Multiset Good // supported p F ∧ F.card = 1} :=
    Equiv.ofBijective (fun a : Subtype p => ⟨{a.val}, by simpa [supported] using a.2, by simp⟩) (by
      constructor
      · intro a b h
        exact Subtype.ext (Multiset.singleton_inj.mp (congrArg (fun z : {F : Multiset Good // supported p F ∧ F.card = 1} => z.val) h))
      · intro F
        obtain ⟨a,ha⟩ := Multiset.card_eq_one.mp F.2.2
        refine ⟨⟨a,F.2.1 a (ha ▸ Multiset.mem_singleton_self a)⟩,Subtype.ext ha.symm⟩)
  unfold mass
  rw [← e.tsum_eq]
  apply tsum_congr
  intro a
  change x ^ fwt ({a.val} : Multiset Good) = x ^ wt a.val
  simp [fwt]

private theorem forests_zero (x : ℝ≥0∞) (p : Good → Prop) :
    forests x p 0 = 1 + forests x p 1 := by
  rw [forests, mass_part fwt x _ (· = 0)]
  congr 1
  · rw [mass_single _ _ _ 0 (by simp [supported]) (fun _ h => h.2)]
    simp [fwt]
  · apply mass_eq_of_iff
    intro F
    simp [Nat.one_le_iff_ne_zero, Multiset.card_eq_zero]

private def branches (a : Good) : Multiset Good := Classical.choose (join_surjective a)

private theorem branches_card (a : Good) : (branches a).card ≠ 1 :=
  Classical.choose (Classical.choose_spec (join_surjective a))

private theorem join_branches (a : Good) : join (branches a) (branches_card a) = a :=
  Classical.choose_spec (Classical.choose_spec (join_surjective a))

private theorem branches_join (F : Multiset Good) (h : F.card ≠ 1) :
    branches (join F h) = F := join_injective (join_branches (join F h))

private theorem branches_injective : Injective branches := by
  intro a b h
  have ha := join_branches a
  have hb := join_branches b
  rw [← ha, ← hb]
  congr 1

private theorem branches_leaf (a : Good) : branches a = 0 ↔ a = leaf := by
  rw [← branches_join 0 (by simp)]
  exact branches_injective.eq_iff

private theorem branches_nonleaf (a : Good) (h : a ≠ leaf) :
    2 ≤ (branches a).card ∧ wt a = fwt (branches a) := by
  have h₀ : branches a ≠ 0 := (branches_leaf a).not.mpr h
  have hc : (branches a).card ≠ 0 := Multiset.card_eq_zero.not.mpr h₀
  have hc' := branches_card a
  refine ⟨by omega,?_⟩
  have := join_wt (branches a) hc'
  rwa [join_branches, if_neg h₀, zero_add] at this

private theorem branch_wt_lt {a b : Good} (h : b ∈ branches a) : wt b < wt a := by
  have ha : a ≠ leaf := by
    intro he
    have := (branches_leaf a).mpr he
    simp [this] at h
  obtain ⟨hc,hw⟩ := branches_nonleaf a ha
  have h₀ : (branches a).erase b ≠ 0 := by
    intro he
    have hh := Multiset.cons_erase h
    rw [he] at hh
    have := congrArg Multiset.card hh
    simp at this
    omega
  rw [hw, ← Multiset.cons_erase h, fwt_cons]
  have := fwt_pos _ h₀
  omega

private theorem branch_mass_le (x : ℝ≥0∞) (p : Good → Prop) (q : Multiset Good → Prop)
    (h : ∀ a, p a → a ≠ leaf → q (branches a)) :
    mass wt x (fun a => p a ∧ a ≠ leaf) ≤ mass fwt x q :=
  mass_le (fun a => ⟨branches a.val,h a.val a.2.1 a.2.2⟩)
    (fun _ _ h => Subtype.ext (branches_injective (congrArg Subtype.val h)))
    (fun a => (branches_nonleaf a.val a.2.2).2)

private theorem mass_wt_covers (x c : ℝ≥0∞) (p : Good → Prop)
    (h : ∀ n : ℕ, mass wt x (fun a => p a ∧ wt a ≤ n) ≤ c) :
    mass wt x p ≤ c := by
  rw [mass, ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  let f (a : s) : {a : Good // p a ∧ wt a ≤ s.sup (fun a => wt a.val)} :=
    ⟨a.val.val,a.val.2,Finset.le_sup (f := fun a => wt a.val) a.2⟩
  have hf : Injective f := by
    rintro ⟨⟨a,_⟩,_⟩ ⟨⟨b,_⟩,_⟩ he
    exact Subtype.ext (Subtype.ext (congrArg (fun z : {a : Good // p a ∧ wt a ≤ s.sup (fun a => wt a.val)} => z.val) he))
  calc
    _ = ∑' a : s, x ^ wt a.val.val := (s.tsum_subtype (fun a => x ^ wt a.val)).symm
    _ ≤ _ := (ENNReal.tsum_comp_le_tsum_of_injective hf
      (fun a : {a : Good // p a ∧ wt a ≤ s.sup (fun a => wt a.val)} => x ^ wt a.val)).trans (h _)

private theorem numeric_bounds :
    (2 : ℝ≥0∞)⁻¹ + 4⁻¹ ≤ 1 ∧
    (8 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ ^ 2 * 2 ≤ 4⁻¹ ∧
    (4 : ℝ≥0∞)⁻¹ * 2 ≤ 1 ∧
    (1 : ℝ≥0∞) < 3 * 4⁻¹ + (3 * 4⁻¹ : ℝ≥0∞)^2 ∧
    (3 : ℝ≥0∞) * 4⁻¹ < 1 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals first
    | refine (ENNReal.toReal_le_toReal ?_ ?_).mp ?_
    | refine (ENNReal.toReal_lt_toReal ?_ ?_).mp ?_
  all_goals first
    | finiteness
    | simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_inv, ENNReal.toReal_one, ENNReal.toReal_ofNat]
      norm_num

private theorem small_tree_mass :
    mass wt (8⁻¹ : ℝ≥0∞) (fun _ => True) ≤ 4⁻¹ := by
  apply mass_wt_covers
  intro n
  induction n with
  | zero =>
    rw [mass_false _ _ _ (fun a h => (Nat.not_lt_zero _)
      (lt_of_lt_of_le (wt_pos a) h.2))]
    exact zero_le
  | succ n ih =>
    let x : ℝ≥0∞ := 8⁻¹
    change mass wt x (fun a => True ∧ wt a ≤ n+1) ≤ 4⁻¹
    rw [mass_part wt x _ (· = leaf)]
    have hl : mass wt x (fun a => (True ∧ wt a ≤ n+1) ∧ a = leaf) = x := by
      rw [mass_single _ _ _ leaf (by simp) (fun _ h => h.2), wt_leaf, pow_one]
    rw [hl]
    have hb := branch_mass_le x (fun a => True ∧ wt a ≤ n+1)
      (fun F => supported (fun a => True ∧ wt a ≤ n) F ∧ 2 ≤ F.card)
      (fun a ha h => ⟨fun b hb => ⟨trivial,by have := branch_wt_lt hb; omega⟩,
        (branches_nonleaf a h).1⟩)
    have hmass := (forests_le x (fun a => True ∧ wt a ≤ n) 2)
    have hi : (1 - mass wt x (fun a => True ∧ wt a ≤ n))⁻¹ ≤ 2 := by
      apply (ENNReal.inv_le_iff_inv_le).2
      exact ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top (by simp) ih)
        ((add_le_add (le_refl ((2 : ℝ≥0∞)⁻¹)) ih).trans numeric_bounds.1)
    refine (add_le_add (le_refl x) (hb.trans (hmass.trans (mul_le_mul' (pow_le_pow_left' ih 2) hi)))).trans ?_
    change (8 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ ^ 2 * 2 ≤ 4⁻¹
    exact numeric_bounds.2.1

private def criticalSet : Set ℝ≥0∞ := {x | forests x (fun _ => True) 1 ≤ 1}

private theorem criticalSet_closed : IsClosed criticalSet := by
  have he : criticalSet =
      ⋂ s : Finset {F : Multiset Good // supported (fun _ => True) F ∧ 1 ≤ F.card},
        {x | (∑ F ∈ s, x ^ fwt F.val) ≤ 1} := by
    ext x
    simp [criticalSet, forests, mass, ENNReal.tsum_eq_iSup_sum, iSup_le_iff]
  rw [he]
  apply isClosed_iInter
  intro s
  exact isClosed_le (continuous_finsetSum _ (fun F _ => ENNReal.continuous_pow _)) continuous_const

private theorem small_mem_criticalSet : (8⁻¹ : ℝ≥0∞) ∈ criticalSet := by
  have hs := small_tree_mass
  have h := forests_le (8⁻¹ : ℝ≥0∞) (fun _ => True) 1
  have hi : (1 - mass wt (8⁻¹ : ℝ≥0∞) (fun _ => True))⁻¹ ≤ 2 := by
    apply (ENNReal.inv_le_iff_inv_le).2
    exact ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top (by simp) hs)
      ((add_le_add (le_refl ((2 : ℝ≥0∞)⁻¹)) hs).trans numeric_bounds.1)
  exact h.trans ((mul_le_mul' (by simpa only [pow_one] using hs) hi).trans numeric_bounds.2.2.1)

private theorem criticalSet_le {x : ℝ≥0∞} (hx : x ∈ criticalSet) : x ≤ 3 * 4⁻¹ := by
  let P (F : Multiset Good) := supported (fun _ => True) F ∧ 1 ≤ F.card
  let a : Subtype P := ⟨{leaf},by simp [P, supported]⟩
  let b : Subtype P := ⟨leaf ::ₘ {leaf},by simp [P, supported]⟩
  have hab : a ≠ b := by
    intro he
    have hc := congrArg (fun F : Subtype P => F.val.card) he
    simp [a,b] at hc
  have h := ENNReal.sum_le_tsum (f := fun F : Subtype P => x ^ fwt F.val) {a,b}
  have hh : x + x^2 ≤ 1 := by
    refine le_trans ?_ (h.trans hx)
    simp [a,b,hab, fwt]
  by_contra! hlt
  have h₁ : (3 * 4⁻¹ : ℝ≥0∞) + (3 * 4⁻¹ : ℝ≥0∞)^2 ≤ x+x^2 :=
    add_le_add hlt.le (pow_le_pow_left' hlt.le _)
  have h₂ : (1 : ℝ≥0∞) < 3 * 4⁻¹ + (3 * 4⁻¹ : ℝ≥0∞)^2 := numeric_bounds.2.2.2.1
  exact (not_lt_of_ge hh) (h₂.trans_le h₁)

private def critical : ℝ≥0∞ := sSup criticalSet

private theorem critical_mem : critical ∈ criticalSet :=
  criticalSet_closed.sSup_mem ⟨_,small_mem_criticalSet⟩

private theorem critical_pos : 0 < critical :=
  (show 0 < (8⁻¹ : ℝ≥0∞) by simp).trans_le (le_sSup small_mem_criticalSet)

private theorem critical_lt_one : critical < 1 :=
  (criticalSet_le critical_mem).trans_lt numeric_bounds.2.2.2.2

private theorem all_mass_critical : mass wt critical (fun _ => True) ≤ 1 := by
  rw [← mass_one_forest]
  exact (mass_mono (fun _ h => ⟨h.1,h.2.ge⟩)).trans critical_mem

private theorem finite_forest_mass (x : ℝ≥0∞) (hx : x < 1) (p : Good → Prop)
    [Finite (Subtype p)] : forests x p 0 < ∞ := by
  let A := Subtype p
  let := Fintype.ofFinite A
  let e := Fintype.equivFin A
  let lift (F : {F : Multiset Good // supported p F ∧ 0 ≤ F.card}) : Multiset A :=
    F.val.pmap (fun a h => (⟨a,h⟩ : A)) F.2.1
  have hl (F) : (lift F).map Subtype.val = F.val := by
    have hm := Multiset.map_pmap (fun a : A => a.val)
      (fun (a : Good) (h : p a) => (⟨a,h⟩ : A)) F.val F.2.1
    exact hm.trans ((Multiset.pmap_eq_map p id F.val F.2.1).trans (Multiset.map_id _))
  let f (F : {F : Multiset Good // supported p F ∧ 0 ≤ F.card}) :
      Fin (Fintype.card A) → ℕ := fun i => (lift F).count (e.symm i)
  have hf : Injective f := by
    intro F G h
    have hh : lift F = lift G := by
      ext a
      simpa [f] using congrFun h (e a)
    exact Subtype.ext ((hl F).symm.trans ((congrArg (Multiset.map Subtype.val) hh).trans (hl G)))
  have hc F : (∑ i, f F i) = F.val.card := by
    rw [← hl F, Multiset.card_map]
    unfold f
    rw [Fintype.sum_equiv e.symm _ (fun a => (lift F).count a) (fun _ => rfl)]
    exact Multiset.sum_count_eq_card (fun _ _ => Finset.mem_univ _)
  have h₀ (F : {F : Multiset Good // supported p F ∧ 0 ≤ F.card}) :
      x ^ fwt F.val ≤ x ^ (∑ i, f F i) := by
    rw [hc]
    exact pow_le_pow_right_of_le_one' hx.le (fwt_ge_card _)
  have h₁ : forests x p 0 ≤ ∑' g : Fin (Fintype.card A) → ℕ, x ^ (∑ i, g i) :=
    (ENNReal.tsum_le_tsum h₀).trans (ENNReal.tsum_comp_le_tsum_of_injective hf _)
  exact h₁.trans_lt ((tsum_pow_sum_fin (fun n : ℕ => n) x (Fintype.card A)).trans_lt
    (ENNReal.pow_lt_top (tsum_geometric_lt_top.mpr hx)))

private theorem continuousAt_mass {A : Type} (w : A → ℕ) (p : A → Prop)
    {r b : ℝ} (hr : 0 < r) (hrb : r < b) (hb : mass w (ENNReal.ofReal b) p < ∞) :
    ContinuousAt (fun x : ℝ => mass w (ENNReal.ofReal x) p) r := by
  have hb₀ : 0 ≤ b := (hr.trans hrb).le
  have hsum : Summable (fun a : Subtype p => b ^ w a.val) := by
    have hs := NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top hb.ne)
    change Summable (fun a : Subtype p => (ENNReal.ofReal b ^ w a.val).toReal) at hs
    simpa only [← ENNReal.ofReal_pow hb₀, ENNReal.toReal_ofReal (pow_nonneg hb₀ _)] using hs
  have hh : ContinuousOn (fun x : ℝ => ∑' a : Subtype p, x ^ w a.val) (Set.Ioo 0 b) := by
    apply continuousOn_tsum (fun _ => (continuous_id.pow _).continuousOn) hsum
    intro a x hx
    change ‖x ^ w a.val‖ ≤ b ^ w a.val
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx.1.le _)]
    exact pow_le_pow_left₀ hx.1.le hx.2.le _
  have he : ContinuousOn (fun x : ℝ => mass w (ENNReal.ofReal x) p) (Set.Ioo 0 b) := by
    refine (ENNReal.continuous_ofReal.comp_continuousOn hh).congr ?_
    intro x hx
    have hs : Summable (fun a : Subtype p => x ^ w a.val) :=
      hsum.of_nonneg_of_le (fun _ => pow_nonneg hx.1.le _) (fun _ => pow_le_pow_left₀ hx.1.le hx.2.le _)
    change mass w (ENNReal.ofReal x) p = ENNReal.ofReal (∑' a : Subtype p, x ^ w a.val)
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => pow_nonneg hx.1.le _) hs]
    simp [mass, ENNReal.ofReal_pow hx.1.le]
  exact he.continuousAt (isOpen_Ioo.mem_nhds ⟨hr,hrb⟩)

private def avoids (k a : Good) : Prop := ¬ fringe a.val k.val

private theorem k_not_avoids (k : Good) : ¬ avoids k k := by
  intro hk
  apply hk
  exact ⟨(model k.val).root,
    (Tree.shape_eq (model k.val).rootSubtree).trans (model_shape k.val)⟩

private theorem avoids_branch {k a b : Good} (ha : avoids k a) (hb : b ∈ branches a) :
    avoids k b := by
  intro h
  apply ha
  rw [← join_branches a]
  exact (join_fringe _ _ _).mpr (.inr ⟨b,hb,h⟩)

private theorem avoiding_gap (k : Good) :
    forests critical (avoids k) 1 + critical ^ wt k ≤ 1 := by
  let P (F : Multiset Good) := supported (fun _ => True) F ∧ 1 ≤ F.card
  have h := critical_mem
  change mass fwt critical P ≤ 1 at h
  rw [mass_part fwt critical P (supported (avoids k))] at h
  have h₁ : forests critical (avoids k) 1 ≤
      mass fwt critical (fun F => P F ∧ supported (avoids k) F) :=
    mass_mono (fun _ h => ⟨⟨fun _ _ => trivial,h.2⟩,h.1⟩)
  have h₂ : critical ^ wt k ≤ mass fwt critical (fun F => P F ∧ ¬ supported (avoids k) F) := by
    let a : {F : Multiset Good // P F ∧ ¬supported (avoids k) F} :=
      ⟨{k},⟨by simp [P,supported],fun h => k_not_avoids k (h k (by simp))⟩⟩
    simpa [mass,a,fwt] using ENNReal.le_tsum (f := fun F : {F : Multiset Good //
      P F ∧ ¬supported (avoids k) F} => critical ^ fwt F.val) a
  exact (add_le_add h₁ h₂).trans h

private theorem tail_small (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ mass wt critical (fun a => N < wt a) < ε := by
  have hsum : (∑' a : Good, critical ^ wt a) ≠ ∞ := by
    have h : (∑' a : Good, critical ^ wt a) ≤ 1 := by
      let e : Good ≃ {a : Good // True} :=
        ⟨fun a => ⟨a,trivial⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
      exact ((e.tsum_eq (fun a : {a : Good // True} => critical ^ wt a.val)).le).trans all_mass_critical
    exact ne_top_of_le_ne_top (by simp) h
  have ht := ENNReal.tendsto_tsum_compl_atTop_zero hsum
  obtain ⟨s,hs⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 ε hε)
  let N := max 1 (s.sup wt)
  refine ⟨N,le_max_left _ _,lt_of_le_of_lt ?_ (hs s le_rfl)⟩
  exact mass_mono (fun a ha hmem => not_lt_of_ge
    ((Finset.le_sup (f := wt) hmem).trans (le_max_right 1 _)) ha)

private def smallForest (p : Good → Prop) (N : ℕ) (F : Multiset Good) : Prop :=
  supported (fun a => p a ∧ wt a ≤ N) F

private def baseForest (p : Good → Prop) (N : ℕ) (F : Multiset Good) : Prop :=
  smallForest p N F ∧ 2 ≤ F.card ∧ N < fwt F

private theorem base_le_tail (p : Good → Prop) (N : ℕ) (x : ℝ≥0∞) :
    mass fwt x (baseForest p N) ≤ mass wt x (fun a => N < wt a) := by
  have hcard (F : Subtype (baseForest p N)) : F.val.card ≠ 1 := by have := F.2.2.1; omega
  have hwt (F : Subtype (baseForest p N)) : wt (join F.val (hcard F)) = fwt F.val := by
    have hz : F.val ≠ 0 := by
      intro h
      have hh := F.2.2.1
      simp [h] at hh
    simp [join_wt, hz]
  exact mass_le (fun F => ⟨join F.val (hcard F), (hwt F).symm ▸ F.2.2.2⟩)
    (fun F G h => Subtype.ext (join_injective (hF := hcard F) (hG := hcard G)
      (congrArg (fun a : {a : Good // N < wt a} => a.val) h)))
    (fun F => (hwt F).symm)

-- Split a forest according to whether it has zero, one, or at least two large components.
private theorem large_forest_le (x : ℝ≥0∞) (p : Good → Prop) (N n : ℕ) :
    mass fwt x (fun F => supported (fun a => p a ∧ wt a ≤ n) F ∧
        2 ≤ F.card ∧ N < fwt F) ≤
      mass fwt x (baseForest p N) +
      (forests x (fun a => p a ∧ wt a ≤ N) 1 *
        mass wt x (fun a => (p a ∧ N < wt a) ∧ wt a ≤ n) +
      forests x (fun a => p a ∧ wt a ≤ N) 0 *
        forests x (fun a => (p a ∧ N < wt a) ∧ wt a ≤ n) 2) := by
  let Q (F : Multiset Good) := supported (fun a => p a ∧ wt a ≤ n) F ∧ 2 ≤ F.card ∧ N < fwt F
  let A (F : Multiset Good) := F.filter (fun a => wt a ≤ N)
  let B (F : Multiset Good) := F.filter (fun a => ¬ wt a ≤ N)
  have hab (F) : A F + B F = F := Multiset.filter_add_not _ _
  have ha (F) (hF : Q F) : smallForest p N (A F) := by
    intro a ha
    obtain ⟨hm,hw⟩ := Multiset.mem_filter.mp ha
    exact ⟨(hF.1 a hm).1,hw⟩
  have hb (F) (hF : Q F) : supported (fun a => (p a ∧ N < wt a) ∧ wt a ≤ n) (B F) := by
    intro a ha
    obtain ⟨hm,hw⟩ := Multiset.mem_filter.mp ha
    exact ⟨⟨(hF.1 a hm).1, Nat.lt_of_not_ge hw⟩,(hF.1 a hm).2⟩
  have hcards (F) : (A F).card + (B F).card = F.card := by rw [← Multiset.card_add,hab]
  change mass fwt x Q ≤ _
  rw [mass_part fwt x Q (fun F => B F = 0),
    mass_part fwt x (fun F => Q F ∧ B F ≠ 0) (fun F => (B F).card = 1)]
  refine add_le_add (mass_mono ?_) (add_le_add ?_ ?_)
  · intro F hF
    have he : A F = F := by simpa [hF.2] using hab F
    exact ⟨he ▸ ha F hF.1,hF.1.2⟩
  · rw [← mass_one_forest x (fun a => (p a ∧ N < wt a) ∧ wt a ≤ n), forests, ← mass_prod]
    refine mass_le (fun F => ⟨(A F.val,B F.val),⟨⟨ha _ F.2.1.1,?_⟩,
      ⟨hb _ F.2.1.1,F.2.2⟩⟩⟩) ?_ ?_
    · have h := hcards F.val
      have h₂ : 2 ≤ F.val.card := F.2.1.1.2.1
      have h₁ : (B F.val).card = 1 := F.2.2
      change 1 ≤ (A F.val).card
      omega
    · intro F G h
      have he := congrArg (fun z => z.val.1 + z.val.2) h
      exact Subtype.ext ((hab F.val).symm.trans (he.trans (hab G.val)))
    · intro F
      rw [← fwt_add, hab]
  · rw [forests, forests, ← mass_prod]
    refine mass_le (fun F => ⟨(A F.val,B F.val),⟨⟨ha _ F.2.1.1,Nat.zero_le _⟩,
      ⟨hb _ F.2.1.1,?_⟩⟩⟩) ?_ ?_
    · have h₀ := Multiset.card_eq_zero.not.mpr F.2.1.2
      have h₁ : (B F.val).card ≠ 1 := F.2.2
      change 2 ≤ (B F.val).card
      omega
    · intro F G h
      have he := congrArg (fun z => z.val.1 + z.val.2) h
      exact Subtype.ext ((hab F.val).symm.trans (he.trans (hab G.val)))
    · intro F
      rw [← fwt_add, hab]

private theorem inverse_gap_le_two {b : ℝ≥0∞} (hb : b ≤ 2⁻¹) : (1 - b)⁻¹ ≤ 2 := by
  apply ENNReal.inv_le_iff_inv_le.mpr
  rw [← ENNReal.one_sub_inv_two]
  exact tsub_le_tsub_left hb _

-- The missing singleton forest gives a strict bound on the contribution of one large child.
private theorem avoiding_mass_bounded (k : Good) :
    ∃ x : ℝ≥0∞, critical < x ∧ x < 1 ∧ mass wt x (avoids k) < ∞ := by
  let g := critical ^ wt k
  let d : ℝ≥0∞ := g * 16⁻¹
  let c : ℝ≥0∞ := 4 * d
  have hg : 0 < g := ENNReal.pow_pos critical_pos _
  have hg₁ : g ≤ 1 := by simpa [g] using pow_le_pow_left' critical_lt_one.le (wt k)
  have hd : 0 < d := ENNReal.mul_pos_iff.mpr ⟨hg,by simp⟩
  have hc : 0 < c := ENNReal.mul_pos_iff.mpr ⟨by simp,hd⟩
  have hd' : d ≤ 2⁻¹ := by
    have hl : (16 : ℝ≥0∞)⁻¹ ≤ 2⁻¹ := ENNReal.inv_le_inv.mpr (by norm_num)
    exact (mul_le_mul' hg₁ hl).trans_eq (one_mul _)
  have hcg : 2*c < g := by
    have hgf : g ≠ ∞ := ne_top_of_le_ne_top (by simp) hg₁
    have hf : 2*c ≠ ∞ := by dsimp [c,d]; finiteness
    apply (ENNReal.toReal_lt_toReal hf hgf).mp
    have hgp := ENNReal.toReal_pos hg.ne' hgf
    simp only [c,d, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_inv]
    linarith
  obtain ⟨N,hN,ht⟩ := tail_small (d*c) (ENNReal.mul_pos_iff.mpr ⟨hd,hc⟩)
  let p := avoids k
  let small (a : Good) := p a ∧ wt a ≤ N
  let C (x : ℝ≥0∞) := forests x small 1
  let P (x : ℝ≥0∞) := mass fwt x (baseForest p N)
  have hC : C critical + g ≤ 1 := by
    exact (add_le_add (mass_mono (fun _ h => ⟨fun a ha => (h.1 a ha).1,h.2⟩)) le_rfl).trans
      (avoiding_gap k)
  have hCs : C critical + 2*c < 1 := by
    have hCf : C critical ≠ ∞ := ne_top_of_le_ne_top (by simp)
      ((le_self_add : C critical ≤ C critical + g).trans hC)
    exact (ENNReal.add_lt_add_left hCf hcg).trans_le hC
  have hPs : P critical < d*c := (base_le_tail p N critical).trans_lt ht
  have hsmall : Finite (Subtype small) := Finite.of_injective
    (fun a : Subtype small => (⟨a.val,a.2.2⟩ : {a : Good // wt a ≤ N}))
    (fun _ _ h => Subtype.ext (congrArg (fun z : {a : Good // wt a ≤ N} => z.val) h))
  have hrTop : critical ≠ ∞ := critical_lt_one.ne_top
  let r := critical.toReal
  have hr : 0 < r := ENNReal.toReal_pos critical_pos.ne' hrTop
  have hr₁ : r < 1 := by simpa [r] using (ENNReal.toReal_lt_toReal hrTop (by simp)).mpr critical_lt_one
  obtain ⟨b,hrb,hb⟩ := exists_between hr₁
  have hfinite := finite_forest_mass (ENNReal.ofReal b) (ENNReal.ofReal_lt_one.mpr hb) small
  have hCa : ContinuousAt (fun x : ℝ => C (ENNReal.ofReal x)) r :=
    continuousAt_mass fwt _ hr hrb ((mass_mono (fun _ h => ⟨h.1,Nat.zero_le _⟩)).trans_lt hfinite)
  have hPa : ContinuousAt (fun x : ℝ => P (ENNReal.ofReal x)) r :=
    continuousAt_mass fwt _ hr hrb ((mass_mono (fun _ h => ⟨h.1,Nat.zero_le _⟩)).trans_lt hfinite)
  have hir : ENNReal.ofReal r = critical := ENNReal.ofReal_toReal hrTop
  have hev₁ : ∀ᶠ x : ℝ in 𝓝 r, C (ENNReal.ofReal x) + 2*c < 1 := by
    refine (hCa.add (continuousAt_const (y := 2*c))).eventually_lt continuousAt_const ?_
    change C (ENNReal.ofReal r) + 2*c < 1
    rwa [hir]
  have hev₂ : ∀ᶠ x : ℝ in 𝓝 r, P (ENNReal.ofReal x) < d*c :=
    hPa.eventually_lt continuousAt_const (by simpa only [hir])
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp (hev₁.and hev₂)
  obtain ⟨t,hrt,ht'⟩ := exists_between (lt_min (by linarith : r < r+ε) hr₁)
  have hte : dist t r < ε := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hrt)]
    have := (lt_min_iff.mp ht').1
    linarith
  let x := ENNReal.ofReal t
  have hx : critical < x := by
    rw [← hir]
    exact (ENNReal.ofReal_lt_ofReal_iff (hr.trans hrt)).mpr hrt
  have hx₁ : x < 1 := ENNReal.ofReal_lt_one.mpr (lt_min_iff.mp ht').2
  obtain ⟨hCx,hPx⟩ := he hte
  change C x + 2*c < 1 at hCx
  change P x < d*c at hPx
  have hC₁ : C x ≤ 1 := (le_self_add : C x ≤ C x + 2*c).trans hCx.le
  have hS : forests x small 0 ≤ 2 := by
    rw [forests_zero]
    simpa [C, one_add_one_eq_two] using add_le_add (le_refl (1 : ℝ≥0∞)) hC₁
  have hl : mass wt x (fun a => p a ∧ N < wt a) ≤ d := by
    apply mass_wt_covers
    intro n
    induction n with
    | zero =>
      rw [mass_false _ _ _ (by intro a h; have := h.1.2; have := h.2; omega)]
      exact zero_le
    | succ n ih =>
      let Q (a : Good) := (p a ∧ N < wt a) ∧ wt a ≤ n+1
      have hLeaf (a : Good) (ha : Q a) : a ≠ leaf := by
        intro he
        have h := ha.1.2
        rw [he,wt_leaf] at h
        omega
      change mass wt x Q ≤ d
      have h₁ := branch_mass_le x Q
        (fun F => supported (fun a => p a ∧ wt a ≤ n) F ∧ 2 ≤ F.card ∧ N < fwt F)
        (fun a ha hn => ⟨fun b hb => ⟨avoids_branch ha.1.1 hb,
          by have := branch_wt_lt hb; have := ha.2; omega⟩,
          (branches_nonleaf a hn).1,(branches_nonleaf a hn).2 ▸ ha.1.2⟩)
      have h₂ : mass wt x Q ≤ _ :=
        (mass_mono (fun a ha => ⟨ha,hLeaf a ha⟩)).trans h₁
      have hi := inverse_gap_le_two (ih.trans hd')
      have hthree : forests x (fun a => (p a ∧ N < wt a) ∧ wt a ≤ n) 2 ≤ d^2 * 2 :=
        (forests_le _ _ _).trans (mul_le_mul' (pow_le_pow_left' ih 2) hi)
      calc
        _ ≤ _ := h₂.trans (large_forest_le x p N n)
        _ ≤ d*c + (C x * d + 2*(d^2 * 2)) :=
          add_le_add hPx.le (add_le_add (mul_le_mul' le_rfl ih) (mul_le_mul' hS hthree))
        _ = (C x + 2*c)*d := by dsimp [c]; ring
        _ ≤ d := by simpa using mul_le_mul' hCx.le (le_refl d)
  have hsmallFinite : mass wt x small < ∞ := by
    rw [← mass_one_forest]
    exact (mass_mono (fun _ h => ⟨h.1,Nat.zero_le _⟩)).trans_lt (finite_forest_mass x hx₁ small)
  refine ⟨x,hx,hx₁,?_⟩
  rw [mass_part wt x p (fun a => wt a ≤ N)]
  refine ENNReal.add_lt_top.mpr ⟨hsmallFinite,?_⟩
  simpa only [not_le] using hl.trans_lt (hd'.trans_lt (by finiteness))

private abbrev Context := {F : Multiset Good // supported (fun _ => True) F ∧ 1 ≤ F.card}

private def levelMass (x : ℝ≥0∞) (n : ℕ) := mass wt x (fun a => wt a = n)

-- A large child and its complementary forest are recovered by filtering at the size cutoff.
private theorem levelMass_join (x : ℝ≥0∞) (s : Finset Context) (N n : ℕ)
    (hs : ∀ F ∈ s, fwt F.val ≤ N) (hn : 2*N < n) :
    (∑ F ∈ s, x ^ fwt F.val * levelMass x (n - fwt F.val)) ≤ levelMass x n := by
  let D := Σ F : s, {a : Good // wt a = n - fwt F.val.val}
  have hw (z : D) : N < wt z.2.val := by
    have := hs z.1.val z.1.2
    have h := z.2.2
    omega
  have hc (z : D) : (z.2.val ::ₘ z.1.val.val).card ≠ 1 := by
    have := z.1.val.2.2
    simp only [Multiset.card_cons]
    omega
  let inj (z : D) : {a : Good // wt a = n} :=
    ⟨join (z.2.val ::ₘ z.1.val.val) (hc z), by
      have h := z.2.2
      have hh := hs z.1.val z.1.2
      rw [join_wt, if_neg (Multiset.cons_ne_zero),zero_add,fwt_cons]
      omega⟩
  have hfilter (z : D) :
      (z.2.val ::ₘ z.1.val.val).filter (fun a => N < wt a) = {z.2.val} := by
    rw [Multiset.filter_cons_of_pos (p := fun a : Good => N < wt a) _ (hw z)]
    have he : z.1.val.val.filter (fun a => N < wt a) = 0 := by
      apply Multiset.filter_eq_nil.mpr
      intro a ha
      exact not_lt_of_ge ((wt_le_fwt ha).trans (hs z.1.val z.1.2))
    rw [he]
    rfl
  have hinj : Injective inj := by
    intro z z' h
    have hj : join (z.2.val ::ₘ z.1.val.val) (hc z) =
        join (z'.2.val ::ₘ z'.1.val.val) (hc z') :=
      congrArg (fun a : {a : Good // wt a = n} => a.val) h
    have hF := join_injective hj
    have hf := congrArg (Multiset.filter fun a => N < wt a) hF
    rw [hfilter,hfilter] at hf
    have ha := Multiset.singleton_inj.mp hf
    have hh : z.1.val.val = z'.1.val.val := by
      rw [ha] at hF
      exact Multiset.cons_inj_right _ |>.mp hF
    have h₁ : z.1 = z'.1 := Subtype.ext (Subtype.ext hh)
    cases z with
    | mk F a =>
      cases z' with
      | mk G b =>
        change F = G at h₁
        subst G
        exact congrArg (Sigma.mk F) (Subtype.ext ha)
  have HI := ENNReal.tsum_comp_le_tsum_of_injective hinj
    (fun a : {a : Good // wt a = n} => x ^ wt a.val)
  refine le_trans ?_ HI
  change _ ≤ ∑' z : D, x ^ wt (inj z).val
  rw [ENNReal.tsum_sigma']
  have he (F : s) (a : {a : Good // wt a = n - fwt F.val.val}) :
      wt (inj ⟨F,a⟩).val = fwt F.val.val + wt a.val := by
    change wt (join (a.val ::ₘ F.val.val) (hc ⟨F,a⟩)) = _
    rw [join_wt,if_neg Multiset.cons_ne_zero,zero_add,fwt_cons,Nat.add_comm]
  simp_rw [he, pow_add, ENNReal.tsum_mul_left]
  exact (s.tsum_subtype (fun F => x ^ fwt F.val * levelMass x (n - fwt F.val))).symm.le

private theorem all_mass_lower {x : ℝ≥0∞} (hx : critical < x) (hx₁ : x < 1) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧ ∃ N : ℕ, ∀ n > N, c ≤ levelMass x n := by
  have hx₀ : 0 < x := critical_pos.trans hx
  have htotal : 1 < forests x (fun _ => True) 1 := by
    by_contra! h
    exact (not_le_of_gt hx) (le_sSup (show x ∈ criticalSet from h))
  change 1 < ∑' F : Context, x ^ fwt F.val at htotal
  rw [ENNReal.tsum_eq_iSup_sum, lt_iSup_iff] at htotal
  obtain ⟨s,hs⟩ := htotal
  let N := max 1 (s.sup fun F => fwt F.val)
  let c := x^(2*N)
  have hN (F : Context) (hF : F ∈ s) : fwt F.val ≤ N :=
    (Finset.le_sup (f := fun F => fwt F.val) hF).trans (le_max_right 1 _)
  have hF (F : Context) : 0 < fwt F.val := by
    apply fwt_pos
    intro he
    have hh := F.2.2
    simp [he] at hh
  refine ⟨c,ENNReal.pow_pos hx₀ _,(ENNReal.pow_lt_top (hx₁.trans_le le_top)).ne,N,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h : n ≤ 2*N
    · obtain ⟨a,ha⟩ := exists_wt n ((Nat.zero_le _).trans_lt hn)
      have h₁ : x^n ≤ levelMass x n := by
        simpa [levelMass,mass,ha] using ENNReal.le_tsum
          (f := fun a : {a : Good // wt a = n} => x ^ wt a.val) ⟨a,ha⟩
      exact (pow_le_pow_right_of_le_one' hx₁.le h).trans h₁
    · have hstep := levelMass_join x s N n hN (Nat.lt_of_not_ge h)
      have hlo : (∑ F ∈ s, x ^ fwt F.val) * c ≤
          ∑ F ∈ s, x ^ fwt F.val * levelMass x (n - fwt F.val) := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro F hmem
        apply mul_le_mul' le_rfl
        have hwt := hN F hmem
        have hpos := hF F
        exact ih (n - fwt F.val) (by omega) (by omega)
      exact (show c ≤ (∑ F ∈ s, x ^ fwt F.val) * c from
        by simpa using mul_le_mul' hs.le (le_refl c)).trans (hlo.trans hstep)

private def count (p : Good → Prop) (n : ℕ) : ℕ :=
  Nat.card {a : Good // p a ∧ wt a = n}

private theorem ncard_level (p : Shape → Prop) (n : ℕ) :
    {s | valid s ∧ weight s = n ∧ p s}.ncard = count (fun a => p a.val) n := by
  apply Nat.card_congr
  exact
    { toFun := fun s => ⟨⟨s.val,s.2.1⟩,s.2.2.2,s.2.2.1⟩
      invFun := fun a => ⟨a.val.val,a.val.2,a.2.2,a.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem mass_count (p : Good → Prop) (x : ℝ≥0∞) (n : ℕ) :
    mass wt x (fun a => p a ∧ wt a = n) = (count p n : ℝ≥0∞) * x^n :=
  mass_level p x n

private theorem count_split (p : Good → Prop) (n : ℕ) :
    (count (fun _ => True) n : ℝ) = (count p n : ℝ) + (count (fun a => ¬p a) n : ℝ) := by
  have he := mass_part wt 1 (fun a => True ∧ wt a = n) p
  have h₁ := mass_eq_of_iff wt 1 (fun a => (True ∧ wt a = n) ∧ p a)
    (fun a => p a ∧ wt a = n) (by intro a; tauto)
  have h₂ := mass_eq_of_iff wt 1 (fun a => (True ∧ wt a = n) ∧ ¬p a)
    (fun a => ¬p a ∧ wt a = n) (by intro a; tauto)
  rw [h₁,h₂,mass_count,mass_count,mass_count] at he
  simp only [one_pow, mul_one] at he
  have h := congrArg ENNReal.toReal he
  simpa [ENNReal.toReal_add (by simp : (count p n : ℝ≥0∞) ≠ ∞)
    (by simp : (count (fun a => ¬p a) n : ℝ≥0∞) ≠ ∞)] using h

private theorem avoid_ratio_zero (k : Good) :
    Tendsto (fun n => (count (avoids k) n : ℝ) / count (fun _ => True) n) atTop (𝓝 0) := by
  obtain ⟨x,hx,hx₁,hB⟩ := avoiding_mass_bounded k
  obtain ⟨y,hy,hyx⟩ := exists_between hx
  obtain ⟨c,hc,hcf,N,hN⟩ := all_mass_lower hy (hyx.trans hx₁)
  let B := (mass wt x (avoids k)).toReal
  let X := x.toReal
  let Y := y.toReal
  let C := c.toReal
  have hX : 0 < X := ENNReal.toReal_pos (critical_pos.trans hx).ne' hx₁.ne_top
  have hY : 0 < Y := ENNReal.toReal_pos (critical_pos.trans hy).ne' (hyx.trans hx₁).ne_top
  have hC : 0 < C := ENNReal.toReal_pos hc.ne' hcf
  have hYX : Y < X := (ENNReal.toReal_lt_toReal (hyx.trans hx₁).ne_top hx₁.ne_top).mpr hyx
  have hlow (n : ℕ) (hn : N < n) :
      C ≤ (count (fun _ => True) n : ℝ) * Y^n := by
    have h := hN n hn
    change c ≤ mass wt y (fun a => wt a = n) at h
    have he := mass_eq_of_iff wt y (fun a => wt a = n)
      (fun a => True ∧ wt a = n) (by simp)
    rw [he,mass_count] at h
    have hfin : (count (fun _ => True) n : ℝ≥0∞) * y ^ n ≠ ∞ := by
      finiteness [(hyx.trans hx₁).ne_top]
    simpa [C,Y,ENNReal.toReal_mul,ENNReal.toReal_pow] using ENNReal.toReal_mono hfin h
  have hupp (n : ℕ) : (count (avoids k) n : ℝ) * X^n ≤ B := by
    have h : mass wt x (fun a => avoids k a ∧ wt a = n) ≤ mass wt x (avoids k) :=
      mass_mono (fun _ ha => ha.1)
    rw [mass_count] at h
    simpa [B,X,ENNReal.toReal_mul,ENNReal.toReal_pow] using ENNReal.toReal_mono hB.ne h
  have hupper : ∀ᶠ n in atTop,
      (count (avoids k) n : ℝ) / count (fun _ => True) n ≤ (B / C) * (Y / X)^n := by
    filter_upwards [eventually_gt_atTop N] with n hn
    have hpos : 0 < (count (fun _ => True) n : ℝ) :=
      pos_of_mul_pos_left (hC.trans_le (hlow n hn)) (pow_nonneg hY.le _)
    have h₁ := (le_div_iff₀ (pow_pos hX n)).mpr (hupp n)
    have h₂ := (div_le_iff₀ (pow_pos hY n)).mpr (hlow n hn)
    calc
      _ ≤ (B / X^n) / (C / Y^n) :=
        div_le_div₀ (by positivity) h₁ (by positivity) h₂
      _ = _ := by rw [div_pow]; field_simp
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hY.le hX.le) ((div_lt_one hX).mpr hYX)
  have hh : Tendsto (fun n : ℕ => (B / C) * (Y / X)^n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul ht
  exact squeeze_zero' (Eventually.of_forall fun _ => by positivity) hupper hh

private theorem result (K : S_mo_496514.RootedTree) (m : ℕ) (_hm : 2 ≤ m) (hK : HasLeaves K m) :
    Tendsto (fun n : ℕ => ((shapesContaining n K).ncard : ℝ) / (allShapes n).ncard)
      atTop (𝓝 1) := by
  have hv : valid (Quot.mk SameShape K) := by
    rw [← Tree.ofRooted_shape K,Tree.valid_shape]
    exact hK.1
  let k : Good := ⟨Quot.mk SameShape K,hv⟩
  have hA (n : ℕ) : (allShapes n).ncard = count (fun _ => True) n := by
    rw [allShapes_eq]
    simpa using ncard_level (fun _ => True) n
  have hF (n : ℕ) : (shapesContaining n K).ncard = count (fun a => fringe a.val k.val) n := by
    rw [contains_eq]
    exact ncard_level (fun s => fringe s k.val) n
  have H := (tendsto_const_nhds (x := (1 : ℝ))).sub (avoid_ratio_zero k)
  simp only [sub_zero] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [hA,hF]
  have hs := count_split (avoids k) n
  simp only [avoids, not_not] at hs
  have ha : 0 < (count (fun _ => True) n : ℝ) := by
    obtain ⟨a,ha⟩ := exists_wt n hn
    have hf : Finite {a : Good // True ∧ wt a = n} := Finite.of_injective
      (fun a : {a : Good // True ∧ wt a = n} => (⟨a.val,a.2.2.le⟩ : {a : Good // wt a ≤ n}))
      (fun _ _ h => Subtype.ext (congrArg (fun a : {a : Good // wt a ≤ n} => a.val) h))
    have : Nonempty {a : Good // True ∧ wt a = n} := ⟨a,trivial,ha⟩
    exact_mod_cast (show 0 < count (fun _ => True) n from Nat.card_pos)
  have hh : (count (fun _ => True) n : ℝ) - count (avoids k) n =
      count (fun a => fringe a.val k.val) n := by linarith
  change 1 - _ = _
  rw [← hh, sub_div, div_self (ne_of_gt ha)]

end
end OMA.Mo496514

theorem OMA.solution : type_of% @OMA.S_mo_496514.main := OMA.Mo496514.result
