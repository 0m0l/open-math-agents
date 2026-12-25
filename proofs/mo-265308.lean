import OMAStatements.S_mo_265308
import Mathlib

-- Problem: mo-265308
-- Upstream: https://mathoverflow.net/questions/265308
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Sol_mo_265308
open OMA.S_mo_265308

variable {L : Type}

def mk (S : EdgeScale L) (t : L) : List (Child L) → List (Child L)
  | [] => []
  | [d] =>
    match d with
    | .leaf => [.leaf]
    | .edge t₂ es => [.edge (S.max t t₂) es]
  | d₁ :: d₂ :: ds =>
    match S.decEq t S.zero with
    | isTrue _ => d₁ :: d₂ :: ds
    | isFalse _ => [.edge t (d₁ :: d₂ :: ds)]

def rt : List (Child L) → PTree L
  | [] => .node []
  | [d] =>
    match d with
    | .leaf => .leaf
    | .edge _ ds => .node ds
  | d₁ :: d₂ :: ds => .node (d₁ :: d₂ :: ds)

theorem mk_two_zero (S : EdgeScale L) (t : L) (h : t = S.zero) (a b : Child L) (l) :
    mk S t (a :: b :: l) = a :: b :: l := by
  simp only [mk]
  cases S.decEq t S.zero with
  | isTrue _ => rfl
  | isFalse h' => exact absurd h h'

theorem mk_two_ne (S : EdgeScale L) (t : L) (h : t ≠ S.zero) (a b : Child L) (l) :
    mk S t (a :: b :: l) = [.edge t (a :: b :: l)] := by
  simp only [mk]
  cases S.decEq t S.zero with
  | isTrue h' => exact absurd h' h
  | isFalse h' => rfl

theorem normChild_edge (S : EdgeScale L) (t : L) (ds) :
    normChild S (.edge t ds) = mk S t (normList S ds) := by
  rw [normChild]
  rcases normList S ds with _ | ⟨d, _ | ⟨d2, l⟩⟩
  · rfl
  · cases d <;> rfl
  · rfl

theorem normalize_node (S : EdgeScale L) (ds) :
    normalize S (.node ds) = rt (normList S ds) := by
  rw [OMA.S_mo_265308.normalize]
  rcases normList S ds with _ | ⟨d, _ | ⟨d2, l⟩⟩
  · rfl
  · cases d <;> rfl
  · rfl

theorem mk_zero (S : EdgeScale L) (l) : mk S S.zero l = l := by
  rcases l with _ | ⟨d, _ | ⟨d2, l⟩⟩
  · rfl
  · cases d
    · rfl
    · simp [mk, S.max_zero_left]
  · exact mk_two_zero S _ rfl _ _ _

theorem mk_mk (S : EdgeScale L) (t₁ t₂ l) : mk S t₁ (mk S t₂ l) = mk S (S.max t₁ t₂) l := by
  rcases l with _ | ⟨d, _ | ⟨d2, l⟩⟩
  · rfl
  · cases d
    · rfl
    · simp [mk, S.max_assoc]
  · cases S.decEq t₂ S.zero with
    | isTrue h => subst h; rw [mk_zero, S.max_zero_right]
    | isFalse h =>
      rw [mk_two_ne S _ h, mk_two_ne S _ (fun h' => h (S.max_eq_zero _ _ h').2)]
      rfl

theorem rt_mk (S : EdgeScale L) (t l) : rt (mk S t l) = rt l := by
  rcases l with _ | ⟨d, _ | ⟨d2, l⟩⟩
  · rfl
  · cases d <;> rfl
  · cases S.decEq t S.zero with
    | isTrue h => rw [mk_two_zero S _ h]
    | isFalse h => rw [mk_two_ne S _ h]; rfl

theorem normList_append (S : EdgeScale L) (a b) :
    normList S (a ++ b) = normList S a ++ normList S b := by
  induction a with
  | nil => simp [normList]
  | cons c cs ih => simp [normList, ih]

theorem normList_single (S : EdgeScale L) (c) : normList S [c] = normChild S c := by
  simp [normList]

theorem list_sound (S : EdgeScale L) {a b} (h : ListRel S true a b) :
    normList S a = normList S b := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ h1 h2 => exact h1.trans h2
  | append _ _ h1 h2 => rw [normList_append, normList_append, h1, h2]
  | edge_congr t _ ih => rw [normList_single, normList_single, normChild_edge, normChild_edge, ih]
  | contract_zero ds => rw [normList_single, normChild_edge, mk_zero]
  | elim_unary_leaf t =>
    rw [normList_single, normList_single, normChild_edge, normList_single, normChild]; rfl
  | elim_unary_edge t₁ t₂ ds =>
    rw [normList_single, normList_single, normChild_edge, normList_single, normChild_edge,
      normChild_edge, mk_mk]
  | prune_stump t _ => rw [normList_single, normChild_edge, normList]; rfl

theorem tree_sound (S : EdgeScale L) {a b} (h : TreeRel S true a b) :
    normalize S a = normalize S b := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ h1 h2 => exact h1.trans h2
  | node_congr h => rw [normalize_node, normalize_node, list_sound S h]
  | elim_root_leaf => rw [normalize_node, normList_single, normChild, OMA.S_mo_265308.normalize]; rfl
  | elim_root_edge t ds =>
    rw [normalize_node, normList_single, normChild_edge, rt_mk, normalize_node]

theorem cons_rel {S : EdgeScale L} {p c c' cs cs'} (h : ListRel S p [c] [c'])
    (h' : ListRel S p cs cs') : ListRel S p (c :: cs) (c' :: cs') :=
  ListRel.append (pre₁ := [c]) (pre₂ := [c']) h h'

theorem mk_rel (S : EdgeScale L) (t l) : ListRel S true [.edge t l] (mk S t l) := by
  rcases l with _ | ⟨d, _ | ⟨d2, l⟩⟩
  · exact .prune_stump t rfl
  · cases d
    · exact .elim_unary_leaf t
    · exact .elim_unary_edge _ _ _
  · cases S.decEq t S.zero with
    | isTrue h => rw [mk_two_zero S _ h, h]; exact .contract_zero _
    | isFalse h => rw [mk_two_ne S _ h]; exact .refl _

mutual
theorem child_rel (S : EdgeScale L) : (c : Child L) → ListRel S true [c] (normChild S c)
  | .leaf => by rw [normChild]; exact .refl _
  | .edge t ds => by
    rw [normChild_edge]
    exact .trans (.edge_congr t (list_rel S ds)) (mk_rel S t _)
theorem list_rel (S : EdgeScale L) : (cs : List (Child L)) → ListRel S true cs (normList S cs)
  | [] => by rw [normList]; exact .refl _
  | c :: cs => by
    rw [normList]
    exact ListRel.append (pre₁ := [c]) (child_rel S c) (list_rel S cs)
end

theorem rt_rel (S : EdgeScale L) (p l) : TreeRel S p (.node l) (rt l) := by
  rcases l with _ | ⟨d, _ | ⟨d2, l⟩⟩
  · exact .refl _
  · cases d
    · exact .elim_root_leaf
    · exact .elim_root_edge _ _
  · exact .refl _

theorem tree_rel (S : EdgeScale L) (T) : TreeRel S true T (normalize S T) := by
  cases T with
  | leaf => rw [OMA.S_mo_265308.normalize]; exact .refl _
  | node cs => rw [normalize_node]; exact .trans (.node_congr (list_rel S cs)) (rt_rel S _ _)

theorem tree_iff (S : EdgeScale L) (a b) :
    TreeRel S true a b ↔ normalize S a = normalize S b :=
  ⟨tree_sound S, fun h => .trans (tree_rel S a) (h ▸ .symm (tree_rel S b))⟩

theorem red_append (S : EdgeScale L) (a b) (ha : IsReducedList S a) (hb : IsReducedList S b) :
    IsReducedList S (a ++ b) := by
  induction a with
  | nil => exact hb
  | cons c cs ih =>
    simp only [IsReducedList, List.cons_append] at ha ⊢
    exact ⟨ha.1, ih ha.2⟩

theorem mk_red (S : EdgeScale L) (t l) (h : IsReducedList S l) : IsReducedList S (mk S t l) := by
  rcases l with _ | ⟨d, _ | ⟨d2, l⟩⟩
  · exact h
  · cases d
    · exact h
    · simp only [mk, IsReducedList, IsReducedChild] at h ⊢
      exact ⟨⟨fun h' => h.1.1 (S.max_eq_zero _ _ h').2, h.1.2⟩, trivial⟩
  · cases S.decEq t S.zero with
    | isTrue h' => rw [mk_two_zero S _ h']; exact h
    | isFalse h' =>
      rw [mk_two_ne S _ h', IsReducedList, IsReducedChild]
      exact ⟨⟨h', by simp, h⟩, by simp [IsReducedList]⟩

mutual
theorem child_red (S : EdgeScale L) : (c : Child L) → IsReducedList S (normChild S c)
  | .leaf => by simp [normChild, IsReducedList, IsReducedChild]
  | .edge t ds => by rw [normChild_edge]; exact mk_red S t _ (list_red S ds)
theorem list_red (S : EdgeScale L) : (cs : List (Child L)) → IsReducedList S (normList S cs)
  | [] => by simp [normList, IsReducedList]
  | c :: cs => by rw [normList]; exact red_append S _ _ (child_red S c) (list_red S cs)
end

theorem node_red (S : EdgeScale L) (l) (h : 2 ≤ l.length) (h' : IsReducedList S l) :
    IsReduced S (.node l) := by
  rcases l with _ | ⟨d, l⟩
  · simp at h
  · exact ⟨h, h'⟩

theorem tree_red (S : EdgeScale L) (T) : IsReduced S (normalize S T) := by
  cases T with
  | leaf => rw [OMA.S_mo_265308.normalize]; trivial
  | node cs =>
    rw [normalize_node]
    have h := list_red S cs
    revert h
    rcases normList S cs with _ | ⟨d, _ | ⟨d2, l⟩⟩
    · intro _; trivial
    · cases d
      · intro _; trivial
      · intro h
        simp only [IsReducedList, IsReducedChild] at h
        exact node_red S _ h.1.2.1 h.1.2.2
    · intro h; exact node_red S _ (by simp) h

theorem leaves_append (a b : List (Child L)) :
    leavesList (a ++ b) = leavesList a + leavesList b := by
  induction a with
  | nil => simp [leavesList]
  | cons c cs ih => simp [leavesList, ih, Nat.add_assoc]

theorem list_leaves {S : EdgeScale L} {p a b} (h : ListRel S p a b) :
    leavesList a = leavesList b := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ h1 h2 => exact h1.trans h2
  | append _ _ h1 h2 => rw [leaves_append, leaves_append, h1, h2]
  | edge_congr t _ ih => simp [leavesList, Child.leaves, ih]
  | _ => simp [leavesList, Child.leaves]

theorem tree_leaves {S : EdgeScale L} {p a b} (h : TreeRel S p a b) : a.leaves = b.leaves := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ h1 h2 => exact h1.trans h2
  | node_congr h => exact list_leaves h
  | _ => simp [PTree.leaves, leavesList, Child.leaves]

mutual
theorem red_child_leaves (S : EdgeScale L) : (c : Child L) → IsReducedChild S c → 1 ≤ c.leaves
  | .leaf, _ => by simp [Child.leaves]
  | .edge t ds, h => by
    rw [IsReducedChild] at h
    have := red_list_leaves S ds h.2.2
    rw [Child.leaves]; omega
theorem red_list_leaves (S : EdgeScale L) :
    (cs : List (Child L)) → IsReducedList S cs → cs.length ≤ leavesList cs
  | [], _ => by simp
  | c :: cs, h => by
    rw [IsReducedList] at h
    have h1 := red_child_leaves S c h.1
    have h2 := red_list_leaves S cs h.2
    rw [leavesList, List.length_cons]; omega
end

theorem red_one (S : EdgeScale L) (c) (h : IsReducedChild S c) (h' : c.leaves ≤ 1) :
    c = .leaf := by
  cases c with
  | leaf => rfl
  | edge t ds =>
    rw [IsReducedChild] at h
    have := red_list_leaves S ds h.2.2
    rw [Child.leaves] at h'; omega

theorem red_cases (S : EdgeScale L) (T : PTree L) (h : IsReduced S T) :
    T = .leaf ∨ T = stump ∨ (2 ≤ T.leaves ∧ (T.leaves = 2 → T = corolla 2)) := by
  rcases T with _ | l
  · exact .inl rfl
  · rcases l with _ | ⟨a, l⟩
    · exact .inr (.inl rfl)
    · have h : 2 ≤ (a :: l).length ∧ IsReducedList S (a :: l) := h
      have h3 := red_list_leaves S _ h.2
      refine .inr (.inr ⟨Nat.le_trans h.1 h3, fun h2 => ?_⟩)
      have h2 : leavesList (a :: l) = 2 := h2
      rcases l with _ | ⟨b, _ | ⟨c, l⟩⟩
      · simp at h
      · simp only [IsReducedList] at h
        simp only [leavesList] at h2
        have ha := red_child_leaves S a h.2.1
        have hb := red_child_leaves S b h.2.2.1
        rw [red_one S a h.2.1 (by omega), red_one S b h.2.2.1 (by omega)]
        rfl
      · simp only [List.length_cons] at h3; omega

theorem norm_cases (S : EdgeScale L) (T : PTree L) :
    (T.leaves = 0 → TreeRel S true T stump) ∧ (T.leaves = 1 → TreeRel S true T .leaf) ∧
    (T.leaves = 2 → TreeRel S true T (corolla 2)) := by
  have hr := tree_rel S T
  have hl := tree_leaves hr
  have h1 : (PTree.leaf : PTree L).leaves = 1 := rfl
  have h0 : (stump : PTree L).leaves = 0 := by simp [stump, PTree.leaves, leavesList]
  rcases red_cases S _ (tree_red S T) with h | h | ⟨h, h'⟩
  · rw [h] at hr hl
    exact ⟨fun _ => by omega, fun _ => hr, fun _ => by omega⟩
  · rw [h] at hr hl
    exact ⟨fun _ => hr, fun _ => by omega, fun _ => by omega⟩
  · exact ⟨fun _ => by omega, fun _ => by omega, fun e => h' (by omega) ▸ hr⟩

/- grafting -/
mutual
def gc (x : Child L) : Child L → Nat → Child L
  | .leaf, 0 => x
  | .leaf, _ + 1 => .leaf
  | .edge t cs, i => .edge t (gl x cs i)
def gl (x : Child L) : List (Child L) → Nat → List (Child L)
  | [], _ => []
  | c :: cs, i => if i < c.leaves then gc x c i :: cs else c :: gl x cs (i - c.leaves)
end

mutual
theorem gc_eq (S : EdgeScale L) (ds) :
    (c : Child L) → (i : Nat) → c.graft S ds i = gc (.edge S.one ds) c i
  | .leaf, 0 => by rw [Child.graft, gc]
  | .leaf, _ + 1 => by rw [Child.graft, gc]
  | .edge t cs, i => by rw [Child.graft, gc, gl_eq S ds cs i]
theorem gl_eq (S : EdgeScale L) (ds) :
    (cs : List (Child L)) → (i : Nat) → graftList S ds cs i = gl (.edge S.one ds) cs i
  | [], _ => by rw [graftList, gl]
  | c :: cs, i => by rw [graftList, gl, gc_eq S ds c i, gl_eq S ds cs _]
end

mutual
theorem gc_ge (x : Child L) : (c : Child L) → (i : Nat) → c.leaves ≤ i → gc x c i = c
  | .leaf, 0, h => by simp [Child.leaves] at h
  | .leaf, _ + 1, _ => by rw [gc]
  | .edge t cs, i, h => by rw [Child.leaves] at h; rw [gc, gl_ge x cs i h]
theorem gl_ge (x : Child L) : (cs : List (Child L)) → (i : Nat) → leavesList cs ≤ i → gl x cs i = cs
  | [], _, _ => by rw [gl]
  | c :: cs, i, h => by
    rw [leavesList] at h
    rw [gl, if_neg (by omega), gl_ge x cs _ (by omega)]
end

mutual
theorem gc_id : (c : Child L) → (i : Nat) → gc .leaf c i = c
  | .leaf, 0 => by rw [gc]
  | .leaf, _ + 1 => by rw [gc]
  | .edge t cs, i => by rw [gc, gl_id cs i]
theorem gl_id : (cs : List (Child L)) → (i : Nat) → gl .leaf cs i = cs
  | [], _ => by rw [gl]
  | c :: cs, i => by rw [gl, gc_id c i, gl_id cs _]; split <;> rfl
end

mutual
theorem gc_leaves (x : Child L) : (c : Child L) → (i : Nat) → i < c.leaves →
    (gc x c i).leaves + 1 = c.leaves + x.leaves
  | .leaf, 0, _ => by rw [gc, Child.leaves]; omega
  | .leaf, _ + 1, h => by simp [Child.leaves] at h
  | .edge t cs, i, h => by
    rw [Child.leaves] at h; rw [gc, Child.leaves, Child.leaves, gl_leaves x cs i h]
theorem gl_leaves (x : Child L) : (cs : List (Child L)) → (i : Nat) → i < leavesList cs →
    leavesList (gl x cs i) + 1 = leavesList cs + x.leaves
  | [], _, h => by simp [leavesList] at h
  | c :: cs, i, h => by
    rw [leavesList] at h
    rw [gl]
    by_cases h' : i < c.leaves
    · have := gc_leaves x c i h'
      rw [if_pos h', leavesList, leavesList]; omega
    · have := gl_leaves x cs (i - c.leaves) (by omega)
      rw [if_neg h', leavesList, leavesList]; omega
end

mutual
theorem gc_seq (x y : Child L) (j : Nat) (hj : j < x.leaves) : (c : Child L) → (i : Nat) →
    i < c.leaves → gc y (gc x c i) (i + j) = gc (gc y x j) c i
  | .leaf, 0, _ => by rw [gc, gc, Nat.zero_add]
  | .leaf, _ + 1, h => by simp [Child.leaves] at h
  | .edge t cs, i, h => by
    rw [Child.leaves] at h; rw [gc, gc, gc, gl_seq x y j hj cs i h]
theorem gl_seq (x y : Child L) (j : Nat) (hj : j < x.leaves) : (cs : List (Child L)) →
    (i : Nat) → i < leavesList cs → gl y (gl x cs i) (i + j) = gl (gc y x j) cs i
  | [], _, h => by simp [leavesList] at h
  | c :: cs, i, h => by
    rw [leavesList] at h
    rw [gl, gl]
    by_cases h' : i < c.leaves
    · have := gc_leaves x c i h'
      rw [if_pos h', if_pos h', gl, if_pos (by omega), gc_seq x y j hj c i h']
    · rw [if_neg h', if_neg h', gl, if_neg (by omega),
        ← gl_seq x y j hj cs (i - c.leaves) (by omega)]
      congr 2; omega
end

mutual
theorem gc_par (x y : Child L) : (c : Child L) → (i j : Nat) → i < j →
    j < c.leaves → gc y (gc x c i) (j + x.leaves - 1) = gc x (gc y c j) i
  | .leaf, _, _, h, h' => by simp [Child.leaves] at h'; omega
  | .edge t cs, i, j, h, h' => by
    rw [Child.leaves] at h'; rw [gc, gc, gc, gc, gl_par x y cs i j h h']
theorem gl_par (x y : Child L) : (cs : List (Child L)) → (i j : Nat) → i < j →
    j < leavesList cs → gl y (gl x cs i) (j + x.leaves - 1) = gl x (gl y cs j) i
  | [], _, _, _, h => by simp [leavesList] at h
  | c :: cs, i, j, h, h' => by
    rw [leavesList] at h'
    rw [gl, gl]
    by_cases hj : j < c.leaves
    · have hi : i < c.leaves := by omega
      have h1 := gc_leaves x c i hi
      have h2 := gc_leaves y c j hj
      rw [if_pos hi, if_pos hj, gl, gl, if_pos (by omega), if_pos (by omega),
        gc_par x y c i j h hj]
    · by_cases hi : i < c.leaves
      · have h1 := gc_leaves x c i hi
        rw [if_pos hi, if_neg hj, gl, gl, if_neg (by omega), if_pos hi]
        congr 2; omega
      · rw [if_neg hi, if_neg hj, gl, gl, if_neg (by omega), if_neg hi,
          ← gl_par x y cs (i - c.leaves) (j - c.leaves) (by omega) (by omega)]
        congr 2; omega
end

theorem gl_append (x : Child L) (a b) (i : Nat) :
    gl x (a ++ b) i =
      if i < leavesList a then gl x a i ++ b else a ++ gl x b (i - leavesList a) := by
  induction a generalizing i with
  | nil => simp [leavesList]
  | cons c cs ih =>
    rw [List.cons_append, gl, gl, leavesList, ih]
    by_cases h : i < c.leaves
    · rw [if_pos h, if_pos h, if_pos (by omega)]; rfl
    · rw [if_neg h, if_neg h]
      by_cases h' : i - c.leaves < leavesList cs
      · rw [if_pos h', if_pos (by omega)]; rfl
      · rw [if_neg h', if_neg (by omega), Nat.sub_sub]; rfl

theorem gl_edge (x : Child L) (t ds) (i : Nat) : gl x [.edge t ds] i = [.edge t (gl x ds i)] := by
  rw [gl, gc, Child.leaves]
  by_cases h : i < leavesList ds
  · rw [if_pos h]
  · rw [if_neg h, gl, gl_ge x ds i (by omega)]

def att (S : EdgeScale L) : PTree L → Child L
  | .leaf => .leaf
  | .node ds => .edge S.one ds

def rl : PTree L → List (Child L)
  | .leaf => [.leaf]
  | .node ds => ds

theorem att_leaves (S : EdgeScale L) (T) : (att S T).leaves = T.leaves := by
  cases T <;> simp [att, Child.leaves, PTree.leaves]

theorem graft_node (S : EdgeScale L) (cs i T) :
    (PTree.node cs).graft S i T = .node (gl (att S T) cs i) := by
  cases T with
  | leaf => simp [PTree.graft, att, gl_id]
  | node ds => simp [PTree.graft, att, gl_eq]

theorem graft_leaf (S : EdgeScale L) (T : PTree L) : PTree.graft S .leaf 0 T = T := by
  simp [PTree.graft]

theorem graft_rl (S : EdgeScale L) (T₁ i T₂) (h : i < T₁.leaves) :
    TreeRel S true (T₁.graft S i T₂) (.node (gl (att S T₂) (rl T₁) i)) := by
  cases T₁ with
  | leaf =>
    have : i = 0 := by simp [PTree.leaves] at h; exact h
    subst this
    rw [graft_leaf]
    have : gl (att S T₂) (rl .leaf) 0 = [att S T₂] := by simp [rl, gl, gc, Child.leaves]
    rw [this]
    cases T₂ with
    | leaf => exact .symm .elim_root_leaf
    | node ds => exact .symm (.elim_root_edge _ _)
  | node cs => rw [graft_node]; exact .refl _

theorem att_unary (S : EdgeScale L) (t T) : ListRel S true [.edge t [att S T]] [att S T] := by
  cases T with
  | leaf => exact .elim_unary_leaf t
  | node ds =>
    have := ListRel.elim_unary_edge (S := S) (pruneStumps := true) t S.one ds
    rw [S.max_one_right] at this
    exact this

theorem att_rel (S : EdgeScale L) {T T'} (h : TreeRel S true T T') :
    ListRel S true [att S T] [att S T'] := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ h1 h2 => exact .trans h1 h2
  | node_congr h => exact .edge_congr _ h
  | elim_root_leaf => exact .elim_unary_leaf _
  | elim_root_edge t ds =>
    have := ListRel.elim_unary_edge (S := S) (pruneStumps := true) S.one t ds
    rw [S.max_one_left] at this
    exact this

theorem gl_rel (S : EdgeScale L) (T) {a b} (h : ListRel S true a b) :
    ∀ i, ListRel S true (gl (att S T) a i) (gl (att S T) b i) := by
  induction h with
  | refl => exact fun _ => .refl _
  | symm _ ih => exact fun i => .symm (ih i)
  | trans _ _ h1 h2 => exact fun i => .trans (h1 i) (h2 i)
  | append h h' h1 h2 =>
    intro i
    rw [gl_append, gl_append, list_leaves h]
    split
    · exact .append (h1 i) h'
    · exact .append h (h2 _)
  | edge_congr t _ ih => intro i; rw [gl_edge, gl_edge]; exact .edge_congr t (ih i)
  | contract_zero ds => intro i; rw [gl_edge]; exact .contract_zero _
  | elim_unary_leaf t =>
    intro i
    rw [gl_edge]
    cases i with
    | zero =>
      have : gl (att S T) [.leaf] 0 = [att S T] := by simp [gl, gc, Child.leaves]
      rw [this]; exact att_unary S t T
    | succ n =>
      rw [gl_ge _ _ _ (by simp [leavesList, Child.leaves])]; exact .elim_unary_leaf t
  | elim_unary_edge t₁ t₂ ds =>
    intro i; rw [gl_edge, gl_edge, gl_edge]; exact .elim_unary_edge _ _ _
  | prune_stump t _ => intro i; rw [gl_edge, gl]; exact .prune_stump t rfl

mutual
theorem gc_arg (S : EdgeScale L) {x y : Child L} (h : ListRel S true [x] [y]) :
    (c : Child L) → (i : Nat) → ListRel S true [gc x c i] [gc y c i]
  | .leaf, 0 => by rw [gc, gc]; exact h
  | .leaf, _ + 1 => by rw [gc, gc]; exact .refl _
  | .edge t cs, i => by rw [gc, gc]; exact .edge_congr t (gl_arg S h cs i)
theorem gl_arg (S : EdgeScale L) {x y : Child L} (h : ListRel S true [x] [y]) :
    (cs : List (Child L)) → (i : Nat) → ListRel S true (gl x cs i) (gl y cs i)
  | [], _ => by rw [gl, gl]; exact .refl _
  | c :: cs, i => by
    rw [gl, gl]
    by_cases h' : i < c.leaves
    · rw [if_pos h', if_pos h']; exact cons_rel (gc_arg S h c i) (.refl _)
    · rw [if_neg h', if_neg h']; exact cons_rel (.refl _) (gl_arg S h cs _)
end

theorem rl_rel (S : EdgeScale L) (T) {a b} (h : TreeRel S true a b) (i) :
    TreeRel S true (.node (gl (att S T) (rl a) i)) (.node (gl (att S T) (rl b) i)) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ h1 h2 => exact .trans h1 h2
  | node_congr h => exact .node_congr (gl_rel S T h i)
  | elim_root_leaf => exact .refl _
  | elim_root_edge t ds =>
    simp only [rl]
    rw [gl_edge]; exact .elim_root_edge _ _

theorem graft_congr (S : EdgeScale L) (T₁ T₁' T₂ T₂' : PTree L) (i : Nat) (hi : i < T₁.leaves)
    (h1 : TreeRel S true T₁ T₁') (h2 : TreeRel S true T₂ T₂') :
    TreeRel S true (T₁.graft S i T₂) (T₁'.graft S i T₂') :=
  .trans (graft_rl S T₁ i T₂ hi) (.trans (rl_rel S T₂ h1 i)
    (.trans (.node_congr (gl_arg S (att_rel S h2) _ i))
      (.symm (graft_rl S T₁' i T₂' (tree_leaves h1 ▸ hi)))))

theorem graft_right (S : EdgeScale L) (T : PTree L) (i : Nat) : T.graft S i .leaf = T := by
  cases T with
  | leaf => cases i <;> simp [PTree.graft]
  | node cs => rw [graft_node]; simp [att, gl_id]

theorem att_graft (S : EdgeScale L) (T₂ T₃ : PTree L) (j : Nat) (h : j < T₂.leaves) :
    att S (T₂.graft S j T₃) = gc (att S T₃) (att S T₂) j := by
  cases T₂ with
  | leaf =>
    have : j = 0 := by simp [PTree.leaves] at h; exact h
    subst this
    rw [graft_leaf]; simp [att, gc]
  | node cs => rw [graft_node]; simp [att, gc]

theorem graft_seq (S : EdgeScale L) (T₁ T₂ T₃ : PTree L) (i j : Nat) (hi : i < T₁.leaves)
    (hj : j < T₂.leaves) :
    (T₁.graft S i T₂).graft S (i + j) T₃ = T₁.graft S i (T₂.graft S j T₃) := by
  cases T₁ with
  | leaf =>
    have : i = 0 := by simp [PTree.leaves] at hi; exact hi
    subst this
    rw [graft_leaf, graft_leaf, Nat.zero_add]
  | node cs =>
    rw [graft_node, graft_node, graft_node, att_graft S _ _ _ hj,
      gl_seq _ _ j (by rw [att_leaves]; exact hj) cs i hi]

theorem graft_par (S : EdgeScale L) (T₁ T₂ T₃ : PTree L) (i j : Nat) (hi : i < j)
    (hj : j < T₁.leaves) :
    (T₁.graft S i T₂).graft S (j + T₂.leaves - 1) T₃ = (T₁.graft S j T₃).graft S i T₂ := by
  cases T₁ with
  | leaf => simp [PTree.leaves] at hj; omega
  | node cs =>
    rw [graft_node, graft_node, graft_node, graft_node, ← att_leaves S T₂, gl_par _ _ cs i j hi hj]

/- the invariant separating the non-relative construction -/
def ev (S : EdgeScale L) (t : L) (v : Nat) : Nat :=
  if v = 1 then 1 else match S.decEq t S.zero with
    | isTrue _ => v
    | isFalse _ => 2

theorem ev_zero (S : EdgeScale L) (t v) (h : t = S.zero) : ev S t v = v := by
  unfold ev
  cases S.decEq t S.zero with
  | isTrue _ => dsimp only; split <;> omega
  | isFalse h' => exact absurd h h'

theorem ev_ne (S : EdgeScale L) (t v) (h : t ≠ S.zero) : ev S t v = if v = 1 then 1 else 2 := by
  unfold ev
  cases S.decEq t S.zero with
  | isTrue h' => exact absurd h' h
  | isFalse h' => rfl

theorem ev_one (S : EdgeScale L) (t v) : ev S t v = 1 ↔ v = 1 := by
  cases S.decEq t S.zero with
  | isTrue h => rw [ev_zero S t v h]
  | isFalse h => rw [ev_ne S t v h]; split <;> omega

theorem ev_ev (S : EdgeScale L) (t₁ t₂ v) : ev S t₁ (ev S t₂ v) = ev S (S.max t₁ t₂) v := by
  cases S.decEq t₂ S.zero with
  | isTrue h => rw [ev_zero S t₂ v h, h, S.max_zero_right]
  | isFalse h =>
    rw [ev_ne S t₂ v h, ev_ne S (S.max t₁ t₂) v (fun h' => h (S.max_eq_zero _ _ h').2)]
    cases S.decEq t₁ S.zero with
    | isTrue h => rw [ev_zero S _ _ h]
    | isFalse h => rw [ev_ne S _ _ h]; split <;> simp

mutual
def cv (S : EdgeScale L) : Child L → Nat
  | .leaf => 1
  | .edge t ds => ev S t (lv S ds)
def lv (S : EdgeScale L) : List (Child L) → Nat
  | [] => 0
  | c :: cs => cv S c + lv S cs
end

theorem lv_append (S : EdgeScale L) (a b) : lv S (a ++ b) = lv S a + lv S b := by
  induction a with
  | nil => simp [lv]
  | cons c cs ih => simp [lv, ih, Nat.add_assoc]

theorem lv_rel (S : EdgeScale L) {a b} (h : ListRel S false a b) : lv S a = lv S b := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ h1 h2 => exact h1.trans h2
  | append _ _ h1 h2 => rw [lv_append, lv_append, h1, h2]
  | edge_congr t _ ih => simp [lv, cv, ih]
  | contract_zero ds => simp [lv, cv, ev_zero]
  | elim_unary_leaf t => simp [lv, cv, ev_one]
  | elim_unary_edge t₁ t₂ ds => simp [lv, cv, ev_ev]
  | prune_stump t h => cases h

theorem tv_rel (S : EdgeScale L) {a b} (h : TreeRel S false a b) :
    lv S (rl a) = 1 ↔ lv S (rl b) = 1 := by
  induction h with
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ h1 h2 => exact h1.trans h2
  | node_congr h => simp only [rl]; rw [lv_rel S h]
  | elim_root_leaf => exact Iff.rfl
  | elim_root_edge t ds => simp [rl, lv, cv, ev_one]

theorem sep (S : EdgeScale L) :
    ¬ TreeRel S false ((corolla 2).graft S 0 stump) .leaf ∧
    ¬ TreeRel S false ((corolla 2).graft S 1 stump) .leaf := by
  have h1 : S.one ≠ S.zero := fun h => S.zero_ne_one h.symm
  constructor <;> intro h <;> have h := tv_rel S h <;>
    simp [corolla, stump, List.replicate, graft_node, att, gl, gc, rl, lv, cv, Child.leaves,
      ev_ne S _ _ h1] at h

theorem norm_bin (S : EdgeScale L) (a b : Child L) (ha : normChild S a = [a])
    (hb : normChild S b = [b]) : normChild S (.edge S.one [a, b]) = [.edge S.one [a, b]] := by
  rw [normChild_edge, normList, normList_single, ha, hb]
  exact mk_two_ne S _ (fun h => S.zero_ne_one h.symm) _ _ _

theorem norm_bin_root (S : EdgeScale L) (a b : Child L) (ha : normChild S a = [a])
    (hb : normChild S b = [b]) : normalize S (.node [a, b]) = .node [a, b] := by
  rw [normalize_node, normList, normList_single, ha, hb]; rfl

theorem norm_lf (S : EdgeScale L) : normChild S .leaf = [.leaf] := by rw [normChild]

theorem assoc_ne (S : EdgeScale L) : ¬ TreeRel S true (leftAssoc S.one) (rightAssoc S.one) := by
  intro h
  have h := tree_sound S h
  have hl := norm_lf S
  unfold leftAssoc rightAssoc at h
  rw [norm_bin_root S _ _ (norm_bin S _ _ hl hl) hl,
    norm_bin_root S _ _ hl (norm_bin S _ _ hl hl)] at h
  simp at h

def vs (S : EdgeScale L) : Fin 5 → PTree L
  | 0 => .node [.edge S.one [.edge S.one [.leaf, .leaf], .leaf], .leaf]
  | 1 => .node [.edge S.one [.leaf, .edge S.one [.leaf, .leaf]], .leaf]
  | 2 => .node [.edge S.one [.leaf, .leaf], .edge S.one [.leaf, .leaf]]
  | 3 => .node [.leaf, .edge S.one [.edge S.one [.leaf, .leaf], .leaf]]
  | 4 => .node [.leaf, .edge S.one [.leaf, .edge S.one [.leaf, .leaf]]]

theorem fin5 {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) :
    ∀ k, P k
  | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4

theorem vs_norm (S : EdgeScale L) : ∀ k, normalize S (vs S k) = vs S k := by
  have hl := norm_lf S
  have h2 := norm_bin S _ _ hl hl
  exact fin5 (norm_bin_root S _ _ (norm_bin S _ _ h2 hl) hl)
    (norm_bin_root S _ _ (norm_bin S _ _ hl h2) hl)
    (norm_bin_root S _ _ h2 h2)
    (norm_bin_root S _ _ hl (norm_bin S _ _ h2 hl))
    (norm_bin_root S _ _ hl (norm_bin S _ _ hl h2))

theorem vs_inj (S : EdgeScale L) : ∀ a b, a ≠ b → vs S a ≠ vs S b := by
  refine fin5 ?_ ?_ ?_ ?_ ?_ <;> refine fin5 ?_ ?_ ?_ ?_ ?_ <;> simp [vs]

theorem vs_leaves (S : EdgeScale L) : ∀ k, (vs S k).leaves = 4 := by
  refine fin5 ?_ ?_ ?_ ?_ ?_ <;> simp [vs, PTree.leaves, leavesList, Child.leaves]

theorem degen (S : EdgeScale L) (t₁ t₂ : L) : TreeRel S true
    ((PTree.node [.edge t₁ [.leaf, .edge t₂ [.leaf, .leaf]], .leaf]).graft S 0 stump)
    (leftAssoc (S.max t₁ t₂)) := by
  have : gl (att S stump) [.edge t₁ [.leaf, .edge t₂ [.leaf, .leaf]], .leaf] 0 =
      [.edge t₁ [.edge S.one [], .edge t₂ [.leaf, .leaf]], .leaf] := by
    simp [gl, gc, att, stump, Child.leaves, leavesList]
  rw [graft_node, this]
  refine .node_congr (cons_rel (.trans (.edge_congr t₁ ?_) (.elim_unary_edge _ _ _)) (.refl _))
  exact ListRel.append (pre₁ := [.edge S.one []]) (pre₂ := []) (.prune_stump _ rfl) (.refl _)

mutual
theorem zc (S : EdgeScale L) : (c : Child L) →
    ListRel S true [c.zeroScale S] (List.replicate c.leaves .leaf)
  | .leaf => by rw [Child.zeroScale, Child.leaves]; exact .refl _
  | .edge t ds => by
    rw [Child.zeroScale, Child.leaves]; exact .trans (.contract_zero _) (zl S ds)
theorem zl (S : EdgeScale L) : (cs : List (Child L)) →
    ListRel S true (zeroScaleList S cs) (List.replicate (leavesList cs) .leaf)
  | [] => by rw [zeroScaleList, leavesList]; exact .refl _
  | c :: cs => by
    rw [zeroScaleList, leavesList, ← List.replicate_append_replicate]
    exact ListRel.append (pre₁ := [_]) (zc S c) (zl S cs)
end

theorem aug (S : EdgeScale L) (T : PTree L) :
    TreeRel S true (T.zeroScale S) (stdCorolla T.leaves) := by
  cases T with
  | leaf => exact .refl _
  | node cs =>
    rw [PTree.zeroScale, PTree.leaves]
    refine .trans (.node_congr (zl S cs)) ?_
    rcases leavesList cs with _ | _ | n
    · exact .refl _
    · exact .elim_root_leaf
    · exact .refl _

def S3 : EdgeScale (Fin 3) where
  zero := 0
  one := 2
  max a b := if a ≤ b then b else a
  decEq := inferInstance
  zero_ne_one := by decide
  max_zero_left := by decide
  max_zero_right := by decide
  max_one_left := by decide
  max_one_right := by decide
  max_assoc := by decide
  max_eq_zero := by decide

theorem degs (S : EdgeScale L) (t : L) (i : Nat) (hi : i < 3) :
    TreeRel S true ((leftAssoc t).graft S i stump) (corolla 2) ∧
    TreeRel S true ((rightAssoc t).graft S i stump) (corolla 2) := by
  have h0 : (att S stump).leaves = 0 := by simp [att, stump, Child.leaves, leavesList]
  constructor
  · refine (norm_cases S _).2.2 ?_
    have hl : leavesList [Child.edge t [.leaf, .leaf], .leaf] = 3 := by
      simp [leavesList, Child.leaves]
    have := gl_leaves (att S stump) [.edge t [.leaf, .leaf], .leaf] i (by omega)
    rw [leftAssoc, graft_node, PTree.leaves]; omega
  · refine (norm_cases S _).2.2 ?_
    have hl : leavesList [Child.leaf, Child.edge t [.leaf, .leaf]] = 3 := by
      simp [leavesList, Child.leaves]
    have := gl_leaves (att S stump) [.leaf, .edge t [.leaf, .leaf]] i (by omega)
    rw [rightAssoc, graft_node, PTree.leaves]; omega

theorem unit2 (S : EdgeScale L) (i : Nat) (hi : i < 2) :
    TreeRel S true ((corolla 2).graft S i stump) .leaf := by
  have h0 : (att S stump).leaves = 0 := by simp [att, stump, Child.leaves, leavesList]
  refine (norm_cases S _).2.1 ?_
  have hl : leavesList (List.replicate 2 (Child.leaf : Child L)) = 2 := by
    simp [leavesList, Child.leaves, List.replicate]
  have := gl_leaves (att S stump) (List.replicate 2 .leaf) i (by omega)
  rw [corolla, graft_node, PTree.leaves]; omega

end OMA.Sol_mo_265308

open OMA.S_mo_265308 OMA.Sol_mo_265308 in
theorem OMA.solution : type_of% @OMA.S_mo_265308.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro L S T₁ T₂
    exact ⟨tree_rel S T₁, tree_red S T₁, tree_iff S T₁ T₂, tree_leaves⟩
  · intro L S
    exact ⟨graft_congr S, graft_leaf S, graft_right S,
      fun T₁ T₂ T₃ i j hi hj => graft_seq S T₁ T₂ T₃ i j hi hj ▸ .refl _,
      fun T₁ T₂ T₃ i j hi hj => graft_par S T₁ T₂ T₃ i j hi hj ▸ .refl _,
      fun T => (norm_cases S T).1, unit2 S 0 (by decide), unit2 S 1 (by decide)⟩
  · intro L S
    exact sep S
  · intro L S
    refine ⟨fun T => (norm_cases S T).2.1, fun T => (norm_cases S T).2.2, ?_, ?_, assoc_ne S,
      fun t i hi => degs S t i hi, ⟨vs S, vs_leaves S, ?_⟩, degen S⟩
    · exact .node_congr (ListRel.append (pre₁ := [_]) (pre₂ := [.leaf, .leaf])
        (.contract_zero _) (.refl [.leaf]))
    · exact .node_congr (cons_rel (.refl _) (.contract_zero _))
    · intro a b hab h
      have h := tree_sound S h
      rw [vs_norm, vs_norm] at h
      exact vs_inj S a b hab h
  · intro L S T
    exact aug S T
  · exact ⟨S3, 1, by decide, by decide, by decide, by decide⟩
