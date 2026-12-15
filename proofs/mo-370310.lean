import OMAStatements.S_mo_370310

/-!
A satisfying assignment puts the variable path on false literals and the
clause path on true literals. In the converse direction, a cut through
each clause forces a literal occurrence onto the clause path. Cutting
both branches of one variable at omitted occurrences would separate the
endpoints of the variable path. Thus that path traverses one complete
branch of every variable, and the opposite signs give an assignment.
-/

open OMA.S_mo_370310

namespace TemporalPaths

theorem zip_tail_cons_cons {V : Type*} (x y : V) (l : List V) :
    (x :: y :: l).zip (x :: y :: l).tail =
      (x, y) :: (y :: l).zip (y :: l).tail := rfl

theorem chain_iff_zip {V : Type*} {R : V → V → Prop} (p : List V) :
    List.IsChain R p ↔ ∀ e ∈ p.zip p.tail, R e.1 e.2 := by
  induction p with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil => simp
    | cons y l =>
      rw [List.isChain_cons_cons, ih, zip_tail_cons_cons, List.forall_mem_cons]

theorem zip_tail_mem {V : Type*} {p : List V} {x y : V}
    (h : (x, y) ∈ p.zip p.tail) : x ∈ p ∧ y ∈ p := by
  induction p with
  | nil => simp at h
  | cons a l ih =>
    cases l with
    | nil => simp at h
    | cons b t =>
      rw [zip_tail_cons_cons, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · simp
      · exact ⟨List.mem_cons_of_mem _ (ih h).1, List.mem_cons_of_mem _ (ih h).2⟩

theorem hasEdge_members {V : Type*} {p : List V} {x y : V}
    (h : HasEdge p x y) : x ∈ p ∧ y ∈ p := by
  rcases h.2 with h | h
  · exact zip_tail_mem h
  · exact (zip_tail_mem h).symm

theorem edge_symm {V : Type*} {p : List V} {x y : V}
    (h : HasEdge p x y) : HasEdge p y x := ⟨h.1.symm, h.2.symm⟩

theorem available_symm {v c : ℕ} (F : Formula v c) (period : Bool) :
    ∀ ⦃x y⦄, available F period x y → available F period y x := by
  intro x y h
  cases period
  · change HasEdge [Vertex.start, Vertex.variable 0] x y ∨
        HasEdge [Vertex.variable (Fin.last v), Vertex.finish] x y ∨
        (∃ i b, HasEdge (variableChain F i b) x y) at h
    rcases h with h | h | ⟨i, b, h⟩
    · exact Or.inl (edge_symm h)
    · exact Or.inr (Or.inl (edge_symm h))
    · exact Or.inr (Or.inr ⟨i, b, edge_symm h⟩)
  · change HasEdge [Vertex.start, Vertex.clause 0] x y ∨
        HasEdge [Vertex.clause (Fin.last c), Vertex.finish] x y ∨
        (∃ j k, HasEdge (clauseChain j k) x y) at h
    rcases h with h | h | ⟨j, k, h⟩
    · exact Or.inl (edge_symm h)
    · exact Or.inr (Or.inl (edge_symm h))
    · exact Or.inr (Or.inr ⟨j, k, edge_symm h⟩)

theorem available_ne {v c : ℕ} {F : Formula v c} {period : Bool} {x y : Vertex v c}
    (h : available F period x y) : x ≠ y := by
  cases period <;> rcases h with h | h | ⟨i, b, h⟩ <;> exact h.1

def varOccurrences {v c : ℕ} (F : Formula v c) (i : Fin v) (b : Bool) : List (Vertex v c) :=
  (List.finRange c).flatMap (fun j =>
    ((List.finRange 3).filter fun k => F j k == (i, b)).map (Vertex.occurrence j))

theorem variableChain_eq {v c : ℕ} (F : Formula v c) (i : Fin v) (b : Bool) :
    variableChain F i b = Vertex.variable i.castSucc :: (varOccurrences F i b ++ [Vertex.variable i.succ]) := rfl

theorem mem_varOccurrences {v c : ℕ} {F : Formula v c} {i : Fin v} {b : Bool} {x : Vertex v c} :
    x ∈ varOccurrences F i b ↔ ∃ j k, x = Vertex.occurrence j k ∧ F j k = (i, b) := by
  rw [varOccurrences, List.mem_flatMap]
  constructor
  · rintro ⟨j, _, hj⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
    exact ⟨j, k, rfl, beq_iff_eq.mp (List.mem_filter.mp hk).2⟩
  · rintro ⟨j, k, rfl, h⟩
    exact ⟨j, by simp, List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨by simp, beq_iff_eq.mpr h⟩, rfl⟩⟩

theorem occurrences_nodup {v c : ℕ} (F : Formula v c) (i : Fin v) (b : Bool) :
    (varOccurrences F i b).Nodup := by
  rw [varOccurrences, List.nodup_flatMap]
  constructor
  · intro j _
    apply List.Nodup.map (fun k k' h => by injection h)
    exact (List.nodup_finRange 3).filter _
  · apply (List.nodup_finRange c).imp
    intro j j' h
    apply List.disjoint_left.mpr
    intro x hx hy
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨k', _, heq⟩ := List.mem_map.mp hy
    exact h (Vertex.occurrence.inj heq).1.symm

theorem variableChain_nodup {v c : ℕ} (F : Formula v c) (i : Fin v) (b : Bool) :
    (variableChain F i b).Nodup := by
  rw [variableChain_eq, List.nodup_cons, List.nodup_append']
  have hdistinct : i.castSucc ≠ i.succ := by
    intro h
    have hval := congrArg Fin.val h
    simp at hval
  have hnot (j : Fin (v + 1)) : Vertex.variable j ∉ varOccurrences F i b := by
    intro h
    obtain ⟨k, l, heq, _⟩ := mem_varOccurrences.mp h
    cases heq
  refine ⟨?_, occurrences_nodup F i b, List.nodup_singleton _, ?_⟩
  · exact fun h => (List.mem_append.mp h).elim (hnot _) (fun h => by
      exact hdistinct (by simpa only [List.mem_singleton, Vertex.variable.injEq] using h))
  · apply List.disjoint_left.mpr
    intro x hx hy
    rw [List.mem_singleton] at hy
    exact hnot _ (hy ▸ hx)

private theorem variable_initial_neighbor {v c : ℕ} {F : Formula v c} {y : Vertex v c}
    (h : available F false Vertex.start y) : y = Vertex.variable 0 := by
  rcases h with h | h | ⟨i, b, h⟩
  · exact (show Vertex.start ≠ y ∧ y = Vertex.variable 0 by simpa [HasEdge] using h).2
  · have hm := (hasEdge_members h).1
    simp at hm
  · have hm := (hasEdge_members h).1
    simp [variableChain_eq, mem_varOccurrences] at hm

private theorem clause_initial_neighbor {v c : ℕ} {F : Formula v c} {y : Vertex v c}
    (h : available F true Vertex.start y) : y = Vertex.clause 0 := by
  rcases h with h | h | ⟨j, k, h⟩
  · exact (show Vertex.start ≠ y ∧ y = Vertex.clause 0 by simpa [HasEdge] using h).2
  · have hm := (hasEdge_members h).1
    simp at hm
  · have hm := (hasEdge_members h).1
    simp [clauseChain] at hm

theorem no_valid_in_both_periods {v c : ℕ} (F : Formula v c) :
    ¬ ∃ p, ∀ period : Bool, Valid F period p := by
  rintro ⟨p, hp⟩
  have hfalse := hp false
  have htrue := hp true
  cases p with
  | nil => simp [Valid] at hfalse
  | cons x l =>
    have hx : x = Vertex.start := Option.some.inj hfalse.2.1
    subst x
    cases l with
    | nil => have hf := hfalse.2.2.1; simp at hf
    | cons y l =>
      have hm : (Vertex.start, y) ∈ (Vertex.start :: y :: l).zip (Vertex.start :: y :: l).tail := by
        rw [zip_tail_cons_cons]
        simp
      have hv := variable_initial_neighbor (hfalse.2.2.2 _ hm)
      have hc := clause_initial_neighbor (htrue.2.2.2 _ hm)
      cases hv.symm.trans hc

end TemporalPaths

open OMA.S_mo_370310

namespace TemporalPaths

theorem zip_tail_ne_of_nodup {V : Type*} {l : List V} (hl : l.Nodup)
    {x y : V} (h : (x, y) ∈ l.zip l.tail) : x ≠ y := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    cases l with
    | nil => simp at h
    | cons b t =>
      rw [zip_tail_cons_cons, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · intro heq
        exact (List.nodup_cons.mp hl).1 (by simp [heq])
      · exact ih (List.nodup_cons.mp hl).2 h

def safeGraph {v c : ℕ} (F : Formula v c) (period : Bool) (safe : Vertex v c → Prop) :
    SimpleGraph (Vertex v c) where
  Adj x y := available F period x y ∧ safe x ∧ safe y
  symm := ⟨fun _ _ h => ⟨available_symm F period h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h => available_ne h.1 rfl⟩

theorem safeGraph_adj {v c : ℕ} {F : Formula v c} {period : Bool} {safe : Vertex v c → Prop}
    {x y : Vertex v c} : (safeGraph F period safe).Adj x y ↔
      available F period x y ∧ safe x ∧ safe y := Iff.rfl

theorem reachable_of_list {V : Type*} {G : SimpleGraph V} {l : List V} {a b : V}
    (ha : l.head? = some a) (hb : l.getLast? = some b) (hchain : List.IsChain G.Adj l) :
    G.Reachable a b := by
  have hne : l ≠ [] := by
    intro h
    subst l
    simp at ha
  have hha : l.head hne = a := Option.some.inj ((List.head?_eq_some_head hne).symm.trans ha)
  have hhb : l.getLast hne = b := Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hb)
  exact ⟨(SimpleGraph.Walk.ofSupport l hne hchain).copy hha hhb⟩

theorem reachable_fin_last {V : Type*} {G : SimpleGraph V} {n : ℕ} (f : Fin (n + 1) → V)
    (h : ∀ i : Fin n, G.Reachable (f i.castSucc) (f i.succ)) :
    G.Reachable (f 0) (f (Fin.last n)) := by
  exact Fin.induction (motive := fun j => G.Reachable (f 0) (f j))
    (SimpleGraph.Reachable.refl _) (fun i hi => hi.trans (h i)) (Fin.last n)

private theorem safe_of_mem_walk {v c : ℕ} {F : Formula v c} {period : Bool}
    {safe : Vertex v c → Prop} {a b : Vertex v c} (p : (safeGraph F period safe).Walk a b)
    (ha : safe a) : ∀ x ∈ p.support, safe x := by
  induction p with
  | nil => simpa using ha
  | cons h p ih =>
    intro x hx
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ha
    · exact ih (safeGraph_adj.mp h).2.2 x hx

theorem safe_valid_of_reachable {v c : ℕ} {F : Formula v c} {period : Bool}
    {safe : Vertex v c → Prop} (h : (safeGraph F period safe).Reachable Vertex.start Vertex.finish)
    (hs : safe Vertex.start) : ∃ p, Valid F period p ∧ ∀ x ∈ p, safe x := by
  obtain ⟨w⟩ := h
  let w' := w.bypass
  refine ⟨w'.support, ⟨w.bypass_isPath.support_nodup, ?_, ?_, ?_⟩, safe_of_mem_walk w' hs⟩
  · simp only [List.head?_eq_some_head w'.support_ne_nil, SimpleGraph.Walk.head_support]
  · simp only [List.getLast?_eq_some_getLast w'.support_ne_nil, SimpleGraph.Walk.getLast_support]
  · exact (chain_iff_zip w'.support).mp (w'.isChain_adj_support.imp fun _ _ h => (safeGraph_adj.mp h).1)

def assignmentSafe {v c : ℕ} (F : Formula v c) (σ : Fin v → Bool) (period : Bool) :
    Vertex v c → Prop
  | .start | .finish => True
  | .variable _ => period = false
  | .clause _ => period = true
  | .occurrence j k =>
    if period then σ (F j k).1 = (F j k).2 else σ (F j k).1 ≠ (F j k).2

private theorem variableChain_safe {v c : ℕ} (F : Formula v c) (σ : Fin v → Bool) (i : Fin v) :
    ∀ x ∈ variableChain F i (!(σ i)), assignmentSafe F σ false x := by
  intro x hx
  rw [variableChain_eq, List.mem_cons, List.mem_append, List.mem_singleton] at hx
  rcases hx with rfl | hx | rfl
  · rfl
  · obtain ⟨j, k, rfl, heq⟩ := mem_varOccurrences.mp hx
    simp [assignmentSafe, heq]
  · rfl

private theorem clauseChain_nodup {v c : ℕ} (j : Fin c) (k : Fin 3) :
    (clauseChain (v := v) j k).Nodup := by
  have h : j.castSucc ≠ j.succ := by
    intro heq
    have hv := congrArg Fin.val heq
    simp at hv
  simpa [clauseChain] using h

private theorem clauseChain_safe {v c : ℕ} (F : Formula v c) (σ : Fin v → Bool)
    (j : Fin c) (k : Fin 3) (h : σ (F j k).1 = (F j k).2) :
    ∀ x ∈ clauseChain j k, assignmentSafe F σ true x := by
  intro x hx
  simp only [clauseChain, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> simp [assignmentSafe, h]

private theorem reachable_variableChain {v c : ℕ} (F : Formula v c) (σ : Fin v → Bool)
    (i : Fin v) : (safeGraph F false (assignmentSafe F σ false)).Reachable
      (Vertex.variable i.castSucc) (Vertex.variable i.succ) := by
  let l := variableChain F i (!(σ i))
  have hl : l.Nodup := variableChain_nodup F i _
  apply reachable_of_list (l := l)
  · simp [l, variableChain_eq]
  · change (variableChain F i (!(σ i))).getLast? = some (Vertex.variable i.succ)
    rw [variableChain_eq, ← List.cons_append, List.getLast?_append_of_ne_nil _ (by simp)]
    rfl
  rw [chain_iff_zip]
  intro e he
  have hne := zip_tail_ne_of_nodup hl he
  have hm := zip_tail_mem he
  exact safeGraph_adj.mpr ⟨Or.inr (Or.inr ⟨i, !(σ i), hne, Or.inl he⟩),
    variableChain_safe F σ i _ hm.1, variableChain_safe F σ i _ hm.2⟩

private theorem reachable_clauseChain {v c : ℕ} (F : Formula v c) (σ : Fin v → Bool)
    (j : Fin c) (k : Fin 3) (h : σ (F j k).1 = (F j k).2) :
    (safeGraph F true (assignmentSafe F σ true)).Reachable
      (Vertex.clause j.castSucc) (Vertex.clause j.succ) := by
  let l := clauseChain (v := v) j k
  have hl : l.Nodup := clauseChain_nodup j k
  apply reachable_of_list (l := l)
  · rfl
  · rfl
  rw [chain_iff_zip]
  intro e he
  have hne := zip_tail_ne_of_nodup hl he
  have hm := zip_tail_mem he
  exact safeGraph_adj.mpr ⟨Or.inr (Or.inr ⟨j, k, hne, Or.inl he⟩),
    clauseChain_safe F σ j k h _ hm.1, clauseChain_safe F σ j k h _ hm.2⟩

private theorem reachable_variable_path {v c : ℕ} (F : Formula v c) (σ : Fin v → Bool) :
    (safeGraph F false (assignmentSafe F σ false)).Reachable Vertex.start Vertex.finish := by
  let G := safeGraph F false (assignmentSafe F σ false)
  have hs : G.Adj Vertex.start (Vertex.variable 0) :=
    safeGraph_adj.mpr ⟨Or.inl (by simp [HasEdge]), trivial, rfl⟩
  have hf : G.Adj (Vertex.variable (Fin.last v)) Vertex.finish :=
    safeGraph_adj.mpr ⟨Or.inr (Or.inl (by simp [HasEdge])), rfl, trivial⟩
  have hchain : G.Reachable (Vertex.variable 0) (Vertex.variable (Fin.last v)) :=
    reachable_fin_last Vertex.variable (reachable_variableChain F σ)
  exact hs.reachable.trans (hchain.trans hf.reachable)

private theorem reachable_clause_path {v c : ℕ} (F : Formula v c) (σ : Fin v → Bool)
    (hσ : ∀ j, ∃ k, σ (F j k).1 = (F j k).2) :
    (safeGraph F true (assignmentSafe F σ true)).Reachable Vertex.start Vertex.finish := by
  let G := safeGraph F true (assignmentSafe F σ true)
  have hs : G.Adj Vertex.start (Vertex.clause 0) :=
    safeGraph_adj.mpr ⟨Or.inl (by simp [HasEdge]), trivial, rfl⟩
  have hf : G.Adj (Vertex.clause (Fin.last c)) Vertex.finish :=
    safeGraph_adj.mpr ⟨Or.inr (Or.inl (by simp [HasEdge])), rfl, trivial⟩
  have hchain : G.Reachable (Vertex.clause 0) (Vertex.clause (Fin.last c)) := by
    apply reachable_fin_last Vertex.clause
    intro j
    obtain ⟨k, hk⟩ := hσ j
    exact reachable_clauseChain F σ j k hk
  exact hs.reachable.trans (hchain.trans hf.reachable)

theorem paths_of_satisfiable {v c : ℕ} {F : Formula v c} (h : Satisfiable F) :
    ∃ p q, DisjointInside p q ∧ ∀ period : Bool, Valid F period p ∨ Valid F period q := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨p, hp, hps⟩ := safe_valid_of_reachable (reachable_variable_path F σ) trivial
  obtain ⟨q, hq, hqs⟩ := safe_valid_of_reachable (reachable_clause_path F σ hσ) trivial
  refine ⟨p, q, ?_, fun b => by cases b; exact Or.inl hp; exact Or.inr hq⟩
  intro x hxp hxq
  have h1 := hps x hxp
  have h2 := hqs x hxq
  cases x <;> simp [assignmentSafe] at *
  exact h1 h2

end TemporalPaths

open OMA.S_mo_370310

namespace TemporalPaths

private theorem all_of_chain {V : Type*} {P : V → Prop} {p : List V}
    (hchain : List.IsChain (fun x y => P x → P y) p)
    (hhead : ∀ x, p.head? = some x → P x) : ∀ x ∈ p, P x := by
  induction p with
  | nil => simp
  | cons a l ih =>
    have ha : P a := hhead a rfl
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · cases l with
      | nil => simp at hx
      | cons b t =>
        exact ih hchain.of_cons (fun y hy => by
          have hb : y = b := (Option.some.inj hy).symm
          subst y
          exact hchain.rel ha) x hx

theorem finish_of_invariant {v c : ℕ} {F : Formula v c} {period : Bool}
    {p : List (Vertex v c)} (hp : Valid F period p) (P : Vertex v c → Prop)
    (hs : P Vertex.start)
    (hstep : ∀ x ∈ p, ∀ y ∈ p, available F period x y → P x → P y) :
    P Vertex.finish := by
  have hchain : List.IsChain (fun x y => P x → P y) p := by
    rw [chain_iff_zip]
    intro e he
    have hm := zip_tail_mem he
    exact hstep e.1 hm.1 e.2 hm.2 (hp.2.2.2 e he)
  have hne : p ≠ [] := by
    intro he
    have hs' := hp.2.1
    simp [he] at hs'
  have hf : p.getLast hne = Vertex.finish :=
    Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hp.2.2.1)
  have hhead (x) (hx : p.head? = some x) : P x := by
    have h : x = Vertex.start := Option.some.inj (hx.symm.trans hp.2.1)
    simpa only [h] using hs
  exact all_of_chain hchain hhead Vertex.finish (by simpa only [hf] using List.getLast_mem hne)

private def clauseCut {v c : ℕ} (j : Fin c) (x : Vertex v c) : Prop :=
  match x with
  | .start => True
  | .finish => False
  | .clause i => i.val ≤ j.val
  | .occurrence k _ => k < j
  | .variable _ => False

private theorem clause_cut_on_other_chain {v c : ℕ} {j k : Fin c} (hkj : k ≠ j)
    (i : Fin 3) {x : Vertex v c} (hx : x ∈ clauseChain k i) :
    clauseCut j x ↔ k < j := by
  simp only [clauseChain, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · change k.val ≤ j.val ↔ k < j
    omega
  · rfl
  · change k.val + 1 ≤ j.val ↔ k < j
    omega

private theorem clause_occurrence_at_edge {v c : ℕ} {j : Fin c} {k : Fin 3} {x y : Vertex v c}
    (h : HasEdge (clauseChain j k) x y) : x = Vertex.occurrence j k ∨ y = Vertex.occurrence j k := by
  let a : Vertex v c := Vertex.clause j.castSucc
  let b : Vertex v c := Vertex.clause j.succ
  let o : Vertex v c := Vertex.occurrence j k
  change x ≠ y ∧ ((x, y) ∈ [(a, o), (o, b)] ∨ (y, x) ∈ [(a, o), (o, b)]) at h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  change x = o ∨ y = o
  tauto

theorem clause_occurrence_in_valid {v c : ℕ} {F : Formula v c} {p : List (Vertex v c)}
    (hp : Valid F true p) (j : Fin c) : ∃ k, Vertex.occurrence j k ∈ p := by
  by_contra! hmiss
  apply finish_of_invariant hp (clauseCut j) trivial
  intro x hx y hy hxy hxcut
  rcases hxy with h | h | ⟨k, i, h⟩
  · obtain ⟨_, hm⟩ := hasEdge_members h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> simp [clauseCut]
  · obtain ⟨hm, _⟩ := hasEdge_members h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have hj := j.isLt
      simp only [clauseCut, Fin.val_last] at hxcut
      omega
    · exact hxcut.elim
  · by_cases hkj : k = j
    · subst k
      rcases clause_occurrence_at_edge h with rfl | rfl
      · exact (hmiss i hx).elim
      · exact (hmiss i hy).elim
    · obtain ⟨hmx, hmy⟩ := hasEdge_members h
      exact (clause_cut_on_other_chain hkj i hmy).2
        ((clause_cut_on_other_chain hkj i hmx).1 hxcut)

theorem adjacent_idxOf {V : Type*} [BEq V] [LawfulBEq V] {p : List V} (hp : p.Nodup)
    {x y : V} (h : (x, y) ∈ p.zip p.tail) : p.idxOf y = p.idxOf x + 1 := by
  obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp h
  simp only [List.getElem_zip, List.getElem_tail, Prod.mk.injEq] at heq
  obtain ⟨hx, hy⟩ := heq
  rw [← hx, ← hy, hp.idxOf_getElem, hp.idxOf_getElem]

theorem same_side_of_zip {V : Type*} [BEq V] [LawfulBEq V] {p : List V} (hp : p.Nodup)
    {x y z : V} (h : (x, y) ∈ p.zip p.tail) (hxz : x ≠ z) (hyz : y ≠ z) :
    (p.idxOf x < p.idxOf z ↔ p.idxOf y < p.idxOf z) := by
  obtain ⟨hx, hy⟩ := zip_tail_mem h
  have hnx : p.idxOf x ≠ p.idxOf z := fun h => hxz ((List.idxOf_inj hx).mp h)
  have hny : p.idxOf y ≠ p.idxOf z := fun h => hyz ((List.idxOf_inj hy).mp h)
  have hn := adjacent_idxOf hp h
  omega

end TemporalPaths

open OMA.S_mo_370310

namespace TemporalPaths

private def hole {v c : ℕ} (missing : Bool → Fin c × Fin 3) (b : Bool) : Vertex v c :=
  Vertex.occurrence (missing b).1 (missing b).2

private def variableCut {v c : ℕ} (F : Formula v c) (i : Fin v)
    (missing : Bool → Fin c × Fin 3) : Vertex v c → Prop
  | .start => True
  | .finish => False
  | .variable j => j.val ≤ i.val
  | .clause _ => False
  | .occurrence j k =>
      let lit := F j k
      if lit.1 = i then
        let l := variableChain F i lit.2
        l.idxOf (Vertex.occurrence j k) < l.idxOf (hole missing lit.2)
      else lit.1 < i

private theorem cut_of_other_variable {v c : ℕ} {F : Formula v c}
    {i k : Fin v} (hki : k ≠ i) (missing : Bool → Fin c × Fin 3) (b : Bool)
    {x : Vertex v c} (hx : x ∈ variableChain F k b) :
    variableCut F i missing x ↔ k < i := by
  rw [variableChain_eq, List.mem_cons, List.mem_append, List.mem_singleton] at hx
  rcases hx with rfl | hx | rfl
  · change k.val ≤ i.val ↔ k < i
    omega
  · obtain ⟨j, a, rfl, heq⟩ := mem_varOccurrences.mp hx
    simp [variableCut, heq, hki]
  · change k.val + 1 ≤ i.val ↔ k < i
    omega

private theorem variableChain_last_index {v c : ℕ} (F : Formula v c) (i : Fin v) (b : Bool) :
    (variableChain F i b).idxOf (Vertex.variable i.succ) = (variableChain F i b).length - 1 := by
  let l := variableChain F i b
  have hn : l ≠ [] := by simp [l, variableChain_eq]
  have hlast : l.getLast? = some (Vertex.variable i.succ) := by
    change (variableChain F i b).getLast? = some (Vertex.variable i.succ)
    rw [variableChain_eq, ← List.cons_append, List.getLast?_append_of_ne_nil _ (by simp)]
    rfl
  have hval : l.getLast hn = Vertex.variable i.succ :=
    Option.some.inj ((List.getLast?_eq_some_getLast hn).symm.trans hlast)
  change l.idxOf (Vertex.variable i.succ) = l.length - 1
  rw [← hval, List.getLast_eq_getElem, (variableChain_nodup F i b).idxOf_getElem]

private theorem cut_of_distinguished_variable {v c : ℕ} {F : Formula v c}
    {i : Fin v} (missing : Bool → Fin c × Fin 3) (b : Bool)
    (hmiss : hole (v := v) missing b ∈ varOccurrences F i b)
    {x : Vertex v c} (hx : x ∈ variableChain F i b) :
    variableCut F i missing x ↔
      (variableChain F i b).idxOf x < (variableChain F i b).idxOf (hole missing b) := by
  rw [variableChain_eq, List.mem_cons, List.mem_append, List.mem_singleton] at hx
  rcases hx with rfl | hx | rfl
  · have hhead : (variableChain F i b).idxOf (Vertex.variable i.castSucc) = 0 := by
      simp [variableChain_eq]
    have hpositive : 0 < (variableChain F i b).idxOf (hole missing b) := by
      rw [variableChain_eq, List.idxOf_cons_ne _ (by simp [hole])]
      omega
    exact iff_of_true (show i.val ≤ i.val from le_rfl) (hhead.symm ▸ hpositive)
  · obtain ⟨j, k, rfl, heq⟩ := mem_varOccurrences.mp hx
    simp [variableCut, heq]
  · rw [variableChain_last_index]
    have hm : hole (v := v) missing b ∈ variableChain F i b := by
      rw [variableChain_eq, List.mem_cons, List.mem_append]
      exact Or.inr (Or.inl hmiss)
    have hlt := List.idxOf_lt_length_iff.mpr hm
    change (i.val + 1 ≤ i.val) ↔ _
    omega

private theorem variable_cut_preserved {v c : ℕ} {F : Formula v c} {p : List (Vertex v c)}
    (i : Fin v) (missing : Bool → Fin c × Fin 3)
    (hmem : ∀ b, hole (v := v) missing b ∈ varOccurrences F i b)
    (hnot : ∀ b, hole missing b ∉ p) :
    ∀ x ∈ p, ∀ y ∈ p, available F false x y → variableCut F i missing x → variableCut F i missing y := by
  intro x hx y hy hxy hxcut
  rcases hxy with h | h | ⟨k, b, h⟩
  · obtain ⟨_, hm⟩ := hasEdge_members h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> simp [variableCut]
  · obtain ⟨hm, _⟩ := hasEdge_members h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have hi := i.isLt
      simp only [variableCut, Fin.val_last] at hxcut
      omega
    · exact hxcut.elim
  · obtain ⟨hmx, hmy⟩ := hasEdge_members h
    by_cases hki : k = i
    · subst k
      have hnx : x ≠ hole missing b := fun h => hnot b (h ▸ hx)
      have hny : y ≠ hole missing b := fun h => hnot b (h ▸ hy)
      have hside : (variableChain F i b).idxOf x < (variableChain F i b).idxOf (hole missing b) ↔
          (variableChain F i b).idxOf y < (variableChain F i b).idxOf (hole missing b) := by
        rcases h.2 with h | h
        · exact same_side_of_zip (variableChain_nodup F i b) h hnx hny
        · exact (same_side_of_zip (variableChain_nodup F i b) h hny hnx).symm
      exact (cut_of_distinguished_variable missing b (hmem b) hmy).mpr
        (hside.mp ((cut_of_distinguished_variable missing b (hmem b) hmx).mp hxcut))
    · exact (cut_of_other_variable hki missing b hmy).mpr
        ((cut_of_other_variable hki missing b hmx).mp hxcut)

theorem sign_occurrences_in_valid {v c : ℕ} {F : Formula v c} {p : List (Vertex v c)}
    (hp : Valid F false p) (i : Fin v) :
    ∃ b, ∀ j k, F j k = (i, b) → Vertex.occurrence j k ∈ p := by
  classical
  by_contra! h
  have hchoose (b : Bool) : ∃ jk : Fin c × Fin 3,
      F jk.1 jk.2 = (i, b) ∧ Vertex.occurrence jk.1 jk.2 ∉ p := by
    obtain ⟨j, k, hjk, hm⟩ := h b
    exact ⟨(j,k), hjk, hm⟩
  choose missing heq hnot using hchoose
  have hmem (b) : hole (v := v) missing b ∈ varOccurrences F i b :=
    mem_varOccurrences.mpr ⟨(missing b).1, (missing b).2, rfl, heq b⟩
  exact finish_of_invariant hp (variableCut F i missing) trivial
    (variable_cut_preserved i missing hmem hnot)

private theorem satisfiable_of_separated {v c : ℕ} {F : Formula v c}
    {p q : List (Vertex v c)} (hp : Valid F false p) (hq : Valid F true q)
    (hd : DisjointInside p q) : Satisfiable F := by
  classical
  choose b hb using sign_occurrences_in_valid hp
  refine ⟨fun i => !(b i), ?_⟩
  intro j
  obtain ⟨k, hk⟩ := clause_occurrence_in_valid hq j
  refine ⟨k, ?_⟩
  by_contra hn
  have he : (F j k).2 = b (F j k).1 := by
    cases hb' : b (F j k).1 <;> cases hl : (F j k).2 <;> simp_all
  have hPair : F j k = ((F j k).1, b (F j k).1) := Prod.ext rfl he
  have hm := hb (F j k).1 j k hPair
  have hEnd := hd _ hm hk
  rcases hEnd with hStart | hFinish
  · cases hStart
  · cases hFinish

theorem satisfiable_of_paths {v c : ℕ} {F : Formula v c}
    (h : ∃ p q, DisjointInside p q ∧ ∀ period : Bool, Valid F period p ∨ Valid F period q) :
    Satisfiable F := by
  obtain ⟨p, q, hd, h⟩ := h
  rcases h false with hpf | hqf <;> rcases h true with hpt | hqt
  · exact (no_valid_in_both_periods F ⟨p, fun b => by cases b; exact hpf; exact hpt⟩).elim
  · exact satisfiable_of_separated hpf hqt hd
  · exact satisfiable_of_separated hqf hpt (fun x hq hp => hd x hp hq)
  · exact (no_valid_in_both_periods F ⟨q, fun b => by cases b; exact hqf; exact hqt⟩).elim

end TemporalPaths

theorem OMA.solution : type_of% @OMA.S_mo_370310.main := by
  intro v c F
  exact ⟨TemporalPaths.no_valid_in_both_periods F,
    TemporalPaths.paths_of_satisfiable, TemporalPaths.satisfiable_of_paths⟩
