import OMAReductions.R_Erdos982_erdos_982_R1_H2_R1_H1_R1

open private E982C.genA E982C.Atom E982C.cp E982C.enc E982C.Eq' E982C.others E982C.vs E982C.prs
  E982C.pairsOf E982C.subsets E982C.classCls E982C.ordCls E982C.code from OMAReductions.R_Erdos982_erdos_982_R1

open private OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1.caseCnf
  OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1.capLits
  OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1.inArc from OMAReductions.R_Erdos982_erdos_982_R1_H2_R1_H1_R1

namespace OMA.Sol_H2

open E982C

private abbrev inArc := OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1.inArc
private abbrev capLits := OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1.capLits
private abbrev caseCnf := OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1.caseCnf

private theorem subsets_of_sublist {α : Type} :
    ∀ {L S : List α} {k : ℕ}, S.Sublist L → S.length = k → S ∈ E982C.subsets k L
  | L, [], 0, _, _ => by cases L <;> simp [E982C.subsets]
  | [], _ :: _, _, h, _ => by cases h
  | x :: xs, S, k + 1, h, hl => by
    simp only [E982C.subsets, List.mem_append, List.mem_map]
    cases h with
    | cons _ h' => exact Or.inr (subsets_of_sublist h' hl)
    | cons_cons _ h' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      exact Or.inl ⟨_, subsets_of_sublist h' hl, rfl⟩
  | _, _ :: _, 0, _, hl => by simp at hl

private theorem cp_mem_prs (a b : Fin 12) (h : a ≠ b) : E982C.cp a b ∈ E982C.prs 12 := by
  revert a b h
  decide +kernel

private theorem cp_ne (a x y : Fin 12) (hxy : x ≠ y) (hxa : x ≠ a) (hya : y ≠ a) :
    E982C.cp a x ≠ E982C.cp a y := by
  revert a x y hxy hxa hya
  decide +kernel

private theorem eq'_comm (P Q : Fin 12 × Fin 12) (h : P ≠ Q) : E982C.Eq' P Q = E982C.Eq' Q P := by
  have hcode : E982C.code P ≠ E982C.code Q := by
    revert P Q h
    decide +kernel
  unfold E982C.Eq'
  split_ifs with h1 h2 h2
  · exact absurd (lt_trans h1 h2) (lt_irrefl _)
  · rfl
  · rfl
  · exfalso; apply hcode; omega

private theorem inArc_dichotomy (a b x y : Fin 12)
    (hx : inArc a b x = true) (hy : inArc a b y = true) (hxy : x ≠ y) :
    inArc x b y = true ∨ inArc y b x = true := by
  revert a b x y hx hy hxy
  decide +kernel

private theorem inArc_ne (a b x : Fin 12) (hx : inArc a b x = true) : x ≠ a ∧ x ≠ b ∧ a ≠ b := by
  revert a b x hx
  decide +kernel

private theorem mem_capLits (a b x y : Fin 12) (hx : inArc a b x = true)
    (hy : y = b ∨ inArc x b y = true) :
    (E982C.Atom.L (E982C.cp a x) (E982C.cp a y), true) ∈ capLits a b := by
  simp only [OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1.capLits, List.mem_flatMap, List.mem_finRange, true_and]
  refine ⟨x, a, y, ?_⟩
  simp [hx, hy]

private theorem refute_cap (bc : Fin 12 × Fin 12) (a b : Fin 12)
    (hab : (a, b) = (0, bc.1) ∨ (a, b) = (bc.1, bc.2) ∨ (a, b) = (bc.2, 0))
    (hlen : 5 ≤ ((E982C.others a).filter (fun y => inArc a b y)).length) :
    (caseCnf bc.1 bc.2).Unsat := by
  classical
  intro f
  by_contra hsat
  have hsat' : (caseCnf bc.1 bc.2).eval f = true := by
    cases h : (caseCnf bc.1 bc.2).eval f <;> simp_all
  dsimp only [caseCnf] at hsat'
  unfold OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1.caseCnf at hsat'
  rw [Std.Sat.CNF.eval_relabel] at hsat'
  set g := f ∘ E982C.enc
  simp only [Std.Sat.CNF.eval, Array.all_eq_true_iff_forall_mem, List.mem_toArray, List.mem_append,
    List.mem_map] at hsat'
  have hgen : ∀ cl ∈ (E982C.genA 12 5).clauses, cl.eval g = true := fun cl hcl =>
    hsat' cl (Or.inl (by simpa using hcl))
  have hcap : ∀ l ∈ capLits a b, g l.1 = l.2 := by
    intro l hl
    have hcl : Std.Sat.CNF.Clause.eval g [l] = true := by
      apply hsat' [l]
      right
      refine ⟨l, ?_, rfl⟩
      rcases hab with h | h | h <;> cases h
      · exact Or.inl (Or.inl hl)
      · exact Or.inl (Or.inr hl)
      · exact Or.inr hl
    simpa [Std.Sat.CNF.Clause.eval] using hcl
  let X := ((E982C.others a).filter (fun y => inArc a b y)).take 5
  have hXlen : X.length = 5 := by simp [X, hlen]
  have hXmem : ∀ y ∈ X, inArc a b y = true := fun y hy => by
    have hy' := List.mem_of_mem_take hy
    exact (List.mem_filter.mp hy').2
  obtain ⟨x0, hx0⟩ : ∃ x0, x0 ∈ X := by
    cases hX : X with
    | nil => simp [hX] at hXlen
    | cons x _ => exact ⟨x, by simp⟩
  have hne_ab : a ≠ b := (inArc_ne a b x0 (hXmem x0 hx0)).2.2
  let S := (E982C.others a).filter (fun y => decide (y = b ∨ y ∈ X))
  have hSsub : S.Sublist (E982C.others a) := List.filter_sublist
  have hSnd : S.Nodup := (E982C.vs_nodup.filter _).filter _
  have hSlen : S.length = 6 := by
    have hXnd : X.Nodup := ((E982C.vs_nodup.filter _).filter _).take
    have hb_notin : b ∉ X := fun hb => (inArc_ne a b b (hXmem b hb)).2.1 rfl
    rw [← List.toFinset_card_of_nodup hSnd]
    have hset : S.toFinset = insert b X.toFinset := by
      ext y
      simp only [S, List.mem_toFinset, List.mem_filter, E982C.others, E982C.vs, List.mem_finRange,
        true_and, bne_iff_ne, decide_eq_true_eq, Finset.mem_insert]
      constructor
      · rintro ⟨_, hy⟩
        exact hy
      · intro hy
        refine ⟨?_, hy⟩
        rcases hy with rfl | hy
        · exact hne_ab.symm
        · exact (inArc_ne a b y (hXmem y hy)).1
    rw [hset, Finset.card_insert_of_notMem (by simpa using hb_notin),
      List.toFinset_card_of_nodup hXnd, hXlen]
  have hcl_mem : ((E982C.pairsOf S).map (fun (u, w) => (E982C.Eq' (E982C.cp a u) (E982C.cp a w), true))) ∈
      E982C.classCls 12 5 := by
    simp only [E982C.classCls, List.mem_flatMap, List.mem_map]
    exact ⟨a, List.mem_finRange a, S, subsets_of_sublist hSsub hSlen, rfl⟩
  have hcl_eval : Std.Sat.CNF.Clause.eval g
      ((E982C.pairsOf S).map (fun (u, w) => (E982C.Eq' (E982C.cp a u) (E982C.cp a w), true))) = true := by
    apply hgen
    simp only [E982C.genA, List.mem_toArray, List.mem_append]
    exact Or.inl (Or.inl (Or.inr hcl_mem))
  simp only [Std.Sat.CNF.Clause.eval, List.any_map, List.any_eq_true] at hcl_eval
  obtain ⟨⟨u, w⟩, huw, heq⟩ := hcl_eval
  obtain ⟨huS, hwS, huw_ne⟩ := E982C.mem_pairsOf huw
  have hu_mem : u = b ∨ inArc a b u = true := by
    have h1 := (List.mem_filter.mp huS).2
    simp only [decide_eq_true_eq] at h1
    rcases h1 with rfl | h1
    · exact Or.inl rfl
    · exact Or.inr (hXmem u h1)
  have hw_mem : w = b ∨ inArc a b w = true := by
    have h1 := (List.mem_filter.mp hwS).2
    simp only [decide_eq_true_eq] at h1
    rcases h1 with rfl | h1
    · exact Or.inl rfl
    · exact Or.inr (hXmem w h1)
  have hne_uw : u ≠ w := fun h => huw_ne hSnd h
  have hne_ua : u ≠ a := by simpa [S, E982C.others, E982C.vs] using (List.mem_filter.mp huS).1
  have hne_wa : w ≠ a := by simpa [S, E982C.others, E982C.vs] using (List.mem_filter.mp hwS).1
  have hordered : ∃ x y : Fin 12, inArc a b x = true ∧ (y = b ∨ inArc x b y = true) ∧
      x ≠ y ∧ x ≠ a ∧ y ≠ a ∧ g (E982C.Eq' (E982C.cp a x) (E982C.cp a y)) = true := by
    have heq' : g (E982C.Eq' (E982C.cp a u) (E982C.cp a w)) = true := by simpa using heq
    rcases hu_mem with rfl | hu <;> rcases hw_mem with rfl | hw
    · exact absurd rfl hne_uw
    · exact ⟨w, u, hw, Or.inl rfl, hne_uw.symm, hne_wa, hne_ua, by
        rw [eq'_comm _ _ (cp_ne a w u hne_uw.symm hne_wa hne_ua)]; exact heq'⟩
    · exact ⟨u, w, hu, Or.inl rfl, hne_uw, hne_ua, hne_wa, heq'⟩
    · rcases inArc_dichotomy a b u w hu hw hne_uw with h | h
      · exact ⟨u, w, hu, Or.inr h, hne_uw, hne_ua, hne_wa, heq'⟩
      · exact ⟨w, u, hw, Or.inr h, hne_uw.symm, hne_wa, hne_ua, by
          rw [eq'_comm _ _ (cp_ne a w u hne_uw.symm hne_wa hne_ua)]; exact heq'⟩
  obtain ⟨x, y, hx_arc, hy_arc, hxy, hxa, hya, heq_xy⟩ := hordered
  have hlt_xy : g (E982C.Atom.L (E982C.cp a x) (E982C.cp a y)) = true :=
    hcap _ (mem_capLits a b x y hx_arc hy_arc)
  have hord_mem : [(E982C.Eq' (E982C.cp a x) (E982C.cp a y), false),
      (E982C.Atom.L (E982C.cp a x) (E982C.cp a y), false)] ∈ E982C.ordCls 12 := by
    simp only [E982C.ordCls, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    left
    refine ⟨E982C.cp a x, cp_mem_prs a x hxa.symm, E982C.cp a y, cp_mem_prs a y hya.symm, ?_⟩
    have hne_pq : (E982C.cp a x != E982C.cp a y) = true := bne_iff_ne.mpr (cp_ne a x y hxy hxa hya)
    simp [hne_pq]
  have hord_eval : Std.Sat.CNF.Clause.eval g
      [(E982C.Eq' (E982C.cp a x) (E982C.cp a y), false),
       (E982C.Atom.L (E982C.cp a x) (E982C.cp a y), false)] = true := by
    apply hgen
    simp only [E982C.genA, List.mem_toArray, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr hord_mem)))
  simp [Std.Sat.CNF.Clause.eval, heq_xy, hlt_xy] at hord_eval

private theorem has_five_cap :
    ∀ bc ∈ ([(1,1), (2,2), (3,3), (4,4), (5,5), (6,6), (7,7), (8,8), (9,9), (10,10), (11,11), (1,2),
      (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (2,4), (2,5), (2,6), (2,8), (2,9), (3,6)] :
      List (Fin 12 × Fin 12)),
    ∃ ab ∈ [(0, bc.1), (bc.1, bc.2), (bc.2, 0)],
      5 ≤ ((E982C.others ab.1).filter (fun y => inArc ab.1 ab.2 y)).length := by
  decide +kernel

theorem h2_sol : OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1.H2 := by
  intro bc hbc
  obtain ⟨⟨a, b⟩, hab, hlen⟩ := has_five_cap bc hbc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
  exact refute_cap bc a b hab hlen

end OMA.Sol_H2

theorem OMA.solution : OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1.H2 :=
  OMA.Sol_H2.h2_sol
