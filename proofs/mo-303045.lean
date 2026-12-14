import OMAStatements.S_mo_303045

namespace OMA.Mo303045

open OMA.S_mo_303045

private def arity5 : Fin 5 → ℕ := ![0, 1, 0, 0, 1]

private def t2 : Term arity5 := .agent 2 Fin.elim0

private lemma sum_arity_zero {n : ℕ} (hn : n = 0) (f : Fin n → ℕ) : ∑ i, f i = 0 := by
  subst hn; simp

private lemma sum_arity_one {n : ℕ} (hn : n = 1) (f : Fin n → ℕ) :
    ∑ i, f i = f ⟨0, by omega⟩ := by
  subst hn; simp

private lemma ofFn_arity_zero {α : Type} {n : ℕ} (hn : n = 0) (f : Fin n → α) :
    List.ofFn f = [] := by
  subst hn; simp

private lemma ofFn_arity_one {α : Type} {n : ℕ} (hn : n = 1) (f : Fin n → α) :
    List.ofFn f = [f ⟨0, by omega⟩] := by
  subst hn; simp [List.ofFn_succ]

private lemma t2_names (x : ℕ) : t2.names x = 0 := by
  simp only [t2, Term.names, sum_arity_zero (show arity5 2 = 0 by decide)]

private lemma term_rename_refl : ∀ t : Term arity5, t.rename (Equiv.refl ℕ) = t
  | .var _ => rfl
  | .agent _ args => by
    simp only [Term.rename]
    congr 1
    funext i
    exact term_rename_refl (args i)

private def rule5 (a b : Fin 5) : Option (Pattern a b arity5) :=
  if h01 : a = 0 ∧ b = 1 then
    some ⟨fun i => (h01.1 ▸ i).elim0, fun _ => t2⟩
  else if h34 : a = 3 ∧ b = 4 then
    some ⟨fun i => (h34.1 ▸ i).elim0, fun _ => t2⟩
  else none

private def S5 : System arity5 where
  rule := rule5
  uniqueOrientation := by
    intro a b hne hs
    fin_cases a <;> fin_cases b <;> simp_all [rule5]
  linear := by
    intro a b p hp x
    fin_cases a <;> fin_cases b <;> simp [rule5] at hp
    · subst hp
      simp [Pattern.names, t2_names,
        sum_arity_zero (show arity5 0 = 0 by decide)]
    · subst hp
      simp [Pattern.names, t2_names,
        sum_arity_zero (show arity5 3 = 0 by decide)]

private def c₁ : Config arity5 :=
  ⟨[.var 0], [(.agent 0 Fin.elim0, .agent 1 (fun _ => .var 0))]⟩

private def c₂ : Config arity5 :=
  ⟨[.var 0], [(.agent 3 Fin.elim0, .agent 4 (fun _ => .var 0))]⟩

private def c_target : Config arity5 :=
  ⟨[t2], []⟩

private def mid : Config arity5 :=
  ⟨[.var 0], [(.var 0, t2)]⟩

private lemma c₁_linear : c₁.Linear := by
  intro x
  simp [c₁, Config.names, Term.names,
    sum_arity_zero (show arity5 0 = 0 by decide),
    sum_arity_one (show arity5 1 = 1 by decide)]
  split_ifs <;> omega

private lemma c₂_linear : c₂.Linear := by
  intro x
  simp [c₂, Config.names, Term.names,
    sum_arity_zero (show arity5 3 = 0 by decide),
    sum_arity_one (show arity5 4 = 1 by decide)]
  split_ifs <;> omega

private lemma c_target_linear : c_target.Linear := by
  intro x
  simp [c_target, Config.names, t2_names]

private lemma mid_linear : mid.Linear := by
  intro x
  simp [mid, Config.names, Term.names, t2_names]
  split_ifs <;> omega

private lemma reaches_c₁ : Reaches S5 c₁ c_target := by
  have h1 : Move S5 c₁ mid := by
    have hrule : S5.rule 0 1 = some ⟨fun i => i.elim0, fun _ => t2⟩ := by
      simp [S5, rule5]
    have hmove := Move.interact (S := S5) (I := [.var 0]) (E := []) (a := 0) (b := 1)
      (args := Fin.elim0) (args' := fun _ => .var 0) hrule (Equiv.refl ℕ) (by
        intro x hx
        exfalso
        apply hx
        simp [Pattern.names, t2_names,
          sum_arity_zero (show arity5 0 = 0 by decide),
          sum_arity_one (show arity5 1 = 1 by decide)])
    rw [ofFn_arity_zero (show arity5 0 = 0 by decide),
      ofFn_arity_one (show arity5 1 = 1 by decide),
      List.nil_append, List.append_nil, term_rename_refl] at hmove
    exact hmove
  have h2 : Move S5 mid c_target :=
    Move.collect (I := []) (J := []) (E := []) (x := 0) (u := t2)
      (t := .var 0) (t' := t2) Term.SubstOnce.here
  exact Relation.ReflTransGen.head ⟨h1, c₁_linear, mid_linear⟩
    (Relation.ReflTransGen.single ⟨h2, mid_linear, c_target_linear⟩)

private lemma reaches_c₂ : Reaches S5 c₂ c_target := by
  have h1 : Move S5 c₂ mid := by
    have hrule : S5.rule 3 4 = some ⟨fun i => i.elim0, fun _ => t2⟩ := by
      simp [S5, rule5]
    have hmove := Move.interact (S := S5) (I := [.var 0]) (E := []) (a := 3) (b := 4)
      (args := Fin.elim0) (args' := fun _ => .var 0) hrule (Equiv.refl ℕ) (by
        intro x hx
        exfalso
        apply hx
        simp [Pattern.names, t2_names,
          sum_arity_zero (show arity5 3 = 0 by decide),
          sum_arity_one (show arity5 4 = 1 by decide)])
    rw [ofFn_arity_zero (show arity5 3 = 0 by decide),
      ofFn_arity_one (show arity5 4 = 1 by decide),
      List.nil_append, List.append_nil, term_rename_refl] at hmove
    exact hmove
  have h2 : Move S5 mid c_target :=
    Move.collect (I := []) (J := []) (E := []) (x := 0) (u := t2)
      (t := .var 0) (t' := t2) Term.SubstOnce.here
  exact Relation.ReflTransGen.head ⟨h1, c₂_linear, mid_linear⟩
    (Relation.ReflTransGen.single ⟨h2, mid_linear, c_target_linear⟩)

private def termCount (k : Fin 5) : Term arity5 → ℕ
  | .var _ => 0
  | .agent a args => (if a = k then 1 else 0) + ∑ i, termCount k (args i)

private def configCount (k : Fin 5) (cfg : Config arity5) : ℕ :=
  (cfg.interface.map (termCount k)).sum +
    (cfg.equations.map (fun e => termCount k e.1 + termCount k e.2)).sum

private lemma termCount_rename (k : Fin 5) (ρ : ℕ → ℕ) :
    ∀ t : Term arity5, termCount k (t.rename ρ) = termCount k t
  | .var _ => rfl
  | .agent a args => by
    simp only [Term.rename, termCount]
    congr 1
    exact Finset.sum_congr rfl fun i _ => termCount_rename k ρ (args i)

private lemma configCount_rename (k : Fin 5) (ρ : ℕ → ℕ) (cfg : Config arity5) :
    configCount k (cfg.rename ρ) = configCount k cfg := by
  simp [configCount, Config.rename, List.map_map, Function.comp_def, termCount_rename]

private lemma termCount_subst (k : Fin 5) {x : ℕ} {u t t' : Term arity5}
    (h : Term.SubstOnce x u t t') :
    termCount k t' = termCount k t + termCount k u := by
  induction h with
  | here => simp [termCount]
  | @down a args i t h ih =>
    simp only [termCount]
    have h1 : ∑ j, termCount k (Function.update args i t j) =
        termCount k t + ∑ j ∈ Finset.univ.erase i, termCount k (args j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have h2 : ∑ j, termCount k (args j) =
        termCount k (args i) + ∑ j ∈ Finset.univ.erase i, termCount k (args j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    omega

private lemma map_ofFn {α β : Type} {n : ℕ} (g : α → β) (f : Fin n → α) :
    (List.ofFn f).map g = List.ofFn (g ∘ f) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.ofFn_succ, ih]; rfl

private lemma sum_ofFn {n : ℕ} (f : Fin n → ℕ) : (List.ofFn f).sum = ∑ i, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.ofFn_succ, Fin.sum_univ_succ, ih]

private lemma termCount_t2_2 : termCount 2 t2 = 1 := by
  simp only [t2, termCount, sum_arity_zero (show arity5 2 = 0 by decide)]
  decide

private lemma termCount_t2_3 : termCount 3 t2 = 0 := by
  simp only [t2, termCount, sum_arity_zero (show arity5 2 = 0 by decide)]
  decide

private lemma c1_count2 : configCount 2 c₁ = 0 := by
  simp only [c₁, configCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    termCount, sum_arity_zero (show arity5 0 = 0 by decide),
    sum_arity_one (show arity5 1 = 1 by decide)]
  decide

private lemma c1_count3 : configCount 3 c₁ = 0 := by
  simp only [c₁, configCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    termCount, sum_arity_zero (show arity5 0 = 0 by decide),
    sum_arity_one (show arity5 1 = 1 by decide)]
  decide

private lemma c2_count3 : configCount 3 c₂ = 1 := by
  simp only [c₂, configCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    termCount, sum_arity_zero (show arity5 3 = 0 by decide),
    sum_arity_one (show arity5 4 = 1 by decide)]
  decide

private lemma rule5_eq_some {a b : Fin 5} {p : Pattern a b arity5}
    (h : rule5 a b = some p) :
    (a = 0 ∧ b = 1) ∨ (a = 3 ∧ b = 4) := by
  by_cases h01 : a = 0 ∧ b = 1
  · exact Or.inl h01
  · by_cases h34 : a = 3 ∧ b = 4
    · exact Or.inr h34
    · simp [rule5, h01, h34] at h

private lemma move_counts {s t : Config arity5} (h : Move S5 s t) :
    configCount 3 t ≤ configCount 3 s ∧
      configCount 2 s + configCount 3 s ≤ configCount 2 t + configCount 3 t := by
  cases h with
  | @permute I E E' hp =>
    have heq : ∀ k, configCount k ⟨I, E⟩ = configCount k ⟨I, E'⟩ := fun k => by
      simp only [configCount]
      rw [(hp.map _).sum_eq]
    rw [heq 2, heq 3]
    exact ⟨le_rfl, le_rfl⟩
  | flipEq =>
    simp only [configCount, List.map_cons, List.sum_cons]
    omega
  | rename _ _ =>
    rw [configCount_rename, configCount_rename]
    exact ⟨le_rfl, le_rfl⟩
  | collect hs =>
    have h2 := termCount_subst 2 hs
    have h3 := termCount_subst 3 hs
    simp [configCount, List.map_append, termCount]
    omega
  | indirect hs =>
    have h2 := termCount_subst 2 hs
    have h3 := termCount_subst 3 hs
    simp [configCount, termCount]
    omega
  | @interact I E a b args args' p hp ρ _ =>
    have hcount : ∀ k, configCount k ⟨I, List.ofFn (fun i => (args i, (p.left i).rename ρ)) ++
        List.ofFn (fun i => (args' i, (p.right i).rename ρ)) ++ E⟩ =
        (I.map (termCount k)).sum + (∑ i, termCount k (args i)) +
          (∑ i, termCount k (p.left i)) + (∑ i, termCount k (args' i)) +
          (∑ i, termCount k (p.right i)) +
          (E.map (fun e => termCount k e.1 + termCount k e.2)).sum := by
      intro k
      simp only [configCount, List.map_append, List.sum_append, map_ofFn, sum_ofFn,
        Function.comp_def, Finset.sum_add_distrib, termCount_rename]
      omega
    rcases rule5_eq_some hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [S5, rule5] at hp
      subst hp
      rw [hcount 2, hcount 3]
      simp only [configCount, List.map_cons, List.sum_cons, termCount,
        sum_arity_zero (show arity5 0 = 0 by decide),
        sum_arity_one (show arity5 1 = 1 by decide),
        termCount_t2_2, termCount_t2_3]
      have h02 : (if (0 : Fin 5) = 2 then 1 else 0) = 0 := by decide
      have h03 : (if (0 : Fin 5) = 3 then 1 else 0) = 0 := by decide
      have h12 : (if (1 : Fin 5) = 2 then 1 else 0) = 0 := by decide
      have h13 : (if (1 : Fin 5) = 3 then 1 else 0) = 0 := by decide
      omega
    · simp [S5, rule5] at hp
      subst hp
      rw [hcount 2, hcount 3]
      simp only [configCount, List.map_cons, List.sum_cons, termCount,
        sum_arity_zero (show arity5 3 = 0 by decide),
        sum_arity_one (show arity5 4 = 1 by decide),
        termCount_t2_2, termCount_t2_3, ite_true]
      have h32 : (if (3 : Fin 5) = 2 then 1 else 0) = 0 := by decide
      have h42 : (if (4 : Fin 5) = 2 then 1 else 0) = 0 := by decide
      have h43 : (if (4 : Fin 5) = 3 then 1 else 0) = 0 := by decide
      omega

private lemma reaches_counts {s t : Config arity5} (h : Reaches S5 s t) :
    configCount 3 t ≤ configCount 3 s ∧
      configCount 2 s + configCount 3 s ≤ configCount 2 t + configCount 3 t := by
  induction h with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | tail _ hstep ih =>
    have hm := move_counts hstep.1
    omega

end OMA.Mo303045

theorem OMA.solution : type_of% @OMA.S_mo_303045.main := by
  refine ⟨5, OMA.Mo303045.arity5, OMA.Mo303045.S5,
    OMA.Mo303045.c₁, OMA.Mo303045.c₂, OMA.Mo303045.c_target,
    OMA.Mo303045.c₁_linear, OMA.Mo303045.c₂_linear, OMA.Mo303045.c_target_linear,
    OMA.Mo303045.reaches_c₁, OMA.Mo303045.reaches_c₂, ?_⟩
  rintro ⟨d, _, hd1, hd2⟩
  have h1 := (OMA.Mo303045.reaches_counts hd1).2
  have h2 := (OMA.Mo303045.reaches_counts hd2).1
  rw [OMA.Mo303045.c1_count2, OMA.Mo303045.c1_count3] at h1
  rw [OMA.Mo303045.c2_count3] at h2
  omega
