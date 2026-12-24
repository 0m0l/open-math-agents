import OMAStatements.S_arxiv_1806_11265

-- Same counterexample and argument as the merged proof by @caa1982.

open OMA.S_arxiv_1806_11265 Finset

namespace X2W

/-- Parent map of the tree: `1 = v` is the root, `0 = u` and `2 = w` its children,
`3, 4, 5` hang at `u`, `6, ..., 10` at `v`, `11, 12, 13` at `w`. -/
def par : Fin 14 → Fin 14 := ![1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2]

def T : SimpleGraph (Fin 14) := SimpleGraph.fromRel fun a b => par a = b

theorem T_adj (a b : Fin 14) : T.Adj a b ↔ a ≠ b ∧ (par a = b ∨ par b = a) :=
  SimpleGraph.fromRel_adj _ a b

instance : DecidableRel T.Adj := fun a b => decidable_of_iff _ (T_adj a b).symm

theorem depth : ∀ a : Fin 14, a = 1 ∨ par a = 1 ∨ par (par a) = 1 := by decide

theorem adj_par (a : Fin 14) (h : a ≠ 1) : T.Adj a (par a) :=
  (T_adj _ _).2 ⟨by revert a; decide, Or.inl rfl⟩

theorem T_conn : T.Connected := by
  have hp : ∀ a, T.Reachable a (par a) := fun a => by
    by_cases h : a = 1
    · subst h; exact .refl _
    · exact (adj_par a h).reachable
  have r : ∀ a, T.Reachable a 1 := fun a => by
    have := (hp a).trans ((hp _).trans (hp _))
    rwa [(by decide : ∀ a : Fin 14, par (par (par a)) = 1) a] at this
  exact (SimpleGraph.connected_iff _).2 ⟨fun u v => (r u).trans (r v).symm, ⟨0⟩⟩

theorem T_choosable : IsChoosable T 2 := by
  intro L hL
  choose g hg1 hg2 using fun v c => exists_mem_ne (by rw [hL v]; decide : 1 < (L v).card) c
  let f : Fin 14 → ℕ := fun a =>
    if a = 1 then g 1 0 else if par a = 1 then g a (g 1 0) else g a (g (par a) (g 1 0))
  have key : ∀ a, a ≠ 1 → f a ≠ f (par a) := by
    intro a ha
    have := depth a
    simp only [f]
    split_ifs <;> simp_all
  refine ⟨f, ⟨fun a => by simp only [f]; split_ifs <;> subst_vars <;> apply hg1, fun u v huv => ?_⟩⟩
  obtain ⟨hne, rfl | rfl⟩ := (T_adj u v).1 huv
  · exact key u fun e => hne (by subst e; decide)
  · exact (key v fun e => hne (by subst e; decide)).symm

def Xs : Finset (Fin 14) := {1, 3, 4, 5, 11, 12, 13}

theorem T_balanced : HasBalancedBipartition T := by
  refine ⟨Xs, ?_, by decide, by decide⟩
  decide

def L : Fin 14 → Finset ℕ :=
  ![{1, 3}, {1, 2}, {2, 3}, {2, 3}, {2, 3}, {2, 3}, {1, 2}, {1, 2}, {1, 2}, {1, 2}, {1, 2},
    {1, 3}, {1, 3}, {1, 3}]

theorem L_ok : IsAssignment L 2 := by
  unfold IsAssignment
  decide

theorem T_not_eq : ¬ IsEquitablyChoosable T 2 := by
  intro h
  obtain ⟨f, ⟨m, hp⟩, hc⟩ := h L L_ok
  have q : ∀ v, v ≠ 1 → f v ≠ f (par v) := fun v hv => hp v (par v) (adj_par v hv)
  have m0 := m 0
  have m1 := m 1
  have m2 := m 2
  have q0 := q 0 (by decide)
  have q2 := q 2 (by decide)
  simp [L, par] at m0 m1 m2 q0 q2
  have key : ∀ c (S : Finset (Fin 14)), (∀ v ∈ S, f v = c) → S.card ≤ 7 := fun c S hS =>
    (card_le_card fun v hv => mem_filter.2 ⟨mem_univ _, hS v hv⟩).trans (by simpa using hc c)
  rcases m1 with h1 | h1 <;> [refine absurd (key 2 {3, 4, 5, 6, 7, 8, 9, 10} ?_) (by decide);
    refine absurd (key 1 {6, 7, 8, 9, 10, 11, 12, 13} ?_) (by decide)] <;>
  · intro v hv
    have hm := m v
    have hq := q v
    fin_cases v <;> simp [L, par] at hv hm hq ⊢ <;> omega

end X2W

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1806_11265.main) := fun h =>
  X2W.T_not_eq ((h _ X2W.T X2W.T_conn).2 ⟨X2W.T_choosable, X2W.T_balanced⟩)
