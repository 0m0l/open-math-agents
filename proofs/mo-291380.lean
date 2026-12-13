import OMAStatements.S_mo_291380

open OMA.S_mo_291380
open scoped BigOperators

namespace OMA.Mo291380

def level {m : ℕ} : Fin m ⊕ Fin m → ℕ
  | .inl _ => 0
  | .inr j => j.val + 1

def graph (m : ℕ) : SimpleGraph (Fin m ⊕ Fin m) where
  Adj u v := u ≠ v ∧ level u ≤ level v + 1 ∧ level v ≤ level u + 1
  symm := by
    constructor
    intro u v h
    exact ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless := by
    constructor
    intro u h
    exact h.1 rfl

lemma clique {m : ℕ} {i j : Fin m} (h : i ≠ j) :
    (graph m).Adj (.inl i) (.inl j) :=
  ⟨fun e => h (Sum.inl.inj e), by simp [level], by simp [level]⟩

lemma right_reachable {m : ℕ} (a : Fin m) (k : ℕ) (hk : k < m) :
    (graph m).Reachable (.inl a) (.inr ⟨k, hk⟩) := by
  induction k with
  | zero =>
    apply SimpleGraph.Adj.reachable
    exact ⟨by simp, by simp [level], by simp [level]⟩
  | succ k ih =>
    have hkm : k < m := by omega
    apply (ih hkm).trans
    apply SimpleGraph.Adj.reachable
    refine ⟨?_, ?_, ?_⟩
    · intro e
      exact Nat.ne_of_lt (Nat.lt_succ_self k) (congrArg Fin.val (Sum.inr.inj e))
    · dsimp [level]
      omega
    · dsimp [level]
      omega

lemma connected {m : ℕ} (hm : 0 < m) : (graph m).Connected := by
  let a : Fin m := ⟨0, hm⟩
  have ha (v : Fin m ⊕ Fin m) :
      (graph m).Reachable (.inl a) v := by
    cases v with
    | inl i =>
      by_cases h : a = i
      · subst i
        exact SimpleGraph.Reachable.refl _
      · exact (clique h).reachable
    | inr j =>
      exact right_reachable a j.val j.isLt
  have : Nonempty (Fin m ⊕ Fin m) := ⟨.inl a⟩
  exact ⟨fun u v => (ha u).symm.trans (ha v)⟩

lemma walk_bound {m : ℕ} {u v : Fin m ⊕ Fin m} (p : (graph m).Walk u v) :
    level v ≤ level u + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have hstep := h.2.2
    simp only [SimpleGraph.Walk.length_cons]
    omega

lemma dist_bound {m : ℕ} (hc : (graph m).Connected) (i j : Fin m) :
    j.val + 1 ≤ (graph m).dist (.inl i) (.inr j) := by
  have hr := hc.preconnected (.inl i) (.inr j)
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  rw [← hp]
  simpa [level] using walk_bound p

lemma sum_levels (m : ℕ) : m * m ≤ 2 * ∑ j : Fin m, (j.val + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    nlinarith

end OMA.Mo291380

theorem OMA.solution : type_of% @OMA.S_mo_291380.main := by
  classical
  intro m hm
  let G := OMA.Mo291380.graph m
  have hc : G.Connected := OMA.Mo291380.connected hm
  refine ⟨G, hc, fun _ _ h => OMA.Mo291380.clique h, ?_⟩
  have hcross : m * (∑ j : Fin m, (j.val + 1)) ≤
      ∑ u : Fin m ⊕ Fin m, ∑ v : Fin m ⊕ Fin m, G.dist u v := by
    calc
      m * (∑ j : Fin m, (j.val + 1)) =
          ∑ i : Fin m, ∑ j : Fin m, (j.val + 1) := by simp
      _ ≤ ∑ i : Fin m, ∑ v : Fin m ⊕ Fin m, G.dist (.inl i) v := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Fintype.sum_sum_type]
        calc
          _ ≤ ∑ j : Fin m, G.dist (.inl i) (.inr j) :=
            Finset.sum_le_sum fun j _ => OMA.Mo291380.dist_bound hc i j
          _ ≤ _ := Nat.le_add_left _ _
      _ ≤ _ := by
        rw [Fintype.sum_sum_type]
        exact Nat.le_add_right _ _
  have hmultiply := Nat.mul_le_mul_left m (OMA.Mo291380.sum_levels m)
  calc
    m * (2 * m)^2 = 4 * (m * (m * m)) := by ring
    _ ≤ 4 * (m * (2 * ∑ j : Fin m, (j.val + 1))) :=
      Nat.mul_le_mul_left 4 hmultiply
    _ = 8 * (m * ∑ j : Fin m, (j.val + 1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 8 hcross
