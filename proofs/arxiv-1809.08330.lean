import OMAStatements.S_arxiv_1809_08330
import Mathlib

open OMA.S_arxiv_1809_08330

private lemma spec {n} (p : Fin n → ℝ) (a : ℝ) : rejectionCount p a ≤ (below p (threshold n a (rejectionCount p a))).card := (Finset.mem_filter.mp (Finset.max'_mem (eligible p a) _)).2

private lemma bound {n k} (p : Fin n → ℝ) (a : ℝ) (h : k ≤ (below p (threshold n a k)).card) : k ≤ rejectionCount p a := by
  apply Finset.le_max'
  apply Finset.mem_filter.mpr
  have := Finset.card_le_univ (below p (threshold n a k))
  simp at this
  exact ⟨Finset.mem_range.mpr (by omega), h⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_08330.main := by
  classical
  intro n p hp a ha i
  let q := Function.update p i 0
  let r := rejectionCount p a
  let s := rejectionCount q a
  let t := threshold n a
  change (p i ≤ t r ↔ p i ≤ t s) ∧ (p i ≤ t s ↔ s = r)
  have monoT : Monotone t := by
    intro x y h
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast h) ha.1.le) (Nat.cast_nonneg _)
  have sub (k l : ℕ) (h : k ≤ l) : below p (t k) ⊆ below q (t l) := by
    intro j hj
    simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have hh := hj.trans (monoT h)
    by_cases e : j = i
    · subst j
      simpa [q] using (hp i).1.trans hh
    · simpa [q, Function.update_of_ne e] using hh
  have hrs : r ≤ s := bound q a ((spec p a).trans (Finset.card_le_card (sub r r le_rfl)))
  have eqn (h : p i ≤ t s) : s = r := by
    apply Nat.le_antisymm _ hrs
    apply bound p a
    apply (spec q a).trans
    apply Finset.card_le_card
    intro j hj
    by_cases e : j = i
    · simpa [below, e] using h
    · simpa [below, q, Function.update_of_ne e, t, s] using hj
  have back (h : s = r) : p i ≤ t r := by
    by_contra hn
    have hi : i ∉ below p (t r) := by simpa [below] using hn
    have ins : insert i (below p (t r)) ⊆ below q (t (r+1)) := by
      intro j hj
      rcases Finset.mem_insert.mp hj with e | hj
      · subst j
        simp [below, q, t, threshold]
        have hn : 0 < n := by exact_mod_cast (Fin.pos i)
        have ha0 : 0 < a := ha.1
        positivity
      · exact sub r (r+1) (by omega) hj
    have hc := Finset.card_le_card ins
    rw [Finset.card_insert_of_notMem hi] at hc
    have hs : r+1 ≤ s := bound q a ((Nat.add_le_add_right (spec p a) 1).trans hc)
    omega
  exact ⟨⟨fun h => h.trans (monoT hrs), fun h => back (eqn h)⟩, ⟨eqn, fun h => h ▸ back h⟩⟩
