import OMAReductions.R_oeis_a252984_R1

-- Credit: @open-math-agents
-- Each H becomes its own step once this file is accepted. Proving all of them closes oeis-a252984.R1.H2.

/-!
# Reduction oeis-a252984.R1.H2.R1: prefix absorption and the `(S + m) ∣ P * S` divisibility criterion

Target: `OMA.R_oeis_a252984_R1.H2`, i.e., every positive integer `m ≥ 1` appears in A252984 (`a`).

Write `S_k = (tab k).sum` and `P_k = (tab k).prod` for the running sum and product of the first
`k + 1` terms. By the identity `P_k * (S_k + m) = P_k * S_k + P_k * m`, the greedy divisibility
condition `(S_k + m) ∣ P_k * m` is equivalent to `(S_k + m) ∣ P_k * S_k`.

Assuming by strong induction that every `1 ≤ j < m` already appears in `a`:

* `H1` (prefix absorption): there is a threshold `K` such that all `1 ≤ j < m` lie in `tab k`
  for every `k ≥ K`.
* `H2` (open core): for any `m ≥ 1` and threshold `K` with all `1 ≤ j < m` present in `tab K`,
  there is some `k ≥ K` such that `(S_k + m) ∣ P_k * S_k`.
* `H3` (selection equivalence): once all `1 ≤ j < m` lie in `tab k` and `m ∉ tab k`,
  `(S_k + m) ∣ P_k * S_k` forces `next (tab k) = m`.

`H1` and `H3` are elementary structural lemmas; `H2` isolates the genuine open smoothness/divisor
problem along the greedy trajectory.
-/

namespace OMA.R_oeis_a252984_R1_H2_R1

open OMA.S_oeis_a252984

private lemma tab_length : ∀ k : ℕ, (tab k).length = k + 1
  | 0 => by simp [tab]
  | k + 1 => by simp [tab, tab_length k]

private lemma a_succ_eq_next (k : ℕ) : a (k + 1) = next (tab k) := by
  unfold a
  rw [tab]
  simp [List.getD_eq_getElem?_getD, tab_length k]

private lemma mem_tab_exists_a : ∀ {k x : ℕ}, x ∈ tab k → ∃ i : ℕ, a i = x
  | 0, x, hx => by
    simp [tab] at hx
    exact ⟨0, by simp [a, tab, hx]⟩
  | k + 1, x, hx => by
    simp [tab] at hx
    rcases hx with hx | rfl
    · exact mem_tab_exists_a hx
    · exact ⟨k + 1, a_succ_eq_next k⟩

/-- Prefix absorption: if every `1 ≤ j < m` appears in `a`, there is a threshold `K` after which
all of them remain in `tab k`. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → (∀ j : ℕ, 1 ≤ j → j < m → ∃ k : ℕ, a k = j) →
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ j : ℕ, 1 ≤ j → j < m → j ∈ tab k

/-- Open core: once every `1 ≤ j < m` has appeared in `tab K`, some `k ≥ K` satisfies
`(S_k + m) ∣ P_k * S_k` (equivalently `(S_k + m) ∣ P_k * m`). -/
def H2 : Prop :=
  ∀ m K : ℕ, 1 ≤ m → (∀ j : ℕ, 1 ≤ j → j < m → j ∈ tab K) →
    ∃ k : ℕ, K ≤ k ∧ ((tab k).sum + m) ∣ (tab k).prod * (tab k).sum

/-- Selection equivalence: when `m ≥ 1` is the least positive integer absent from `tab k`,
`(S_k + m) ∣ P_k * S_k` forces `next (tab k) = m`. -/
def H3 : Prop :=
  ∀ k m : ℕ, 1 ≤ m → (∀ j : ℕ, 1 ≤ j → j < m → j ∈ tab k) → m ∉ tab k →
    ((tab k).sum + m) ∣ (tab k).prod * (tab k).sum → next (tab k) = m

theorem main : H1 → H2 → H3 → OMA.R_oeis_a252984_R1.H2 := by
  intro h1 h2 h3 m hm
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    obtain ⟨K, hK⟩ := h1 m hm (fun j hj1 hjm => ih j hjm hj1)
    by_contra hmiss
    push_neg at hmiss
    obtain ⟨k, hKk, hdvd⟩ := h2 m K hm (hK K le_rfl)
    have hnotin : m ∉ tab k := by
      intro hmem
      obtain ⟨i, hi⟩ := mem_tab_exists_a hmem
      exact hmiss i hi
    have hnext : next (tab k) = m := h3 k m hm (hK k hKk) hnotin hdvd
    exact hmiss (k + 1) (by rw [a_succ_eq_next]; exact hnext)

end OMA.R_oeis_a252984_R1_H2_R1
