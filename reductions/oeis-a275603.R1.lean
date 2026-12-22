import OMAStatements.S_oeis_a275603

-- Reduction oeis-a275603.R1 of A275603: The concatenation of a(n) and |a(n)-a(n+1)| is prime. Terms are distinct. This is the lexicographically first sequence with this p
-- Credit: @EN1AK
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a275603_R1

open OMA.S_oeis_a275603

private lemma terms_length (k : ℕ) : (terms k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private lemma a_succ (n : ℕ) : a (n + 1) = (terms n).headD 0 := by
  unfold a
  have hlen : n < (terms (n + 1)).length := by rw [terms_length]; omega
  rw [show n + 1 - 1 = n by omega, List.getD_reverse _ hlen, terms_length]
  have hi : n + 1 + 1 - 1 - n = 1 := by omega
  rw [hi]
  change (next (terms n) :: terms n).getD 1 0 = (terms n).headD 0
  cases terms n <;> rfl

private lemma head_mem (k : ℕ) : (terms k).headD 0 ∈ terms k := by
  have hlen := terms_length k
  cases h : terms k with
  | nil => rw [h] at hlen; simp at hlen
  | cons z l => simp

private lemma head_mem_of_le {j k : ℕ} (h : j ≤ k) : (terms j).headD 0 ∈ terms k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => simpa using head_mem j
  | succ d ih =>
    rw [Nat.add_succ, terms]
    exact List.mem_cons_of_mem _ ih

private lemma head_pos
    (fresh : ∀ k : ℕ, 0 < next (terms k) ∧ next (terms k) ∉ terms k)
    (k : ℕ) : 0 < (terms k).headD 0 := by
  cases k with
  | zero => simp [terms]
  | succ k => simpa [terms] using (fresh k).1

private lemma head_index_injective
    (fresh : ∀ k : ℕ, 0 < next (terms k) ∧ next (terms k) ∉ terms k) {p q : ℕ}
    (heq : (terms p).headD 0 = (terms q).headD 0) : p = q := by
  rcases lt_trichotomy p q with hpq | hpq | hqp
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
    have hmem : (terms (r + 1)).headD 0 ∈ terms r := by
      rw [← heq]
      exact head_mem_of_le (show p ≤ r by omega)
    exact ((fresh r).2 (by simpa [terms] using hmem)).elim
  · exact hpq
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
    have hmem : (terms (r + 1)).headD 0 ∈ terms r := by
      rw [heq]
      exact head_mem_of_le (show q ≤ r by omega)
    exact ((fresh r).2 (by simpa [terms] using hmem)).elim

private lemma mem_terms_has_index {m : ℕ} : ∀ {k : ℕ}, m ∈ terms k →
    ∃ j ≤ k, m = (terms j).headD 0 := by
  intro k
  induction k with
  | zero =>
    intro hm
    simp [terms] at hm
    subst m
    exact ⟨0, le_rfl, rfl⟩
  | succ k ih =>
    intro hm
    rw [terms] at hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨k + 1, le_rfl, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := ih hm
      exact ⟨j, by omega, rfl⟩

/-- Each greedy extension is positive and genuinely new. -/
def H1 : Prop := ∀ k : ℕ, 0 < next (terms k) ∧ next (terms k) ∉ terms k

/-- Every positive integer eventually occurs in the greedy history. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → ∃ k : ℕ, m ∈ terms k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275603.main := by
  intro fresh cover
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    change 1 ≤ n at hn
    change 0 < a n
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [a_succ]
    exact head_pos fresh p
  · intro m hm n hn heq
    change 1 ≤ m at hm
    change 1 ≤ n at hn
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [a_succ, a_succ] at heq
    have := head_index_injective fresh heq
    omega
  · intro m hm
    change 0 < m at hm
    obtain ⟨k, hk⟩ := cover m hm
    obtain ⟨j, hj, rfl⟩ := mem_terms_has_index hk
    refine ⟨j + 1, by simp, ?_⟩
    exact a_succ j

end OMA.R_oeis_a275603_R1
