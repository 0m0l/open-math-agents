import OMAStatements.S_oeis_a083758

-- Reduction oeis-a083758.R1 of A083758: Lexicographically earliest infinite sequence of distinct primes such that the concatenation of the initial n terms is a prime for
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a083758_R1

open OMA.S_oeis_a083758

private lemma seqRev_succ' (n : ℕ) : seqRev (n + 1) =
    sInf {p : ℕ | Nat.Prime p ∧ p ∉ seqRev n ∧
      Nat.Prime (concat10 (concatList (seqRev n).reverse) p)} :: seqRev n := rfl

private lemma a_succ' (n : ℕ) : a (n + 1) =
    sInf {p : ℕ | Nat.Prime p ∧ p ∉ seqRev n ∧
      Nat.Prime (concat10 (concatList (seqRev n).reverse) p)} := by
  simp [a, seqRev_succ']

private lemma a_zero' : a 0 = 2 := by
  simp [a, seqRev]

private lemma mem_seqRev' (m n : ℕ) : m ∈ seqRev n ↔ ∃ i ≤ n, a i = m := by
  induction n with
  | zero =>
    simp only [seqRev, List.mem_singleton, Nat.le_zero, exists_eq_left, a_zero']
    exact eq_comm
  | succ n ih =>
    rw [seqRev_succ', List.mem_cons, ih, ← a_succ']
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨n + 1, le_rfl, h.symm⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_or_ge i (n + 1) with hlt | hge
      · exact Or.inr ⟨i, by omega, h⟩
      · left
        have : i = n + 1 := by omega
        subst this
        exact h.symm

/-- The greedy construction never gets stuck: at every stage some prime not used yet can be
appended so that the concatenation stays prime. -/
def H1 : Prop :=
  ∀ n : ℕ, ∃ p : ℕ, Nat.Prime p ∧ p ∉ seqRev n ∧
    Nat.Prime (concat10 (concatList (seqRev n).reverse) p)

/-- Every prime other than 2 and 5, appended to the current prefix, gives a prime
concatenation at infinitely many stages. -/
def H2 : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ≠ 2 → p ≠ 5 → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    Nat.Prime (concat10 (concatList (seqRev n).reverse) p)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083758.main := by
  intro h1 h2
  have hmem : ∀ n : ℕ, Nat.Prime (a (n + 1)) ∧ a (n + 1) ∉ seqRev n ∧
      Nat.Prime (concat10 (concatList (seqRev n).reverse) (a (n + 1))) := by
    intro n
    rw [a_succ']
    exact Nat.sInf_mem (h1 n)
  have hinj : Function.Injective a := by
    have key : ∀ i j : ℕ, i < j → a i ≠ a j := by
      intro i j hij heq
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      apply (hmem k).2.1
      rw [mem_seqRev']
      exact ⟨i, by omega, heq⟩
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (key i j h)
    · exact h
    · exact absurd hij.symm (key j i h)
  intro q hq hq5
  by_cases hq2 : q = 2
  · exact ⟨0, by rw [a_zero', hq2]⟩
  by_contra hno
  push_neg at hno
  have hnot : ∀ n, q ∉ seqRev n := by
    intro n hn
    obtain ⟨i, -, hi⟩ := (mem_seqRev' q n).1 hn
    exact hno i hi
  have hT : {n : ℕ | Nat.Prime (concat10 (concatList (seqRev n).reverse) q)}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨n, hn, hp⟩ := h2 q hq hq2 hq5 (N + 1)
    exact ⟨n, hp, by omega⟩
  have hmaps : Set.MapsTo (fun n => a (n + 1))
      {n : ℕ | Nat.Prime (concat10 (concatList (seqRev n).reverse) q)} (Set.Iic q) := by
    intro n hn
    simp only [Set.mem_Iic]
    rw [a_succ']
    exact Nat.sInf_le ⟨hq, hnot n, hn⟩
  obtain ⟨x, -, y, -, hxy, hfxy⟩ := hT.exists_ne_map_eq_of_mapsTo hmaps (Set.finite_Iic q)
  have := hinj hfxy
  omega

end OMA.R_oeis_a083758_R1
