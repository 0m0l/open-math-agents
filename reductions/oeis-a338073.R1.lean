import OMAStatements.S_oeis_a338073

-- Reduction oeis-a338073.R1 of A338073: Rearrangement of positive integers except 3 defined by A083758.
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a338073_R1

open OMA.S_oeis_a338073

private lemma seqRev_succ' (n : ℕ) : seqRev (n + 1) =
    sInf {p : ℕ | Nat.Prime p ∧ p ∉ seqRev n ∧
      Nat.Prime (concat10 (concatList (seqRev n).reverse) p)} :: seqRev n := rfl

private lemma a_succ' (n : ℕ) : a083758 (n + 1) =
    sInf {p : ℕ | Nat.Prime p ∧ p ∉ seqRev n ∧
      Nat.Prime (concat10 (concatList (seqRev n).reverse) p)} := by
  simp [a083758, seqRev_succ']

private lemma a_zero' : a083758 0 = 2 := by
  simp [a083758, seqRev]

private lemma mem_seqRev' (m n : ℕ) : m ∈ seqRev n ↔ ∃ i ≤ n, a083758 i = m := by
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

private lemma seqRev_last' (n : ℕ) : ∃ l : List ℕ, seqRev n = l ++ [2] := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨a083758 (n + 1) :: l, ?_⟩
    rw [seqRev_succ', a_succ', hl]
    rfl

private lemma concat10_ge' (x y : ℕ) : x ≤ concat10 x y := by
  unfold concat10
  have : 1 ≤ 10 ^ (Nat.digits 10 y).length := Nat.one_le_pow _ _ (by norm_num)
  nlinarith

private lemma foldl_ge' (r : List ℕ) (x : ℕ) : x ≤ r.foldl concat10 x := by
  induction r generalizing x with
  | nil => simp
  | cons y r ih =>
    simp only [List.foldl_cons]
    exact le_trans (concat10_ge' x y) (ih _)

private lemma pref_ge' (n : ℕ) : 2 ≤ concatList (seqRev n).reverse := by
  obtain ⟨l, hl⟩ := seqRev_last' n
  rw [hl, List.reverse_append]
  simp only [List.reverse_singleton, List.singleton_append, concatList, List.foldl_cons]
  have h2 : concat10 0 2 = 2 := by decide
  rw [h2]
  exact foldl_ge' _ _

private lemma not_prime_concat_five' (x : ℕ) (hx : 1 ≤ x) : ¬ Nat.Prime (concat10 x 5) := by
  have h : concat10 x 5 = x * 10 + 5 := by
    simp [concat10]
  rw [h]
  intro hp
  have hd : 5 ∣ x * 10 + 5 := ⟨x * 2 + 1, by ring⟩
  rcases hp.eq_one_or_self_of_dvd 5 hd with h1 | h1 <;> omega

private lemma primeCounting_prime' (q : ℕ) (hq : q.Prime) :
    Nat.primeCounting q = Nat.count Nat.Prime q + 1 := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
  simp [hq]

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

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338073.main := by
  intro h1 h2
  -- the chosen term at stage n + 1 belongs to the candidate set
  have hmem : ∀ n : ℕ, Nat.Prime (a083758 (n + 1)) ∧ a083758 (n + 1) ∉ seqRev n ∧
      Nat.Prime (concat10 (concatList (seqRev n).reverse) (a083758 (n + 1))) := by
    intro n
    rw [a_succ']
    exact Nat.sInf_mem (h1 n)
  have hprime : ∀ n : ℕ, Nat.Prime (a083758 n) := by
    intro n
    cases n with
    | zero => rw [a_zero']; norm_num
    | succ n => exact (hmem n).1
  have hne5 : ∀ n : ℕ, a083758 n ≠ 5 := by
    intro n
    cases n with
    | zero => rw [a_zero']; norm_num
    | succ n =>
      intro h
      have := (hmem n).2.2
      rw [h] at this
      exact not_prime_concat_five' _ (le_trans (by norm_num) (pref_ge' n)) this
  have hinj : Function.Injective a083758 := by
    have key : ∀ i j : ℕ, i < j → a083758 i ≠ a083758 j := by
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
  have hcountinj : ∀ p q : ℕ, p.Prime → q.Prime →
      Nat.count Nat.Prime p = Nat.count Nat.Prime q → p = q := by
    intro p q hp hq h
    rw [← Nat.nth_count hp, ← Nat.nth_count hq, h]
  refine ⟨?_, ?_⟩
  · intro i j hij
    have hi := primeCounting_prime' _ (hprime i)
    have hj := primeCounting_prime' _ (hprime j)
    simp only [a] at hij
    apply hinj
    apply hcountinj _ _ (hprime i) (hprime j)
    omega
  · ext m
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, rfl⟩
      simp only [a]
      rw [primeCounting_prime' _ (hprime n)]
      refine ⟨by omega, ?_⟩
      intro h3
      have hc : Nat.count Nat.Prime (a083758 n) = Nat.count Nat.Prime 5 := by
        have : Nat.count Nat.Prime 5 = 2 := by decide
        omega
      exact hne5 n (hcountinj _ _ (hprime n) (by norm_num) hc)
    · rintro ⟨hm0, hm3⟩
      set q := Nat.nth Nat.Prime (m - 1) with hqdef
      have hq : q.Prime := Nat.prime_nth_prime _
      have hcq : Nat.count Nat.Prime q = m - 1 := Nat.primeCounting'_nth_eq _
      have hpiq : Nat.primeCounting q = m := by
        rw [primeCounting_prime' _ hq, hcq]; omega
      have hq5 : q ≠ 5 := by
        intro h
        have : Nat.count Nat.Prime 5 = 2 := by decide
        rw [h] at hcq
        omega
      suffices hex : ∃ n, a083758 n = q by
        obtain ⟨n, hn⟩ := hex
        exact ⟨n, by simp only [a]; rw [hn, hpiq]⟩
      by_cases hq2 : q = 2
      · exact ⟨0, by rw [a_zero', hq2]⟩
      by_contra hno
      push Not at hno
      have hnot : ∀ n, q ∉ seqRev n := by
        intro n hn
        obtain ⟨i, -, hi⟩ := (mem_seqRev' q n).1 hn
        exact hno i hi
      have hT : {n : ℕ | Nat.Prime (concat10 (concatList (seqRev n).reverse) q)}.Infinite := by
        apply Set.infinite_of_forall_exists_gt
        intro N
        obtain ⟨n, hn, hp⟩ := h2 q hq hq2 hq5 (N + 1)
        exact ⟨n, hp, by omega⟩
      have hmaps : Set.MapsTo (fun n => a083758 (n + 1))
          {n : ℕ | Nat.Prime (concat10 (concatList (seqRev n).reverse) q)} (Set.Iic q) := by
        intro n hn
        simp only [Set.mem_Iic]
        rw [a_succ']
        exact Nat.sInf_le ⟨hq, hnot n, hn⟩
      obtain ⟨x, -, y, -, hxy, hfxy⟩ := hT.exists_ne_map_eq_of_mapsTo hmaps (Set.finite_Iic q)
      have := hinj hfxy
      omega

end OMA.R_oeis_a338073_R1
