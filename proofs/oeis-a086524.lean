import OMAStatements.S_oeis_a086524

/-!
Amarnath Murthy's conjecture, OEIS A086524. The first disproof in PR #15748
uses the missing mean 17. The smallest eligible prime, 5, also fails.
An odd prime mean forces consecutive odd terms to agree modulo four.
Thus every positive term is at least five, and five cannot recur.
-/

open OMA.S_oeis_a086524

private lemma seed (n : ℕ) : 5 ∈ terms n := by
  induction n with
  | zero => simp [terms]
  | succ n ih => simp [terms, ih]

private lemma next_info (n : ℕ) (hn : next (terms n) ≠ 0) :
    let q := next (terms n)
    2 ≤ q ∧ q % 2 = 1 ∧ q ≠ 5 ∧
      ∃ m, m.Prime ∧ (terms n).getLast?.getD 0 + q = 2 * m := by
  let S := {q : ℕ | q.Prime ∧ q ≠ 2 ∧ q ∉ terms n ∧
    ∃ m, m.Prime ∧ (terms n).getLast?.getD 0 + q = 2 * m}
  change sInf S ≠ 0 at hn
  have hs : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty] at hn
    exact hn rfl
  obtain ⟨hp, ho, hu, hm⟩ := Nat.sInf_mem hs
  exact ⟨hp.two_le, hp.eq_two_or_odd.resolve_left ho,
    fun e => hu (show next (terms n) ∈ terms n by rw [e]; exact seed n), hm⟩

private lemma last_info (n : ℕ) :
    let v := (terms n).getLast?.getD 0
    v = 0 ∨ (5 ≤ v ∧ v % 4 = 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [terms, List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.getD_some]
    by_cases h : next (terms n) = 0
    · exact Or.inl h
    obtain ⟨hq, ho, _, m, hm, he⟩ := next_info n h
    have := hm.eq_two_or_odd
    dsimp only at ih
    right
    omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a086524.main) := by
  intro h
  obtain ⟨n, hn, he⟩ := h 5 (by decide) (by decide)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have eqn : (terms k).getLast?.getD 0 + next (terms k) = 10 := by
    simpa [a, terms] using he
  have hl := last_info k
  dsimp only at hl
  by_cases hz : next (terms k) = 0
  · omega
  obtain ⟨_, ho, h5, _⟩ := next_info k hz
  have hr := last_info (k+1)
  simp [terms] at hr
  omega
