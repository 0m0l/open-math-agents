import OMAReductions.R_oeis_a087583_R1

/-! # Greedy prime walks via a shifted-prime problem
A sufficient number-theoretic condition is unboundedness of prime translates
of palindromes at each odd prime. Only finitely many differences and primes
have to be excluded at each stage. The second step concerns just 15 moves.
-/
namespace OMA.R_oeis_a087583_R1_H1_R1
open OMA.S_oeis_a087583

def H1 : Prop := ∀ p : ℕ, p.Prime → 2 < p → ∀ B : ℕ,
  ∃ d : ℕ, B < d ∧ IsPalindrome d ∧ (p + d).Prime

def H2 : Prop := ∀ a : ℕ → ℕ, a 0 = 2 →
  (∀ n < 15, eligible a n (a (n+1)) ∧
    (prefersDown a n → a (n+1) < a n ∧
      ∀ p, eligible a n p → p < a n → absDiff (a n) (a (n+1)) ≤ absDiff (a n) p) ∧
    (¬ prefersDown a n → a n < a (n+1) ∧ ∀ p, eligible a n p → a (n+1) ≤ p)) →
  a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 5 ∧ a 3 = 11 ∧ a 4 = 7 ∧
  a 5 = 29 ∧ a 6 = 37 ∧ a 7 = 103 ∧ a 8 = 59 ∧ a 9 = 271 ∧ a 10 = 19 ∧
  a 11 = 107 ∧ a 12 = 349 ∧ a 13 = 127 ∧ a 14 = 359 ∧ a 15 = 157

lemma available (h : H1) (a : ℕ → ℕ) (n : ℕ) (ha : a 0 = 2)
    (hp : (a n).Prime) (hn : n = 0 ∨ 2 < a n) : ∃ p, eligible a n p := by
  rcases hn with rfl | hn
  · refine ⟨3, ?_⟩
    simp [eligible, usedPrimes, usedDiffs, ha, absDiff, IsPalindrome, Nat.prime_three]
  let S := usedPrimes a n ∪ usedDiffs a n
  obtain ⟨d, hd, hpal, hpr⟩ := h _ hp hn (S.sup id)
  have eq : absDiff (a n + d) (a n) = d := by simp [absDiff]
  refine ⟨a n + d, hpr, ?_, eq.symm ▸ hpal, ?_⟩
  · intro hm
    have hh : a n + d ≤ S.sup id := Finset.le_sup (f := id) (Finset.mem_union_left _ hm)
    omega
  · rw [eq]
    intro hm
    exact (not_le.mpr hd) (Finset.le_sup (f := id) (Finset.mem_union_right _ hm))

lemma chooseMove (a : ℕ → ℕ) (n : ℕ) (ex : ∃ p, eligible a n p) :
    ∃ q, eligible a n q ∧
      (prefersDown a n → q < a n ∧
        ∀ p, eligible a n p → p < a n → absDiff (a n) q ≤ absDiff (a n) p) ∧
      (¬ prefersDown a n → a n < q ∧ ∀ p, eligible a n p → q ≤ p) := by
  classical
  by_cases h : prefersDown a n
  · let S := (Finset.range (a n)).filter (eligible a n)
    have ne : S.Nonempty := by
      obtain ⟨p, he, hl⟩ := h
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl, he⟩⟩
    obtain ⟨hl, he⟩ := Finset.mem_filter.mp (S.max'_mem ne)
    have lt := Finset.mem_range.mp hl
    refine ⟨_, he, fun _ => ⟨lt, ?_⟩, fun nh => (nh h).elim⟩
    intro p ep lp
    have hle := S.le_max' p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lp, ep⟩)
    unfold absDiff
    omega
  · have he := Nat.find_spec ex
    have hne : Nat.find ex ≠ a n := by
      intro eq
      exact he.2.1 (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), eq.symm⟩)
    exact ⟨_, he, fun hh => (h hh).elim, fun _ =>
      ⟨lt_of_le_of_ne (not_lt.mp (fun hl => h ⟨_, he, hl⟩)) (Ne.symm hne),
        fun _ ep => Nat.find_min' ex ep⟩⟩

theorem main : H1 → H2 → OMA.R_oeis_a087583_R1.H1 := by
  intro h initial
  classical
  let pick := fun (a : ℕ → ℕ) (n : ℕ) =>
    if ex : ∃ p, eligible a n p then (chooseMove a n ex).choose else 2
  let hist : ℕ → ℕ → ℕ := Nat.rec (fun _ => 2) (fun n a i =>
    if i ≤ n then a i else pick a n)
  let a := fun i => hist i i
  have stable (n i : ℕ) (hi : i ≤ n) : hist n i = a i := by
    induction n with
    | zero =>
      obtain rfl : i = 0 := by omega
      rfl
    | succ n ih =>
      by_cases e : i = n+1
      · subst i; rfl
      · change (if i ≤ n then hist n i else pick (hist n) n) = a i
        rw [if_pos (by omega), ih (by omega)]
  have start : a 0 = 2 := rfl
  have walk : IsGreedy a := by
    refine ⟨start, ?_⟩
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have prev : (a n).Prime ∧ (n = 0 ∨ 2 < a n) := by
        cases n with
        | zero => exact ⟨Nat.prime_two, Or.inl rfl⟩
        | succ m =>
          have he := (ih m (by omega)).1
          have hne : a (m+1) ≠ 2 := by
            intro e
            exact he.2.1 (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), start.trans e.symm⟩)
          exact ⟨he.1, Or.inr (lt_of_le_of_ne he.1.two_le (Ne.symm hne))⟩
      have hp : usedPrimes (hist n) n = usedPrimes a n :=
        Finset.image_congr (fun i hi => stable n i (by simp at hi; omega))
      have hd : usedDiffs (hist n) n = usedDiffs a n := by
        apply Finset.image_congr
        intro i hi
        have hi' := Finset.mem_range.mp hi
        dsimp only
        rw [stable n (i+1) (by omega), stable n i (by omega)]
      have e : ∀ p, eligible (hist n) n p = eligible a n p := by
        intro p
        unfold eligible
        rw [hp, hd, stable n n le_rfl]
      have ex := available h a n start prev.1 prev.2
      have ex' : ∃ p, eligible (hist n) n p := by simp only [e]; exact ex
      have eq : a (n+1) = (chooseMove (hist n) n ex').choose := by
        change (if n+1 ≤ n then hist n (n+1) else pick (hist n) n) = _
        rw [if_neg (by omega)]
        exact dif_pos ex'
      have spec := (chooseMove (hist n) n ex').choose_spec
      rw [eq]
      simpa only [prefersDown, e, stable n n le_rfl] using spec
  exact ⟨a, walk, initial a start (fun n _ => walk.2 n)⟩

end OMA.R_oeis_a087583_R1_H1_R1
