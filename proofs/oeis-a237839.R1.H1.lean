import OMAReductions.R_oeis_a237839_R1

open OMA.S_oeis_a237839

private def witnesses : Array (ℕ × ℕ) := #[
  (0, 0), (0, 0), (0, 0), (0, 0), (3, 4), (3, 0), (2, 5), (2, 5), (2, 4), (4, 0),
  (3, 4), (1, 3), (1, 3), (1, 3), (1, 10), (1, 2), (1, 2), (2, 15), (2, 8), (2, 13),
  (2, 7), (7, 12), (11, 12), (6, 11), (6, 10), (10, 0), (10, 25), (9, 24), (5, 9), (1, 5),
  (1, 8), (1, 8), (1, 8), (1, 8), (1, 19), (1, 4), (1, 4), (1, 4), (1, 7), (1, 30),
  (1, 6), (6, 16), (6, 28), (6, 15), (6, 27), (26, 27), (3, 14), (3, 14), (3, 5), (3, 5),
  (5, 13), (5, 23), (5, 23), (5, 22), (12, 22), (21, 22), (21, 42), (21, 34), (20, 21), (11, 20),
  (4, 20), (4, 19), (4, 19), (4, 19), (4, 18), (4, 10), (4, 18), (4, 18), (17, 18), (2, 17),
  (2, 17), (2, 17), (2, 9), (2, 9), (2, 16), (16, 52), (16, 31), (15, 0), (15, 30), (15, 30),
  (3, 15), (3, 8), (3, 8), (3, 14), (3, 14), (3, 14), (3, 14), (3, 14), (3, 22), (3, 13),
  (13, 26), (13, 26), (7, 13), (7, 13), (7, 13), (25, 41), (12, 67), (12, 20), (12, 24), (12, 24),
  (12, 39), (12, 63), (12, 19), (23, 38), (62, 0)
]

private abbrev twin (p : ℕ) : Prop := p.Prime ∧ (p + 2).Prime

-- The array records the number of twin-prime starts below each multiple of 64.
private def prefixCounts : Array ℕ := #[
  0, 7, 10, 14, 17, 20, 21, 23, 24, 26, 28, 30, 30, 33, 35, 35,
  36, 39, 41, 41, 43, 46, 46, 48, 50, 50, 52, 55, 56, 56, 58, 60,
  62, 65, 67, 68, 69, 71, 72, 72, 73, 74, 76, 78, 80, 80, 80, 82,
  82, 83, 84, 86, 87, 91, 91, 93, 97, 97, 98, 99, 100, 101, 103, 105,
  107, 109, 110, 114, 115, 115, 116, 118, 119, 121, 122, 124, 124, 124, 126, 128,
  129, 129, 130, 131, 131, 132, 135, 136, 136, 139, 140, 140, 143, 143, 143, 143,
  145, 146, 147, 148, 149, 150, 150
]

private def trialDivisors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79]

private theorem trialDivisors_complete :
    ∀ d : Fin 82, d.val.Prime ↔ d.val ∈ trialDivisors := by decide

private abbrev trialPrime (p : ℕ) : Prop :=
  2 ≤ p ∧ trialDivisors.all (fun d => (p == d) || !(p % d == 0)) = true

private lemma trialPrime_iff {p : ℕ} (hp : p < 6724) : trialPrime p ↔ p.Prime := by
  constructor
  · rintro ⟨h₂, tests⟩
    by_contra hn
    have hsmall : p.minFac < 82 := by
      by_contra! h
      have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
      have hbig : 82 ^ 2 ≤ p.minFac ^ 2 := Nat.pow_le_pow_left h 2
      omega
    have hmem := (trialDivisors_complete ⟨p.minFac, hsmall⟩).mp
      (Nat.minFac_prime (by omega : p ≠ 1))
    have hpass := List.all_eq_true.mp tests p.minFac hmem
    have hmod := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)
    have hne : p ≠ p.minFac := fun h => hn (Nat.prime_def_minFac.mpr ⟨h₂, h.symm⟩)
    simp [hmod, hne] at hpass
  · intro h
    refine ⟨h.two_le, List.all_eq_true.mpr ?_⟩
    intro d hd
    have hdlt : d < 82 := by simp [trialDivisors] at hd; omega
    have hdp := (trialDivisors_complete ⟨d, hdlt⟩).mpr hd
    by_cases he : p = d
    · simp [he]
    · have hmod : p % d ≠ 0 := by
        intro hz
        exact he ((Nat.dvd_prime_two_le h hdp.two_le).mp (Nat.dvd_of_mod_eq_zero hz)).symm
      simp [he, hmod]

private def primeDecision (p : ℕ) : Decidable p.Prime :=
  if h : p < 6724 then decidable_of_iff (trialPrime p) (trialPrime_iff h)
  else Nat.decidablePrime p

private def blockCount (start len : ℕ) : ℕ :=
  @Nat.count (fun k => twin (start + k)) (fun k => by
    letI : Decidable (start + k).Prime := primeDecision _
    letI : Decidable (start + k + 2).Prime := primeDecision _
    exact instDecidableAnd) len

private lemma count_add (start len : ℕ) :
    Nat.count twin (start + len) = Nat.count twin start + blockCount start len := by
  rw [Nat.count_add twin]
  unfold blockCount
  congr 2
  all_goals apply Subsingleton.elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem verifyBlocks (i : ℕ) (hi : i < 102) :
    prefixCounts[i + 1]! = prefixCounts[i]! + blockCount (i * 64) 64 := by
  interval_cases i <;> decide +kernel

private theorem prefix_correct (i : ℕ) (hi : i ≤ 102) :
    Nat.count twin (i * 64) = prefixCounts[i]! := by
  induction i with
  | zero => decide
  | succ i ih =>
    have check := verifyBlocks i (by omega)
    rw [show (i + 1) * 64 = i * 64 + 64 by omega, count_add, ih (by omega)]
    exact check.symm

private def countTwins (x : ℕ) : ℕ :=
  prefixCounts[(x + 1) / 64]! + blockCount (((x + 1) / 64) * 64) ((x + 1) % 64)

private lemma countTwins_eq (x : ℕ) (hx : x < 6528) : countTwins x = T x := by
  have hq : (x + 1) / 64 ≤ 102 := by omega
  have hsplit : (x + 1) / 64 * 64 + (x + 1) % 64 = x + 1 := by omega
  unfold countTwins
  rw [← prefix_correct _ hq, ← count_add, hsplit]
  exact Nat.count_eq_card_filter_range _ _

private abbrev valid (n k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ n ∧ k * n < 6528 ∧ twin (countTwins (k * n))

private def exceptions : Finset ℕ := {5, 9, 25, 77, 104}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkWitnesses (n : ℕ) (lo : 3 < n) (hi : n ≤ 104) :
    valid n witnesses[n]!.1 ∧
      (n ∉ exceptions → valid n witnesses[n]!.2 ∧
        witnesses[n]!.1 ≠ witnesses[n]!.2) := by
  interval_cases n <;> decide +kernel

private lemma mem_good {n k : ℕ} (h : valid n k) :
    k ∈ (Finset.Icc 1 n).filter (fun k => (T (k * n)).Prime ∧ (T (k * n) + 2).Prime) := by
  obtain ⟨lo, hi, bound, ok⟩ := h
  rw [countTwins_eq _ bound] at ok
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo, hi⟩, ok⟩

theorem OMA.solution : OMA.R_oeis_a237839_R1.H1 := by
  intro n lo hi
  obtain ⟨first, second⟩ := checkWitnesses n lo hi
  refine ⟨Finset.card_pos.mpr ⟨_, mem_good first⟩, ?_⟩
  intro hs
  by_contra h
  obtain ⟨another, distinct⟩ := second h
  have two : 1 < a n :=
    Finset.one_lt_card.mpr ⟨_, mem_good first, _, mem_good another, distinct⟩
  omega
