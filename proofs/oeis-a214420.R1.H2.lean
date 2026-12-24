import OMAReductions.R_oeis_a214420_R1

-- Proof of oeis-a214420.R1.H2

open OMA.S_oeis_a214420

private def fullMask : ℕ := (1 <<< 3613279) - 1

private lemma testBit_mask (k r : ℕ) : ((1 <<< k) - 1).testBit r = decide (r < k) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

private lemma testBit_fullMask (r : ℕ) : fullMask.testBit r = decide (r < 3613279) :=
  testBit_mask 3613279 r

private def orShift (S : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => orShift S k (acc ||| ((S <<< hendecagonal k) &&& fullMask))

private lemma testBit_orShift (S : ℕ) :
    ∀ k acc r, (orShift S k acc).testBit r = true ↔
      acc.testBit r = true ∨
      (r < 3613279 ∧ ∃ j < k, hendecagonal j ≤ r ∧ S.testBit (r - hendecagonal j) = true)
  | 0, acc, r => by simp [orShift]
  | k + 1, acc, r => by
    rw [orShift, testBit_orShift S k, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
      testBit_fullMask, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · rintro ((hacc | ⟨⟨hle, htb⟩, hlt⟩) | ⟨hlt, j, hj, hle, htb⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨hlt, k, Nat.lt_succ_self k, hle, htb⟩
      · exact Or.inr ⟨hlt, j, Nat.lt_succ_of_lt hj, hle, htb⟩
    · rintro (hacc | ⟨hlt, j, hj, hle, htb⟩)
      · exact Or.inl (Or.inl hacc)
      · by_cases heq : j = k
        · subst heq
          exact Or.inl (Or.inr ⟨⟨hle, htb⟩, hlt⟩)
        · exact Or.inr ⟨hlt, j, by omega, hle, htb⟩

private def S1 : ℕ := orShift 1 897 0
private def S2 : ℕ := orShift S1 897 0
private def S3 : ℕ := orShift S2 897 0
private def excMask : ℕ := (fullMask ^^^ 1) &&& (fullMask ^^^ S3)

private lemma hendecagonal_gt (k : ℕ) (hk : 897 ≤ k) : 3613278 < hendecagonal k := by
  unfold hendecagonal
  have h1 : 9 * 897 - 7 ≤ 9 * k - 7 := by omega
  have h2 : 897 * (9 * 897 - 7) ≤ k * (9 * k - 7) := Nat.mul_le_mul hk h1
  omega

private lemma testBit_one_eq (r : ℕ) : (1 : ℕ).testBit r = true ↔ r = 0 := by
  cases r with
  | zero => simp
  | succ d => simp [Nat.testBit_succ]

private lemma testBit_S1 (r : ℕ) :
    S1.testBit r = true ↔ r < 3613279 ∧ ∃ a < 897, r = hendecagonal a := by
  rw [S1, testBit_orShift]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, testBit_one_eq]
  constructor
  · rintro ⟨hlt, a, ha, hle, hsub⟩
    exact ⟨hlt, a, ha, by omega⟩
  · rintro ⟨hlt, a, ha, rfl⟩
    exact ⟨hlt, a, ha, le_refl _, Nat.sub_self _⟩

private lemma testBit_S2 (r : ℕ) :
    S2.testBit r = true ↔ r < 3613279 ∧ ∃ a < 897, ∃ b < 897, r = hendecagonal a + hendecagonal b := by
  rw [S2, testBit_orShift]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, testBit_S1]
  constructor
  · rintro ⟨hlt, b, hb, hle, _, a, ha, hsub⟩
    exact ⟨hlt, a, ha, b, hb, by omega⟩
  · rintro ⟨hlt, a, ha, b, hb, rfl⟩
    refine ⟨hlt, b, hb, by omega, by omega, a, ha, by omega⟩

private lemma testBit_S3 (r : ℕ) :
    S3.testBit r = true ↔ r < 3613279 ∧ IsSumOfThree r := by
  rw [S3, testBit_orShift]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, testBit_S2]
  constructor
  · rintro ⟨hlt, c, hc, hle, _, a, ha, b, hb, hsub⟩
    exact ⟨hlt, a, b, c, by omega⟩
  · rintro ⟨hlt, a, b, c, rfl⟩
    have ha : a < 897 := by
      by_contra hge
      have := hendecagonal_gt a (by omega)
      omega
    have hb : b < 897 := by
      by_contra hge
      have := hendecagonal_gt b (by omega)
      omega
    have hc : c < 897 := by
      by_contra hge
      have := hendecagonal_gt c (by omega)
      omega
    refine ⟨hlt, c, hc, by omega, by omega, a, ha, b, hb, by omega⟩

private lemma testBit_excMask (r : ℕ) :
    excMask.testBit r = true ↔ 0 < r ∧ r ≤ 3613278 ∧ ¬ IsSumOfThree r := by
  rw [excMask, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor, testBit_fullMask,
    Bool.and_eq_true]
  by_cases hlt : r < 3613279
  · rw [decide_eq_true hlt]
    simp only [Bool.true_xor, Bool.not_eq_true']
    have hne0 : (1 : ℕ).testBit r = false ↔ 0 < r := by
      cases r with
      | zero => simp
      | succ d => simp [Nat.testBit_succ]
    have hnot3 : S3.testBit r = false ↔ ¬ IsSumOfThree r := by
      rw [← Bool.not_eq_true, testBit_S3]
      simp [hlt]
    rw [hne0, hnot3]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega, h2⟩
    · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
  · rw [decide_eq_false hlt]
    simp only [Bool.false_xor]
    have h1f : (1 : ℕ).testBit r = false := by
      cases r with
      | zero => omega
      | succ d => simp [Nat.testBit_succ]
    rw [h1f]
    simp only [Bool.false_eq_true, false_and, false_iff]
    omega

private def popcount8 (x : ℕ) : ℕ :=
  (x &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1) + ((x >>> 3) &&& 1) +
  ((x >>> 4) &&& 1) + ((x >>> 5) &&& 1) + ((x >>> 6) &&& 1) + ((x >>> 7) &&& 1)

private def popcountTree : ℕ → ℕ → ℕ
  | 0, m => popcount8 m
  | d + 1, m =>
    if m = 0 then 0
    else
      let half := 8 * (2 ^ d)
      popcountTree d (m &&& ((1 <<< half) - 1)) + popcountTree d (m >>> half)

private lemma bit_val_eq (m i : ℕ) :
    ((m >>> i) &&& 1) = if m.testBit i = true then 1 else 0 := by
  rw [Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (m >>> i) with h | h <;> simp [h]

private lemma popcount8_eq (m : ℕ) :
    popcount8 m = ((Finset.range 8).filter (fun i => m.testBit i = true)).card := by
  have hr : Finset.range 8 = {0, 1, 2, 3, 4, 5, 6, 7} := by decide
  rw [hr, popcount8]
  have h0 : (m &&& 1) = if m.testBit 0 = true then 1 else 0 := by
    simpa using bit_val_eq m 0
  rw [h0, bit_val_eq m 1, bit_val_eq m 2, bit_val_eq m 3,
    bit_val_eq m 4, bit_val_eq m 5, bit_val_eq m 6, bit_val_eq m 7]
  have hstep : ∀ (a : ℕ) (s : Finset ℕ), a ∉ s →
      ((insert a s).filter (fun i => m.testBit i = true)).card =
        (if m.testBit a = true then 1 else 0) + (s.filter (fun i => m.testBit i = true)).card := by
    intro a s has
    rw [Finset.filter_insert]
    split_ifs with ha
    · rw [Finset.card_insert_of_notMem (fun h => has (Finset.mem_filter.mp h).1), add_comm]
    · simp
  rw [hstep 0 _ (by decide), hstep 1 _ (by decide), hstep 2 _ (by decide),
    hstep 3 _ (by decide), hstep 4 _ (by decide), hstep 5 _ (by decide),
    hstep 6 _ (by decide),
    show ({7} : Finset ℕ) = insert 7 ∅ from rfl, hstep 7 _ (by decide)]
  simp only [Finset.filter_empty, Finset.card_empty, add_zero]
  ring

private lemma popcountTree_eq :
    ∀ d m, popcountTree d m = ((Finset.range (8 * 2 ^ d)).filter (fun i => m.testBit i = true)).card
  | 0, m => by simpa [popcountTree] using popcount8_eq m
  | d + 1, m => by
    unfold popcountTree
    by_cases hm0 : m = 0
    · subst hm0
      simp
    · rw [if_neg hm0]
      dsimp only
      rw [popcountTree_eq d, popcountTree_eq d]
      set half := 8 * 2 ^ d
      have h2 : 8 * 2 ^ (d + 1) = half + half := by
        rw [pow_succ]; ring
      rw [h2]
      have hunion : Finset.range (half + half) = Finset.range half ∪ Finset.Ico half (half + half) := by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range half) (Finset.Ico half (half + half)) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_range] at hi1
        simp only [Finset.mem_Ico] at hi2
        omega
      rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
      congr 1
      · congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_and, Nat.shiftLeft_eq,
          one_mul, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨hi, hm, _⟩; exact ⟨hi, hm⟩
        · rintro ⟨hi, hm⟩; exact ⟨hi, hm, hi⟩
      · refine Finset.card_bij (fun j _ => half + j) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico,
            Nat.testBit_shiftRight] at hj ⊢
          exact ⟨⟨by omega, by omega⟩, hj.2⟩
        · intro j1 _ j2 _ heq; omega
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_Ico] at hi
          refine ⟨i - half, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_shiftRight]
          refine ⟨by omega, ?_⟩
          rw [show half + (i - half) = i by omega]
          exact hi.2

private lemma popcount_excMask : popcountTree 19 excMask = 12453 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a214420_R1.H2 := by
  have hset : {n : ℕ | 0 < n ∧ n ≤ 3613278 ∧ ¬ IsSumOfThree n} =
      (((Finset.range (8 * 2 ^ 19)).filter (fun i => excMask.testBit i = true)) : Set ℕ) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
      testBit_excMask]
    constructor
    · rintro ⟨h0, hle, hnot⟩
      exact ⟨by omega, h0, hle, hnot⟩
    · rintro ⟨_, h0, hle, hnot⟩
      exact ⟨h0, hle, hnot⟩
  rw [OMA.R_oeis_a214420_R1.H2, hset, Set.ncard_coe_finset, ← popcountTree_eq 19 excMask,
    popcount_excMask]
