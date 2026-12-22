import OMAStatements.S_mo_402123

namespace OMA.S_mo_402123

private lemma altTerm_add (k a b : Nat) :
    altTerm k (a + b) = altTerm k a + altTerm k b := by
  unfold altTerm
  split <;> omega

private lemma altTerm_succ_cancel (k a : Nat) :
    altTerm (k + 1) a + altTerm k a = 0 := by
  unfold altTerm
  split <;> split <;> omega

private lemma altTerm_sub_one (k a : Nat) (ha : 1 ≤ a) :
    altTerm k (a - 1) = altTerm k a - altTerm k 1 := by
  unfold altTerm
  split <;> omega

private lemma altTerm_even_sub (n j : Nat) (hj : j ≤ 2 * n) :
    altTerm (2 * n - j) = altTerm j := by
  funext v
  unfold altTerm
  have hmod : (2 * n - j) % 2 = j % 2 := by omega
  rw [hmod]

private lemma part1 (d n : Nat) (c b r : Nat → Nat)
    (hr0 : r 0 = 0) (hrd : r (d + 1) = 0)
    (hc : ∀ k, k ≤ d → c k = b k + r k + r (k + 1)) :
    (∀ k, k ≤ d + 1 → altSum c k - altSum b k = altTerm (k + 1) (r k)) ∧
    altSum c (d + 1) = altSum b (d + 1) ∧
    (∀ k, k ≤ d → b k ≤ c k) ∧
    ((∀ k, n < k → k ≤ d → c k = 0) →
      ∀ k, n < k → k ≤ d → b k = 0 ∧ r k = 0 ∧ r (k + 1) = 0) := by
  have hstrong : ∀ k, k ≤ d + 1 → altSum c k - altSum b k = altTerm (k + 1) (r k) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [altSum, altTerm, hr0]
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hck := hc k (by omega)
      simp only [altSum, hck]
      have h1 : altTerm k (b k + r k + r (k + 1)) =
          altTerm k (b k) + altTerm k (r k) + altTerm k (r (k + 1)) := by
        rw [altTerm_add, altTerm_add]
      have h2 := altTerm_succ_cancel k (r k)
      have h4 : altTerm (k + 1 + 1) (r (k + 1)) = altTerm k (r (k + 1)) := by
        unfold altTerm
        have : (k + 1 + 1) % 2 = k % 2 := by omega
        rw [this]
      omega
  refine ⟨hstrong, ?_, ?_, ?_⟩
  · have h := hstrong (d + 1) (Nat.le_refl _)
    rw [hrd] at h
    unfold altTerm at h
    split at h <;> omega
  · intro k hk
    have := hc k hk
    omega
  · intro hzero k hnk hkd
    have h1 := hc k hkd
    have h2 := hzero k hnk hkd
    omega

private lemma part2 (n : Nat) (c : Nat → Nat) :
    (∀ k, k ≤ 2 * n → dualIndex (2 * n) (dualIndex (2 * n) k) = k) ∧
    (∀ k, k ≤ 2 * n → (k ≤ n ↔ n ≤ dualIndex (2 * n) k)) ∧
    ((∀ k, n < k → k ≤ 2 * n → c k = 0) →
      ∀ k, k < n → dualCounts (2 * n) c k = 0) ∧
    altSum (dualCounts (2 * n) c) (2 * n + 1) = altSum c (2 * n + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk; unfold dualIndex; omega
  · intro k hk; unfold dualIndex; omega
  · intro hc k hk
    unfold dualCounts dualIndex
    split
    · exact hc (2 * n - k) (by omega) (by omega)
    · rfl
  · have hrev : ∀ m, m ≤ 2 * n + 1 →
        altSum (dualCounts (2 * n) c) m =
        altSum c (2 * n + 1) - altSum c (2 * n + 1 - m) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp [altSum]
      | succ m ih =>
        intro hm
        have ih' := ih (by omega)
        simp only [altSum]
        have hstep : 2 * n + 1 - m = (2 * n - m) + 1 := by omega
        have hstep2 : 2 * n + 1 - (m + 1) = 2 * n - m := by omega
        have hdual : dualCounts (2 * n) c m = c (2 * n - m) := by
          unfold dualCounts dualIndex
          have : m ≤ 2 * n := by omega
          simp [this]
        have hterm : altTerm m (c (2 * n - m)) = altTerm (2 * n - m) (c (2 * n - m)) := by
          rw [altTerm_even_sub n m (by omega)]
        rw [hdual, hterm, ih', hstep2]
        rw [hstep]
        simp only [altSum]
        omega
    have h := hrev (2 * n + 1) (Nat.le_refl _)
    have h0 : 2 * n + 1 - (2 * n + 1) = 0 := by omega
    rw [h0] at h
    change altSum (dualCounts (2 * n) c) (2 * n + 1) = altSum c (2 * n + 1) - 0 at h
    omega

private lemma negCount_append (xs ys : List Int) :
    negCount (xs ++ ys) = negCount xs + negCount ys := by
  induction xs with
  | nil => simp [negCount]
  | cons x xs ih =>
    simp only [List.cons_append, negCount, ih]
    omega

private lemma negCount_negHess (xs : List Int) :
    negCount (negHess xs) = posCount xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [negHess, List.map_cons, negCount, posCount, ← negHess, ih]
    have h : (-x < 0) ↔ (0 < x) := by omega
    by_cases hx : 0 < x
    · have hnx : -x < 0 := h.mpr hx
      rw [if_pos hnx, if_pos hx]
    · have hnx : ¬ (-x < 0) := fun hc => hx (h.mp hc)
      rw [if_neg hnx, if_neg hx]

private lemma negCount_add_posCount (xs : List Int) (hnd : nonDegenerate xs) :
    negCount xs + posCount xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx0 : x ≠ 0 := hnd x (List.mem_cons_self ..)
    have hxs : nonDegenerate xs := fun y hy => hnd y (List.mem_cons_of_mem x hy)
    have ih' := ih hxs
    simp only [negCount, posCount, List.length_cons]
    by_cases h1 : x < 0
    · have h2 : ¬ (0 < x) := by omega
      simp [h1, h2]; omega
    · have h2 : 0 < x := by omega
      simp [h1, h2]; omega

private lemma int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have hmul := Int.mul_nonneg h' h'
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

private lemma quadEnergy_nonneg (w x : List Int) (hw : ∀ a, a ∈ w → 1 ≤ a) :
    0 ≤ quadEnergy w x := by
  induction w generalizing x with
  | nil => simp [quadEnergy]
  | cons a ws ih =>
    cases x with
    | nil => simp [quadEnergy]
    | cons z xs =>
      simp only [quadEnergy]
      have ha : 1 ≤ a := hw a (List.mem_cons_self ..)
      have hws : ∀ b, b ∈ ws → 1 ≤ b := fun b hb => hw b (List.mem_cons_of_mem a hb)
      have h1 : 0 ≤ a * (z * z) := Int.mul_nonneg (by omega) (int_sq_nonneg z)
      have h2 : 0 ≤ quadEnergy ws xs := ih xs hws
      omega

private lemma quadEnergy_zero (w x : List Int) (hx : ∀ z, z ∈ x → z = 0) :
    quadEnergy w x = 0 := by
  induction w generalizing x with
  | nil => simp [quadEnergy]
  | cons a ws ih =>
    cases x with
    | nil => simp [quadEnergy]
    | cons z xs =>
      simp only [quadEnergy]
      have hz : z = 0 := hx z (List.mem_cons_self ..)
      have hxs : ∀ y, y ∈ xs → y = 0 := fun y hy => hx y (List.mem_cons_of_mem z hy)
      rw [hz, ih xs hxs]
      simp

private lemma quadEnergy_coercive (w x : List Int) (R : Int)
    (hw : ∀ a, a ∈ w → 1 ≤ a) (hlen : w.length = x.length)
    (hmem : ∃ z, z ∈ x ∧ R ≤ z * z) : R ≤ quadEnergy w x := by
  induction w generalizing x with
  | nil =>
    cases x with
    | nil => rcases hmem with ⟨z, hz, _⟩; simp at hz
    | cons _ _ => simp at hlen
  | cons a ws ih =>
    cases x with
    | nil => simp at hlen
    | cons z xs =>
      simp only [quadEnergy]
      have ha : 1 ≤ a := hw a (List.mem_cons_self ..)
      have hws : ∀ b, b ∈ ws → 1 ≤ b := fun b hb => hw b (List.mem_cons_of_mem a hb)
      have hlen' : ws.length = xs.length := by simp at hlen; exact hlen
      have hsq : 0 ≤ z * z := int_sq_nonneg z
      have ha_mul : z * z ≤ a * (z * z) := by
        have hdiff : 0 ≤ (a - 1) * (z * z) := Int.mul_nonneg (by omega) hsq
        have hexp : (a - 1) * (z * z) = a * (z * z) - z * z := by
          rw [Int.sub_mul, Int.one_mul]
        omega
      have hrest : 0 ≤ quadEnergy ws xs := quadEnergy_nonneg ws xs hws
      rcases hmem with ⟨y, hy, hR⟩
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy'
      · omega
      · have hih := ih xs hws hlen' ⟨y, hy', hR⟩
        omega

private lemma part4 (d n k : Nat) (c : Nat → Nat)
    (hkd : k + 1 ≤ d) (hck : 1 ≤ c k) (hck1 : 1 ≤ c (k + 1)) :
    altSum (cancelPair c k) (d + 1) = altSum c (d + 1) ∧
    ((∀ j, n < j → j ≤ d → c j = 0) →
      ∀ j, n < j → j ≤ d → cancelPair c k j = 0) ∧
    (n < k → supercritCount (cancelPair c k) n (d + 1) + 2 = supercritCount c n (d + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have halt : ∀ m,
        altSum (cancelPair c k) m =
        if m ≤ k then altSum c m
        else if m = k + 1 then altSum c m - altTerm k 1
        else altSum c m := by
      intro m
      induction m with
      | zero =>
        simp [altSum]
      | succ m ih =>
        simp only [altSum]
        by_cases hm1 : m < k
        · have hne1 : m ≠ k := by omega
          have hne2 : m ≠ k + 1 := by omega
          have hcp : cancelPair c k m = c m := by unfold cancelPair; simp [hne1, hne2]
          have hle1 : m ≤ k := by omega
          have hle2 : m + 1 ≤ k := by omega
          rw [ih, if_pos hle1, if_pos hle2, hcp]
        · by_cases hm2 : m = k
          · subst hm2
            have hcp : cancelPair c m m = c m - 1 := by unfold cancelPair; simp
            have hle1 : m ≤ m := Nat.le_refl m
            have hle2 : ¬ (m + 1 ≤ m) := by omega
            rw [ih, if_pos hle1, if_neg hle2, if_pos rfl, hcp, altTerm_sub_one m (c m) hck]
            omega
          · by_cases hm3 : m = k + 1
            · subst hm3
              have hcp : cancelPair c k (k + 1) = c (k + 1) - 1 := by
                unfold cancelPair; simp
              have hle1 : ¬ (k + 1 ≤ k) := by omega
              have hle2 : ¬ (k + 1 + 1 ≤ k) := by omega
              have hne2 : k + 1 + 1 ≠ k + 1 := by omega
              rw [ih, if_neg hle1, if_pos rfl, if_neg hle2, if_neg hne2, hcp,
                  altTerm_sub_one (k + 1) (c (k + 1)) hck1]
              have hcan := altTerm_succ_cancel k 1
              omega
            · have hne1 : m ≠ k := by omega
              have hne2 : m ≠ k + 1 := by omega
              have hcp : cancelPair c k m = c m := by unfold cancelPair; simp [hne1, hne2]
              have hle1 : ¬ (m ≤ k) := by omega
              have hle2 : ¬ (m + 1 ≤ k) := by omega
              have hne3 : m + 1 ≠ k + 1 := by omega
              rw [ih, if_neg hle1, if_neg hne2, if_neg hle2, if_neg hne3, hcp]
    have h := halt (d + 1)
    have h1 : ¬ (d + 1 ≤ k) := by omega
    have h2 : d + 1 ≠ k + 1 := by omega
    rw [if_neg h1, if_neg h2] at h
    exact h
  · intro hc j hnj hjd
    have hcj := hc j hnj hjd
    unfold cancelPair
    split
    · omega
    · split <;> omega
  · intro hnk
    have hsc : ∀ m,
        supercritCount (cancelPair c k) n m +
          (if m ≤ k then 0 else if m = k + 1 then 1 else 2) =
        supercritCount c n m := by
      intro m
      induction m with
      | zero =>
        simp [supercritCount]
      | succ m ih =>
        simp only [supercritCount]
        by_cases hm1 : m < k
        · have hne1 : m ≠ k := by omega
          have hne2 : m ≠ k + 1 := by omega
          have hcp : cancelPair c k m = c m := by unfold cancelPair; simp [hne1, hne2]
          have hle1 : m ≤ k := by omega
          have hle2 : m + 1 ≤ k := by omega
          rw [if_pos hle1] at ih
          rw [if_pos hle2, hcp]
          omega
        · by_cases hm2 : m = k
          · subst hm2
            have hcp : cancelPair c m m = c m - 1 := by unfold cancelPair; simp
            have hle1 : m ≤ m := Nat.le_refl m
            have hle2 : ¬ (m + 1 ≤ m) := by omega
            rw [if_pos hle1] at ih
            rw [if_neg hle2, if_pos rfl, hcp, if_pos hnk, if_pos hnk]
            omega
          · by_cases hm3 : m = k + 1
            · subst hm3
              have hcp : cancelPair c k (k + 1) = c (k + 1) - 1 := by
                unfold cancelPair; simp
              have hle1 : ¬ (k + 1 ≤ k) := by omega
              have hle2 : ¬ (k + 1 + 1 ≤ k) := by omega
              have hne2 : k + 1 + 1 ≠ k + 1 := by omega
              have hnk1 : n < k + 1 := by omega
              rw [if_neg hle1, if_pos rfl] at ih
              rw [if_neg hle2, if_neg hne2, hcp, if_pos hnk1, if_pos hnk1]
              omega
            · have hne1 : m ≠ k := by omega
              have hne2 : m ≠ k + 1 := by omega
              have hcp : cancelPair c k m = c m := by unfold cancelPair; simp [hne1, hne2]
              have hle1 : ¬ (m ≤ k) := by omega
              have hle2 : ¬ (m + 1 ≤ k) := by omega
              have hne3 : m + 1 ≠ k + 1 := by omega
              rw [if_neg hle1, if_neg hne2] at ih
              rw [if_neg hle2, if_neg hne3, hcp]
              omega
    have h := hsc (d + 1)
    have h1 : ¬ (d + 1 ≤ k) := by omega
    have h2 : d + 1 ≠ k + 1 := by omega
    rw [if_neg h1, if_neg h2] at h
    exact h

end OMA.S_mo_402123

theorem OMA.solution : type_of% @OMA.S_mo_402123.main := by
  open OMA.S_mo_402123 in
  refine ⟨part1, part2, ⟨negCount_append, negCount_negHess, ?_, ?_⟩, part4⟩
  · intro n xs hnd hlen
    have hsum := negCount_add_posCount xs hnd
    rw [← negCount_negHess xs, hlen] at hsum
    exact ⟨hsum, by omega⟩
  · intro w x R hw
    exact ⟨quadEnergy_nonneg w x hw, quadEnergy_zero w x, quadEnergy_coercive w x R hw⟩
