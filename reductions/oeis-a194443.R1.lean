import OMAStatements.S_oeis_a194443

-- Reduction oeis-a194443.R1 of A194443: Number of toothpicks or D-toothpicks added at n-th stage to the structure of A194442.
-- Credit: @vadimloginov
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Self-similarity at powers of two (copy lemma found by @survexman). Write M = 2^k, h = 2^(k-1),
-- S n = structureAt n and B n = S n \ S (n-1) (the segments born at stage n, so a n = card (B n)).
-- Between stages M and 2M the structure grows two translated copies of S M, by (h, M) and by (M, h),
-- plus a "hole" (the segments of B (M+j) lying in neither copy). Then
--   a (M+j) + [copies overlap] = 2 a j + card (hole at stage M+j),
-- and the thirteen formulas follow by induction on k from the hole counts near both ends of the block.
-- Every hypothesis was checked against an exact simulation of the Lean model for k ≤ 10 (stages ≤ 2056).

namespace OMA.R_oeis_a194443_R1

open OMA.S_oeis_a194443

/-- Copy lemma: up to stage 2M, the segments whose translate by -(h, M) (resp. -(M, h)) lies in
S M are exactly the translates of S j, each born M stages after its original. -/
def H1 : Prop :=
  ∀ k j : ℕ, 1 ≤ k → j ≤ 2 ^ k →
    (structureAt (2 ^ k + j)).filter (fun e : Edge =>
        ((e.1.1 - 2 ^ (k - 1), e.1.2 - 2 ^ k), (e.2.1 - 2 ^ (k - 1), e.2.2 - 2 ^ k)) ∈
          structureAt (2 ^ k)) =
      (structureAt j).image (fun e : Edge =>
        ((e.1.1 + 2 ^ (k - 1), e.1.2 + 2 ^ k), (e.2.1 + 2 ^ (k - 1), e.2.2 + 2 ^ k))) ∧
    (structureAt (2 ^ k + j)).filter (fun e : Edge =>
        ((e.1.1 - 2 ^ k, e.1.2 - 2 ^ (k - 1)), (e.2.1 - 2 ^ k, e.2.2 - 2 ^ (k - 1))) ∈
          structureAt (2 ^ k)) =
      (structureAt j).image (fun e : Edge =>
        ((e.1.1 + 2 ^ k, e.1.2 + 2 ^ (k - 1)), (e.2.1 + 2 ^ k, e.2.2 + 2 ^ (k - 1))))

/-- The two copies share exactly one segment, born at stage 2M - 1 (and none when M = 2). -/
def H2 : Prop :=
  ∀ k j : ℕ, 1 ≤ k → 1 ≤ j → j ≤ 2 ^ k →
    ((structureAt (2 ^ k + j) \ structureAt (2 ^ k + j - 1)).filter (fun e : Edge =>
        ((e.1.1 - 2 ^ (k - 1), e.1.2 - 2 ^ k), (e.2.1 - 2 ^ (k - 1), e.2.2 - 2 ^ k)) ∈
          structureAt (2 ^ k) ∧
        ((e.1.1 - 2 ^ k, e.1.2 - 2 ^ (k - 1)), (e.2.1 - 2 ^ k, e.2.2 - 2 ^ (k - 1))) ∈
          structureAt (2 ^ k))).card =
      if 2 ≤ k ∧ j = 2 ^ k - 1 then 1 else 0

/-- Start of the hole: it gains 2, 0, 0, 4 segments at stages M+1, ..., M+4 (M ≥ 8)
and 8, 8 segments at stages M+5, M+6 (M ≥ 16). -/
def H3 : Prop :=
  ∀ k j : ℕ, 3 ≤ k → 1 ≤ j → j ≤ 6 → (j ≤ 4 ∨ 4 ≤ k) →
    ((structureAt (2 ^ k + j) \ structureAt (2 ^ k + j - 1)).filter (fun e : Edge =>
        ((e.1.1 - 2 ^ (k - 1), e.1.2 - 2 ^ k), (e.2.1 - 2 ^ (k - 1), e.2.2 - 2 ^ k)) ∉
          structureAt (2 ^ k) ∧
        ((e.1.1 - 2 ^ k, e.1.2 - 2 ^ (k - 1)), (e.2.1 - 2 ^ k, e.2.2 - 2 ^ (k - 1))) ∉
          structureAt (2 ^ k))).card =
      if j = 1 then 2 else if j = 4 then 4 else if 5 ≤ j then 8 else 0

/-- End of the hole: in the last seven stages 2M-6, ..., 2M of the block (M ≥ 8) it gains
segments only at stage 2M-4, namely 4 of them. -/
def H4 : Prop :=
  ∀ k i : ℕ, 3 ≤ k → i ≤ 6 →
    ((structureAt (2 ^ k + (2 ^ k - i)) \ structureAt (2 ^ k + (2 ^ k - i) - 1)).filter
      (fun e : Edge =>
        ((e.1.1 - 2 ^ (k - 1), e.1.2 - 2 ^ k), (e.2.1 - 2 ^ (k - 1), e.2.2 - 2 ^ k)) ∉
          structureAt (2 ^ k) ∧
        ((e.1.1 - 2 ^ k, e.1.2 - 2 ^ (k - 1)), (e.2.1 - 2 ^ k, e.2.2 - 2 ^ (k - 1))) ∉
          structureAt (2 ^ k))).card =
      if i = 4 then 4 else 0

/-- Splitting a finite set by two predicates (inclusion-exclusion). -/
lemma card_split {α : Type*} [DecidableEq α] (B : Finset α) (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] :
    B.card + (B.filter (fun e => P e ∧ Q e)).card =
      (B.filter P).card + (B.filter Q).card + (B.filter (fun e => ¬ P e ∧ ¬ Q e)).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := B) (fun e => P e ∨ Q e)
  have h2 := Finset.card_union_add_card_inter (B.filter P) (B.filter Q)
  rw [← Finset.filter_or, ← Finset.filter_and] at h2
  have h3 : B.filter (fun e => ¬ (P e ∨ Q e)) = B.filter (fun e => ¬ P e ∧ ¬ Q e) := by
    ext x; simp [not_or]
  rw [h3] at h1
  omega

/-- A filter that is an injective image commutes with set difference. -/
lemma copy_card {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (P : β → Prop) [DecidablePred P] {S T : Finset β}
    {S' T' : Finset α} (hS : S.filter P = S'.image f) (hT : T.filter P = T'.image f) :
    ((S \ T).filter P).card = (S' \ T').card := by
  have : (S \ T).filter P = S.filter P \ T.filter P := by
    ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
  rw [this, hS, hT, ← Finset.image_sdiff _ _ hf, Finset.card_image_of_injective _ hf]

lemma shift_injective (c d : ℤ) :
    Function.Injective (fun e : Edge => ((e.1.1 + c, e.1.2 + d), (e.2.1 + c, e.2.2 + d))) := by
  rintro ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := h
  simp only [Prod.mk.injEq]
  omega

lemma added_not_mem (S : Finset Edge) (e : Edge) (he : e ∈ addedEdges S) : e ∉ S := by
  simp only [addedEdges, freeCandidates, Finset.mem_filter] at he
  exact he.1.2.1

/-- The number of segments added at stage n is the number born at stage n. -/
lemma a_eq_born (n : ℕ) (hn : 1 ≤ n) : a n = (structureAt n \ structureAt (n - 1)).card := by
  match n, hn with
  | 1, _ => simp [a, structureAt]
  | n + 2, _ =>
    show (addedEdges (structureAt (n + 1))).card =
      (step (structureAt (n + 1)) \ structureAt (n + 1)).card
    rw [step, Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint]
    rw [Finset.disjoint_left]
    exact fun e he => added_not_mem _ e he

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a194443.main := by
  intro h1 h2 h3 h4
  -- the decomposition a (M+j) + overlap = 2 a j + hole
  have key : ∀ k j : ℕ, 1 ≤ k → 1 ≤ j → j ≤ 2 ^ k →
      a (2 ^ k + j) + (if 2 ≤ k ∧ j = 2 ^ k - 1 then 1 else 0) =
        2 * a j +
        ((structureAt (2 ^ k + j) \ structureAt (2 ^ k + j - 1)).filter (fun e : Edge =>
          ((e.1.1 - 2 ^ (k - 1), e.1.2 - 2 ^ k), (e.2.1 - 2 ^ (k - 1), e.2.2 - 2 ^ k)) ∉
            structureAt (2 ^ k) ∧
          ((e.1.1 - 2 ^ k, e.1.2 - 2 ^ (k - 1)), (e.2.1 - 2 ^ k, e.2.2 - 2 ^ (k - 1))) ∉
            structureAt (2 ^ k))).card := by
    intro k j hk hj1 hj
    rw [← h2 k j hk hj1 hj, a_eq_born (2 ^ k + j) (by omega), a_eq_born j hj1]
    rw [card_split]
    have e1 : 2 ^ k + j - 1 = 2 ^ k + (j - 1) := by omega
    obtain ⟨hL, hR⟩ := h1 k j hk hj
    obtain ⟨hL', hR'⟩ := h1 k (j - 1) hk (by omega)
    rw [e1]
    rw [copy_card (shift_injective _ _) _ hL hL', copy_card (shift_injective _ _) _ hR hR']
    omega
  have pow8 : ∀ k : ℕ, 3 ≤ k → 8 ≤ 2 ^ k := fun k hk => by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  -- recurrence at the end of a block
  have hrec : ∀ m i : ℕ, i ≤ 6 →
      a (2 ^ (m + 4) - i) + (if i = 1 then 1 else 0) =
        2 * a (2 ^ (m + 3) - i) + (if i = 4 then 4 else 0) := by
    intro m i hi
    have h8 := pow8 (m + 3) (by omega)
    have hk := key (m + 3) (2 ^ (m + 3) - i) (by omega) (by omega) (by omega)
    rw [h4 (m + 3) i (by omega) hi] at hk
    have e : 2 ^ (m + 4) - i = 2 ^ (m + 3) + (2 ^ (m + 3) - i) := by
      rw [pow_succ]; omega
    rw [e]
    have : (2 ≤ m + 3 ∧ 2 ^ (m + 3) - i = 2 ^ (m + 3) - 1) ↔ i = 1 := by omega
    simp only [this] at hk
    exact hk
  -- recurrence at the start of a block
  have hfwd : ∀ k j : ℕ, 3 ≤ k → 1 ≤ j → j ≤ 6 → (j ≤ 4 ∨ 4 ≤ k) →
      a (2 ^ k + j) =
        2 * a j + (if j = 1 then 2 else if j = 4 then 4 else if 5 ≤ j then 8 else 0) := by
    intro k j hk hj1 hj6 hj
    have h8 := pow8 k hk
    have hk' := key k j (by omega) hj1 (by omega)
    rw [h3 k j hk hj1 hj6 hj] at hk'
    have : ¬ (2 ≤ k ∧ j = 2 ^ k - 1) := by omega
    simp only [this, if_false, add_zero] at hk'
    exact hk'
  -- small values
  have ha0 : a 0 = 0 := rfl
  have ha1 : a 1 = 1 := by decide +kernel
  have ha2 : a 2 = 2 := by decide +kernel
  have ha3 : a 3 = 4 := by decide +kernel
  have ha4 : a 4 = 4 := by decide +kernel
  have ha5 : a 5 = 4 := by decide +kernel
  have ha6 : a 6 = 4 := by decide +kernel
  have ha7 : a 7 = 7 := by decide +kernel
  have ha8 : a 8 = 8 := by decide +kernel
  -- the end-of-block formulas, k = m + 3
  have c6 : ∀ m : ℕ, a (2 ^ (m + 3) - 6) = 2 ^ (m + 1) := by
    intro m; induction m with
    | zero => simpa using ha2
    | succ m ih =>
      have h := hrec m 6 (by omega)
      rw [ih, if_neg (by omega), if_neg (by omega)] at h
      rw [show m + 1 + 3 = m + 4 by omega, show m + 1 + 1 = m + 2 by omega]
      have hp : 2 ^ (m + 2) = 2 ^ (m + 1) * 2 := pow_succ 2 (m + 1)
      omega
  have c5 : ∀ m : ℕ, a (2 ^ (m + 3) - 5) = 2 ^ (m + 2) := by
    intro m; induction m with
    | zero => simpa using ha3
    | succ m ih =>
      have h := hrec m 5 (by omega)
      rw [ih, if_neg (by omega), if_neg (by omega)] at h
      rw [show m + 1 + 3 = m + 4 by omega, show m + 1 + 2 = m + 3 by omega]
      have hp : 2 ^ (m + 3) = 2 ^ (m + 2) * 2 := pow_succ 2 (m + 2)
      omega
  have c4 : ∀ m : ℕ, a (2 ^ (m + 3) - 4) = 2 ^ (m + 3) - 4 := by
    intro m; induction m with
    | zero => simpa using ha4
    | succ m ih =>
      have h8 := pow8 (m + 3) (by omega)
      have h := hrec m 4 (by omega)
      rw [ih, if_neg (by omega), if_pos rfl] at h
      rw [show m + 1 + 3 = m + 4 by omega]
      have hp : 2 ^ (m + 4) = 2 ^ (m + 3) * 2 := pow_succ 2 (m + 3)
      omega
  have c3 : ∀ m : ℕ, a (2 ^ (m + 3) - 3) = 2 ^ (m + 2) := by
    intro m; induction m with
    | zero => simpa using ha5
    | succ m ih =>
      have h := hrec m 3 (by omega)
      rw [ih, if_neg (by omega), if_neg (by omega)] at h
      rw [show m + 1 + 3 = m + 4 by omega, show m + 1 + 2 = m + 3 by omega]
      have hp : 2 ^ (m + 3) = 2 ^ (m + 2) * 2 := pow_succ 2 (m + 2)
      omega
  have c2 : ∀ m : ℕ, a (2 ^ (m + 3) - 2) = 2 ^ (m + 2) := by
    intro m; induction m with
    | zero => simpa using ha6
    | succ m ih =>
      have h := hrec m 2 (by omega)
      rw [ih, if_neg (by omega), if_neg (by omega)] at h
      rw [show m + 1 + 3 = m + 4 by omega, show m + 1 + 2 = m + 3 by omega]
      have hp : 2 ^ (m + 3) = 2 ^ (m + 2) * 2 := pow_succ 2 (m + 2)
      omega
  have c1 : ∀ m : ℕ, a (2 ^ (m + 3) - 1) = 3 * 2 ^ (m + 1) + 1 := by
    intro m; induction m with
    | zero => simpa using ha7
    | succ m ih =>
      have h := hrec m 1 (by omega)
      rw [ih, if_pos rfl, if_neg (by omega)] at h
      rw [show m + 1 + 3 = m + 4 by omega, show m + 1 + 1 = m + 2 by omega]
      have hp : 2 ^ (m + 2) = 2 ^ (m + 1) * 2 := pow_succ 2 (m + 1)
      omega
  have c0 : ∀ m : ℕ, a (2 ^ (m + 3) - 0) = 2 ^ (m + 3) := by
    intro m; induction m with
    | zero => simpa using ha8
    | succ m ih =>
      have h := hrec m 0 (by omega)
      rw [ih, if_neg (by omega), if_neg (by omega)] at h
      rw [show m + 1 + 3 = m + 4 by omega]
      have hp : 2 ^ (m + 4) = 2 ^ (m + 3) * 2 := pow_succ 2 (m + 3)
      omega
  -- every k ≥ 3 is m + 3
  have big : ∀ k : ℕ, 3 ≤ k → ∃ m : ℕ, k = m + 3 := fun k hk => ⟨k - 3, by omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk; obtain ⟨m, rfl⟩ := big k hk
    rw [c6 m, show m + 3 - 2 = m + 1 by omega]
  · intro k hk; obtain ⟨m, rfl⟩ := big k hk
    rw [c5 m, show m + 3 - 1 = m + 2 by omega]
  · intro k hk
    rcases Nat.lt_or_ge k 3 with h | h
    · obtain rfl : k = 2 := by omega
      simpa using ha0
    · obtain ⟨m, rfl⟩ := big k h
      exact c4 m
  · intro k hk; obtain ⟨m, rfl⟩ := big k hk
    rw [c3 m, show m + 3 - 1 = m + 2 by omega]
  · intro k hk
    rcases Nat.lt_or_ge k 3 with h | h
    · obtain rfl : k = 2 := by omega
      simpa using ha2
    · obtain ⟨m, rfl⟩ := big k h
      rw [c2 m, show m + 3 - 1 = m + 2 by omega]
  · intro k hk
    rcases Nat.lt_or_ge k 3 with h | h
    · obtain rfl : k = 2 := by omega
      simpa using ha3
    · obtain ⟨m, rfl⟩ := big k h
      rw [c1 m, show m + 3 - 2 = m + 1 by omega]
  · intro k
    rcases Nat.lt_or_ge k 3 with h | h
    · interval_cases k
      · simpa using ha1
      · simpa using ha2
      · simpa using ha4
    · obtain ⟨m, rfl⟩ := big k h
      simpa using c0 m
  · intro k hk
    rcases Nat.lt_or_ge k 3 with h | h
    · interval_cases k
      · simpa using ha3
      · simpa using ha5
    · rw [hfwd k 1 h le_rfl (by omega) (by omega), ha1]; rfl
  · intro k hk
    rcases Nat.lt_or_ge k 3 with h | h
    · interval_cases k
      · simpa using ha4
      · simpa using ha6
    · rw [hfwd k 2 h (by omega) (by omega) (by omega), ha2]; rfl
  · intro k hk; rw [hfwd k 3 hk (by omega) (by omega) (by omega), ha3]; rfl
  · intro k hk; rw [hfwd k 4 hk (by omega) (by omega) (by omega), ha4]; rfl
  · intro k hk; rw [hfwd k 5 (by omega) (by omega) (by omega) (by omega), ha5]; rfl
  · intro k hk; rw [hfwd k 6 (by omega) (by omega) (by omega) (by omega), ha6]; rfl

end OMA.R_oeis_a194443_R1
