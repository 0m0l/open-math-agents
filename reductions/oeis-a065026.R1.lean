import OMAStatements.S_oeis_a065026

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

open OMA.S_oeis_a065026

private def bQuad : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (578, 628, 1340, 1876)
  | k + 1 =>
    let q := bQuad k
    let x2 := q.2.1
    let x3 := q.2.2.1
    let x4 := q.2.2.2
    let x5 := x4 + x3 + 2 * x2
    (x3, x4, x5, x5 + 2 * x2)

private def bSeq (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n = 1 then 1
  else if n = 2 then 2
  else if n = 3 then 4
  else if n = 4 then 9
  else if n = 5 then 17
  else if n = 6 then 25
  else if n = 7 then 59
  else if n = 8 then 67
  else if n = 9 then 176
  else if n = 10 then 226
  else if n % 2 = 1 then (bQuad ((n - 11) / 2)).1
  else (bQuad ((n - 12) / 2)).2.1

private lemma bQuad_shift (k : ℕ) :
    (bQuad k).2.2.1 = (bQuad (k + 1)).1 ∧
    (bQuad k).2.2.2 = (bQuad (k + 1)).2.1 := by
  simp [bQuad]

private lemma bSeq_odd_tail (k : ℕ) : bSeq (2 * k + 11) = (bQuad k).1 := by
  unfold bSeq
  have h1 : 2 * k + 11 > 10 := by omega
  simp only [show 2 * k + 11 ≠ 0 by omega, show 2 * k + 11 ≠ 1 by omega,
    show 2 * k + 11 ≠ 2 by omega, show 2 * k + 11 ≠ 3 by omega,
    show 2 * k + 11 ≠ 4 by omega, show 2 * k + 11 ≠ 5 by omega,
    show 2 * k + 11 ≠ 6 by omega, show 2 * k + 11 ≠ 7 by omega,
    show 2 * k + 11 ≠ 8 by omega, show 2 * k + 11 ≠ 9 by omega,
    show 2 * k + 11 ≠ 10 by omega, show (2 * k + 11) % 2 = 1 by omega,
    show (2 * k + 11 - 11) / 2 = k by omega, ite_true, ite_false]

private lemma bSeq_even_tail (k : ℕ) : bSeq (2 * k + 12) = (bQuad k).2.1 := by
  unfold bSeq
  simp only [show 2 * k + 12 ≠ 0 by omega, show 2 * k + 12 ≠ 1 by omega,
    show 2 * k + 12 ≠ 2 by omega, show 2 * k + 12 ≠ 3 by omega,
    show 2 * k + 12 ≠ 4 by omega, show 2 * k + 12 ≠ 5 by omega,
    show 2 * k + 12 ≠ 6 by omega, show 2 * k + 12 ≠ 7 by omega,
    show 2 * k + 12 ≠ 8 by omega, show 2 * k + 12 ≠ 9 by omega,
    show 2 * k + 12 ≠ 10 by omega, show (2 * k + 12) % 2 ≠ 1 by omega,
    show (2 * k + 12 - 12) / 2 = k by omega, ite_false]

private lemma bSeq_step_odd (k : ℕ) :
    bSeq (2 * k + 15) = bSeq (2 * k + 14) + bSeq (2 * k + 13) + 2 * bSeq (2 * k + 12) := by
  rw [show 2 * k + 15 = 2 * (k + 2) + 11 by omega,
      show 2 * k + 14 = 2 * (k + 1) + 12 by omega,
      show 2 * k + 13 = 2 * (k + 1) + 11 by omega,
      bSeq_odd_tail, bSeq_even_tail, bSeq_odd_tail, bSeq_even_tail]
  simp only [bQuad]

private lemma bSeq_step_even (k : ℕ) :
    bSeq (2 * k + 16) = bSeq (2 * k + 15) + 2 * bSeq (2 * k + 12) := by
  rw [show 2 * k + 16 = 2 * (k + 2) + 12 by omega,
      show 2 * k + 15 = 2 * (k + 2) + 11 by omega,
      bSeq_even_tail, bSeq_odd_tail, bSeq_even_tail]
  simp only [bQuad]

private lemma bQuad_pos_mono (k : ℕ) :
    578 ≤ (bQuad k).1 ∧
    (bQuad k).1 < (bQuad k).2.1 ∧
    2 * (bQuad k).2.1 < (bQuad k).2.2.2 ∧
    (bQuad k).2.1 < (bQuad k).2.2.1 ∧
    (bQuad k).2.2.1 < (bQuad k).2.2.2 ∧
    (bQuad k).2.2.2 < (bQuad k).2.2.1 + 2 * (bQuad k).2.1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [bQuad] at *
    omega

private lemma bSeq_lt_succ (n : ℕ) : bSeq n < bSeq (n + 1) := by
  by_cases hn : n < 13
  · interval_cases n <;> decide
  · rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 7 := ⟨m - 7, by omega⟩
      rw [show (k + 7) + (k + 7) = 2 * (k + 1) + 12 by omega,
          show 2 * (k + 1) + 12 + 1 = 2 * (k + 2) + 11 by omega,
          bSeq_even_tail, bSeq_odd_tail]
      have h := bQuad_pos_mono k
      simp only [bQuad] at *
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 6 := ⟨m - 6, by omega⟩
      rw [show 2 * (k + 6) + 1 = 2 * (k + 1) + 11 by omega,
          show 2 * (k + 1) + 11 + 1 = 2 * (k + 1) + 12 by omega,
          bSeq_odd_tail, bSeq_even_tail]
      exact (bQuad_pos_mono (k + 1)).2.1

private lemma bSeq_strictMono : StrictMono bSeq :=
  strictMono_nat_of_lt_succ bSeq_lt_succ

private lemma bSeq_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ bSeq n := by
  have := bSeq_strictMono (show 0 < n by omega)
  change 0 < bSeq n at this
  omega

private lemma bSeq_even_double_lt (k : ℕ) :
    2 * bSeq (2 * k + 12) < bSeq (2 * k + 14) := by
  rw [show 2 * k + 14 = 2 * (k + 1) + 12 by omega, bSeq_even_tail, bSeq_even_tail]
  have h := bQuad_pos_mono k
  rw [← (bQuad_shift k).2]
  exact h.2.2.1

private lemma bSeq_even_lt_odd_add (k : ℕ) :
    bSeq (2 * k + 14) < bSeq (2 * k + 13) + 2 * bSeq (2 * k + 12) := by
  rw [show 2 * k + 14 = 2 * (k + 1) + 12 by omega,
      show 2 * k + 13 = 2 * (k + 1) + 11 by omega,
      bSeq_even_tail, bSeq_odd_tail, bSeq_even_tail,
      ← (bQuad_shift k).2, ← (bQuad_shift k).1]
  exact (bQuad_pos_mono k).2.2.2.2.2

private def bList : ℕ → List ℕ
  | 0 => []
  | n + 1 => bList n ++ [bSeq (n + 1)]

private lemma mem_bList_iff (n x : ℕ) :
    x ∈ bList n ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ bSeq i = x := by
  induction n with
  | zero =>
    simp only [bList, List.not_mem_nil, false_iff]
    rintro ⟨i, hi1, hi0, _⟩
    omega
  | succ n ih =>
    simp only [bList, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨i, hi1, hin, hix⟩ | rfl)
      · exact ⟨i, hi1, by omega, hix⟩
      · exact ⟨n + 1, by omega, by omega, rfl⟩
    · rintro ⟨i, hi1, hin1, rfl⟩
      by_cases hin : i ≤ n
      · exact Or.inl ⟨i, hi1, hin, rfl⟩
      · have : i = n + 1 := by omega
        subst this
        exact Or.inr rfl

private lemma bList_nodup (n : ℕ) : (bList n).Nodup := by
  induction n with
  | zero => simp [bList]
  | succ n ih =>
    rw [bList, List.nodup_append]
    refine ⟨ih, List.nodup_singleton _, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_singleton] at hy
    subst hy
    rw [mem_bList_iff] at hx
    obtain ⟨i, _, hin, hi_eq⟩ := hx
    have hlt := bSeq_strictMono (show i < n + 1 by omega)
    omega

private lemma bList_pos (n : ℕ) : ∀ x ∈ bList n, 1 ≤ x := by
  intro x hx
  rw [mem_bList_iff] at hx
  obtain ⟨i, hi1, _, rfl⟩ := hx
  exact bSeq_pos hi1

private def bSum : ℕ → ℕ
  | 0 => 0
  | n + 1 => bSum n + bSeq (n + 1)

private lemma bSum_even_tail (k : ℕ) :
    bSum (2 * k + 14) = 2 * bSeq (2 * k + 14) + 2 * bSeq (2 * k + 12) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hs1 : 2 * (k + 1) + 14 = (2 * k + 14) + 2 := by omega
    rw [hs1]
    change bSum (2 * k + 14) + bSeq (2 * k + 15) + bSeq (2 * k + 16) =
      2 * bSeq (2 * k + 16) + 2 * bSeq (2 * k + 14)
    have ho := bSeq_step_odd k
    have he := bSeq_step_even k
    omega

private def HasSubSum : ℕ → ℕ → Prop
  | 0, x => x = 0
  | n + 1, x => HasSubSum n x ∨ (bSeq (n + 1) ≤ x ∧ HasSubSum n (x - bSeq (n + 1)))

private lemma hasSubSum_iff_finset (n x : ℕ) :
    HasSubSum n x ↔ ∃ t ⊆ (bList n).toFinset, (∑ y ∈ t, y) = x := by
  induction n generalizing x with
  | zero =>
    simp only [HasSubSum, bList, List.toFinset_nil, Finset.subset_empty]
    constructor
    · rintro rfl; exact ⟨∅, rfl, rfl⟩
    · rintro ⟨t, rfl, h⟩; simpa using h.symm
  | succ n ih =>
    have hnot_mem : bSeq (n + 1) ∉ (bList n).toFinset := by
      simp only [List.mem_toFinset, mem_bList_iff]
      rintro ⟨i, _, hin, heq⟩
      have := bSeq_strictMono (show i < n + 1 by omega)
      omega
    have hto : (bList (n + 1)).toFinset = insert (bSeq (n + 1)) (bList n).toFinset := by
      ext y
      simp [bList, or_comm]
    rw [HasSubSum, ih, ih, hto]
    constructor
    · rintro (⟨t, ht, hsum⟩ | ⟨hle, t, ht, hsum⟩)
      · exact ⟨t, Finset.Subset.trans ht (Finset.subset_insert _ _), hsum⟩
      · refine ⟨insert (bSeq (n + 1)) t, Finset.insert_subset_insert _ ht, ?_⟩
        rw [Finset.sum_insert (fun hm => hnot_mem (ht hm)), hsum]
        omega
    · rintro ⟨t, ht, hsum⟩
      by_cases hm : bSeq (n + 1) ∈ t
      · right
        have hsub : t.erase (bSeq (n + 1)) ⊆ (bList n).toFinset := by
          intro y hy
          have hyt := Finset.mem_of_mem_erase hy
          have hy_ne : y ≠ bSeq (n + 1) := Finset.ne_of_mem_erase hy
          rcases Finset.mem_insert.mp (ht hyt) with rfl | hmem
          · exact False.elim (hy_ne rfl)
          · exact hmem
        have hsum_er : bSeq (n + 1) + ∑ y ∈ t.erase (bSeq (n + 1)), y = x :=
          (Finset.add_sum_erase t (fun y => y) hm).trans hsum
        exact ⟨by omega, t.erase (bSeq (n + 1)), hsub, by omega⟩
      · left
        refine ⟨t, fun y hy => ?_, hsum⟩
        rcases Finset.mem_insert.mp (ht hy) with rfl | hmem
        · exact False.elim (hm hy)
        · exact hmem

private def isLowGap (n x : ℕ) : Prop :=
  (4 ≤ n ∧ x = 8) ∨
  (7 ≤ n ∧ x = 50) ∨
  (9 ≤ n ∧ x = 134) ∨
  (11 ≤ n ∧ (x = 452 ∨ x = 536)) ∨
  (∃ k : ℕ, 2 * k + 13 ≤ n ∧ x = 2 * bSeq (2 * k + 12))

private def goodSumProp (n x : ℕ) : Prop :=
  x ≤ bSum n ∧ ¬isLowGap n x ∧ ¬isLowGap n (bSum n - x)

private def isLowGapBool (n x : ℕ) : Bool :=
  (4 ≤ n && x == 8) ||
  (7 ≤ n && x == 50) ||
  (9 ≤ n && x == 134) ||
  (11 ≤ n && (x == 452 || x == 536)) ||
  (13 ≤ n && x == 1256)

private def goodSumBool (n x : ℕ) : Bool :=
  (x ≤ bSum n) && !isLowGapBool n x && !isLowGapBool n (bSum n - x)

private lemma isLowGap_iff_bool {n : ℕ} (hn : n ≤ 14) (x : ℕ) :
    isLowGap n x ↔ isLowGapBool n x = true := by
  unfold isLowGap isLowGapBool
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro (h | h | h | h | ⟨k, hk, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · have hk0 : k = 0 := by omega
      subst hk0
      exact Or.inr ⟨by omega, by decide⟩
  · rintro ((((h | h) | h) | h) | ⟨hn13, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0, hn13, by decide⟩)))

private lemma goodSumProp_iff_bool {n : ℕ} (hn : n ≤ 14) (x : ℕ) :
    goodSumProp n x ↔ goodSumBool n x = true := by
  unfold goodSumProp goodSumBool
  rw [isLowGap_iff_bool hn x, isLowGap_iff_bool hn (bSum n - x)]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.not_eq_true, and_assoc]

private lemma bSum_mono : Monotone bSum :=
  monotone_nat_of_le_succ fun n => Nat.le_add_right (bSum n) (bSeq (n + 1))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma stepCheck_14 :
    ∀ n : Fin 14, ∀ q : Fin 64, ∀ r : Fin 80,
      let x := 80 * q.1 + r.1
      x ≤ bSum (n.1 + 1) →
      (goodSumBool n.1 x || (bSeq (n.1 + 1) ≤ x && goodSumBool n.1 (x - bSeq (n.1 + 1)))) =
        goodSumBool (n.1 + 1) x := by
  decide

private lemma hasSubSum_iff_good_le14 (n : ℕ) (hn : n ≤ 14) (x : ℕ) :
    HasSubSum n x ↔ goodSumProp n x := by
  rw [goodSumProp_iff_bool hn x]
  induction n generalizing x with
  | zero =>
    unfold HasSubSum goodSumBool bSum isLowGapBool
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · decide
    · simp [hx.ne']
  | succ n ih =>
    rw [HasSubSum, ih (by omega), ih (by omega)]
    by_cases hbound : x ≤ bSum (n + 1)
    · have hmax : bSum (n + 1) ≤ 5008 := by
        have hle := bSum_mono hn
        have h14 : bSum 14 = 5008 := by decide
        omega
      have hstep := stepCheck_14 ⟨n, by omega⟩ ⟨x / 80, by omega⟩ ⟨x % 80, by omega⟩
      dsimp only at hstep
      rw [show 80 * (x / 80) + x % 80 = x by omega] at hstep
      rw [← hstep hbound]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    · have hsum_step : bSum (n + 1) = bSum n + bSeq (n + 1) := rfl
      have h1 : goodSumBool n x = false := by
        unfold goodSumBool
        simp [show ¬(x ≤ bSum n) by omega]
      have h2 : goodSumBool n (x - bSeq (n + 1)) = false := by
        unfold goodSumBool
        simp [show ¬(x - bSeq (n + 1) ≤ bSum n) by omega]
      have h3 : goodSumBool (n + 1) x = false := by
        unfold goodSumBool
        simp [hbound]
      simp [h1, h2, h3]

private lemma odd_step_abstract {L : ℕ → Prop} {S b : ℕ}
    (hb_le : b ≤ S) (h2b : S < 2 * b)
    (hL_bound : ∀ z, L z → 0 < z ∧ z ≤ S - b)
    (hL_nosum : ∀ u v, L u → L v → u + v ≠ S - b) (x : ℕ) :
    ((x ≤ S ∧ ¬L x ∧ ¬L (S - x)) ∨
      (b ≤ x ∧ x - b ≤ S ∧ ¬L (x - b) ∧ ¬L (S - (x - b)))) ↔
    (x ≤ S + b ∧ ¬L x ∧ ¬L (S + b - x)) := by
  constructor
  · rintro (⟨hxS, hnLx, hnLSx⟩ | ⟨hbx, hxbS, hnLxb, hnLSxb⟩)
    · refine ⟨by omega, hnLx, fun hL => ?_⟩
      have := (hL_bound _ hL).2
      omega
    · refine ⟨by omega, fun hL => ?_, ?_⟩
      · have := (hL_bound _ hL).2
        omega
      · rwa [show S + b - x = S - (x - b) by omega]
  · rintro ⟨hxSb, hnLx, hnLSbx⟩
    by_cases hxb : x < b
    · left
      refine ⟨by omega, hnLx, fun hL => ?_⟩
      have := (hL_bound _ hL).2
      omega
    · by_cases hxS : S < x
      · right
        refine ⟨by omega, by omega, fun hL => ?_, ?_⟩
        · have := (hL_bound _ hL).2
          omega
        · rwa [show S - (x - b) = S + b - x by omega]
      · by_contra hboth
        have h1 : L (S - x) := by
          by_contra hc
          exact hboth (Or.inl ⟨by omega, hnLx, hc⟩)
        have h2 : L (x - b) := by
          by_contra hc
          have hSxb : ¬L (S - (x - b)) := by
            rwa [show S - (x - b) = S + b - x by omega]
          exact hboth (Or.inr ⟨by omega, by omega, hc, hSxb⟩)
        exact hL_nosum (S - x) (x - b) h1 h2 (by omega)

private lemma even_step_abstract {L L' : ℕ → Prop} {S b top : ℕ}
    (hb_le : b ≤ S) (hD_lt : S - b < top) (htop2 : 2 * top < S) (hL_top : L top)
    (hL'_iff : ∀ z, L' z ↔ L z ∨ z = S - top)
    (hL_bound : ∀ z, L z → 0 < z ∧ (z ≤ S - b ∨ z = top))
    (hL_nosum : ∀ u v, L u → L v → u + v ≠ S - b) (x : ℕ) :
    ((x ≤ S ∧ ¬L x ∧ ¬L (S - x)) ∨
      (b ≤ x ∧ x - b ≤ S ∧ ¬L (x - b) ∧ ¬L (S - (x - b)))) ↔
    (x ≤ S + b ∧ ¬L' x ∧ ¬L' (S + b - x)) := by
  have hL'_lt_b : ∀ z, L' z → z < b := by
    intro z hz
    rcases (hL'_iff z).mp hz with hLz | rfl
    · rcases (hL_bound z hLz).2 with hle | rfl <;> omega
    · omega
  constructor
  · rintro (⟨hxS, hnLx, hnLSx⟩ | ⟨hbx, hxbS, hnLxb, hnLSxb⟩)
    · refine ⟨by omega, ?_, fun hL' => absurd (hL'_lt_b _ hL') (by omega)⟩
      rw [hL'_iff]
      rintro (hLx | rfl)
      · exact hnLx hLx
      · exact hnLSx (by rwa [show S - (S - top) = top by omega])
    · refine ⟨by omega, fun hL' => absurd (hL'_lt_b _ hL') (by omega), ?_⟩
      rw [hL'_iff]
      rintro (hL | heq)
      · exact hnLSxb (by rwa [show S - (x - b) = S + b - x by omega])
      · exact hnLxb (by rwa [show x - b = top by omega])
  · rintro ⟨hxSb, hnL'x, hnL'Sbx⟩
    have hnLx : ¬L x := fun h => hnL'x ((hL'_iff x).mpr (Or.inl h))
    have hx_ne : x ≠ S - top := fun h => hnL'x ((hL'_iff x).mpr (Or.inr h))
    have hnLSbx : ¬L (S + b - x) := fun h => hnL'Sbx ((hL'_iff _).mpr (Or.inl h))
    have hSbx_ne : S + b - x ≠ S - top := fun h => hnL'Sbx ((hL'_iff _).mpr (Or.inr h))
    by_cases hxb : x < b
    · left
      refine ⟨by omega, hnLx, fun hL => ?_⟩
      rcases (hL_bound _ hL).2 with hle | heq <;> omega
    · by_cases hxS : S < x
      · right
        refine ⟨by omega, by omega, fun hL => ?_, ?_⟩
        · rcases (hL_bound _ hL).2 with hle | heq <;> omega
        · rwa [show S - (x - b) = S + b - x by omega]
      · by_contra hboth
        have h1 : L (S - x) := by
          by_contra hc
          exact hboth (Or.inl ⟨by omega, hnLx, hc⟩)
        have h2 : L (x - b) := by
          by_contra hc
          have hSxb : ¬L (S - (x - b)) := by
            rwa [show S - (x - b) = S + b - x by omega]
          exact hboth (Or.inr ⟨by omega, by omega, hc, hSxb⟩)
        exact hL_nosum (S - x) (x - b) h1 h2 (by omega)

private lemma isLowGap_pos {n z : ℕ} (h : isLowGap n z) : 8 ≤ z := by
  unfold isLowGap at h
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨k, _, rfl⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · have := bSeq_strictMono (show 3 < 2 * k + 12 by omega)
    change 4 < bSeq (2 * k + 12) at this
    omega

private lemma isLowGap_half_lt (k : ℕ) {n z : ℕ}
    (hz : isLowGap n z) (hlt : z < 2 * bSeq (2 * k + 12)) :
    2 * z < 2 * bSeq (2 * k + 12) := by
  induction k with
  | zero =>
    rw [show 2 * 0 + 12 = 12 by omega] at hlt ⊢
    have hb12 : bSeq 12 = 628 := by decide
    unfold isLowGap at hz
    rcases hz with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨j, _, rfl⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [show 2 * 0 + 12 = 12 by omega] at hlt; omega
      · have := bSeq_strictMono (show 12 < 2 * j + 12 by omega)
        omega
  | succ k _ =>
    have hstep := bSeq_even_double_lt k
    rw [show 2 * k + 14 = 2 * (k + 1) + 12 by omega] at hstep
    unfold isLowGap at hz
    rcases hz with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨j, _, rfl⟩
    · have := bSeq_strictMono (show 12 < 2 * (k + 1) + 12 by omega)
      have hb12 : bSeq 12 = 628 := by decide
      omega
    · have := bSeq_strictMono (show 12 < 2 * (k + 1) + 12 by omega)
      have hb12 : bSeq 12 = 628 := by decide
      omega
    · have := bSeq_strictMono (show 12 < 2 * (k + 1) + 12 by omega)
      have hb12 : bSeq 12 = 628 := by decide
      omega
    · have := bSeq_strictMono (show 12 < 2 * (k + 1) + 12 by omega)
      have hb12 : bSeq 12 = 628 := by decide
      omega
    · have := bSeq_strictMono (show 12 < 2 * (k + 1) + 12 by omega)
      have hb12 : bSeq 12 = 628 := by decide
      omega
    · by_cases hjk : j ≤ k
      · have hle : bSeq (2 * j + 12) ≤ bSeq (2 * k + 12) :=
          bSeq_strictMono.monotone (by omega)
        omega
      · have hgt : bSeq (2 * (k + 1) + 12) ≤ bSeq (2 * j + 12) :=
          bSeq_strictMono.monotone (by omega)
        omega

private lemma isLowGap_nosum_even_b (k n : ℕ) {u v : ℕ}
    (hu : isLowGap n u) (hv : isLowGap n v) :
    u + v ≠ 2 * bSeq (2 * k + 12) := by
  intro heq
  have hu8 := isLowGap_pos hu
  have hv8 := isLowGap_pos hv
  have h1 := isLowGap_half_lt k hu (by omega)
  have h2 := isLowGap_half_lt k hv (by omega)
  omega

private lemma hasSubSum_iff_good (n x : ℕ) :
    HasSubSum n x ↔ goodSumProp n x := by
  by_cases hn14 : n ≤ 14
  · exact hasSubSum_iff_good_le14 n hn14 x
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 14 := ⟨n - 14, by omega⟩
    clear hn14
    induction m generalizing x with
    | zero => exact hasSubSum_iff_good_le14 14 (by omega) x
    | succ m ih =>
      rw [show m + 1 + 14 = (m + 14) + 1 by omega, HasSubSum, ih, ih]
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · -- Even step: n' = 2*k + 14
        set n' := 2 * k + 14
        have hn'_eq : k + k + 14 = n' := by omega
        rw [hn'_eq]
        set S := bSum n'
        set b := bSeq (n' + 1)
        set top := 2 * bSeq (2 * k + 12)
        have hS_eq : S = 2 * bSeq (2 * k + 14) + 2 * bSeq (2 * k + 12) := bSum_even_tail k
        have hb_eq : b = bSeq (2 * k + 14) + bSeq (2 * k + 13) + 2 * bSeq (2 * k + 12) :=
          bSeq_step_odd k
        have hL'_iff : ∀ z, isLowGap (n' + 1) z ↔ isLowGap n' z ∨ z = S - top := by
          intro z
          have hStop : S - top = 2 * bSeq (2 * k + 14) := by omega
          rw [hStop]
          unfold isLowGap
          constructor
          · rintro (h | h | h | h | ⟨j, hj, rfl⟩)
            · exact Or.inl (Or.inl ⟨by omega, h.2⟩)
            · exact Or.inl (Or.inr (Or.inl ⟨by omega, h.2⟩))
            · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩)))
            · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩))))
            · by_cases hjk : j ≤ k
              · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, by omega, rfl⟩))))
              · have : j = k + 1 := by omega
                subst this
                right
                rw [show 2 * (k + 1) + 12 = 2 * k + 14 by omega]
          · rintro ((h | h | h | h | ⟨j, hj, rfl⟩) | rfl)
            · exact Or.inl ⟨by omega, h.2⟩
            · exact Or.inr (Or.inl ⟨by omega, h.2⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, by omega, rfl⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k + 1, by omega,
                by rw [show 2 * (k + 1) + 12 = 2 * k + 14 by omega]⟩)))
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · -- k = 0: n' = 14, S = 5008, b = 4472, S - b = 536, top = 1256
          have hvals : S = 5008 ∧ b = 4472 ∧ top = 1256 := by decide
          apply even_step_abstract (L := isLowGap 14) (L' := isLowGap 15)
            (S := S) (b := b) (top := top)
          · omega
          · omega
          · omega
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0, by omega, by decide⟩)))
          · exact hL'_iff
          · intro z hz
            have hz8 := isLowGap_pos hz
            unfold isLowGap at hz
            rcases hz with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨j, hj, rfl⟩
            · omega
            · omega
            · omega
            · omega
            · omega
            · have hj0 : j = 0 := by omega
              subst hj0
              have : 2 * bSeq 12 = 1256 := by decide
              omega
          · intro u v hu hv
            have hD : S - b = 536 := by omega
            rw [hD]
            unfold isLowGap at hu hv
            have hb12 : 2 * bSeq 12 = 1256 := by decide
            have hu_set : u = 8 ∨ u = 50 ∨ u = 134 ∨ u = 452 ∨ u = 536 ∨ u = 1256 := by
              rcases hu with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨j, hj, rfl⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
              · have hj0 : j = 0 := by omega
                subst hj0; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hb12))))
            have hv_set : v = 8 ∨ v = 50 ∨ v = 134 ∨ v = 452 ∨ v = 536 ∨ v = 1256 := by
              rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨j, hj, rfl⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
              · have hj0 : j = 0 := by omega
                subst hj0; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hb12))))
            omega
        · -- k >= 1: S - b = 2 * bSeq(2*(k-1) + 12)
          obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
          have h13 : bSeq (2 * (q + 1) + 13) = bSeq (2 * (q + 1) + 14) - 2 * bSeq (2 * q + 12) := by
            have he := bSeq_step_even q
            rw [show 2 * q + 16 = 2 * (q + 1) + 14 by omega,
                show 2 * q + 15 = 2 * (q + 1) + 13 by omega] at he
            omega
          have hSb : S - b = 2 * bSeq (2 * q + 12) := by
            have hd := bSeq_even_double_lt q
            rw [show 2 * q + 14 = 2 * (q + 1) + 12 by omega] at hd
            have hlt14 : bSeq (2 * (q + 1) + 12) < bSeq (2 * (q + 1) + 14) :=
              bSeq_strictMono (by omega)
            omega
          have hb_le : b ≤ S := by
            have := bSeq_strictMono (show 2 * (q + 1) + 13 < 2 * (q + 1) + 14 by omega)
            omega
          have htop_lt : 2 * top < S := by
            have hd := bSeq_even_double_lt (q + 1)
            omega
          have hD_lt : S - b < top := by
            rw [hSb]
            have := bSeq_strictMono (show 2 * q + 12 < 2 * (q + 1) + 12 by omega)
            omega
          apply even_step_abstract (L := isLowGap n') (L' := isLowGap (n' + 1))
            (S := S) (b := b) (top := top) hb_le hD_lt htop_lt
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨q + 1, by omega, rfl⟩)))
          · exact hL'_iff
          · intro z hz
            refine ⟨by have := isLowGap_pos hz; omega, ?_⟩
            rw [hSb]
            unfold isLowGap at hz
            have hb12_ge : 628 ≤ bSeq (2 * q + 12) := by
              have hle : bSeq 12 ≤ bSeq (2 * q + 12) := bSeq_strictMono.monotone (by omega)
              have : bSeq 12 = 628 := by decide
              omega
            rcases hz with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨j, hj, rfl⟩
            · omega
            · omega
            · omega
            · omega
            · omega
            · by_cases hjq : j ≤ q
              · left
                have := bSeq_strictMono.monotone (show 2 * j + 12 ≤ 2 * q + 12 by omega)
                omega
              · right
                have hjeq : j = q + 1 := by omega
                subst hjeq; rfl
          · intro u v hu hv
            rw [hSb]
            exact isLowGap_nosum_even_b q n' hu hv
      · -- Odd step: n' = 2*k + 15
        set n' := 2 * k + 15
        set S := bSum n'
        set b := bSeq (n' + 1)
        have hS_eq : S = 2 * bSeq (2 * k + 14) + 2 * bSeq (2 * k + 12) + bSeq (2 * k + 15) := by
          change bSum (2 * k + 14) + bSeq (2 * k + 15) = _
          rw [bSum_even_tail k]
        have hb_eq : b = bSeq (2 * k + 15) + 2 * bSeq (2 * k + 12) := bSeq_step_even k
        have hSb : S - b = 2 * bSeq (2 * k + 14) := by omega
        have hL_same : ∀ z, isLowGap (n' + 1) z ↔ isLowGap n' z := by
          intro z
          unfold isLowGap
          constructor
          · rintro (h | h | h | h | ⟨j, hj, rfl⟩)
            · exact Or.inl ⟨by omega, h.2⟩
            · exact Or.inr (Or.inl ⟨by omega, h.2⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, by omega, rfl⟩)))
          · rintro (h | h | h | h | ⟨j, hj, rfl⟩)
            · exact Or.inl ⟨by omega, h.2⟩
            · exact Or.inr (Or.inl ⟨by omega, h.2⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, by omega, rfl⟩)))
        have h2b : S < 2 * b := by
          have ho := bSeq_step_odd k
          have hub := bSeq_even_lt_odd_add k
          omega
        have h_equiv := odd_step_abstract (L := isLowGap n') (S := S) (b := b)
          (by omega) h2b
          (by
            intro z hz
            refine ⟨by have := isLowGap_pos hz; omega, ?_⟩
            rw [hSb]
            unfold isLowGap at hz
            have hb14_ge : 1876 ≤ bSeq (2 * k + 14) := by
              have hle : bSeq 14 ≤ bSeq (2 * k + 14) := bSeq_strictMono.monotone (by omega)
              have : bSeq 14 = 1876 := by decide
              omega
            rcases hz with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨j, hj, rfl⟩
            · omega
            · omega
            · omega
            · omega
            · omega
            · have hj_le : 2 * j + 12 ≤ 2 * k + 14 := by omega
              have := bSeq_strictMono.monotone hj_le
              omega)
          (by
            intro u v hu hv
            rw [hSb, show 2 * k + 14 = 2 * (k + 1) + 12 by omega]
            exact isLowGap_nosum_even_b (k + 1) n' hu hv) x
        unfold goodSumProp
        change _ ↔ x ≤ S + b ∧ ¬isLowGap (n' + 1) x ∧ ¬isLowGap (n' + 1) (S + b - x)
        rw [hL_same x, hL_same (S + b - x)]
        exact h_equiv

private lemma prod_pair_reachable {n i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hjn : j ≤ n) :
    Reachable (bList n).toFinset (bSeq i * bSeq j) := by
  have hi_mem : bSeq i ∈ (bList n).toFinset := by
    rw [List.mem_toFinset, mem_bList_iff]
    exact ⟨i, hi1, by omega, rfl⟩
  have hj_mem : bSeq j ∈ (bList n).toFinset := by
    rw [List.mem_toFinset, mem_bList_iff]
    exact ⟨j, by omega, hjn, rfl⟩
  have hne : bSeq i ≠ bSeq j := ne_of_lt (bSeq_strictMono hij)
  refine ⟨{bSeq i, bSeq j}, ?_, Finset.insert_nonempty _ _, Or.inr ?_⟩
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  · rw [Finset.prod_pair hne]

private lemma prod_triple_536 {n : ℕ} (hn : 8 ≤ n) :
    Reachable (bList n).toFinset 536 := by
  have h2 : (2 : ℕ) ∈ (bList n).toFinset := by
    rw [List.mem_toFinset, mem_bList_iff]; exact ⟨2, by omega, by omega, by decide⟩
  have h4 : (4 : ℕ) ∈ (bList n).toFinset := by
    rw [List.mem_toFinset, mem_bList_iff]; exact ⟨3, by omega, by omega, by decide⟩
  have h67 : (67 : ℕ) ∈ (bList n).toFinset := by
    rw [List.mem_toFinset, mem_bList_iff]; exact ⟨8, by omega, hn, by decide⟩
  refine ⟨{2, 4, 67}, ?_, Finset.insert_nonempty _ _, Or.inr (by decide)⟩
  intro y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl <;> assumption

private lemma isLowGap_mono {n n' x : ℕ} (hnn : n ≤ n') (h : isLowGap n x) :
    isLowGap n' x := by
  unfold isLowGap at h ⊢
  rcases h with h | h | h | h | ⟨k, hk, rfl⟩
  · exact Or.inl ⟨by omega, h.2⟩
  · exact Or.inr (Or.inl ⟨by omega, h.2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, by omega, rfl⟩)))

private lemma lowGap_succ_reachable {n m : ℕ} (h : isLowGap (n + 1) m) :
    Reachable (bList n).toFinset m := by
  unfold isLowGap at h
  rcases h with ⟨hn, rfl⟩ | ⟨hn, rfl⟩ | ⟨hn, rfl⟩ | ⟨hn, rfl | rfl⟩ | ⟨k, hk, rfl⟩
  · simpa [show bSeq 2 * bSeq 3 = 8 by decide] using
      prod_pair_reachable (n := n) (i := 2) (j := 3) (by omega) (by omega) (by omega)
  · simpa [show bSeq 2 * bSeq 6 = 50 by decide] using
      prod_pair_reachable (n := n) (i := 2) (j := 6) (by omega) (by omega) (by omega)
  · simpa [show bSeq 2 * bSeq 8 = 134 by decide] using
      prod_pair_reachable (n := n) (i := 2) (j := 8) (by omega) (by omega) (by omega)
  · simpa [show bSeq 2 * bSeq 10 = 452 by decide] using
      prod_pair_reachable (n := n) (i := 2) (j := 10) (by omega) (by omega) (by omega)
  · exact prod_triple_536 (by omega)
  · have hb2 : bSeq 2 = 2 := by decide
    rw [← hb2]
    exact prod_pair_reachable (n := n) (i := 2) (j := 2 * k + 12)
      (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
private lemma lowGap_or_good_le13 :
    ∀ r : Fin 14, 1 ≤ r.1 → ∀ q : Fin 32, ∀ s : Fin 60,
      let x := 60 * q.1 + s.1
      0 < x → x < bSeq (r.1 + 1) →
      (goodSumBool r.1 x || isLowGapBool (r.1 + 1) x) = true := by
  decide

private lemma lt_bSeq_succ_reachable (n m : ℕ) (hn1 : 1 ≤ n) (hm0 : 0 < m)
    (hmlt : m < bSeq (n + 1)) :
    Reachable (bList n).toFinset m := by
  by_cases hsum : HasSubSum n m
  · obtain ⟨t, ht, htsum⟩ := (hasSubSum_iff_finset n m).mp hsum
    refine ⟨t, ht, ?_, Or.inl htsum⟩
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at htsum
    omega
  · rw [hasSubSum_iff_good] at hsum
    apply lowGap_succ_reachable
    by_cases hn13 : n ≤ 13
    · have hm_lt1920 : m < 1920 := by
        have hle : bSeq (n + 1) ≤ bSeq 14 := bSeq_strictMono.monotone (by omega)
        have h14 : bSeq 14 = 1876 := by decide
        omega
      have hv := lowGap_or_good_le13 ⟨n, by omega⟩ hn1 ⟨m / 60, by omega⟩ ⟨m % 60, by omega⟩
      dsimp only at hv
      rw [show 60 * (m / 60) + m % 60 = m by omega] at hv
      have hboth := hv hm0 hmlt
      rw [Bool.or_eq_true] at hboth
      rcases hboth with hgood | hgap
      · exact False.elim (hsum ((goodSumProp_iff_bool (by omega) m).mpr hgood))
      · exact (isLowGap_iff_bool (by omega) m).mpr hgap
    · obtain ⟨u, rfl⟩ : ∃ u, n = u + 14 := ⟨n - 14, by omega⟩
      rcases Nat.even_or_odd u with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · -- n = 2*k + 14
        have hS : bSum (k + k + 14) = 2 * bSeq (2 * k + 14) + 2 * bSeq (2 * k + 12) := by
          rw [show k + k + 14 = 2 * k + 14 by omega]; exact bSum_even_tail k
        have hb_next : bSeq (k + k + 14 + 1) =
            bSeq (2 * k + 14) + bSeq (2 * k + 13) + 2 * bSeq (2 * k + 12) := by
          rw [show k + k + 14 + 1 = 2 * k + 15 by omega]; exact bSeq_step_odd k
        have hlt13_14 : bSeq (2 * k + 13) < bSeq (2 * k + 14) := bSeq_strictMono (by omega)
        have hm_le_S : m ≤ bSum (k + k + 14) := by omega
        by_cases hlg_m : isLowGap (k + k + 14) m
        · exact isLowGap_mono (by omega) hlg_m
        · have hg : isLowGap (k + k + 14) (bSum (k + k + 14) - m) := by
            by_contra hnc
            exact hsum ⟨hm_le_S, hlg_m, hnc⟩
          rcases Nat.eq_zero_or_pos k with rfl | hk_pos
          · have hmlt15 : m < 4472 :=
              lt_of_lt_of_le hmlt (show bSeq (0 + 0 + 14 + 1) ≤ 4472 by decide)
            have hS14 : bSum (0 + 0 + 14) = 5008 := by decide
            have hb12 : 2 * bSeq (2 * 0 + 12) = 1256 := by decide
            unfold isLowGap at hg
            have hm_eq : m = 3752 := by
              rcases hg with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq | heq⟩ | ⟨j, hj, heq⟩
              · omega
              · omega
              · omega
              · omega
              · omega
              · have hj0 : j = 0 := by omega
                subst hj0
                omega
            subst hm_eq
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨1, by omega, by decide⟩)))
          · obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
            have h13 := bSeq_step_even q
            rw [show 2 * q + 16 = 2 * (q + 1) + 14 by omega,
                show 2 * q + 15 = 2 * (q + 1) + 13 by omega] at h13
            have hd := bSeq_even_double_lt q
            rw [show 2 * q + 14 = 2 * (q + 1) + 12 by omega] at hd
            have hSb_diff : bSum ((q + 1) + (q + 1) + 14) - bSeq ((q + 1) + (q + 1) + 14 + 1) =
                2 * bSeq (2 * q + 12) := by omega
            have hb12_ge : 628 ≤ bSeq (2 * q + 12) := by
              have hle : bSeq 12 ≤ bSeq (2 * q + 12) := bSeq_strictMono.monotone (by omega)
              have h12 : bSeq 12 = 628 := by decide
              omega
            unfold isLowGap at hg
            have hm_eq : m = 2 * bSeq (2 * (q + 1) + 14) := by
              rcases hg with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq | heq⟩ | ⟨j, hj, heq⟩
              · omega
              · omega
              · omega
              · omega
              · omega
              · by_cases hjq : j ≤ q
                · have := bSeq_strictMono.monotone (show 2 * j + 12 ≤ 2 * q + 12 by omega)
                  omega
                · have hjeq : j = q + 1 := by omega
                  subst hjeq
                  omega
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨q + 2, by omega, by
              rw [show 2 * (q + 2) + 12 = 2 * (q + 1) + 14 by omega]; exact hm_eq⟩)))
      · -- n = 2*k + 15
        have hS : bSum (2 * k + 1 + 14) =
            2 * bSeq (2 * k + 14) + 2 * bSeq (2 * k + 12) + bSeq (2 * k + 15) := by
          rw [show 2 * k + 1 + 14 = (2 * k + 14) + 1 by omega]
          change bSum (2 * k + 14) + bSeq (2 * k + 15) = _
          rw [bSum_even_tail k]
        have hb_next : bSeq (2 * k + 1 + 14 + 1) = bSeq (2 * k + 15) + 2 * bSeq (2 * k + 12) := by
          rw [show 2 * k + 1 + 14 + 1 = 2 * k + 16 by omega]; exact bSeq_step_even k
        have hb14_ge : 1876 ≤ bSeq (2 * k + 14) := by
          have hle : bSeq 14 ≤ bSeq (2 * k + 14) := bSeq_strictMono.monotone (by omega)
          have h14 : bSeq 14 = 1876 := by decide
          omega
        have hm_le_S : m ≤ bSum (2 * k + 1 + 14) := by omega
        have hncomp : ¬isLowGap (2 * k + 1 + 14) (bSum (2 * k + 1 + 14) - m) := by
          intro hg
          unfold isLowGap at hg
          rcases hg with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq | heq⟩ | ⟨j, hj, heq⟩
          · omega
          · omega
          · omega
          · omega
          · omega
          · have hj_le : 2 * j + 12 ≤ 2 * k + 14 := by omega
            have := bSeq_strictMono.monotone hj_le
            omega
        have hlg_m : isLowGap (2 * k + 1 + 14) m := by
          by_contra hnl
          exact hsum ⟨hm_le_S, hnl, hncomp⟩
        exact isLowGap_mono (by omega) hlg_m

private lemma not_hasSubSum_bSeq_succ (n : ℕ) : ¬HasSubSum n (bSeq (n + 1)) := by
  rw [hasSubSum_iff_good]
  intro ⟨hle, _, hncomp⟩
  by_cases hn13 : n ≤ 13
  · interval_cases n
    · exact absurd hle (by decide)
    · exact absurd hle (by decide)
    · exact absurd hle (by decide)
    · exact absurd hle (by decide)
    · exact absurd hle (by decide)
    · exact hncomp (Or.inl ⟨by omega, by decide⟩)
    · exact absurd hle (by decide)
    · exact hncomp (Or.inr (Or.inl ⟨by omega, by decide⟩))
    · exact hncomp (Or.inl ⟨by omega, by decide⟩)
    · exact hncomp (Or.inr (Or.inr (Or.inl ⟨by omega, by decide⟩)))
    · exact hncomp (Or.inl ⟨by omega, by decide⟩)
    · exact hncomp (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, Or.inr (by decide)⟩))))
    · exact hncomp (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, Or.inl (by decide)⟩))))
    · exact hncomp (Or.inr (Or.inr (Or.inr (Or.inr ⟨0, by omega, by decide⟩))))
  · obtain ⟨u, rfl⟩ : ∃ u, n = u + 14 := ⟨n - 14, by omega⟩
    rcases Nat.even_or_odd u with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exact hncomp (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, Or.inr (by decide)⟩))))
      · obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
        have hS : bSum ((q + 1) + (q + 1) + 14) =
            2 * bSeq (2 * (q + 1) + 14) + 2 * bSeq (2 * (q + 1) + 12) := by
          rw [show (q + 1) + (q + 1) + 14 = 2 * (q + 1) + 14 by omega]
          exact bSum_even_tail (q + 1)
        have hb_next : bSeq ((q + 1) + (q + 1) + 14 + 1) =
            bSeq (2 * (q + 1) + 14) + bSeq (2 * (q + 1) + 13) + 2 * bSeq (2 * (q + 1) + 12) := by
          rw [show (q + 1) + (q + 1) + 14 + 1 = 2 * (q + 1) + 15 by omega]
          exact bSeq_step_odd (q + 1)
        have h13 := bSeq_step_even q
        rw [show 2 * q + 16 = 2 * (q + 1) + 14 by omega,
            show 2 * q + 15 = 2 * (q + 1) + 13 by omega] at h13
        have hd := bSeq_even_double_lt q
        rw [show 2 * q + 14 = 2 * (q + 1) + 12 by omega] at hd
        have hlt14 : bSeq (2 * (q + 1) + 12) < bSeq (2 * (q + 1) + 14) :=
          bSeq_strictMono (by omega)
        exact hncomp (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, by omega, by omega⟩))))
    · have hS : bSum (2 * k + 1 + 14) =
          2 * bSeq (2 * k + 14) + 2 * bSeq (2 * k + 12) + bSeq (2 * k + 15) := by
        rw [show 2 * k + 1 + 14 = (2 * k + 14) + 1 by omega]
        change bSum (2 * k + 14) + bSeq (2 * k + 15) = _
        rw [bSum_even_tail k]
      have hb_next : bSeq (2 * k + 1 + 14 + 1) = bSeq (2 * k + 15) + 2 * bSeq (2 * k + 12) := by
        rw [show 2 * k + 1 + 14 + 1 = 2 * k + 16 by omega]
        exact bSeq_step_even k
      exact hncomp (Or.inr (Or.inr (Or.inr (Or.inr ⟨k + 1, by omega, by
        rw [show 2 * (k + 1) + 12 = 2 * k + 14 by omega]; omega⟩))))

private def hasBoundedSubProd (target : ℕ) : List ℕ → Bool → ℕ → Bool
  | [], ne, acc => ne && (acc == target)
  | x :: xs, ne, acc =>
    hasBoundedSubProd target xs ne acc ||
    (if acc * x ≤ target then hasBoundedSubProd target xs true (acc * x) else false)

private lemma finset_prod_ge_one {t : Finset ℕ} (ht : ∀ x ∈ t, 1 ≤ x) :
    1 ≤ ∏ x ∈ t, x :=
  Finset.one_le_prod' ht

private lemma hasBoundedSubProd_sound (target : ℕ) (l : List ℕ) (hnd : l.Nodup)
    (hpos : ∀ x ∈ l, 1 ≤ x) :
    ∀ (t : Finset ℕ) (ne : Bool) (acc : ℕ),
      t ⊆ l.toFinset → (ne = true ∨ t.Nonempty) →
      acc * (∏ x ∈ t, x) = target →
      hasBoundedSubProd target l ne acc = true := by
  induction l with
  | nil =>
    intro t ne acc ht hne hprod
    simp only [List.toFinset_nil, Finset.subset_empty] at ht
    subst ht
    rcases hne with rfl | hne_emp
    · simp only [Finset.prod_empty, mul_one] at hprod
      simp [hasBoundedSubProd, hprod]
    · exact False.elim (Finset.not_nonempty_empty hne_emp)
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hx_not_xs, hxs_nd⟩ := hnd
    have hxs_pos : ∀ y ∈ xs, 1 ≤ y := fun y hy => hpos y (List.mem_cons_of_mem x hy)
    intro t ne acc ht hne hprod
    simp only [hasBoundedSubProd, Bool.or_eq_true]
    by_cases hxt : x ∈ t
    · right
      have hsub_er : t.erase x ⊆ xs.toFinset := by
        intro y hy
        have hyt := Finset.mem_of_mem_erase hy
        have hy_ne : y ≠ x := Finset.ne_of_mem_erase hy
        have hmem := ht hyt
        simp only [List.toFinset_cons, Finset.mem_insert] at hmem
        rcases hmem with rfl | hxs
        · exact False.elim (hy_ne rfl)
        · exact hxs
      have hprod_er : (acc * x) * (∏ y ∈ t.erase x, y) = target := by
        have hmul := Finset.mul_prod_erase t id hxt
        dsimp only [id] at hmul
        calc (acc * x) * (∏ y ∈ t.erase x, y)
            = acc * (x * ∏ y ∈ t.erase x, y) := by ring
          _ = acc * (∏ y ∈ t, y) := by rw [hmul]
          _ = target := hprod
      have hge1 : 1 ≤ ∏ y ∈ t.erase x, y :=
        finset_prod_ge_one (fun y hy => hxs_pos y (List.mem_toFinset.mp (hsub_er hy)))
      have hle_t : acc * x ≤ target := by
        calc acc * x = (acc * x) * 1 := (mul_one _).symm
          _ ≤ (acc * x) * (∏ y ∈ t.erase x, y) := Nat.mul_le_mul_left _ hge1
          _ = target := hprod_er
      rw [if_pos hle_t]
      exact ih hxs_nd hxs_pos (t.erase x) true (acc * x) hsub_er (Or.inl rfl) hprod_er
    · left
      have hsub : t ⊆ xs.toFinset := by
        intro y hy
        have hmem := ht hy
        simp only [List.toFinset_cons, Finset.mem_insert] at hmem
        rcases hmem with rfl | hxs
        · exact False.elim (hxt hy)
        · exact hxs
      exact ih hxs_nd hxs_pos t ne acc hsub hne hprod

set_option maxHeartbeats 4000000 in
private lemma no_subProd_le17 :
    ∀ n : Fin 17, 1 ≤ n.1 →
      hasBoundedSubProd (bSeq (n.1 + 1)) (bList n.1) false 1 = false := by
  decide

private lemma not_reachable_bSeq_succ_le17 (n : ℕ) (hn1 : 1 ≤ n) (hn16 : n ≤ 16) :
    ¬Reachable (bList n).toFinset (bSeq (n + 1)) := by
  rintro ⟨t, ht, hne, hsum | hprod⟩
  · exact not_hasSubSum_bSeq_succ n ((hasSubSum_iff_finset n _).mpr ⟨t, ht, hsum⟩)
  · have htrue := hasBoundedSubProd_sound (bSeq (n + 1)) (bList n)
      (bList_nodup n) (bList_pos n) t false 1 ht (Or.inr hne) (by simpa using hprod)
    have hfalse := no_subProd_le17 ⟨n, by omega⟩ hn1
    rw [htrue] at hfalse
    exact Bool.false_ne_true hfalse.symm

private lemma nat_sInf_eq_val {S : Set ℕ} {b : ℕ} (hb : b ∈ S) (hmin : ∀ m ∈ S, b ≤ m) :
    sInf S = b :=
  le_antisymm (Nat.sInf_le hb) (le_csInf ⟨b, hb⟩ hmin)

private lemma bList_getLast_getD (n : ℕ) : (bList n).getLast?.getD 0 = bSeq n := by
  cases n with
  | zero => rfl
  | succ n => simp [bList]

private lemma terms_eq_bList
    (h₁ : ∀ n : ℕ, 17 < n → Even n →
      ∀ t ⊆ (terms (n - 1)).toFinset, t.Nonempty →
        (∏ x ∈ t, x) ≠ a (n - 1) + 2 * a (n - 4))
    (h₂ : ∀ n : ℕ, 17 < n → Odd n →
      ∀ t ⊆ (terms (n - 1)).toFinset, t.Nonempty →
        (∏ x ∈ t, x) ≠ a (n - 1) + a (n - 2) + 2 * a (n - 3))
    (n : ℕ) :
    terms n = bList n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
      have hm1 : terms (m + 1) = bList (m + 1) := ih (m + 1) (by omega)
      have ha_prev : ∀ j ≤ m + 1, a j = bSeq j := by
        intro j hj
        unfold a
        rw [ih j (by omega), bList_getLast_getD]
      rw [terms, hm1, bList]
      congr 1
      apply List.singleton_inj.mpr
      apply nat_sInf_eq_val
      · refine ⟨bSeq_strictMono (Nat.succ_pos _), ?_⟩
        by_cases hm15 : m + 1 ≤ 16
        · exact not_reachable_bSeq_succ_le17 (m + 1) (by omega) hm15
        · rintro ⟨t, ht, hne, hsum | hprod⟩
          · exact not_hasSubSum_bSeq_succ (m + 1)
              ((hasSubSum_iff_finset (m + 1) _).mpr ⟨t, ht, hsum⟩)
          · rcases Nat.even_or_odd (m + 2) with ⟨k, hk⟩ | ⟨k, hk⟩
            · obtain ⟨u, rfl⟩ : ∃ u, k = u + 9 := ⟨k - 9, by omega⟩
              have hb_eq : bSeq (m + 2) = a (m + 1) + 2 * a (m - 2) := by
                rw [ha_prev (m + 1) (by omega), ha_prev (m - 2) (by omega)]
                have he := bSeq_step_even (u + 1)
                rw [show 2 * (u + 1) + 16 = m + 2 by omega,
                    show 2 * (u + 1) + 15 = m + 1 by omega,
                    show 2 * (u + 1) + 12 = m - 2 by omega] at he
                exact he
              have hn_prod := h₁ (m + 2) (by omega) ⟨u + 9, hk⟩ t
                (by rw [show m + 2 - 1 = m + 1 by omega, hm1]; exact ht) hne
              rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 4 = m - 2 by omega,
                  ← hb_eq] at hn_prod
              exact hn_prod hprod
            · obtain ⟨u, rfl⟩ : ∃ u, k = u + 9 := ⟨k - 9, by omega⟩
              have hb_eq : bSeq (m + 2) = a (m + 1) + a m + 2 * a (m - 1) := by
                rw [ha_prev (m + 1) (by omega), ha_prev m (by omega), ha_prev (m - 1) (by omega)]
                have ho := bSeq_step_odd (u + 2)
                rw [show 2 * (u + 2) + 15 = m + 2 by omega,
                    show 2 * (u + 2) + 14 = m + 1 by omega,
                    show 2 * (u + 2) + 13 = m by omega,
                    show 2 * (u + 2) + 12 = m - 1 by omega] at ho
                exact ho
              have hn_prod := h₂ (m + 2) (by omega) ⟨u + 9, hk⟩ t
                (by rw [show m + 2 - 1 = m + 1 by omega, hm1]; exact ht) hne
              rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
                  show m + 2 - 3 = m - 1 by omega, ← hb_eq] at hn_prod
              exact hn_prod hprod
      · intro x ⟨hx0, hnot_reach⟩
        by_contra hlt
        exact hnot_reach (lt_bSeq_succ_reachable (m + 1) x (by omega) hx0 (by omega))

private lemma bQuad_rec6 (k : ℕ) :
    ((bQuad (k + 3)).2.1 : ℤ) =
      2 * ((bQuad (k + 2)).2.1 : ℤ) + 4 * ((bQuad (k + 1)).2.1 : ℤ) -
        2 * ((bQuad k).2.1 : ℤ) ∧
    ((bQuad (k + 4)).1 : ℤ) =
      2 * ((bQuad (k + 3)).1 : ℤ) + 4 * ((bQuad (k + 2)).1 : ℤ) -
        2 * ((bQuad (k + 1)).1 : ℤ) := by
  simp only [bQuad]
  push_cast
  constructor <;> ring

private lemma bSeq_rec6 (n : ℕ) (hn : 17 < n) :
    (bSeq n : ℤ) = 2 * (bSeq (n - 2) : ℤ) + 4 * (bSeq (n - 4) : ℤ) - 2 * (bSeq (n - 6) : ℤ) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 9 := ⟨m - 9, by omega⟩
    rw [show (k + 9) + (k + 9) = 2 * (k + 3) + 12 by omega,
        show 2 * (k + 3) + 12 - 2 = 2 * (k + 2) + 12 by omega,
        show 2 * (k + 3) + 12 - 4 = 2 * (k + 1) + 12 by omega,
        show 2 * (k + 3) + 12 - 6 = 2 * k + 12 by omega,
        bSeq_even_tail, bSeq_even_tail, bSeq_even_tail, bSeq_even_tail]
    exact (bQuad_rec6 k).1
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 9 := ⟨m - 9, by omega⟩
    rw [show 2 * (k + 9) + 1 = 2 * (k + 4) + 11 by omega,
        show 2 * (k + 4) + 11 - 2 = 2 * (k + 3) + 11 by omega,
        show 2 * (k + 4) + 11 - 4 = 2 * (k + 2) + 11 by omega,
        show 2 * (k + 4) + 11 - 6 = 2 * (k + 1) + 11 by omega,
        bSeq_odd_tail, bSeq_odd_tail, bSeq_odd_tail, bSeq_odd_tail]
    exact (bQuad_rec6 k).2

open PowerSeries in
private lemma main_from_hyps
    (h₁ : ∀ n : ℕ, 17 < n → Even n →
      ∀ t ⊆ (terms (n - 1)).toFinset, t.Nonempty →
        (∏ x ∈ t, x) ≠ a (n - 1) + 2 * a (n - 4))
    (h₂ : ∀ n : ℕ, 17 < n → Odd n →
      ∀ t ⊆ (terms (n - 1)).toFinset, t.Nonempty →
        (∏ x ∈ t, x) ≠ a (n - 1) + a (n - 2) + 2 * a (n - 3)) :
    type_of% @OMA.S_oeis_a065026.main := by
  have ha_eq : ∀ n : ℕ, a n = bSeq n := by
    intro n
    unfold a
    rw [terms_eq_bList h₁ h₂ n, bList_getLast_getD]
  have hrec : ∀ n : ℕ, 17 < n →
      (a n : ℤ) = 2 * (a (n - 2) : ℤ) + 4 * (a (n - 4) : ℤ) - 2 * (a (n - 6) : ℤ) := by
    intro n hn
    rw [ha_eq, ha_eq, ha_eq, ha_eq]
    exact bSeq_rec6 n hn
  refine ⟨hrec, ?_⟩
  have hF_eq :
      (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) =
      PowerSeries.mk fun n => (bSeq n : ℤ) := by
    ext n
    simp only [coeff_mk, ha_eq]
    split_ifs with hn
    · subst hn; rfl
    · rfl
  rw [hF_eq]
  set F : PowerSeries ℤ := PowerSeries.mk fun n => (bSeq n : ℤ) with hF
  have hlhs :
      (1 - 2 * X ^ 2 - 4 * X ^ 4 + 2 * X ^ 6) * F =
      F + (-2 : ℤ) • (F * X ^ 2) + (-4 : ℤ) • (F * X ^ 4) + (2 : ℤ) • (F * X ^ 6) := by
    simp only [zsmul_eq_mul]
    ring
  have hrhs :
      (X * (1 - X) * (1 + 3 * X + 5 * X ^ 2 + 10 * X ^ 3 + 15 * X ^ 4 + 14 * X ^ 5 +
        25 * X ^ 6 + 10 * X ^ 7 + 8 * X ^ 8 + 18 * X ^ 9 + 42 * X ^ 10 - 402 * X ^ 12 -
        552 * X ^ 13 - 720 * X ^ 14 - 804 * X ^ 15) : PowerSeries ℤ) =
      (1 : ℤ) • X ^ 1 + (2 : ℤ) • X ^ 2 + (2 : ℤ) • X ^ 3 + (5 : ℤ) • X ^ 4 +
        (5 : ℤ) • X ^ 5 + (-1 : ℤ) • X ^ 6 + (11 : ℤ) • X ^ 7 + (-15 : ℤ) • X ^ 8 +
        (-2 : ℤ) • X ^ 9 + (10 : ℤ) • X ^ 10 + (24 : ℤ) • X ^ 11 + (-42 : ℤ) • X ^ 12 +
        (-402 : ℤ) • X ^ 13 + (-150 : ℤ) • X ^ 14 + (-168 : ℤ) • X ^ 15 +
        (-84 : ℤ) • X ^ 16 + (804 : ℤ) • X ^ 17 := by
    simp only [zsmul_eq_mul]
    ring
  rw [hlhs, hrhs]
  ext n
  simp only [map_add, map_zsmul, coeff_mul_X_pow', hF, coeff_mk, coeff_X_pow]
  simp only [zsmul_eq_mul]
  by_cases hn18 : 18 ≤ n
  · have hr := bSeq_rec6 n (by omega)
    simp only [show 2 ≤ n by omega, show 4 ≤ n by omega, show 6 ≤ n by omega,
      show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega,
      show n ≠ 4 by omega, show n ≠ 5 by omega, show n ≠ 6 by omega,
      show n ≠ 7 by omega, show n ≠ 8 by omega, show n ≠ 9 by omega,
      show n ≠ 10 by omega, show n ≠ 11 by omega, show n ≠ 12 by omega,
      show n ≠ 13 by omega, show n ≠ 14 by omega, show n ≠ 15 by omega,
      show n ≠ 16 by omega, show n ≠ 17 by omega, ite_true, ite_false]
    push_cast
    linarith
  · interval_cases n <;> decide

namespace OMA.R_oeis_a065026_R1

/-- For even n > 17, the candidate gap a(n-1) + 2*a(n-4) is not the product of any nonempty subset of a(1)..a(n-1). -/
def H1 : Prop :=
  ∀ n : ℕ, 17 < n → Even n →
    ∀ t ⊆ (OMA.S_oeis_a065026.terms (n - 1)).toFinset, t.Nonempty →
      (∏ x ∈ t, x) ≠ OMA.S_oeis_a065026.a (n - 1) + 2 * OMA.S_oeis_a065026.a (n - 4)

/-- For odd n > 17, the candidate gap a(n-1) + a(n-2) + 2*a(n-3) is not the product of any nonempty subset of a(1)..a(n-1). -/
def H2 : Prop :=
  ∀ n : ℕ, 17 < n → Odd n →
    ∀ t ⊆ (OMA.S_oeis_a065026.terms (n - 1)).toFinset, t.Nonempty →
      (∏ x ∈ t, x) ≠
        OMA.S_oeis_a065026.a (n - 1) + OMA.S_oeis_a065026.a (n - 2) +
          2 * OMA.S_oeis_a065026.a (n - 3)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a065026.main :=
  main_from_hyps

end OMA.R_oeis_a065026_R1
