import OMAStatements.S_oeis_a276796

open OMA.S_oeis_a276796

namespace DSSTrib

-- =========================================================================
-- Reusable Dekking-Shallit-Sloane (2020) Greedy-Queens / Tribonacci Core
-- =========================================================================

private lemma q0 : ∀ k : ℕ, tribWord k <+: tribWord (k + 1)
  | 0 => ⟨[1], rfl⟩
  | k + 1 => by
    obtain ⟨t, ht⟩ := q0 k
    refine ⟨t.flatMap tribStep, ?_⟩
    change (tribWord k).flatMap tribStep ++ t.flatMap tribStep = (tribWord (k + 1)).flatMap tribStep
    rw [← List.flatMap_append, ht]

private lemma q1 {j k : ℕ} (h : j ≤ k) : tribWord j <+: tribWord k := by
  induction k, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ m _ ih => exact ih.trans (q0 m)

private lemma q2 (l : List (Fin 3)) :
    l.length ≤ (l.flatMap tribStep).length := by
  induction l with
  | nil => simp
  | cons c t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hc : 1 ≤ (tribStep c).length := by fin_cases c <;> decide
    omega

private lemma q3 : ∀ k : ℕ, k + 1 ≤ (tribWord k).length
  | 0 => by decide
  | k + 1 => by
    have hp : [0] <+: tribWord k := q1 (Nat.zero_le k)
    obtain ⟨t, ht⟩ := hp
    have hlen : (tribWord k).length = 1 + t.length := by
      rw [← ht, List.length_append, List.length_singleton]
    have hstep : (tribWord (k + 1)).length = 2 + (t.flatMap tribStep).length := by
      change ((tribWord k).flatMap tribStep).length = _
      rw [← ht, List.flatMap_append, List.length_append]
      rfl
    have hge := q2 t
    have ih := q3 k
    omega

private lemma q4 {α : Type*} {l1 l2 : List α} (h : l1 <+: l2) {i : ℕ}
    (hi : i < l1.length) (d : α) : l2.getD i d = l1.getD i d := by
  obtain ⟨t, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma q5 {n k : ℕ} (h : n ≤ k) : (tribWord k).getD n 0 = trib n := by
  unfold trib
  exact q4 (q1 h) (by have := q3 n; omega) 0

private def q6 (m : ℕ) : List (Fin 3) :=
  List.ofFn fun i : Fin m => trib i.1

private lemma q7 (m : ℕ) : (q6 m).length = m := by
  simp [q6]

private lemma q8 {m k : ℕ} (h : m ≤ k) : q6 m = (tribWord k).take m := by
  have hlen : m ≤ (tribWord k).length := by have := q3 k; omega
  apply List.ext_getElem
  · simp [q6, hlen]
  · intro i hi1 hi2
    have him : i < m := by simpa [q6] using hi1
    have hiw : i < (tribWord k).length := by omega
    simp only [q6, List.getElem_ofFn, List.getElem_take]
    have hget : (tribWord k).getD i 0 = (tribWord k)[i]'hiw := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiw]
    rw [← hget, q5 (by omega)]

private lemma q9 (m : ℕ) : q6 (m + 1) = q6 m ++ [trib m] := by
  apply List.ext_getElem
  · simp [q6]
  · intro i hi1 hi2
    simp only [q6, List.length_ofFn] at hi1
    simp only [q6, List.getElem_ofFn]
    by_cases him : i < m
    · rw [List.getElem_append_left (by simp [him])]
      simp
    · have hieq : i = m := by omega
      subst hieq
      rw [List.getElem_append_right (by simp)]
      simp

private def q10 (m : ℕ) : ℕ :=
  ((q6 m).flatMap tribStep).length

private lemma q11 (m : ℕ) : (q6 m).flatMap tribStep = q6 (q10 m) := by
  let k := max m (q10 m)
  have hmk : m ≤ k := le_max_left _ _
  have hLk : q10 m ≤ k := le_max_right _ _
  have hpref1 : q6 m <+: tribWord k := by
    rw [q8 hmk]
    exact List.take_prefix m (tribWord k)
  obtain ⟨t, ht⟩ := hpref1
  have hpref2 : (q6 m).flatMap tribStep <+: tribWord (k + 1) := by
    refine ⟨t.flatMap tribStep, ?_⟩
    change (q6 m).flatMap tribStep ++ t.flatMap tribStep = (tribWord k).flatMap tribStep
    rw [← List.flatMap_append, ht]
  have htake : (q6 m).flatMap tribStep = (tribWord (k + 1)).take (q10 m) := by
    obtain ⟨s, hs⟩ := hpref2
    rw [← hs]
    exact (List.take_left' (rfl : ((q6 m).flatMap tribStep).length = q10 m)).symm
  rw [htake, ← q8 (by omega : q10 m ≤ k + 1)]

private def q12 (a : Fin 3) (m : ℕ) : ℕ :=
  (q6 m).count a

private lemma q13 (a : Fin 3) : q12 a 0 = 0 := rfl

private lemma q14 (a : Fin 3) (m : ℕ) :
    q12 a (m + 1) = q12 a m + (if trib m = a then 1 else 0) := by
  unfold q12
  rw [q9, List.count_append, List.count_singleton]
  by_cases h : trib m = a <;> simp [h]

private lemma q15 (m : ℕ) : q12 0 m + q12 1 m + q12 2 m = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [q14, q14, q14]
    generalize trib m = c
    fin_cases c <;> simp <;> omega

private lemma q16 (u : List (Fin 3)) :
    (u.flatMap tribStep).length = u.length + u.count 0 + u.count 1 ∧
    (u.flatMap tribStep).count 0 = u.length ∧
    (u.flatMap tribStep).count 1 = u.count 0 ∧
    (u.flatMap tribStep).count 2 = u.count 1 := by
  induction u with
  | nil => simp
  | cons c t ih =>
    rcases ih with ⟨hlen, h0, h1, h2⟩
    have hc_len : (tribStep c).length = 1 + (if c == 0 then 1 else 0) + (if c == 1 then 1 else 0) := by
      fin_cases c <;> decide
    have hc_0 : (tribStep c).count 0 = 1 := by fin_cases c <;> decide
    have hc_1 : (tribStep c).count 1 = if c == 0 then 1 else 0 := by fin_cases c <;> decide
    have hc_2 : (tribStep c).count 2 = if c == 1 then 1 else 0 := by fin_cases c <;> decide
    simp only [List.flatMap_cons, List.length_append, List.count_append, List.length_cons,
      List.count_cons, hc_len, hc_0, hc_1, hc_2]
    omega

private lemma q17 (m : ℕ) : q10 m = m + q12 0 m + q12 1 m := by
  have h := (q16 (q6 m)).1
  simpa [q10, q12, q7] using h

private lemma q18 (m : ℕ) : q12 0 (q10 m) = m := by
  have h := (q16 (q6 m)).2.1
  unfold q12
  rw [← q11, h, q7]

private lemma q19 (m : ℕ) : q12 1 (q10 m) = q12 0 m := by
  have h := (q16 (q6 m)).2.2.1
  unfold q12
  rw [← q11, h]

private lemma q20 (m : ℕ) : q12 2 (q10 m) = q12 1 m := by
  have h := (q16 (q6 m)).2.2.2
  unfold q12
  rw [← q11, h]

private lemma q21 (m : ℕ) : q6 (q10 (m + 1)) = q6 (q10 m) ++ tribStep (trib m) := by
  rw [← q11, ← q11, q9, List.flatMap_append]
  simp

private lemma q22 (m : ℕ) : q10 (m + 1) = q10 m + (tribStep (trib m)).length := by
  have h := congrArg List.length (q21 m)
  simpa [q7] using h

private lemma q23 (c : Fin 3) : 1 ≤ (tribStep c).length := by
  fin_cases c <;> decide

private lemma q24 (c : Fin 3) : (tribStep c).length ≤ 2 := by
  fin_cases c <;> decide

private lemma q25 (c : Fin 3) : (tribStep c)[0]'(by have := q23 c; omega) = 0 := by
  fin_cases c <;> decide

private lemma q26 (m : ℕ) : trib (q10 m) = 0 := by
  have hstep : 0 < (tribStep (trib m)).length := by have := q23 (trib m); omega
  have hlt : q10 m < (q6 (q10 (m + 1))).length := by
    rw [q7, q22]; omega
  have h1 : (q6 (q10 (m + 1)))[q10 m]'hlt = trib (q10 m) := by simp [q6]
  have h2 : (q6 (q10 (m + 1)))[q10 m]'hlt = (tribStep (trib m))[0]'hstep := by
    have hidx : (q6 (q10 m) ++ tribStep (trib m))[q10 m]'(by simpa [q7, q22] using hlt) =
        (tribStep (trib m))[0]'hstep := by
      rw [List.getElem_append_right (by simp [q7])]
      simp [q7]
    rw [← hidx]
    congr 1
    exact q21 m
  rw [← h1, h2, q25]

private lemma q27 {m : ℕ} (hne : trib m ≠ 2) :
    trib (q10 m + 1) = if trib m = 0 then 1 else 2 := by
  have hstep_aux : ∀ c : Fin 3, c ≠ 2 → 1 < (tribStep c).length := by
    intro c hc; fin_cases c <;> simp_all [tribStep]
  have hval_aux : ∀ (c : Fin 3) (hc : c ≠ 2),
      (tribStep c)[1]'(hstep_aux c hc) = if c = 0 then 1 else 2 := by
    intro c hc
    fin_cases c
    · rfl
    · rfl
    · exact absurd rfl hc
  have hstep : 1 < (tribStep (trib m)).length := hstep_aux (trib m) hne
  have hlt : q10 m + 1 < (q6 (q10 (m + 1))).length := by
    rw [q7, q22]; omega
  have h1 : (q6 (q10 (m + 1)))[q10 m + 1]'hlt = trib (q10 m + 1) := by simp [q6]
  have h2 : (q6 (q10 (m + 1)))[q10 m + 1]'hlt = (tribStep (trib m))[1]'hstep := by
    have hidx : (q6 (q10 m) ++ tribStep (trib m))[q10 m + 1]'(by
        simpa [q7, q22] using hlt) = (tribStep (trib m))[1]'hstep := by
      rw [List.getElem_append_right (by simp [q7])]
      simp [q7]
    rw [← hidx]
    congr 1
    exact q21 m
  rw [← h1, h2, hval_aux (trib m) hne]

private lemma q28 : q10 0 = 0 := rfl

private lemma q29 : StrictMono q10 := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  rw [q22]
  have := q23 (trib m)
  omega

private lemma q30 (m : ℕ) : m ≤ q10 m := by
  rw [q17]; omega

private lemma q31 (i : ℕ) : ∃ m : ℕ, q10 m ≤ i ∧ i < q10 (m + 1) := by
  induction i with
  | zero =>
    refine ⟨0, by simp [q28], ?_⟩
    have := q29 (Nat.zero_lt_one)
    simpa [q28] using this
  | succ i ih =>
    obtain ⟨m, h1, h2⟩ := ih
    by_cases hlt : i + 1 < q10 (m + 1)
    · exact ⟨m, by omega, hlt⟩
    · have heq : i + 1 = q10 (m + 1) := by omega
      exact ⟨m + 1, by omega, by rw [heq]; exact q29 (Nat.lt_succ_self (m + 1))⟩

private lemma q32 (i : ℕ) : trib i = 0 ↔ ∃ m : ℕ, i = q10 m := by
  constructor
  · intro h0
    obtain ⟨m, h1, h2⟩ := q31 i
    rw [q22] at h2
    have hlen : (tribStep (trib m)).length ≤ 2 := q24 (trib m)
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · exact ⟨m, rfl⟩
    · have hieq : i = q10 m + 1 := by omega
      have hne2 : trib m ≠ 2 := by
        intro h2m
        rw [h2m] at h2
        simp [tribStep] at h2
        omega
      have hval := q27 hne2
      rw [← hieq, h0] at hval
      split_ifs at hval <;> exact absurd hval (by decide)
  · rintro ⟨m, rfl⟩
    exact q26 m

private lemma q33 (i : ℕ) : trib i = 1 ↔ ∃ m : ℕ, i = q10 (q10 m) + 1 := by
  constructor
  · intro h1
    obtain ⟨k, hk1, hk2⟩ := q31 i
    rw [q22] at hk2
    have hlen : (tribStep (trib k)).length ≤ 2 := q24 (trib k)
    rcases eq_or_lt_of_le hk1 with rfl | hgt
    · rw [q26] at h1
      exact absurd h1 (by decide)
    · have hieq : i = q10 k + 1 := by omega
      have hne2 : trib k ≠ 2 := by
        intro h2k
        rw [h2k] at hk2
        simp [tribStep] at hk2
        omega
      have hval := q27 hne2
      rw [← hieq, h1] at hval
      have hk0 : trib k = 0 := by
        by_contra hne0
        rw [if_neg hne0] at hval
        exact absurd hval (by decide)
      obtain ⟨m, rfl⟩ := (q32 k).mp hk0
      exact ⟨m, hieq⟩
  · rintro ⟨m, rfl⟩
    have h0 : trib (q10 m) = 0 := q26 m
    have hval := q27 (m := q10 m) (by rw [h0]; decide)
    simpa [h0] using hval

-- Explicit closed-form greedy sequences q34, q35, q36, q37
def q34 (n : ℕ) : ℕ := if n = 0 then 0 else n + q12 0 (n - 1)
def q35 (n : ℕ) : ℕ := if n = 0 then 0 else 2 * n + q12 0 (n - 1) + q12 1 (n - 1)
def q36 (n : ℕ) : ℕ := if n = 0 then 0 else n + q12 1 (n - 1)
def q37 (n : ℕ) : ℕ := if n = 0 then 0 else 3 * n + 2 * q12 0 (n - 1) + q12 1 (n - 1)

private lemma q38 {n : ℕ} (hn : 1 ≤ n) :
    q34 (n + 1) = q34 n + (if trib (n - 1) = 0 then 2 else 1) := by
  have h1 : n ≠ 0 := by omega
  have h2 : n + 1 ≠ 0 := by omega
  simp only [q34, h1, h2, ↓reduceIte, Nat.add_sub_cancel]
  have hsub : n = (n - 1) + 1 := by omega
  conv_lhs => rw [hsub, q14]
  split_ifs <;> omega

private lemma q39 {n : ℕ} (hn : 1 ≤ n) :
    q36 (n + 1) = q36 n + (if trib (n - 1) = 1 then 2 else 1) := by
  have h1 : n ≠ 0 := by omega
  have h2 : n + 1 ≠ 0 := by omega
  simp only [q36, h1, h2, ↓reduceIte, Nat.add_sub_cancel]
  have hsub : n = (n - 1) + 1 := by omega
  conv_lhs => rw [hsub, q14]
  split_ifs <;> omega

private lemma q40 {n : ℕ} (hn : 1 ≤ n) : q35 n - q34 n = q36 n := by
  have h1 : n ≠ 0 := by omega
  simp only [q34, q35, q36, h1, ↓reduceIte]
  omega

private lemma q41 {n : ℕ} (hn : 1 ≤ n) : q35 n + q34 n = q37 n := by
  have h1 : n ≠ 0 := by omega
  simp only [q34, q35, q37, h1, ↓reduceIte]
  omega

private lemma q42 {n : ℕ} (hn : 1 ≤ n) : q34 n < q35 n := by
  have h1 : n ≠ 0 := by omega
  simp only [q34, q35, h1, ↓reduceIte]
  omega

private lemma q43 {m : ℕ} (hm : 1 ≤ m) : q35 m = q34 (q10 (m - 1) + 1) + 1 := by
  have h1 : m ≠ 0 := by omega
  have h2 : q10 (m - 1) + 1 ≠ 0 := by omega
  simp only [q35, q34, h1, h2, ↓reduceIte, Nat.add_sub_cancel]
  rw [q18, q17]
  omega

private lemma q44 {m : ℕ} (hm : 1 ≤ m) : q37 m = q36 (q10 (q10 (m - 1)) + 2) + 1 := by
  have h1 : m ≠ 0 := by omega
  have h2 : q10 (q10 (m - 1)) + 2 ≠ 0 := by omega
  simp only [q37, q36, h1, h2, ↓reduceIte]
  have hsub : q10 (q10 (m - 1)) + 2 - 1 = q10 (q10 (m - 1)) + 1 := by omega
  rw [hsub, q14, q26]
  simp only [Fin.isValue, zero_ne_one, ↓reduceIte, add_zero, q19, q18]
  rw [q17 (q10 (m - 1)), q18, q19, q17 (m - 1)]
  omega

-- Generic complementary skip-partition lemma
private lemma q45 {A : ℕ → ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hstep : ∀ n, 1 ≤ n → A (n + 1) = A n + (if P (n - 1) then 2 else 1))
    {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : A i < A j := by
  induction j, hij using Nat.le_induction with
  | base =>
    change A i < A (i + 1)
    have := hstep i hi
    split_ifs at this <;> omega
  | succ m hm ih =>
    have h1 : 1 ≤ m := by omega
    have hs := hstep m h1
    split_ifs at hs <;> omega

private lemma q46 {A B idx : ℕ → ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hstep : ∀ n, 1 ≤ n → A (n + 1) = A n + (if P (n - 1) then 2 else 1))
    (hB : ∀ m, 1 ≤ m → B m = A (idx (m - 1) + 1) + 1)
    (hP : ∀ m, P (idx m))
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) : A n ≠ B m := by
  rw [hB m hm]
  set k := idx (m - 1) + 1 with hk_def
  have hk : 1 ≤ k := by omega
  have hsucc : A (k + 1) = A k + 2 := by
    have := hstep k hk
    have hsub : k - 1 = idx (m - 1) := by omega
    rw [hsub, if_pos (hP (m - 1))] at this
    exact this
  rcases lt_trichotomy n k with hlt | rfl | hgt
  · have := q45 hstep hn hlt
    omega
  · omega
  · have hle : k + 1 ≤ n := hgt
    rcases eq_or_lt_of_le hle with rfl | hgt2
    · omega
    · have := q45 hstep (by omega) hgt2
      omega

private lemma q47 {A B idx : ℕ → ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hA1 : A 1 = 1)
    (hstep : ∀ n, 1 ≤ n → A (n + 1) = A n + (if P (n - 1) then 2 else 1))
    (hB : ∀ m, 1 ≤ m → B m = A (idx (m - 1) + 1) + 1)
    (hP : ∀ i, P i → ∃ m, i = idx m)
    (hidx_ge : ∀ m, m ≤ idx m)
    {n x : ℕ} (hn : 1 ≤ n) (hx1 : 1 ≤ x) (hxA : x < A n) :
    (∃ k, 1 ≤ k ∧ k < n ∧ x = A k) ∨ (∃ m, 1 ≤ m ∧ m < n ∧ x = B m) := by
  induction n, hn using Nat.le_induction with
  | base => omega
  | succ n hn ih =>
    by_cases hlt : x < A n
    · rcases ih hlt with ⟨k, hk1, hkn, rfl⟩ | ⟨m, hm1, hmn, rfl⟩
      · exact Or.inl ⟨k, hk1, by omega, rfl⟩
      · exact Or.inr ⟨m, hm1, by omega, rfl⟩
    · rcases eq_or_lt_of_le (show A n ≤ x by omega) with rfl | hgt
      · exact Or.inl ⟨n, hn, by omega, rfl⟩
      · have hs := hstep n hn
        have hPn : P (n - 1) := by
          by_contra hnot
          rw [if_neg hnot] at hs
          omega
        rw [if_pos hPn] at hs
        have hxeq : x = A n + 1 := by omega
        obtain ⟨m0, hm0⟩ := hP (n - 1) hPn
        have hge := hidx_ge m0
        have hBm : B (m0 + 1) = A n + 1 := by
          rw [hB (m0 + 1) (by omega), Nat.add_sub_cancel]
          have : idx m0 + 1 = n := by omega
          rw [this]
        exact Or.inr ⟨m0 + 1, by omega, by omega, by omega⟩

private lemma q48 : IsGreedyPair q34 q35 := by
  refine ⟨rfl, by decide, by decide, fun n hn => ⟨?_, ?_⟩⟩
  · constructor
    · refine ⟨by simp [q34, show n ≠ 0 by omega]; omega, ?_⟩
      rintro (h0 | ⟨k, hk1, hkn, hXk | hYk⟩)
      · simp [q34, q35, show n ≠ 0 by omega] at h0
      · have := q45 (P := fun i => trib i = 0) (fun m hm => q38 hm) hk1 hkn
        omega
      · exact q46 (P := fun i => trib i = 0) (idx := q10)
          (fun m hm => q38 hm) (fun m hm => q43 hm) q26 (by omega) hk1 hYk
    · intro x ⟨hxpos, hnot⟩
      by_contra hlt
      push Not at hlt
      have hcov := q47 (P := fun i => trib i = 0) (idx := q10)
        (by decide) (fun m hm => q38 hm) (fun m hm => q43 hm)
        (fun i hi => (q32 i).mp hi) q30 (by omega) hxpos hlt
      rcases hcov with ⟨k, hk1, hkn, rfl⟩ | ⟨m, hm1, hmn, rfl⟩
      · exact hnot (Or.inr ⟨k, hk1, hkn, Or.inl rfl⟩)
      · exact hnot (Or.inr ⟨m, hm1, hmn, Or.inr rfl⟩)
  · constructor
    · refine ⟨q42 (by omega), ?_, ?_⟩
      · rintro (h0 | ⟨k, hk1, hkn, hXk | hYk⟩)
        · simp [q35, show n ≠ 0 by omega] at h0
        · exact (q46 (P := fun i => trib i = 0) (idx := q10)
            (fun m hm => q38 hm) (fun m hm => q43 hm) q26 hk1 (by omega)) hXk.symm
        · have h1 := q43 hk1
          have h2 := q43 (by omega : 1 ≤ n)
          have hLlt : q10 (k - 1) + 1 < q10 (n - 1) + 1 := by
            have := q29 (show k - 1 < n - 1 by omega)
            omega
          have := q45 (P := fun i => trib i = 0) (fun m hm => q38 hm) (by omega) hLlt
          omega
      · rintro ⟨k, hk1, hkn, hDk | hSk⟩
        · rw [q40 (by omega), q40 hk1] at hDk
          have := q45 (P := fun i => trib i = 1) (fun m hm => q39 hm) hk1 hkn
          omega
        · rw [q40 (by omega), q41 hk1] at hSk
          have hP : ∀ m, trib (q10 (q10 m) + 1) = 1 := fun m => (q33 _).mpr ⟨m, rfl⟩
          exact q46 (P := fun i => trib i = 1) (idx := fun m => q10 (q10 m) + 1)
            (fun m hm => q39 hm) (fun m hm => q44 hm) hP (by omega) hk1 hSk
    · intro y ⟨hygt, _, hnotF⟩
      by_contra hlt
      push Not at hlt
      have hd1 : 1 ≤ y - q34 n := by omega
      have hdlt : y - q34 n < q36 n := by
        have := q40 (by omega : 1 ≤ n)
        omega
      have hidx_ge : ∀ m, m ≤ q10 (q10 m) + 1 := fun m => by
        have h1 := q30 m
        have h2 := q30 (q10 m)
        omega
      have hcov := q47 (P := fun i => trib i = 1) (idx := fun m => q10 (q10 m) + 1)
        (by decide) (fun m hm => q39 hm) (fun m hm => q44 hm)
        (fun i hi => (q33 i).mp hi) hidx_ge (by omega) hd1 hdlt
      rcases hcov with ⟨k, hk1, hkn, hEq⟩ | ⟨m, hm1, hmn, hEq⟩
      · exact hnotF ⟨k, hk1, hkn, Or.inl (by rw [q40 hk1]; exact hEq)⟩
      · exact hnotF ⟨m, hm1, hmn, Or.inr (by rw [q41 hm1]; exact hEq)⟩

lemma q49 {X Y : ℕ → ℕ} (h : IsGreedyPair X Y) :
    ∀ n : ℕ, 1 ≤ n → X n = q34 n ∧ Y n = q35 n := by
  have h0 := q48
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases eq_or_lt_of_le hn with rfl | hn2
    · exact ⟨by rw [h.2.1]; decide, by rw [h.2.2.1]; decide⟩
    · have hU : ∀ m, Used X Y n m ↔ Used q34 q35 n m := by
        intro m
        unfold Used
        rw [h.1, h0.1]
        constructor
        · rintro (rfl | ⟨k, hk1, hkn, hEq⟩)
          · exact Or.inl rfl
          · obtain ⟨hXk, hYk⟩ := ih k hkn hk1
            exact Or.inr ⟨k, hk1, hkn, by rwa [← hXk, ← hYk]⟩
        · rintro (rfl | ⟨k, hk1, hkn, hEq⟩)
          · exact Or.inl rfl
          · obtain ⟨hXk, hYk⟩ := ih k hkn hk1
            exact Or.inr ⟨k, hk1, hkn, by rwa [hXk, hYk]⟩
      have hF : ∀ d, Forbidden X Y n d ↔ Forbidden q34 q35 n d := by
        intro d
        unfold Forbidden
        constructor
        · rintro ⟨k, hk1, hkn, hEq⟩
          obtain ⟨hXk, hYk⟩ := ih k hkn hk1
          exact ⟨k, hk1, hkn, by rwa [← hXk, ← hYk]⟩
        · rintro ⟨k, hk1, hkn, hEq⟩
          obtain ⟨hXk, hYk⟩ := ih k hkn hk1
          exact ⟨k, hk1, hkn, by rwa [hXk, hYk]⟩
      obtain ⟨hX, hY⟩ := h.2.2.2 n hn2
      obtain ⟨hX0, hY0⟩ := h0.2.2.2 n hn2
      have hXset : {x : ℕ | 0 < x ∧ ¬ Used X Y n x} = {x : ℕ | 0 < x ∧ ¬ Used q34 q35 n x} := by
        ext x; simp [hU]
      have hXn : X n = q34 n := hX.unique (hXset ▸ hX0)
      have hYset : {y : ℕ | X n < y ∧ ¬ Used X Y n y ∧ ¬ Forbidden X Y n (y - X n)} =
          {y : ℕ | q34 n < y ∧ ¬ Used q34 q35 n y ∧ ¬ Forbidden q34 q35 n (y - q34 n)} := by
        ext y; simp [hXn, hU, hF]
      have hYn : Y n = q35 n := hY.unique (hYset ▸ hY0)
      exact ⟨hXn, hYn⟩

private lemma q50 (m : ℕ) : a m = q12 0 m := by
  induction m with
  | zero => decide
  | succ m ih =>
    unfold a at ih ⊢
    rw [Finset.sum_range_succ, ih, q14]
    simp [a276793]

end DSSTrib

open OMA.S_oeis_a276796 DSSTrib in
theorem OMA.solution : type_of% @OMA.S_oeis_a276796.main := by
  intro X Y hXY n hn
  have hXn := (q49 hXY n hn).1
  rw [hXn, q50]
  have hn0 : n ≠ 0 := by omega
  simp [q34, hn0]
