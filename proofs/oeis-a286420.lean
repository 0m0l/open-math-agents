import OMAStatements.S_oeis_a286420

namespace OMA.S_oeis_a286420

open Filter Topology





/-! ### Thue-Morse -/

lemma q0 (m : ℕ) : tm (2 * m) = tm m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rfl
  · unfold tm
    rw [Nat.digits_def' (by norm_num) (by omega)]
    simp

lemma q1 (m : ℕ) : tm (2 * m + 1) = 1 - tm m := by
  unfold tm
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  rw [h1, h2, List.count_cons_self]
  omega

lemma q2 (n : ℕ) : tm n ≤ 1 := by
  unfold tm
  omega

/-! ### Letter changes and factors of length 2 -/

/-- The number of j < n with t(j) ≠ t(j+1). -/
def q3 (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, if tm j ≠ tm (j + 1) then 1 else 0

lemma q4 (n : ℕ) : q3 (n + 1) = q3 n + if tm n ≠ tm (n + 1) then 1 else 0 :=
  Finset.sum_range_succ _ _

lemma q5 (n : ℕ) : q3 n ≤ n := by
  induction n with
  | zero => simp [q3]
  | succ n ih => rw [q4]; split_ifs <;> omega

lemma q6 (m : ℕ) : (q3 (2 * m) : ℤ) = 2 * m - q3 m := by
  induction m with
  | zero => simp [q3]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, q4, q4, q4 m]
    have e1 : tm (2 * m + 1) = 1 - tm m := q1 m
    have e2 : tm (2 * m + 1 + 1) = tm (m + 1) := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, q0]
    have e0 : tm (2 * m) = tm m := q0 m
    rw [e0, e1, e2]
    have := q2 m
    have := q2 (m + 1)
    push_cast
    split_ifs <;> omega

lemma q7 (m : ℕ) : (q3 (2 * m + 1) : ℤ) = 2 * m + 1 - q3 m := by
  rw [q4, q0, q1]
  have := q2 m
  push_cast
  rw [q6]
  split_ifs <;> omega

/-- q8(n) = 3 q3(n) - 2n. -/
def q8 (n : ℕ) : ℤ := 3 * (q3 n : ℤ) - 2 * n

lemma q9 (n : ℕ) : |q8 n| ≤ Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · simp [q8, q3]
      · simp [q8, q3, tm]
    · obtain ⟨m, hm | hm⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
      · have hlog : Nat.log 2 n = Nat.log 2 m + 1 := by
          rw [Nat.log_of_one_lt_of_le (by norm_num) h, show n / 2 = m by omega]
        have hE : q8 n = -q8 m := by
          unfold q8
          rw [hm, q6]
          push_cast
          ring
        rw [hE, abs_neg, hlog]
        have := ih m (by omega)
        push_cast
        linarith
      · have hlog : Nat.log 2 n = Nat.log 2 m + 1 := by
          rw [Nat.log_of_one_lt_of_le (by norm_num) h, show n / 2 = m by omega]
        have hE : q8 n = 1 - q8 m := by
          unfold q8
          rw [hm, q7]
          push_cast
          ring
        rw [hE, hlog]
        have := ih m (by omega)
        push_cast
        have := abs_sub (1 : ℤ) (q8 m)
        have : |(1 : ℤ)| = 1 := by norm_num
        linarith

/-- The number of j < n with t(j) t(j+1) = 01. -/
def q10 (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, if tm j = 0 ∧ tm (j + 1) = 1 then 1 else 0

lemma q11 (n : ℕ) : q10 (n + 1) = q10 n + if tm n = 0 ∧ tm (n + 1) = 1 then 1 else 0 :=
  Finset.sum_range_succ _ _

/-- The number of j < n with t(j) t(j+1) = 10. -/
def q12 (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, if tm j = 1 ∧ tm (j + 1) = 0 then 1 else 0

lemma q13 (n : ℕ) : q12 (n + 1) = q12 n + if tm n = 1 ∧ tm (n + 1) = 0 then 1 else 0 :=
  Finset.sum_range_succ _ _

lemma q14 (n : ℕ) : 2 * q10 n = q3 n + tm n := by
  induction n with
  | zero => simp [q10, q3, tm]
  | succ n ih =>
    rw [q11, q4]
    have := q2 n
    have := q2 (n + 1)
    split_ifs <;> omega

lemma q15 (n : ℕ) : q10 n + q12 n = q3 n := by
  induction n with
  | zero => simp [q10, q12, q3]
  | succ n ih =>
    rw [q11, q13, q4]
    have := q2 n
    have := q2 (n + 1)
    split_ifs <;> omega

lemma q16 (m : ℕ) : |6 * (q10 m : ℤ) - 2 * m| ≤ Nat.log 2 m + 4 := by
  have h2 := q14 m
  have hE := q9 m
  have := q2 m
  unfold q8 at hE
  rw [abs_le] at hE ⊢
  push_cast at h2
  constructor <;> omega

/-! ### Generic limit lemma -/

lemma q17 (K C : ℝ) :
    Tendsto (fun n : ℕ => (K * Real.logb 2 (8 * n + 8) + C) / (n : ℝ)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa using this
  have h1 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / n) atTop (𝓝 0) :=
    hlog.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : ∀ᶠ n : ℕ in atTop, (K * Real.logb 2 (8 * n + 8) + C) / (n : ℝ) =
      (K / Real.log 2) * (Real.log (n : ℝ) / n) + (K * Real.log 8 / Real.log 2 + C) * (1 / n) +
      (K * Real.log (1 + 1 / (n : ℝ)) / Real.log 2) * (1 / n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < n := by linarith
    have hsplit : Real.log (8 * n + 8) = Real.log 8 + Real.log n + Real.log (1 + 1 / n) := by
      rw [← Real.log_mul (by norm_num) (by linarith), ← Real.log_mul (by positivity)
        (by positivity)]
      congr 1
      field_simp
    unfold Real.logb
    rw [hsplit]
    field_simp
    ring
  have h3 : Tendsto (fun n : ℕ => K * Real.log (1 + 1 / (n : ℝ)) / Real.log 2) atTop
      (𝓝 (K * Real.log (1 + 0) / Real.log 2)) := by
    apply Tendsto.div_const
    apply Tendsto.const_mul
    apply Tendsto.log _ (by norm_num)
    exact tendsto_const_nhds.add h2
  have hlim : Tendsto (fun n : ℕ => (K / Real.log 2) * (Real.log (n : ℝ) / n) +
      (K * Real.log 8 / Real.log 2 + C) * (1 / n) +
      (K * Real.log (1 + 1 / (n : ℝ)) / Real.log 2) * (1 / n)) atTop (𝓝 0) := by
    have := ((h1.const_mul (K / Real.log 2)).add
      (h2.const_mul (K * Real.log 8 / Real.log 2 + C))).add (h3.mul h2)
    simpa using this
  exact hlim.congr' (hb.mono fun n h => h.symm)

lemma q18 {f : ℕ → ℕ} {p q K C : ℝ} (hq : 0 < q)
    (h : ∀ n : ℕ, 1 ≤ n → |q * (f n : ℝ) - p * n| ≤ K * Real.logb 2 (8 * n + 8) + C) :
    Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 (p / q)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ᶠ n : ℕ in atTop, ‖(f n : ℝ) / n - p / q‖ ≤
      (1 / q) * ((K * Real.logb 2 (8 * n + 8) + C) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.norm_eq_abs, show (f n : ℝ) / n - p / q = (q * f n - p * n) / (q * n) by
      field_simp, abs_div, abs_of_pos (by positivity : (0 : ℝ) < q * n),
      div_le_iff₀ (by positivity)]
    have := h n hn
    calc |q * (f n : ℝ) - p * n| ≤ K * Real.logb 2 (8 * n + 8) + C := this
      _ = 1 / q * ((K * Real.logb 2 (8 * n + 8) + C) / n) * (q * n) := by field_simp
  have hlim := (q17 K C).const_mul (1 / q)
  rw [mul_zero] at hlim
  exact squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) hb hlim

/-! ### Occurrences of 110 in x -/

/-- The number of j < n with x_j x_{j+1} x_{j+2} = 110. -/
def q19 (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, if tm j = 1 ∧ tm (j + 1) = 1 ∧ tm (j + 2) = 0 then 1 else 0

lemma q20 (n : ℕ) :
    q19 (n + 1) = q19 n + if tm n = 1 ∧ tm (n + 1) = 1 ∧ tm (n + 2) = 0 then 1 else 0 :=
  Finset.sum_range_succ _ _

lemma q21 (m : ℕ) : q19 (2 * m) = q10 m := by
  induction m with
  | zero => simp [q19, q10]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, q20, q20, ih, q11]
    have e0 : tm (2 * m) = tm m := q0 m
    have e1 : tm (2 * m + 1) = 1 - tm m := q1 m
    have e2 : tm (2 * m + 1 + 1) = tm (m + 1) := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, q0]
    have e2' : tm (2 * m + 2) = tm (m + 1) := by
      rw [show 2 * m + 2 = 2 * (m + 1) by ring, q0]
    have e3 : tm (2 * m + 1 + 2) = 1 - tm (m + 1) := by
      rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring, q1]
    simp only [e0, e1, e2, e2', e3]
    have := q2 m
    have := q2 (m + 1)
    split_ifs <;> omega

lemma q22 (m : ℕ) : |6 * (q19 (2 * m) : ℤ) - 2 * m| ≤ 3 * Nat.log 2 m + 6 ∧
    q19 (2 * m) ≤ m := by
  rw [q21]
  have h1 := q16 m
  have h2 := q15 m
  have hE := q9 m
  have := q5 m
  unfold q8 at hE
  rw [abs_le] at hE h1 ⊢
  push_cast at h2
  refine ⟨⟨by omega, by omega⟩, by omega⟩

/-- |6 q19(i) - i| <= 3 log2 i + 12 and 2 q19(i) <= i + 2. -/
lemma q23 (i : ℕ) : |6 * (q19 i : ℤ) - i| ≤ 3 * Nat.log 2 i + 12 ∧ 2 * q19 i ≤ i + 2 := by
  obtain ⟨m, rfl | rfl⟩ : ∃ m, i = 2 * m ∨ i = 2 * m + 1 := ⟨i / 2, by omega⟩
  · obtain ⟨hb, hle⟩ := q22 m
    have hlog : Nat.log 2 m ≤ Nat.log 2 (2 * m) := Nat.log_mono_right (by omega)
    rw [abs_le] at hb ⊢
    push_cast at hb ⊢
    refine ⟨⟨by omega, by omega⟩, by omega⟩
  · obtain ⟨hb, hle⟩ := q22 m
    have hs := q20 (2 * m)
    have hlog : Nat.log 2 m ≤ Nat.log 2 (2 * m + 1) := Nat.log_mono_right (by omega)
    rw [abs_le] at hb ⊢
    push_cast at hb ⊢
    split_ifs at hs <;> refine ⟨⟨by omega, by omega⟩, by omega⟩

/-! ### The scan -/

lemma q24 (i : ℕ) :
    (tm (2 * i + 1) = 0 ∧ tm (2 * i + 1 + 1) = 1 ∧ tm (2 * i + 1 + 2) = 0 ∧
      tm (2 * i + 1 + 3) = 0) ↔ (tm i = 1 ∧ tm (i + 1) = 1 ∧ tm (i + 2) = 0) := by
  rw [q1, show 2 * i + 1 + 1 = 2 * (i + 1) by ring, q0,
    show 2 * i + 1 + 2 = 2 * (i + 1) + 1 by ring, q1,
    show 2 * i + 1 + 3 = 2 * (i + 2) by ring, q0]
  have := q2 i
  have := q2 (i + 1)
  have := q2 (i + 2)
  omega

lemma q25 (i : ℕ) :
    ¬ (tm (2 * i) = 0 ∧ tm (2 * i + 1) = 1 ∧ tm (2 * i + 2) = 0 ∧
      tm (2 * i + 3) = 0) := by
  rw [q0, q1, show 2 * i + 2 = 2 * (i + 1) by ring, q0,
    show 2 * i + 3 = 2 * (i + 1) + 1 by ring, q1]
  have := q2 i
  have := q2 (i + 1)
  omega

lemma q26 (k : ℕ) : pos (k + 1) =
    if tm (pos k) = 0 ∧ tm (pos k + 1) = 1 ∧ tm (pos k + 2) = 0 ∧ tm (pos k + 3) = 0
      then pos k + 4 else pos k + 1 := rfl

lemma q27 (i : ℕ) (hP : tm i = 1 ∧ tm (i + 1) = 1 ∧ tm (i + 2) = 0) :
    ¬ (tm (i + 1) = 1 ∧ tm (i + 1 + 1) = 1 ∧ tm (i + 1 + 2) = 0) := by
  rw [show i + 1 + 1 = i + 2 by ring, show i + 1 + 2 = i + 3 by ring]
  omega

/-- q28(k): the number of letters 0 among the first k output letters. -/
noncomputable def q28 (k : ℕ) : ℕ := Nat.count (fun j => w j = 0) k

lemma q29 (k : ℕ) : q28 (k + 1) = q28 k + if w k = 0 then 1 else 0 := by
  unfold q28
  rw [Nat.count_succ]

lemma q30 (n : ℕ) : (if tm n = 0 then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega

/-- The scan invariant. -/
lemma q31 (k : ℕ) : ∃ i,
    (pos k = 2 * i ∧ (k : ℤ) = 2 * i - 3 * q19 i ∧ (q28 k : ℤ) = i - 3 * q19 i) ∨
    (pos k = 2 * i + 1 ∧ (k : ℤ) = 2 * i + 1 - 3 * q19 i ∧
      (q28 k : ℤ) = i + ((if tm i = 0 then 1 else 0 : ℕ) : ℤ) - 3 * q19 i) := by
  induction k with
  | zero => exact ⟨0, Or.inl ⟨rfl, by simp [q19], by simp [q28, q19]⟩⟩
  | succ k ih =>
    obtain ⟨i, ⟨hp, hk, hz⟩ | ⟨hp, hk, hz⟩⟩ := ih
    · have hm : ¬ (tm (pos k) = 0 ∧ tm (pos k + 1) = 1 ∧ tm (pos k + 2) = 0 ∧ tm (pos k + 3) = 0) := by rw [hp]; exact q25 i
      refine ⟨i, Or.inr ⟨?_, ?_, ?_⟩⟩
      · rw [q26, if_neg hm, hp]
      · push_cast; linarith
      · have hw : w k = tm i := by unfold w; rw [if_neg hm, hp, q0]
        rw [q29, hw]
        push_cast
        linarith
    · by_cases hP : tm i = 1 ∧ tm (i + 1) = 1 ∧ tm (i + 2) = 0
      · have hm : tm (pos k) = 0 ∧ tm (pos k + 1) = 1 ∧ tm (pos k + 2) = 0 ∧ tm (pos k + 3) = 0 := by rw [hp]; exact (q24 i).mpr hP
        have hc : q19 (i + 2) = q19 i + 1 := by
          rw [q20, q20, if_pos hP, if_neg (q27 i hP)]
        refine ⟨i + 2, Or.inr ⟨?_, ?_, ?_⟩⟩
        · rw [q26, if_pos hm, hp]; ring
        · rw [hc]; push_cast; linarith
        · have hw : w k = 1 := by unfold w; rw [if_pos hm]
          rw [q29, hw, hc, hP.2.2]
          rw [hP.1] at hz
          norm_num at hz ⊢ <;> linarith
      · have hm : ¬ (tm (pos k) = 0 ∧ tm (pos k + 1) = 1 ∧ tm (pos k + 2) = 0 ∧ tm (pos k + 3) = 0) := by rw [hp]; exact fun h => hP ((q24 i).mp h)
        have hc : q19 (i + 1) = q19 i := by rw [q20, if_neg hP, add_zero]
        refine ⟨i + 1, Or.inl ⟨?_, ?_, ?_⟩⟩
        · rw [q26, if_neg hm, hp]; ring
        · rw [hc]; push_cast; linarith
        · have hw : w k = 1 - tm i := by unfold w; rw [if_neg hm, hp, q1]
          rw [q29, hw, hc]
          have := q2 i
          rcases (show tm i = 0 ∨ tm i = 1 by omega) with h | h <;> rw [h] at hz ⊢ <;>
            norm_num at hz ⊢ <;> linarith

/-- |9 q28(k) - 3 k| <= 9 log2(2k + 8) + 45. -/
lemma q32 (k : ℕ) : |9 * (q28 k : ℤ) - 3 * k| ≤ 9 * Nat.log 2 (2 * k + 8) + 45 := by
  obtain ⟨i, ⟨hp, hk, hz⟩ | ⟨hp, hk, hz⟩⟩ := q31 k
  · obtain ⟨hb, h2⟩ := q23 i
    have hi : i ≤ 2 * k + 8 := by omega
    have hlog : Nat.log 2 i ≤ Nat.log 2 (2 * k + 8) := Nat.log_mono_right hi
    rw [abs_le] at hb ⊢
    constructor <;> omega
  · obtain ⟨hb, h2⟩ := q23 i
    have hi : i ≤ 2 * k + 8 := by omega
    have hlog : Nat.log 2 i ≤ Nat.log 2 (2 * k + 8) := Nat.log_mono_right hi
    have hind := q30 i
    generalize (if tm i = 0 then 1 else 0 : ℕ) = e at hz hind
    rw [abs_le] at hb ⊢
    constructor <;> omega

/-! ### Gaps: a finite check over the factors of t -/

/-- The factor t[p, p+L). -/
def q33 (p L : ℕ) : List ℕ := (List.range L).map (fun i => tm (p + i))

lemma q34 (p L : ℕ) : q33 p (L + 1) = q33 p L ++ [tm (p + L)] := by
  simp [q33, List.range_succ]

lemma q35 (p L m : ℕ) (h : m ≤ L) : (q33 p L).take m = q33 p m := by
  apply List.ext_getElem
  · simp [q33, h]
  · intro j h1 h2
    simp [q33]

lemma q36 (p L m : ℕ) : (q33 p L).drop m = q33 (p + m) (L - m) := by
  apply List.ext_getElem
  · simp [q33]
  · intro j h1 h2
    simp [q33]
    ring_nf

/-- The Thue-Morse morphism applied to a word: x -> x(1-x). -/
def q37 (g : List ℕ) : List ℕ := g.flatMap fun x => [x, 1 - x]

lemma q38 (q m : ℕ) : q37 (q33 q m) = q33 (2 * q) (2 * m) := by
  induction m with
  | zero => simp [q37, q33]
  | succ m ih =>
    rw [q34, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, q34, q34]
    unfold q37 at ih ⊢
    rw [List.flatMap_append, ih]
    have e : tm (2 * q + 2 * m) = tm (q + m) := by
      rw [show 2 * q + 2 * m = 2 * (q + m) by ring, q0]
    have e' : tm (2 * q + (2 * m + 1)) = 1 - tm (q + m) := by
      rw [show 2 * q + (2 * m + 1) = 2 * (q + m) + 1 by ring, q1]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc,
      List.singleton_append, e, e']

/-- A list containing every factor of length L of t (built from the factors of length
L/2 + 1 through the morphism). -/
def q39 : ℕ → List (List ℕ)
  | 0 => [[]]
  | 1 => [[0], [1]]
  | 2 => [[0, 0], [0, 1], [1, 0], [1, 1]]
  | L + 3 => (q39 ((L + 3) / 2 + 1)).flatMap
      fun g => [(q37 g).take (L + 3), ((q37 g).drop 1).take (L + 3)]
termination_by L => L
decreasing_by omega

lemma q40 : ∀ L p, q33 p L ∈ q39 L := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro p
    match L, ih with
    | 0, _ => simp [q33, q39]
    | 1, _ =>
      have := q2 p
      simp [q33, q39]
      omega
    | 2, _ =>
      have h1 := q2 p
      have h2 := q2 (p + 1)
      have e : q33 p 2 = [tm p, tm (p + 1)] := by simp [q33, List.range_succ]
      rw [e]
      simp only [q39]
      rcases (show tm p = 0 ∨ tm p = 1 by omega) with h | h <;>
        rcases (show tm (p + 1) = 0 ∨ tm (p + 1) = 1 by omega) with h' | h' <;> simp [h, h']
    | L + 3, ih =>
      rw [q39, List.mem_flatMap]
      refine ⟨q33 (p / 2) ((L + 3) / 2 + 1), ih _ (by omega) _, ?_⟩
      rw [q38]
      rcases Nat.mod_two_eq_zero_or_one p with hp | hp
      · have : p = 2 * (p / 2) := by omega
        rw [List.mem_cons]
        left
        rw [q35 _ _ _ (by omega), ← this]
      · have : p = 2 * (p / 2) + 1 := by omega
        rw [List.mem_cons, List.mem_singleton]
        right
        rw [q36, q35 _ _ _ (by omega), ← this]

/-- The scan on a finite word, producing r output letters. -/
def q41 : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | r + 1, l => if l.take 4 = [0, 1, 0, 0] then 1 :: q41 r (l.drop 4)
      else l.headD 0 :: q41 r l.tail

lemma q42 (p : ℕ) :
    (tm p = 0 ∧ tm (p + 1) = 1 ∧ tm (p + 2) = 0 ∧ tm (p + 3) = 0) ↔
      q33 p 4 = [0, 1, 0, 0] := by
  simp [q33, List.range_succ]

lemma q43 : ∀ r k L, 4 * r ≤ L →
    q41 r (q33 (pos k) L) = (List.range r).map (fun j => w (k + j)) := by
  intro r
  induction r with
  | zero => intro k L _; rfl
  | succ r ih =>
    intro k L hL
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, q41]
    have htake : (q33 (pos k) L).take 4 = q33 (pos k) 4 := q35 _ _ _ (by omega)
    rw [htake]
    by_cases hm : tm (pos k) = 0 ∧ tm (pos k + 1) = 1 ∧ tm (pos k + 2) = 0 ∧ tm (pos k + 3) = 0
    · rw [if_pos ((q42 _).mp hm)]
      have hw : w k = 1 := by unfold w; rw [if_pos hm]
      have hp : pos (k + 1) = pos k + 4 := by rw [q26, if_pos hm]
      rw [add_zero, hw, q36, ← hp, ih (k + 1) (L - 4) (by omega)]
      congr 1
      apply List.map_congr_left
      intro j _
      simp only [Function.comp, Nat.succ_eq_add_one]
      congr 1
      ring
    · rw [if_neg (fun h => hm ((q42 _).mpr h))]
      have hw : w k = tm (pos k) := by unfold w; rw [if_neg hm]
      have hp : pos (k + 1) = pos k + 1 := by rw [q26, if_neg hm]
      have hhead : (q33 (pos k) L).headD 0 = tm (pos k) := by
        obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
        simp [q33, List.range_succ_eq_map]
      have htail : (q33 (pos k) L).tail = q33 (pos k + 1) (L - 1) := by
        rw [← List.drop_one, q36]
      rw [add_zero, hw, hhead, htail, ← hp, ih (k + 1) (L - 1) (by omega)]
      congr 1
      apply List.map_congr_left
      intro j _
      simp only [Function.comp, Nat.succ_eq_add_one]
      congr 1
      ring

lemma q44 : ∀ f ∈ q39 28, (q41 7 f).getD 0 9 = 0 →
    ((q41 7 f).getD 1 9 = 0 ∨ (q41 7 f).getD 2 9 = 0 ∨ (q41 7 f).getD 3 9 = 0) ∨ (((q41 7 f).getD 1 9 ≠ 0 ∧ (q41 7 f).getD 2 9 ≠ 0 ∧ (q41 7 f).getD 3 9 ≠ 0 ∧ (q41 7 f).getD 4 9 ≠ 0) ∧ ((q41 7 f).getD 5 9 = 0 ∨ (q41 7 f).getD 6 9 = 0)) := by
  decide +kernel

lemma q45 (k : ℕ) (hk : w k = 0) : ∃ d, 1 ≤ d ∧ d ≤ 6 ∧ w (k + d) = 0 := by
  have h := q44 (q33 (pos k) 28) (q40 28 (pos k))
  rw [q43 7 k 28 (by norm_num)] at h
  simp at h
  rcases h hk with (h | h | h) | ⟨-, h | h⟩
  · exact ⟨1, by norm_num, by norm_num, h⟩
  · exact ⟨2, by norm_num, by norm_num, h⟩
  · exact ⟨3, by norm_num, by norm_num, h⟩
  · exact ⟨5, by norm_num, by norm_num, h⟩
  · exact ⟨6, by norm_num, by norm_num, h⟩

lemma q46 (k : ℕ) (hk : w k = 0) (h3 : w (k + 1) ≠ 0 ∧ w (k + 2) ≠ 0 ∧ w (k + 3) ≠ 0) :
    w (k + 4) ≠ 0 := by
  have h := q44 (q33 (pos k) 28) (q40 28 (pos k))
  rw [q43 7 k 28 (by norm_num)] at h
  simp at h
  rcases h hk with (h | h | h) | ⟨⟨-, -, -, h⟩, -⟩
  · exact absurd h h3.1
  · exact absurd h h3.2.1
  · exact absurd h h3.2.2
  · exact h

lemma q47 : w 0 = 0 := by decide

lemma q48 : (setOf (fun k => w k = 0)).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  have hall : ∀ m, ∃ k, m ≤ k ∧ w k = 0 := by
    intro m
    induction m with
    | zero => exact ⟨0, by norm_num, q47⟩
    | succ m ih =>
      obtain ⟨k, hk1, hk2⟩ := ih
      obtain ⟨d, hd1, -, hd⟩ := q45 k hk2
      exact ⟨k + d, by omega, hd⟩
  obtain ⟨k, hk1, hk2⟩ := hall (B + 1)
  have := hB hk2
  omega

lemma q49 (k1 : ℕ) (hp1 : w k1 = 0) {m : ℕ}
    (hc1 : Nat.count (fun k => w k = 0) k1 = m) :
    Nat.nth (fun k => w k = 0) (m + 1) < k1 + 7 := by
  obtain ⟨d, hd1, hd2, hpd⟩ := q45 k1 hp1
  apply Nat.nth_lt_of_lt_count
  have e1 : Nat.count (fun k => w k = 0) (k1 + 1) = m + 1 := by
    rw [Nat.count_succ, hc1, if_pos hp1]
  have e2 : Nat.count (fun k => w k = 0) (k1 + d + 1) =
      Nat.count (fun k => w k = 0) (k1 + d) + 1 := by
    rw [Nat.count_succ, if_pos hpd]
  have e3 := Nat.count_monotone (fun k => w k = 0) (show k1 + 1 ≤ k1 + d by omega)
  have e4 := Nat.count_monotone (fun k => w k = 0) (show k1 + d + 1 ≤ k1 + 7 by omega)
  omega

lemma q50 (m : ℕ) : Nat.nth (fun k => w k = 0) m ≤ 0 + 6 * m := by
  induction m with
  | zero =>
    rw [Nat.nth_zero]
    exact Nat.sInf_le q47
  | succ m ih =>
    have hp1 := Nat.nth_mem_of_infinite q48 m
    have hc1 := Nat.count_nth_of_infinite q48 m
    have := q49 _ hp1 hc1
    omega

lemma q51 {n : ℕ} (hn : 1 ≤ n) :
    |3 * (a n : ℝ) - 9 * n| ≤ 9 * Real.logb 2 (8 * n + 8) + 63 := by
  set k := Nat.nth (fun k => w k = 0) (n - 1) with hk
  have hZ : q28 k = n - 1 := Nat.count_nth_of_infinite q48 (n - 1)
  have h1 := q32 k
  rw [hZ] at h1
  have ha : a n = k + 1 := rfl
  have hk2 : k ≤ 6 * n := by have := q50 (n - 1); omega
  have hlog : (Nat.log 2 (2 * k + 8) : ℝ) ≤ Real.logb 2 (8 * n + 8) + 1 := by
    calc (Nat.log 2 (2 * k + 8) : ℝ) ≤ Real.logb 2 ((2 * k + 8 : ℕ) : ℝ) :=
          Real.natLog_le_logb _ _
      _ ≤ Real.logb 2 (2 * (8 * n + 8)) := by
        apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
        have : (2 * k + 8 : ℕ) ≤ 2 * (8 * n + 8) := by omega
        exact_mod_cast this
      _ = Real.logb 2 (8 * n + 8) + 1 := by
        rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
        ring
  rw [abs_le] at h1
  have hn1 : ((n - 1 : ℕ) : ℤ) = n - 1 := by omega
  rw [hn1] at h1
  rw [abs_le, ha]
  push_cast
  have h1a : (9 * ((n : ℤ) - 1) - 3 * k : ℝ) ≥ -(9 * Nat.log 2 (2 * k + 8) + 45 : ℝ) := by
    exact_mod_cast h1.1
  have h1b : (9 * ((n : ℤ) - 1) - 3 * k : ℝ) ≤ (9 * Nat.log 2 (2 * k + 8) + 45 : ℝ) := by
    exact_mod_cast h1.2
  push_cast at h1a h1b
  constructor <;> linarith

/-- Kimberling's statements: the gaps and the limit. -/
theorem q52 : (∀ n : ℕ, 2 ≤ n → a n - a (n - 1) = 1 ∨ a n - a (n - 1) = 2 ∨ a n - a (n - 1) = 3 ∨ a n - a (n - 1) = 5 ∨ a n - a (n - 1) = 6) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 3) := by
  refine ⟨fun n hn => ?_, ?_⟩
  · classical
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    set p := fun k => w k = 0 with hpdef
    have hinf := q48
    set k1 := Nat.nth p m with hk1
    set k2 := Nat.nth p (m + 1) with hk2def
    have hp1 : p k1 := Nat.nth_mem_of_infinite hinf m
    have hc1 : Nat.count p k1 = m := Nat.count_nth_of_infinite hinf m
    have hlt : k1 < k2 := Nat.nth_strictMono hinf (by omega)
    have ha1 : a (m + 2 - 1) = k1 + 1 := by
      show Nat.nth p (m + 2 - 1 - 1) + 1 = k1 + 1
      rw [show m + 2 - 1 - 1 = m by omega]
    have ha2 : a (m + 2) = k2 + 1 := by
      show Nat.nth p (m + 2 - 1) + 1 = k2 + 1
      rw [show m + 2 - 1 = m + 1 by omega]
    have hk2lt : k2 < k1 + 7 := q49 k1 hp1 (m := m) hc1
    have hnext : ∀ j, k1 < j → j < k2 → w j ≠ 0 := by
      intro j hj1 hj2 hj
      have := Nat.count_strict_mono (p := p) hj hj2
      rw [Nat.count_nth_of_infinite hinf (m + 1)] at this
      have := Nat.count_strict_mono (p := p) hp1 hj1
      rw [hc1] at this
      omega
    rw [ha1, ha2]
    by_cases hnear : k2 ≤ k1 + 3
    · omega
    · have h1 : w (k1 + 1) ≠ 0 := hnext _ (by omega) (by omega)
      have h2 : w (k1 + 2) ≠ 0 := hnext _ (by omega) (by omega)
      have h3 : w (k1 + 3) ≠ 0 := hnext _ (by omega) (by omega)
      have h4 := q46 k1 hp1 ⟨h1, h2, h3⟩
      have hk2 : k2 ≠ k1 + 4 := by
        intro he
        have := Nat.nth_mem_of_infinite hinf (m + 1)
        rw [← hk2def, he] at this
        exact h4 this
      omega
  · have := q18 (f := a) (p := 9) (q := 3) (K := 9) (C := 63) (by norm_num)
      fun n hn => q51 hn
    rw [show ((9 : ℝ) / 3) = 3 by norm_num] at this
    exact this

end OMA.S_oeis_a286420

theorem OMA.solution : type_of% @OMA.S_oeis_a286420.main :=
  OMA.S_oeis_a286420.q52
