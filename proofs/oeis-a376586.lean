import OMAStatements.S_oeis_a376586

namespace OMA.P_oeis_a376586

open OMA.S_oeis_a376586

/-! ## Step 1: Arithmetic helpers for `f376586`, `q0`, and `q1` -/

private lemma q14 (q : ℕ) : f376586 (2 * q + 1) = q := by
  unfold f376586
  have h : (2 * q + 1) % 2 = 1 := by omega
  rw [if_pos h]
  omega

private lemma q44 (q : ℕ) : f376586 (2 * q) = 2 * q := by
  unfold f376586
  have h : (2 * q) % 2 ≠ 1 := by omega
  rw [if_neg h]

private def q0 (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, f376586 (i + 1)

private def q1 (m : ℕ) : ℤ :=
  (-1 : ℤ) ^ (m / 2)

private lemma q4 : q0 0 = 0 := by
  simp [q0]

private lemma q12 (m : ℕ) : q0 (m + 1) = q0 m + f376586 (m + 1) := by
  simp [q0, Finset.sum_range_succ]

private lemma q17 : q0 1 = 0 := by
  simp [q0, f376586]

private lemma q53 : q0 2 = 2 := by
  simp [q0, Finset.sum_range_succ, f376586]

private lemma S376586_mono : Monotone q0 := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step c _ ih =>
    rw [q12]
    omega

private lemma q54 {m : ℕ} (hm : 2 ≤ m) : 1 ≤ f376586 m := by
  unfold f376586
  split_ifs <;> omega

private lemma q22 {m : ℕ} (hm : 2 ≤ m) : m ≤ q0 m := by
  induction m, hm using Nat.le_induction with
  | base => simp [q53]
  | succ k hk ih =>
    rw [q12]
    have hf : 1 ≤ f376586 (k + 1) := q54 (by omega)
    omega

private lemma q18 {m : ℕ} (hm : 2 ≤ m) : 2 ≤ q0 m :=
  le_trans hm (q22 hm)

private lemma q13 (q : ℕ) :
    2 * (q0 (2 * q) + 2 * q + 1) = (q + 1) * (3 * q + 2) := by
  induction q with
  | zero => simp [q4]
  | succ q ih =>
    have h1 : 2 * (q + 1) = 2 * q + 2 := by omega
    rw [h1, q12, q12, q14]
    have h2 : 2 * q + 1 + 1 = 2 * (q + 1) := by omega
    rw [h2, q44]
    ring_nf at ih ⊢
    omega

private lemma q20 (q : ℕ) :
    2 * (q0 (2 * q + 1) + 2 * q + 2) = (q + 1) * (3 * q + 4) := by
  have he := q13 q
  rw [q12, q14]
  ring_nf at he ⊢
  omega

private lemma q46 (q : ℕ) :
    q0 (2 * q) + 2 * q + 1 = (q + 1) * (3 * (q + 1) - 1) / 2 := by
  have h := q13 q
  have hsub : 3 * (q + 1) - 1 = 3 * q + 2 := by omega
  rw [hsub]
  omega

private lemma q49 (q : ℕ) :
    q0 (2 * q + 1) + (2 * q + 1) + 1 = (q + 1) * (3 * (q + 1) + 1) / 2 := by
  have h := q20 q
  have hadd : 3 * (q + 1) + 1 = 3 * q + 4 := by omega
  rw [hadd]
  omega

/-! ## Step 2: Unfolding `P376586` to the master recurrence for `rowPoly376586` -/

private def q5 (r m : ℕ) : ℤ :=
  ∏ t ∈ Finset.range m, (-1 : ℤ) ^ (r + t)

private def q9 (r m : ℕ) : ℕ :=
  ∑ t ∈ Finset.range m, f376586 (r + t + 1)

private lemma q21 (r : ℕ) : q5 r 0 = 1 := by
  simp [q5]

private lemma q23 (r : ℕ) : q9 r 0 = 0 := by
  simp [q9]

private lemma q26 (r m : ℕ) :
    (-1 : ℤ) ^ r * q5 (r + 1) m = q5 r (m + 1) := by
  unfold q5
  rw [Finset.prod_range_succ']
  simp only [add_zero, mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro t _
  have h : r + 1 + t = r + (t + 1) := by omega
  rw [h]

private lemma q28 (r m : ℕ) :
    f376586 (r + 1) + q9 (r + 1) m = q9 r (m + 1) := by
  unfold q9
  rw [Finset.sum_range_succ', add_zero, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  have h : r + 1 + t + 1 = r + (t + 1) + 1 := by omega
  rw [h]

private lemma q24 (m : ℕ) :
    q5 0 m = q1 m := by
  unfold q5 q1
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, zero_add, ← pow_add]
    have hpar : (m / 2 + m) % 2 = ((m + 1) / 2) % 2 := by
      rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · have h1 : (q + q) / 2 = q := by omega
        have h2 : (q + q + 1) / 2 = q := by omega
        rw [h1, h2]; omega
      · have h1 : (2 * q + 1) / 2 = q := by omega
        have h2 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
        rw [h1, h2]; omega
    rcases Nat.even_or_odd (m / 2 + m) with ⟨a, ha⟩ | ⟨a, ha⟩
    · have hb : Even ((m + 1) / 2) := by
        rw [Nat.even_iff]; omega
      rw [Even.neg_one_pow ⟨a, ha⟩, Even.neg_one_pow hb]
    · have hb : Odd ((m + 1) / 2) := by
        rw [Nat.odd_iff]; omega
      rw [Odd.neg_one_pow ⟨a, ha⟩, Odd.neg_one_pow hb]

private lemma q33 (m : ℕ) :
    q9 0 m = q0 m := by
  unfold q9 q0
  apply Finset.sum_congr rfl
  intro t _
  simp

private lemma q51 (n : ℕ) : P376586 n 0 = 1 := by
  rw [P376586]

private lemma q52 {n k : ℕ} (hk : k + 1 ≤ n) :
    P376586 n (k + 1) =
      ((-1 : ℤ) ^ (n - (k + 1))) • (Polynomial.X ^ f376586 (n - k) * P376586 n k) +
        rowPoly376586 (k + 1) := by
  rw [P376586]
  simp [hk, rowPoly376586]

private lemma q47 (n k : ℕ) (hk : k ≤ n) :
    P376586 n k =
      ∑ m ∈ Finset.range (k + 1),
        (q5 (n - k) m) • (Polynomial.X ^ q9 (n - k) m * rowPoly376586 (k - m)) := by
  induction k with
  | zero =>
    simp [q51, q21, q23, rowPoly376586]
  | succ k ih =>
    have hk' : k ≤ n := by omega
    rw [q52 hk, ih hk']
    rw [Finset.mul_sum, Finset.smul_sum]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, q21, q23, pow_zero, one_mul, one_smul]
    refine congrArg (· + rowPoly376586 (k + 1)) (Finset.sum_congr rfl fun m _ => ?_)
    have hnk : n - k = n - (k + 1) + 1 := by omega
    have hkm : k + 1 - (m + 1) = k - m := by omega
    rw [hkm, mul_smul_comm, smul_smul, hnk, q26, ← mul_assoc, ← pow_add,
      q28]

private lemma q36 (n : ℕ) :
    rowPoly376586 (n + 1) =
      ∑ m ∈ Finset.range (n + 1),
        (q1 m) • (Polynomial.X ^ q0 m * rowPoly376586 (n - m)) := by
  change P376586 n n = _
  rw [q47 n n le_rfl]
  apply Finset.sum_congr rfl
  intro m _
  rw [Nat.sub_self, q24, q33]

private lemma q7 (k : ℕ) : T376586 0 k = if k = 0 then 1 else 0 := by
  simp [T376586, rowPoly376586, Polynomial.coeff_one, eq_comm]

private lemma q8 (n k : ℕ) :
    T376586 (n + 1) k =
      ∑ m ∈ Finset.range (n + 1),
        if q0 m ≤ k then q1 m * T376586 (n - m) (k - q0 m) else 0 := by
  unfold T376586
  rw [q36, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro m _
  rw [Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_X_pow_mul']
  split_ifs <;> ring

/-! ## Step 3: Conjectures 2 & 3 (`T(n, 0) = F(n+1)` and `T(n, 1) = 0`) -/

private lemma q40 (n : ℕ) : T376586 n 0 = (Nat.fib (n + 1) : ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [q7]
    | 1 =>
      rw [q8]
      simp [q4, q1, q7]
    | n + 2 =>
      rw [q8]
      have h0 : q0 0 ≤ 0 := by simp [q4]
      have h1 : q0 1 ≤ 0 := by simp [q17]
      have hsum :
          ∑ m ∈ Finset.range (n + 2),
            (if q0 m ≤ 0 then q1 m * T376586 (n + 1 - m) (0 - q0 m) else 0) =
          q1 0 * T376586 (n + 1) 0 + q1 1 * T376586 n 0 := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hrest :
            ∑ x ∈ Finset.range n,
              (if q0 (x + 1 + 1) ≤ 0 then
                q1 (x + 1 + 1) * T376586 (n + 1 - (x + 1 + 1)) (0 - q0 (x + 1 + 1))
              else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro x _
          have hge : 2 ≤ q0 (x + 1 + 1) := q18 (by omega)
          split_ifs with hle
          · omega
          · rfl
        rw [hrest, zero_add, if_pos h1, if_pos h0]
        simp [q4, q17, add_comm]
      rw [hsum]
      simp only [q1, Nat.zero_div, pow_zero, one_mul, show (1 : ℕ) / 2 = 0 by omega]
      rw [ih (n + 1) (by omega), ih n (by omega)]
      have hfib : Nat.fib (n + 2 + 1) = Nat.fib (n + 1) + Nat.fib (n + 1 + 1) := by
        rw [show n + 2 + 1 = (n + 1) + 2 by omega, Nat.fib_add_two]
      rw [hfib]
      push_cast
      ring

private lemma q45 (n : ℕ) : T376586 n 1 = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [q7]
    | 1 =>
      rw [q8]
      simp [q4, q1, q7]
    | n + 2 =>
      rw [q8]
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hrest :
          ∑ x ∈ Finset.range n,
            (if q0 (x + 1 + 1) ≤ 1 then
              q1 (x + 1 + 1) * T376586 (n + 1 - (x + 1 + 1)) (1 - q0 (x + 1 + 1))
            else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        have hge : 2 ≤ q0 (x + 1 + 1) := q18 (by omega)
        split_ifs with hle
        · omega
        · rfl
      rw [hrest, zero_add]
      simp only [zero_add, q4, q17, show (0 : ℕ) ≤ 1 by omega, ↓reduceIte,
        Nat.sub_zero, show n + 1 - 1 = n by omega]
      rw [ih (n + 1) (by omega), ih n (by omega)]
      ring

/-! ## Step 4: Conjectures 4 & 5 (Column generating functions and `A084610` recurrences) -/

private lemma q38 (k : ℕ) :
    (((1 - Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ) : PowerSeries ℤ) * colGF376586 k) =
      (if k = 0 then (1 : PowerSeries ℤ) else 0) +
      ∑ m ∈ Finset.Ico 2 (k + 2),
        if q0 m ≤ k then
          (q1 m) • (PowerSeries.X ^ (m + 1) * colGF376586 (k - q0 m))
        else 0 := by
  ext n
  have hcast :
      ((1 - Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ) : PowerSeries ℤ) =
        1 - PowerSeries.X - PowerSeries.X ^ 2 := by
    simp
  rw [hcast, sub_mul, sub_mul, one_mul, map_sub, map_sub, map_add, map_sum]
  have hX1 : PowerSeries.coeff n (PowerSeries.X * colGF376586 k) =
      if 1 ≤ n then T376586 (n - 1) k else 0 := by
    cases n with
    | zero => simp
    | succ n => simp [PowerSeries.coeff_succ_X_mul, colGF376586]
  have hX2 : PowerSeries.coeff n (PowerSeries.X ^ 2 * colGF376586 k) =
      if 2 ≤ n then T376586 (n - 2) k else 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs <;> simp [colGF376586]
  have hself : PowerSeries.coeff n (colGF376586 k) = T376586 n k := by
    simp [colGF376586]
  rw [hself, hX1, hX2]
  have hsum :
      ∑ m ∈ Finset.Ico 2 (k + 2),
        PowerSeries.coeff n
          (if q0 m ≤ k then
            (q1 m) • (PowerSeries.X ^ (m + 1) * colGF376586 (k - q0 m))
          else 0) =
      ∑ m ∈ Finset.Ico 2 (k + 2),
        if m + 1 ≤ n ∧ q0 m ≤ k then
          q1 m * T376586 (n - (m + 1)) (k - q0 m)
        else 0 := by
    apply Finset.sum_congr rfl
    intro m _
    split_ifs with h1 h2 h3
    · rw [map_smul, smul_eq_mul, PowerSeries.coeff_X_pow_mul']
      simp [h2.1, colGF376586]
    · rw [map_smul, smul_eq_mul, PowerSeries.coeff_X_pow_mul']
      have hnot : ¬ m + 1 ≤ n := fun hle => h2 ⟨hle, h1⟩
      simp [hnot]
    · exfalso; exact h1 h3.2
    · simp
  rw [hsum]
  match n with
  | 0 =>
    simp only [q7, show ¬ (1 ≤ 0) by omega, show ¬ (2 ≤ 0) by omega, ↓reduceIte,
      sub_zero]
    have hrz :
        ∑ m ∈ Finset.Ico 2 (k + 2),
          (if m + 1 ≤ 0 ∧ q0 m ≤ k then
            q1 m * T376586 (0 - (m + 1)) (k - q0 m)
          else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro m _
      simp
    rw [hrz, add_zero]
    split_ifs <;> simp
  | 1 =>
    have hT1 : T376586 1 k = T376586 0 k := by
      rw [q8]
      simp [q4, q1]
    rw [hT1]
    simp only [show (1 : ℕ) ≤ 1 by omega, show ¬ (2 ≤ 1) by omega, ↓reduceIte,
      Nat.sub_self, sub_zero, sub_self]
    have hrz :
        ∑ m ∈ Finset.Ico 2 (k + 2),
          (if m + 1 ≤ 1 ∧ q0 m ≤ k then
            q1 m * T376586 (1 - (m + 1)) (k - q0 m)
          else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      have hm2 : 2 ≤ m := (Finset.mem_Ico.mp hm).1
      have hnot : ¬ (m + 1 ≤ 1 ∧ q0 m ≤ k) := by omega
      rw [if_neg hnot]
    rw [hrz, add_zero]
    split_ifs <;> simp
  | n + 2 =>
    rw [q8]
    simp only [show 1 ≤ n + 2 by omega, show 2 ≤ n + 2 by omega, ↓reduceIte,
      show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega]
    have hconst : PowerSeries.coeff (n + 2) (if k = 0 then (1 : PowerSeries ℤ) else 0) = 0 := by
      split_ifs <;> simp
    rw [hconst, zero_add]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hs0 : q1 0 = 1 := by simp [q1]
    have hs1 : q1 1 = 1 := by simp [q1]
    simp only [zero_add, q4, q17, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
      show n + 1 - 1 = n by omega, hs0, hs1, one_mul]
    have hcancel :
        (∑ x ∈ Finset.range n,
          if q0 (x + 1 + 1) ≤ k then
            q1 (x + 1 + 1) * T376586 (n + 1 - (x + 1 + 1)) (k - q0 (x + 1 + 1))
          else 0) + T376586 n k + T376586 (n + 1) k - T376586 (n + 1) k - T376586 n k =
        ∑ x ∈ Finset.range n,
          if q0 (x + 1 + 1) ≤ k then
            q1 (x + 1 + 1) * T376586 (n + 1 - (x + 1 + 1)) (k - q0 (x + 1 + 1))
          else 0 := by
      ring
    rw [hcancel]
    have hshift :
        (∑ x ∈ Finset.range n,
          if q0 (x + 1 + 1) ≤ k then
            q1 (x + 1 + 1) * T376586 (n + 1 - (x + 1 + 1)) (k - q0 (x + 1 + 1))
          else 0) =
        ∑ m ∈ Finset.Ico 2 (n + 2),
          if q0 m ≤ k then
            q1 m * T376586 (n + 2 - (m + 1)) (k - q0 m)
          else 0 := by
      have hico := Finset.sum_Ico_add'
        (fun m => if q0 m ≤ k then q1 m * T376586 (n + 2 - (m + 1)) (k - q0 m) else 0)
        0 n 2
      rw [zero_add, Nat.Ico_zero_eq_range] at hico
      rw [← hico]
      apply Finset.sum_congr rfl
      intro x _
      have h1 : x + 1 + 1 = x + 2 := by omega
      have h2 : n + 1 - (x + 2) = n + 2 - (x + 2 + 1) := by omega
      rw [h1, h2]
    rw [hshift]
    let g : ℕ → ℤ := fun m =>
      if m + 1 ≤ n + 2 ∧ q0 m ≤ k then
        q1 m * T376586 (n + 2 - (m + 1)) (k - q0 m)
      else 0
    have hlhs :
        (∑ m ∈ Finset.Ico 2 (n + 2),
          if q0 m ≤ k then
            q1 m * T376586 (n + 2 - (m + 1)) (k - q0 m)
          else 0) = ∑ m ∈ Finset.Ico 2 (n + 2), g m := by
      apply Finset.sum_congr rfl
      intro m hm
      have hmn : m + 1 ≤ n + 2 := by
        have := (Finset.mem_Ico.mp hm).2; omega
      dsimp only [g]
      by_cases hS : q0 m ≤ k
      · rw [if_pos hS, if_pos ⟨hmn, hS⟩]
      · rw [if_neg hS, if_neg (fun h => hS h.2)]
    rw [hlhs]
    have hbig1 : ∑ m ∈ Finset.Ico 2 (n + 2), g m = ∑ m ∈ Finset.Ico 2 (max (n + 2) (k + 2)), g m := by
      apply Finset.sum_subset (Finset.Ico_subset_Ico_right (le_max_left _ _))
      intro m hm hnot
      have hlt : ¬ m + 1 ≤ n + 2 := by
        simp only [Finset.mem_Ico, not_and, not_lt] at hnot
        have hm2 : 2 ≤ m := (Finset.mem_Ico.mp hm).1
        have := hnot hm2; omega
      dsimp only [g]
      rw [if_neg (fun h => hlt h.1)]
    have hbig2 : ∑ m ∈ Finset.Ico 2 (k + 2), g m = ∑ m ∈ Finset.Ico 2 (max (n + 2) (k + 2)), g m := by
      apply Finset.sum_subset (Finset.Ico_subset_Ico_right (le_max_right _ _))
      intro m hm hnot
      have hm2 : 2 ≤ m := (Finset.mem_Ico.mp hm).1
      have hmk : k + 2 ≤ m := by
        simp only [Finset.mem_Ico, not_and, not_lt] at hnot
        exact hnot hm2
      have hS : k < q0 m := lt_of_lt_of_le (by omega) (q22 hm2)
      have hnotS : ¬ q0 m ≤ k := by omega
      dsimp only [g]
      rw [if_neg (fun h => hnotS h.2)]
    rw [hbig1, ← hbig2]

private lemma q19 (k : ℕ) :
    ∃ Q : Polynomial ℤ,
      (((1 - Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ) ^ (k / 2 + 1) : Polynomial ℤ) :
        PowerSeries ℤ) * colGF376586 k = (Q : PowerSeries ℤ) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let F : Polynomial ℤ := 1 - Polynomial.X - Polynomial.X ^ 2
    have hstep :
        (F : PowerSeries ℤ) ^ (k / 2 + 1) * colGF376586 k =
          (F : PowerSeries ℤ) ^ (k / 2) *
            ((if k = 0 then (1 : PowerSeries ℤ) else 0) +
              ∑ m ∈ Finset.Ico 2 (k + 2),
                if q0 m ≤ k then
                  (q1 m) • (PowerSeries.X ^ (m + 1) * colGF376586 (k - q0 m))
                else 0) := by
      rw [pow_succ, mul_assoc, q38]
    have hterm :
        ∀ m ∈ Finset.Ico 2 (k + 2),
          ∃ Qm : Polynomial ℤ,
            (F : PowerSeries ℤ) ^ (k / 2) *
              (if q0 m ≤ k then
                (q1 m) • (PowerSeries.X ^ (m + 1) * colGF376586 (k - q0 m))
              else 0) = (Qm : PowerSeries ℤ) := by
      intro m hm
      by_cases hle : q0 m ≤ k
      · have hm2 : 2 ≤ m := (Finset.mem_Ico.mp hm).1
        have hS2 : 2 ≤ q0 m := q18 hm2
        have hlt : k - q0 m < k := by omega
        obtain ⟨Q', hQ'⟩ := ih (k - q0 m) hlt
        have hexp : (k - q0 m) / 2 + 1 ≤ k / 2 := by omega
        let d := k / 2 - ((k - q0 m) / 2 + 1)
        refine ⟨(q1 m) • (Polynomial.X ^ (m + 1) * F ^ d * Q'), ?_⟩
        rw [if_pos hle]
        have hpow : (F : PowerSeries ℤ) ^ (k / 2) =
            (F : PowerSeries ℤ) ^ d * (F : PowerSeries ℤ) ^ ((k - q0 m) / 2 + 1) := by
          rw [← pow_add, show d + ((k - q0 m) / 2 + 1) = k / 2 by omega]
        rw [Polynomial.coe_pow] at hQ'
        rw [hpow]
        push_cast
        rw [mul_smul_comm]
        congr 1
        calc
          (F : PowerSeries ℤ) ^ d * (F : PowerSeries ℤ) ^ ((k - q0 m) / 2 + 1) *
              (PowerSeries.X ^ (m + 1) * colGF376586 (k - q0 m))
              = PowerSeries.X ^ (m + 1) * (F : PowerSeries ℤ) ^ d *
                  ((F : PowerSeries ℤ) ^ ((k - q0 m) / 2 + 1) *
                    colGF376586 (k - q0 m)) := by ring
          _ = PowerSeries.X ^ (m + 1) * (F : PowerSeries ℤ) ^ d * (Q' : PowerSeries ℤ) := by
                rw [hQ']
      · refine ⟨0, ?_⟩
        simp [hle]
    choose Qm hQm using hterm
    refine ⟨(if k = 0 then F ^ (k / 2) else 0) + ∑ m ∈ (Finset.Ico 2 (k + 2)).attach, Qm m.1 m.2, ?_⟩
    rw [Polynomial.coe_pow]
    rw [hstep, mul_add, Finset.mul_sum]
    push_cast
    congr 1
    · split_ifs <;> simp
    · rw [← Finset.sum_attach (Finset.Ico 2 (k + 2)) (fun m =>
          (F : PowerSeries ℤ) ^ (k / 2) *
            if q0 m ≤ k then
              q1 m • (PowerSeries.X ^ (m + 1) * colGF376586 (k - q0 m))
            else 0)]
      have hcoe_sum :
          ((∑ m ∈ (Finset.Ico 2 (k + 2)).attach, Qm m.1 m.2 : Polynomial ℤ) : PowerSeries ℤ) =
          ∑ m ∈ (Finset.Ico 2 (k + 2)).attach, (Qm m.1 m.2 : PowerSeries ℤ) := by
        induction (Finset.Ico 2 (k + 2)).attach using Finset.induction_on with
        | empty => simp
        | @insert a s ha ihs =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coe_add, ihs]
      rw [hcoe_sum]
      apply Finset.sum_congr rfl
      intro m _
      exact hQm m.1 m.2

private lemma q29 (m j : ℕ) (hj : j ≤ 2 * m) :
    ((1 - Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ) ^ m).coeff (2 * m - j) =
      (-1 : ℤ) ^ m * A084610 m j := by
  unfold A084610
  induction m generalizing j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0
    simp
  | succ m ih =>
    have hdeg_le : ∀ n r, 2 * n < r →
        ((1 - Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ) ^ n).coeff r = 0 := by
      intro n r hr
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have h1 : (1 - Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ).natDegree ≤ 2 := by
        compute_degree!
      calc
        ((1 - Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ) ^ n).natDegree
            ≤ n * (1 - Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ).natDegree :=
              Polynomial.natDegree_pow_le
        _ ≤ n * 2 := Nat.mul_le_mul_left n h1
        _ < r := by omega
    have hdeg_le2 : ∀ n r, 2 * n < r →
        ((1 + Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ) ^ n).coeff r = 0 := by
      intro n r hr
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have h1 : (1 + Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ).natDegree ≤ 2 := by
        compute_degree!
      calc
        ((1 + Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ) ^ n).natDegree
            ≤ n * (1 + Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ).natDegree :=
              Polynomial.natDegree_pow_le
        _ ≤ n * 2 := Nat.mul_le_mul_left n h1
        _ < r := by omega
    set P : Polynomial ℤ := (1 - Polynomial.X - Polynomial.X ^ 2) ^ m
    set Q : Polynomial ℤ := (1 + Polynomial.X - Polynomial.X ^ 2) ^ m
    have hL :
        (P * (1 - Polynomial.X - Polynomial.X ^ 2)).coeff (2 * (m + 1) - j) =
          P.coeff (2 * (m + 1) - j) -
          (if 1 ≤ 2 * (m + 1) - j then P.coeff (2 * (m + 1) - j - 1) else 0) -
          (if 2 ≤ 2 * (m + 1) - j then P.coeff (2 * (m + 1) - j - 2) else 0) := by
      have hX1 : (P * Polynomial.X).coeff (2 * (m + 1) - j) =
          if 1 ≤ 2 * (m + 1) - j then P.coeff (2 * (m + 1) - j - 1) else 0 := by
        simpa [pow_one] using Polynomial.coeff_mul_X_pow' P 1 (2 * (m + 1) - j)
      rw [mul_sub, mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_sub, hX1,
        Polynomial.coeff_mul_X_pow']
    have hR :
        (Q * (1 + Polynomial.X - Polynomial.X ^ 2)).coeff j =
          Q.coeff j +
          (if 1 ≤ j then Q.coeff (j - 1) else 0) -
          (if 2 ≤ j then Q.coeff (j - 2) else 0) := by
      have hX1 : (Q * Polynomial.X).coeff j = if 1 ≤ j then Q.coeff (j - 1) else 0 := by
        simpa [pow_one] using Polynomial.coeff_mul_X_pow' Q 1 j
      rw [mul_sub, mul_add, mul_one, Polynomial.coeff_sub, Polynomial.coeff_add, hX1,
        Polynomial.coeff_mul_X_pow']
    rw [pow_succ (1 - Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ),
      pow_succ (-1 : ℤ),
      pow_succ (1 + Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ)]
    change (P * (1 - Polynomial.X - Polynomial.X ^ 2)).coeff (2 * (m + 1) - j) =
      (-1 : ℤ) ^ m * (-1 : ℤ) * (Q * (1 + Polynomial.X - Polynomial.X ^ 2)).coeff j
    rw [hL, hR]
    have hp0 : P.coeff (2 * (m + 1) - j) =
        if 2 ≤ j then (-1 : ℤ) ^ m * Q.coeff (j - 2) else 0 := by
      by_cases h2 : 2 ≤ j
      · rw [if_pos h2, show 2 * (m + 1) - j = 2 * m - (j - 2) by omega]
        exact ih (j - 2) (by omega)
      · rw [if_neg h2]
        exact hdeg_le m _ (by omega)
    have hp1 : (if 1 ≤ 2 * (m + 1) - j then P.coeff (2 * (m + 1) - j - 1) else 0) =
        if 1 ≤ j then (-1 : ℤ) ^ m * Q.coeff (j - 1) else 0 := by
      by_cases h1 : 1 ≤ j
      · by_cases h1' : 1 ≤ 2 * (m + 1) - j
        · rw [if_pos h1', if_pos h1, show 2 * (m + 1) - j - 1 = 2 * m - (j - 1) by omega]
          exact ih (j - 1) (by omega)
        · rw [if_neg h1', if_pos h1]
          have hgt : 2 * m < j - 1 := by omega
          rw [hdeg_le2 m (j - 1) hgt, mul_zero]
      · rw [if_neg h1]
        have h1' : 1 ≤ 2 * (m + 1) - j := by omega
        rw [if_pos h1']
        exact hdeg_le m _ (by omega)
    have hp2 : (if 2 ≤ 2 * (m + 1) - j then P.coeff (2 * (m + 1) - j - 2) else 0) =
        (-1 : ℤ) ^ m * Q.coeff j := by
      by_cases h2' : 2 ≤ 2 * (m + 1) - j
      · rw [if_pos h2', show 2 * (m + 1) - j - 2 = 2 * m - j by omega]
        exact ih j (by omega)
      · rw [if_neg h2']
        have hgt : 2 * m < j := by omega
        rw [hdeg_le2 m j hgt, mul_zero]
    rw [hp0, hp1, hp2]
    split_ifs <;> ring

private lemma q37 :
    ∃ b : ℕ → ℕ, ∀ k n : ℕ, b k ≤ n →
      ∑ j ∈ Finset.range (2 * (k / 2 + 1) + 1),
        A084610 (k / 2 + 1) j * T376586 (n + j) k = 0 := by
  choose Q hQ using q19
  refine ⟨fun k => (Q k).natDegree + 1, ?_⟩
  intro k n hn
  set m := k / 2 + 1
  have hcoeff :
      PowerSeries.coeff (n + 2 * m)
        ((((1 - Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ) ^ m : Polynomial ℤ) :
          PowerSeries ℤ) * colGF376586 k) = 0 := by
    rw [hQ k, Polynomial.coeff_coe]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    dsimp only at hn
    omega
  rw [PowerSeries.coeff_mul] at hcoeff
  have hdeg : ((1 - Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ) ^ m).natDegree ≤ 2 * m := by
    have h1 : (1 - Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ).natDegree ≤ 2 := by
      compute_degree!
    calc
      ((1 - Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ) ^ m).natDegree
          ≤ m * (1 - Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ).natDegree :=
            Polynomial.natDegree_pow_le
      _ ≤ m * 2 := Nat.mul_le_mul_left m h1
      _ = 2 * m := by ring
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i r =>
      PowerSeries.coeff i
        ((((1 - Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ) ^ m : Polynomial ℤ) :
          PowerSeries ℤ)) *
        PowerSeries.coeff r (colGF376586 k))] at hcoeff
  have htrunc :
      (∑ i ∈ Finset.range (n + 2 * m + 1),
        PowerSeries.coeff i
          ((((1 - Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ) ^ m : Polynomial ℤ) :
            PowerSeries ℤ)) *
          PowerSeries.coeff (n + 2 * m - i) (colGF376586 k)) =
      ∑ i ∈ Finset.range (2 * m + 1),
        ((1 - Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ) ^ m).coeff i *
          T376586 (n + 2 * m - i) k := by
    have hsimp :
        (∑ i ∈ Finset.range (n + 2 * m + 1),
          PowerSeries.coeff i
            ((((1 - Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ) ^ m : Polynomial ℤ) :
              PowerSeries ℤ)) *
            PowerSeries.coeff (n + 2 * m - i) (colGF376586 k)) =
        ∑ i ∈ Finset.range (n + 2 * m + 1),
          ((1 - Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ) ^ m).coeff i *
            T376586 (n + 2 * m - i) k := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Polynomial.coeff_coe]
      simp [colGF376586]
    rw [hsimp]
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i _ hnot
    have hgt : ((1 - Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ) ^ m).natDegree < i := by
      simp only [Finset.mem_range, not_lt] at hnot
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
  rw [htrunc] at hcoeff
  have hrev :
      (∑ i ∈ Finset.range (2 * m + 1),
        ((1 - Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ) ^ m).coeff i *
          T376586 (n + 2 * m - i) k) =
      ∑ j ∈ Finset.range (2 * m + 1),
        ((1 - Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ) ^ m).coeff (2 * m - j) *
          T376586 (n + j) k := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro j hj
    have hjle : j ≤ 2 * m := by
      simp only [Finset.mem_range] at hj; omega
    have hsub1 : 2 * m + 1 - 1 - j = 2 * m - j := by omega
    have hsub2 : n + 2 * m - (2 * m - j) = n + j := by omega
    rw [hsub1, hsub2]
  rw [hrev] at hcoeff
  have hfactor :
      (∑ j ∈ Finset.range (2 * m + 1),
        ((1 - Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ) ^ m).coeff (2 * m - j) *
          T376586 (n + j) k) =
      (-1 : ℤ) ^ m *
        ∑ j ∈ Finset.range (2 * m + 1), A084610 m j * T376586 (n + j) k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjle : j ≤ 2 * m := by
      simp only [Finset.mem_range] at hj; omega
    rw [q29 m j hjle, mul_assoc]
  rw [hfactor] at hcoeff
  have hne : (-1 : ℤ) ^ m ≠ 0 := by positivity
  exact (mul_eq_zero.mp hcoeff).resolve_left hne

/-! ## Step 5: Conjecture 1 (Antidiagonal sums equal `A000041(n)`) via Euler's Pentagonal Number Theorem -/

private noncomputable def q2 : PowerSeries ℤ :=
  PowerSeries.mk fun n =>
    if n = 0 then 1
    else -(∑ m ∈ Finset.range n, if q0 m + m + 1 = n then q1 m else 0)

private noncomputable def q6 : PowerSeries ℤ :=
  PowerSeries.mk fun n => ∑ k ∈ Finset.range (n + 1), T376586 (n - k) k

private lemma q39 (n : ℕ) (hn : 1 ≤ n) :
    PowerSeries.coeff n q6 =
      ∑ m ∈ Finset.range n,
        if q0 m + m + 1 ≤ n then
          q1 m * PowerSeries.coeff (n - (q0 m + m + 1)) q6
        else 0 := by
  simp only [q6, PowerSeries.coeff_mk]
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ]
  have hzero : T376586 (r + 1 - (r + 1)) (r + 1) = 0 := by
    rw [Nat.sub_self, q7]
    simp
  rw [hzero, add_zero]
  have hrewrite :
      (∑ k ∈ Finset.range (r + 1), T376586 (r + 1 - k) k) =
      ∑ j ∈ Finset.range (r + 1), T376586 (j + 1) (r - j) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro j hj
    have hjle : j ≤ r := by simp only [Finset.mem_range] at hj; omega
    have h1 : r + 1 - 1 - j = r - j := by omega
    have h2 : r + 1 - (r - j) = j + 1 := by omega
    rw [h1, h2]
  rw [hrewrite]
  have hexp :
      (∑ j ∈ Finset.range (r + 1), T376586 (j + 1) (r - j)) =
      ∑ j ∈ Finset.range (r + 1), ∑ m ∈ Finset.range (r + 1),
        if m ≤ j ∧ q0 m ≤ r - j then
          q1 m * T376586 (j - m) (r - j - q0 m)
        else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjle : j ≤ r := by simp only [Finset.mem_range] at hj; omega
    rw [q8]
    have hsub :
        (∑ m ∈ Finset.range (j + 1),
          if q0 m ≤ r - j then
            q1 m * T376586 (j - m) (r - j - q0 m)
          else 0) =
        ∑ m ∈ Finset.range (j + 1),
          if m ≤ j ∧ q0 m ≤ r - j then
            q1 m * T376586 (j - m) (r - j - q0 m)
          else 0 := by
      apply Finset.sum_congr rfl
      intro m hm
      have hmj : m ≤ j := by simp only [Finset.mem_range] at hm; omega
      simp [hmj]
    rw [hsub]
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro m _ hnot
    have hmj : ¬ m ≤ j := by simp only [Finset.mem_range] at hnot; omega
    simp [hmj]
  rw [hexp, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases hle : q0 m + m + 1 ≤ r + 1
  · rw [if_pos hle, Finset.mul_sum]
    set N := r + 1 - (q0 m + m + 1)
    have hN : N = r - m - q0 m := by omega
    -- Bijection between j ∈ [m, r - S(m)] and k = r - j - S(m) ∈ [0, N]
    have hfilter :
        (∑ j ∈ Finset.range (r + 1),
          if m ≤ j ∧ q0 m ≤ r - j then
            q1 m * T376586 (j - m) (r - j - q0 m)
          else 0) =
        ∑ j ∈ Finset.Ico m (r - q0 m + 1),
          q1 m * T376586 (j - m) (r - j - q0 m) := by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      · ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
      · intro j _; rfl
    rw [hfilter]
    have hico_eq : Finset.Ico m (r - q0 m + 1) = Finset.Ico (0 + m) ((N + 1) + m) := by
      congr 1 <;> omega
    rw [hico_eq, ← Finset.sum_Ico_add']
    rw [Nat.Ico_zero_eq_range, ← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro k hk
    have hkle : k ≤ N := by simp only [Finset.mem_range] at hk; omega
    have h1 : N + 1 - 1 - k = N - k := by omega
    have h2 : (N - k) + m - m = N - k := by omega
    have h3 : r - ((N - k) + m) - q0 m = k := by omega
    rw [h1, h2, h3]
  · rw [if_neg hle]
    apply Finset.sum_eq_zero
    intro j hj
    have hjr : j ≤ r := by simp only [Finset.mem_range] at hj; omega
    have hnot : ¬ (m ≤ j ∧ q0 m ≤ r - j) := by omega
    rw [if_neg hnot]

private lemma q30 : q2 * q6 = 1 := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i q2 * PowerSeries.coeff j q6)]
  match n with
  | 0 =>
    simp [q2, q6, q7]
  | n + 1 =>
    rw [Finset.sum_range_succ']
    simp only [PowerSeries.coeff_one, show n + 1 ≠ 0 by omega, ↓reduceIte, Nat.sub_zero]
    have hp0 : PowerSeries.coeff 0 q2 = 1 := by simp [q2]
    rw [hp0, one_mul]
    have hneg :
        (∑ i ∈ Finset.range (n + 1),
          PowerSeries.coeff (i + 1) q2 * PowerSeries.coeff (n + 1 - (i + 1)) q6) =
        -(∑ m ∈ Finset.range (n + 1),
          if q0 m + m + 1 ≤ n + 1 then
            q1 m * PowerSeries.coeff (n + 1 - (q0 m + m + 1)) q6
          else 0) := by
      have hterm :
          ∀ i ∈ Finset.range (n + 1),
            PowerSeries.coeff (i + 1) q2 * PowerSeries.coeff (n + 1 - (i + 1)) q6 =
            -(∑ m ∈ Finset.range (n + 1),
              if q0 m + m + 1 = i + 1 then
                q1 m * PowerSeries.coeff (n + 1 - (i + 1)) q6
              else 0) := by
        intro i hi
        have hile : i + 1 ≤ n + 1 := by simp only [Finset.mem_range] at hi; omega
        simp only [q2, PowerSeries.coeff_mk, show i + 1 ≠ 0 by omega, ↓reduceIte,
          neg_mul, Finset.sum_mul]
        congr 1
        have hsub :
            (∑ m ∈ Finset.range (i + 1),
              (if q0 m + m + 1 = i + 1 then q1 m else 0) *
                PowerSeries.coeff (n + 1 - (i + 1)) q6) =
            ∑ m ∈ Finset.range (n + 1),
              (if q0 m + m + 1 = i + 1 then q1 m else 0) *
                PowerSeries.coeff (n + 1 - (i + 1)) q6 := by
          apply Finset.sum_subset (Finset.range_mono hile)
          intro m _ hnot
          have hmge : i + 1 ≤ m := by simp only [Finset.mem_range, not_lt] at hnot; omega
          have hne : q0 m + m + 1 ≠ i + 1 := by omega
          rw [if_neg hne, zero_mul]
        rw [hsub]
        apply Finset.sum_congr rfl
        intro m _
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro m _
      by_cases hle : q0 m + m + 1 ≤ n + 1
      · rw [if_pos hle]
        have hmem : q0 m + m ∈ Finset.range (n + 1) := by
          simp only [Finset.mem_range]; omega
        rw [Finset.sum_eq_single (q0 m + m)]
        · simp
        · intro i _ hne
          have hne' : q0 m + m + 1 ≠ i + 1 := by omega
          rw [if_neg hne']
        · intro hnot; exact absurd hmem hnot
      · rw [if_neg hle]
        apply Finset.sum_eq_zero
        intro i hi
        have hile : i + 1 ≤ n + 1 := by simp only [Finset.mem_range] at hi; omega
        have hne : q0 m + m + 1 ≠ i + 1 := by omega
        rw [if_neg hne]
    rw [hneg, q39 (n + 1) (by omega)]
    ring

/-! ### Euler's Pentagonal Number Theorem via 5-line `H_m` telescoping -/

private noncomputable def q3 (N : ℕ) : PowerSeries ℤ :=
  ∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (j + 1))

private noncomputable def q11 (m N : ℕ) : PowerSeries ℤ :=
  ∑ k ∈ Finset.range N,
    PowerSeries.X ^ (m * (k + 1)) * ∏ j ∈ Finset.range k, (1 - PowerSeries.X ^ (m + j))

private lemma q35 (N : ℕ) :
    1 - q11 1 N = q3 N := by
  induction N with
  | zero => simp [q11, q3]
  | succ N ih =>
    unfold q11 at ih ⊢
    rw [Finset.sum_range_succ]
    have hprod :
        ∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (1 + j)) = q3 N := by
      unfold q3
      apply Finset.prod_congr rfl
      intro j _
      rw [add_comm]
    rw [one_mul, hprod, sub_add_eq_sub_sub, ih]
    unfold q3
    rw [Finset.prod_range_succ]
    ring

private lemma q50 (m N : ℕ) :
    q11 m (N + 2) =
      PowerSeries.X ^ m + PowerSeries.X ^ (2 * m) -
      PowerSeries.X ^ (3 * m) * q11 (m + 1) N -
      PowerSeries.X ^ (m * (N + 3)) * ∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (m + 1 + j)) := by
  unfold q11
  rw [Finset.sum_range_succ']
  simp only [zero_add, mul_one, Finset.range_zero, Finset.prod_empty, mul_one]
  have hsplit :
      (∑ k ∈ Finset.range (N + 1),
        (PowerSeries.X : PowerSeries ℤ) ^ (m * (k + 1 + 1)) *
          ∏ j ∈ Finset.range (k + 1), ((1 : PowerSeries ℤ) - PowerSeries.X ^ (m + j))) =
      (∑ k ∈ Finset.range (N + 1),
        (PowerSeries.X : PowerSeries ℤ) ^ (m * (k + 2)) *
          ∏ j ∈ Finset.range k, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (m + 1 + j))) -
      (∑ k ∈ Finset.range (N + 1),
        (PowerSeries.X : PowerSeries ℤ) ^ (m * (k + 3)) *
          ∏ j ∈ Finset.range k, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (m + 1 + j))) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.prod_range_succ', add_zero]
    have hcongr :
        ∏ x ∈ Finset.range k, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (m + (x + 1))) =
        ∏ j ∈ Finset.range k, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (m + 1 + j)) := by
      apply Finset.prod_congr rfl
      intro j _
      rw [show m + (j + 1) = m + 1 + j by omega]
    rw [hcongr]
    have hpow : PowerSeries.X ^ (m * (k + 2)) * PowerSeries.X ^ m =
        (PowerSeries.X : PowerSeries ℤ) ^ (m * (k + 3)) := by
      rw [← pow_add, show m * (k + 2) + m = m * (k + 3) by ring]
    calc
      PowerSeries.X ^ (m * (k + 1 + 1)) *
          ((∏ j ∈ Finset.range k, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (m + 1 + j))) * (1 - PowerSeries.X ^ m))
          = (PowerSeries.X ^ (m * (k + 2)) - PowerSeries.X ^ (m * (k + 2)) * PowerSeries.X ^ m) *
              ∏ j ∈ Finset.range k, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (m + 1 + j)) := by
            rw [show k + 1 + 1 = k + 2 by omega]; ring
      _ = PowerSeries.X ^ (m * (k + 2)) *
              ∏ j ∈ Finset.range k, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (m + 1 + j)) -
            PowerSeries.X ^ (m * (k + 3)) *
              ∏ j ∈ Finset.range k, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (m + 1 + j)) := by
            rw [hpow]; ring
  rw [hsplit]
  rw [Finset.sum_range_succ' (fun k => (PowerSeries.X : PowerSeries ℤ) ^ (m * (k + 2)) *
        ∏ j ∈ Finset.range k, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (m + 1 + j))) N]
  rw [Finset.sum_range_succ (fun k => (PowerSeries.X : PowerSeries ℤ) ^ (m * (k + 3)) *
        ∏ j ∈ Finset.range k, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (m + 1 + j))) N]
  simp only [zero_add, Finset.range_zero, Finset.prod_empty, mul_one, show m * 2 = 2 * m by ring]
  have hcombine :
      (∑ k ∈ Finset.range N,
        (PowerSeries.X : PowerSeries ℤ) ^ (m * (k + 1 + 2)) *
          ∏ j ∈ Finset.range (k + 1), ((1 : PowerSeries ℤ) - PowerSeries.X ^ (m + 1 + j))) -
      (∑ k ∈ Finset.range N,
        (PowerSeries.X : PowerSeries ℤ) ^ (m * (k + 3)) *
          ∏ j ∈ Finset.range k, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (m + 1 + j))) =
      -((PowerSeries.X : PowerSeries ℤ) ^ (3 * m) *
        ∑ k ∈ Finset.range N,
          (PowerSeries.X : PowerSeries ℤ) ^ ((m + 1) * (k + 1)) *
            ∏ j ∈ Finset.range k, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (m + 1 + j))) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.prod_range_succ]
    have h1 : m * (k + 1 + 2) = m * (k + 3) := by ring
    have h2 : m * (k + 3) + (m + 1 + k) = 3 * m + (m + 1) * (k + 1) := by ring
    rw [h1]
    calc
      PowerSeries.X ^ (m * (k + 3)) *
          ((∏ j ∈ Finset.range k, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (m + 1 + j))) *
            (1 - PowerSeries.X ^ (m + 1 + k))) -
        PowerSeries.X ^ (m * (k + 3)) *
          ∏ j ∈ Finset.range k, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (m + 1 + j))
          = -(PowerSeries.X ^ (m * (k + 3)) * PowerSeries.X ^ (m + 1 + k) *
              ∏ j ∈ Finset.range k, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (m + 1 + j))) := by ring
      _ = -(PowerSeries.X ^ (3 * m) *
            (PowerSeries.X ^ ((m + 1) * (k + 1)) *
              ∏ j ∈ Finset.range k, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (m + 1 + j)))) := by
            rw [← pow_add, h2, pow_add, mul_assoc]
  linear_combination hcombine

private lemma q34 :
    ∀ k n m N : ℕ, 1 ≤ m → n < m * (N + 3) →
      PowerSeries.coeff n (q11 m (N + 2 * k)) =
        (∑ j ∈ Finset.range k,
          (-1 : ℤ) ^ j *
            PowerSeries.coeff n
              (PowerSeries.X ^ ((m + j) * (3 * (m + j) - 1) / 2 - m * (3 * m - 1) / 2 + m) +
               PowerSeries.X ^ ((m + j) * (3 * (m + j) + 1) / 2 - m * (3 * m - 1) / 2 + m))) +
        (-1 : ℤ) ^ k *
          PowerSeries.coeff n
            (PowerSeries.X ^ (3 * (k * m + k * (k - 1) / 2)) * q11 (m + k) N) := by
  intro k
  induction k with
  | zero =>
    intro n m N _ _
    simp
  | succ k ih =>
    intro n m N hm hlt
    have hstep := q50 m (N + 2 * k)
    have hN2 : N + 2 * (k + 1) = (N + 2 * k) + 2 := by ring
    rw [hN2, hstep, map_sub, map_sub, map_add]
    have htail_zero :
        PowerSeries.coeff n
          ((PowerSeries.X : PowerSeries ℤ) ^ (m * (N + 2 * k + 3)) *
            ∏ j ∈ Finset.range (N + 2 * k), ((1 : PowerSeries ℤ) - PowerSeries.X ^ (m + 1 + j))) = 0 := by
      rw [PowerSeries.coeff_X_pow_mul']
      have hnot : ¬ m * (N + 2 * k + 3) ≤ n := by nlinarith
      simp [hnot]
    rw [htail_zero, sub_zero]
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases h3m : 3 * m ≤ n
    · rw [if_pos h3m]
      have hlt' : n - 3 * m < (m + 1) * (N + 3) := by
        have hle : n - 3 * m ≤ n := Nat.sub_le _ _
        nlinarith
      rw [ih (n - 3 * m) (m + 1) N (by omega) hlt']
      rw [Finset.sum_range_succ']
      simp only [add_zero, pow_zero, one_mul, Nat.sub_self, zero_add]
      -- Simplify exponents carefully!
      have hexp0 : m * (3 * m + 1) / 2 - m * (3 * m - 1) / 2 + m = 2 * m := by
        have h1 : 2 ∣ m * (3 * m - 1) := by
          rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
          · refine ⟨t * (3 * m - 1), ?_⟩; subst ht; ring
          · refine ⟨m * (3 * t + 1), ?_⟩
            rw [ht, show 3 * (2 * t + 1) - 1 = 2 * (3 * t + 1) by omega]; ring
        have h2 : 2 ∣ m * (3 * m + 1) := by
          rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
          · refine ⟨t * (3 * m + 1), ?_⟩; subst ht; ring
          · refine ⟨m * (3 * t + 2), ?_⟩
            rw [ht, show 3 * (2 * t + 1) + 1 = 2 * (3 * t + 2) by omega]; ring
        have hdiff : m * (3 * m + 1) = m * (3 * m - 1) + 2 * m := by
          have : 1 ≤ 3 * m := by omega
          zify [this]; ring
        omega
      rw [hexp0, map_add]
      have hsum_eq :
          (∑ j ∈ Finset.range k,
            (-1 : ℤ) ^ j *
              PowerSeries.coeff (n - 3 * m)
                (PowerSeries.X ^ ((m + 1 + j) * (3 * (m + 1 + j) - 1) / 2 -
                    (m + 1) * (3 * (m + 1) - 1) / 2 + (m + 1)) +
                 PowerSeries.X ^ ((m + 1 + j) * (3 * (m + 1 + j) + 1) / 2 -
                    (m + 1) * (3 * (m + 1) - 1) / 2 + (m + 1)))) =
          -(∑ j ∈ Finset.range k,
            (-1 : ℤ) ^ (j + 1) *
              PowerSeries.coeff n
                (PowerSeries.X ^ ((m + (j + 1)) * (3 * (m + (j + 1)) - 1) / 2 -
                    m * (3 * m - 1) / 2 + m) +
                 PowerSeries.X ^ ((m + (j + 1)) * (3 * (m + (j + 1)) + 1) / 2 -
                    m * (3 * m - 1) / 2 + m))) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_succ]
        have h3m_shift : ∀ a : ℕ,
            PowerSeries.coeff (n - 3 * m) (PowerSeries.X ^ a : PowerSeries ℤ) =
            PowerSeries.coeff n (PowerSeries.X ^ (a + 3 * m) : PowerSeries ℤ) := by
          intro a
          simp only [PowerSeries.coeff_X_pow]
          split_ifs <;> omega
        rw [map_add, map_add, h3m_shift, h3m_shift]
        have hshift1 :
            (m + 1 + j) * (3 * (m + 1 + j) - 1) / 2 -
              (m + 1) * (3 * (m + 1) - 1) / 2 + (m + 1) + 3 * m =
            (m + (j + 1)) * (3 * (m + (j + 1)) - 1) / 2 - m * (3 * m - 1) / 2 + m := by
          have hd : (m + 1) * (3 * (m + 1) - 1) / 2 = m * (3 * m - 1) / 2 + 3 * m + 1 := by
            have h1 : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
            have h2 : 3 * m - 1 + 1 = 3 * m := by omega
            have h3 : (m + 1) * (3 * m + 2) = m * (3 * m - 1) + 2 * (3 * m + 1) := by
              zify [show 1 ≤ 3 * m by omega]; ring
            rw [h1, h3]; omega
          have hle1 : m * (3 * m - 1) / 2 ≤ (m + 1) * (3 * (m + 1) - 1) / 2 := by omega
          have hle2 : (m + 1) * (3 * (m + 1) - 1) / 2 ≤
              (m + 1 + j) * (3 * (m + 1 + j) - 1) / 2 := by
            apply Nat.div_le_div_right
            exact Nat.mul_le_mul (by omega) (by omega)
          have heq : m + 1 + j = m + (j + 1) := by omega
          rw [heq] at hle2 ⊢
          omega
        have hshift2 :
            (m + 1 + j) * (3 * (m + 1 + j) + 1) / 2 -
              (m + 1) * (3 * (m + 1) - 1) / 2 + (m + 1) + 3 * m =
            (m + (j + 1)) * (3 * (m + (j + 1)) + 1) / 2 - m * (3 * m - 1) / 2 + m := by
          have hd : (m + 1) * (3 * (m + 1) - 1) / 2 = m * (3 * m - 1) / 2 + 3 * m + 1 := by
            have h1 : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
            have h3 : (m + 1) * (3 * m + 2) = m * (3 * m - 1) + 2 * (3 * m + 1) := by
              zify [show 1 ≤ 3 * m by omega]; ring
            rw [h1, h3]; omega
          have hle2 : (m + 1) * (3 * (m + 1) - 1) / 2 ≤
              (m + 1 + j) * (3 * (m + 1 + j) + 1) / 2 := by
            apply Nat.div_le_div_right
            exact Nat.mul_le_mul (by omega) (by omega)
          have heq : m + 1 + j = m + (j + 1) := by omega
          rw [heq] at hle2 ⊢
          omega
        rw [hshift1, hshift2]
        ring
      have hrem_eq :
          PowerSeries.coeff (n - 3 * m)
            (PowerSeries.X ^ (3 * (k * (m + 1) + k * (k - 1) / 2)) * q11 (m + 1 + k) N) =
          PowerSeries.coeff n
            (PowerSeries.X ^ (3 * ((k + 1) * m + (k + 1) * (k + 1 - 1) / 2)) *
              q11 (m + (k + 1)) N) := by
        have h3 : 3 * m + 3 * (k * (m + 1) + k * (k - 1) / 2) =
            3 * ((k + 1) * m + (k + 1) * (k + 1 - 1) / 2) := by
          have htri : k + k * (k - 1) / 2 = (k + 1) * k / 2 := by
            have h2k : 2 * (k + k * (k - 1) / 2) = (k + 1) * k := by
              have hev : 2 ∣ k * (k - 1) := by
                rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
                · refine ⟨t * (k - 1), ?_⟩; subst ht; ring
                · refine ⟨k * t, ?_⟩
                  rw [ht, show 2 * t + 1 - 1 = 2 * t by omega]; ring
              have hdiv : 2 * (k * (k - 1) / 2) = k * (k - 1) := Nat.mul_div_cancel' hev
              cases k with
              | zero => simp
              | succ k' =>
                simp only [Nat.add_sub_cancel] at hdiv ⊢
                linarith [show (k' + 1) * k' + 2 * (k' + 1) = (k' + 1 + 1) * (k' + 1) by ring]
            omega
          simp only [Nat.add_sub_cancel]
          linarith
        rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
        rw [show m + 1 + k = m + (k + 1) by omega]
        split_ifs with h1 h2 h3'
        · congr 1
          rw [Nat.sub_sub, h3]
        · exfalso
          apply h2
          rw [← h3]
          omega
        · exfalso
          apply h1
          rw [← h3] at h3'
          omega
        · rfl
      rw [hsum_eq, hrem_eq, pow_succ]
      ring
    · rw [if_neg h3m, sub_zero]
      rw [Finset.sum_range_succ']
      simp only [add_zero, pow_zero, one_mul, Nat.sub_self, zero_add]
      have hexp0 : m * (3 * m + 1) / 2 - m * (3 * m - 1) / 2 + m = 2 * m := by
        have hdiff : m * (3 * m + 1) = m * (3 * m - 1) + 2 * m := by
          zify [show 1 ≤ 3 * m by omega]; ring
        have h1 : 2 ∣ m * (3 * m - 1) := by
          rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
          · refine ⟨t * (3 * m - 1), ?_⟩; subst ht; ring
          · refine ⟨m * (3 * t + 1), ?_⟩
            rw [ht, show 3 * (2 * t + 1) - 1 = 2 * (3 * t + 1) by omega]; ring
        omega
      rw [hexp0, map_add]
      have hzeros :
          ∑ j ∈ Finset.range k,
            (-1 : ℤ) ^ (j + 1) *
              PowerSeries.coeff n
                (PowerSeries.X ^ ((m + (j + 1)) * (3 * (m + (j + 1)) - 1) / 2 -
                    m * (3 * m - 1) / 2 + m) +
                 PowerSeries.X ^ ((m + (j + 1)) * (3 * (m + (j + 1)) + 1) / 2 -
                    m * (3 * m - 1) / 2 + m)) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        have hge1 : 3 * m ≤ (m + (j + 1)) * (3 * (m + (j + 1)) - 1) / 2 -
            m * (3 * m - 1) / 2 + m := by
          have hd : (m + 1) * (3 * (m + 1) - 1) / 2 = m * (3 * m - 1) / 2 + 3 * m + 1 := by
            have h1 : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
            have h3 : (m + 1) * (3 * m + 2) = m * (3 * m - 1) + 2 * (3 * m + 1) := by
              zify [show 1 ≤ 3 * m by omega]; ring
            rw [h1, h3]; omega
          have hle2 : (m + 1) * (3 * (m + 1) - 1) / 2 ≤
              (m + (j + 1)) * (3 * (m + (j + 1)) - 1) / 2 := by
            apply Nat.div_le_div_right
            exact Nat.mul_le_mul (by omega) (by omega)
          omega
        have hge2 : 3 * m ≤ (m + (j + 1)) * (3 * (m + (j + 1)) + 1) / 2 -
            m * (3 * m - 1) / 2 + m := by
          have hle3 : (m + (j + 1)) * (3 * (m + (j + 1)) - 1) / 2 ≤
              (m + (j + 1)) * (3 * (m + (j + 1)) + 1) / 2 := by
            apply Nat.div_le_div_right
            exact Nat.mul_le_mul_left _ (by omega)
          omega
        rw [map_add, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
        rw [if_neg (by omega), if_neg (by omega)]
        ring
      have hrem0 :
          PowerSeries.coeff n
            (PowerSeries.X ^ (3 * ((k + 1) * m + (k + 1) * (k + 1 - 1) / 2)) *
              q11 (m + (k + 1)) N) = 0 := by
        rw [PowerSeries.coeff_X_pow_mul']
        have hge : 3 * m ≤ 3 * ((k + 1) * m + (k + 1) * (k + 1 - 1) / 2) := by
          have : m ≤ (k + 1) * m := Nat.le_mul_of_pos_left m (by omega)
          omega
        rw [if_neg (by omega)]
      rw [hzeros, hrem0]
      ring

private lemma q25 (n N : ℕ) (hN : n ≤ N) :
    PowerSeries.coeff n (q3 N) = PowerSeries.coeff n q2 := by
  -- Extend `q3 N` to `q3 (3 * n + 2)` since factors `(1 - X^(j+1))` with `j+1 > n` don't change `coeff n`
  have hext : ∀ M, N ≤ M → PowerSeries.coeff n (q3 M) = PowerSeries.coeff n (q3 N) := by
    intro M hNM
    induction M, hNM using Nat.le_induction with
    | base => rfl
    | succ K hNK ih =>
      unfold q3
      rw [Finset.prod_range_succ, mul_sub, mul_one, map_sub]
      have hz : PowerSeries.coeff n (q3 K * PowerSeries.X ^ (K + 1)) = 0 := by
        rw [mul_comm, PowerSeries.coeff_X_pow_mul']
        rw [if_neg (by omega)]
      unfold q3 at hz ih
      rw [hz, sub_zero, ih]
  rw [← hext (N + 2 * (n + 1)) (by omega), ← q35, map_sub]
  have hunroll := q34 (n + 1) n 1 N (le_rfl) (by omega)
  rw [hunroll]
  have hrem :
      PowerSeries.coeff n
        (PowerSeries.X ^ (3 * ((n + 1) * 1 + (n + 1) * (n + 1 - 1) / 2)) *
          q11 (1 + (n + 1)) N) = 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
    have hgt : n < 3 * ((n + 1) * 1 + (n + 1) * (n + 1 - 1) / 2) := by omega
    rw [if_neg (by omega)]
  rw [hrem, mul_zero, add_zero]
  match n with
  | 0 =>
    simp only [PowerSeries.coeff_one, ↓reduceIte, q2, PowerSeries.coeff_mk]
    have hsum0 :
        ∑ j ∈ Finset.range 1,
          (-1 : ℤ) ^ j *
            PowerSeries.coeff 0
              (PowerSeries.X ^ ((1 + j) * (3 * (1 + j) - 1) / 2 - 1 * (3 * 1 - 1) / 2 + 1) +
               PowerSeries.X ^ ((1 + j) * (3 * (1 + j) + 1) / 2 - 1 * (3 * 1 - 1) / 2 + 1)) = 0 := by
      simp
    rw [hsum0, sub_zero]
  | n + 1 =>
    simp only [PowerSeries.coeff_one, show n + 1 ≠ 0 by omega, ↓reduceIte, zero_sub,
      q2, PowerSeries.coeff_mk]
    congr 1
    -- Match the sum over `j ∈ range (n + 2)` of even/odd pentagonal terms with `m ∈ range (n + 1)`
    have hpair :
        (∑ j ∈ Finset.range (n + 2),
          (-1 : ℤ) ^ j *
            PowerSeries.coeff (n + 1)
              (PowerSeries.X ^ ((1 + j) * (3 * (1 + j) - 1) / 2 - 1 * (3 * 1 - 1) / 2 + 1) +
               PowerSeries.X ^ ((1 + j) * (3 * (1 + j) + 1) / 2 - 1 * (3 * 1 - 1) / 2 + 1))) =
        ∑ m ∈ Finset.range (2 * (n + 2)),
          if q0 m + m + 1 = n + 1 then q1 m else 0 := by
      -- Group `m = 2*j` and `m = 2*j + 1`
      have h2sum :
          (∑ m ∈ Finset.range (2 * (n + 2)),
            if q0 m + m + 1 = n + 1 then q1 m else 0) =
          ∑ j ∈ Finset.range (n + 2),
            ((if q0 (2 * j) + 2 * j + 1 = n + 1 then q1 (2 * j) else 0) +
             (if q0 (2 * j + 1) + (2 * j + 1) + 1 = n + 1 then q1 (2 * j + 1) else 0)) := by
        clear hunroll hrem hext
        induction (n + 2) with
        | zero => simp
        | succ k ihk =>
          rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_succ, ihk, add_assoc]
      rw [h2sum]
      apply Finset.sum_congr rfl
      intro j _
      have he1 : (1 + j) * (3 * (1 + j) - 1) / 2 - 1 * (3 * 1 - 1) / 2 + 1 =
          q0 (2 * j) + 2 * j + 1 := by
        rw [q46 j, show 1 * (3 * 1 - 1) / 2 = 1 by decide, show 1 + j = j + 1 by omega]
        have hpos : 1 ≤ (j + 1) * (3 * (j + 1) - 1) / 2 := by
          rw [show 3 * (j + 1) - 1 = 3 * j + 2 by omega]
          have := q13 j
          omega
        omega
      have he2 : (1 + j) * (3 * (1 + j) + 1) / 2 - 1 * (3 * 1 - 1) / 2 + 1 =
          q0 (2 * j + 1) + (2 * j + 1) + 1 := by
        rw [q49 j, show 1 * (3 * 1 - 1) / 2 = 1 by decide, show 1 + j = j + 1 by omega]
        have hpos : 1 ≤ (j + 1) * (3 * (j + 1) + 1) / 2 := by
          rw [show 3 * (j + 1) + 1 = 3 * j + 4 by omega]
          have := q20 j
          omega
        omega
      rw [he1, he2, map_add, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
      have hs1 : q1 (2 * j) = (-1 : ℤ) ^ j := by
        simp [q1]
      have hs2 : q1 (2 * j + 1) = (-1 : ℤ) ^ j := by
        simp [q1, show (2 * j + 1) / 2 = j by omega]
      rw [hs1, hs2, mul_add]
      congr 1
      · by_cases h : q0 (2 * j) + 2 * j + 1 = n + 1
        · rw [if_pos h.symm, if_pos h, mul_one]
        · rw [if_neg (Ne.symm h), if_neg h, mul_zero]
      · by_cases h : q0 (2 * j + 1) + (2 * j + 1) + 1 = n + 1
        · rw [if_pos h.symm, if_pos h, mul_one]
        · rw [if_neg (Ne.symm h), if_neg h, mul_zero]
    rw [hpair]
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro m _ hnot
    have hmge : n + 1 ≤ m := by simp only [Finset.mem_range, not_lt] at hnot; omega
    have hne : q0 m + m + 1 ≠ n + 1 := by omega
    rw [if_neg hne]

/-! ### Partition generating function `q3 N * q15 N = 1` -/

private def q10 (N n : ℕ) : Finset (Nat.Partition n) :=
  Nat.Partition.restricted n (· ≤ N)

private noncomputable def q15 (N : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => ((q10 N n).card : ℤ)

private lemma q41 (n : ℕ) :
    (q10 0 n).card = if n = 0 then 1 else 0 := by
  cases n with
  | zero =>
    have huniv : q10 0 0 = Finset.univ := by
      ext p
      simp [q10, Nat.Partition.restricted]
    rw [huniv]
    simp
  | succ n =>
    have hempty : q10 0 (n + 1) = ∅ := by
      ext p
      simp only [q10, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_forall]
      have hne : p.parts ≠ 0 := by
        intro h
        have := p.parts_sum
        rw [h] at this
        simp at this
      obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
      exact ⟨a, ha, by have := p.parts_pos ha; omega⟩
    rw [hempty]
    simp

private lemma q42 (N n : ℕ) :
    (q10 (N + 1) n).card =
      (q10 N n).card +
        (if N + 1 ≤ n then (q10 (N + 1) (n - (N + 1))).card else 0) := by
  rw [← Finset.card_filter_add_card_filter_not (s := q10 (N + 1) n) (p := fun p => N + 1 ∈ p.parts)]
  rw [add_comm]
  congr 1
  · congr 1
    ext p
    simp only [q10, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hle, hnot⟩ i hi
      have hle' := hle i hi
      have hne : i ≠ N + 1 := fun heq => hnot (heq ▸ hi)
      omega
    · intro hle
      refine ⟨fun i hi => Nat.le_succ_of_le (hle i hi), fun hmem => ?_⟩
      have := hle (N + 1) hmem
      omega
  · by_cases hle : N + 1 ≤ n
    · rw [if_pos hle]
      apply Finset.card_bij (fun p hp =>
        (Nat.Partition.partitionWithPartEquiv (n := n) (a := N + 1) (by omega) hle)
          ⟨p, (Finset.mem_filter.mp hp).2⟩)
      · intro p hp
        simp only [q10, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
          true_and] at hp ⊢
        intro i hi
        have hmem : i ∈ p.parts := by
          have hparts : ((Nat.Partition.partitionWithPartEquiv (n := n) (a := N + 1) (by omega) hle)
              ⟨p, hp.2⟩).parts = p.parts.erase (N + 1) := rfl
          rw [hparts] at hi
          exact Multiset.erase_subset _ _ hi
        exact hp.1 i hmem
      · intro p1 hp1 p2 hp2 heq
        have hinj := (Nat.Partition.partitionWithPartEquiv (n := n) (a := N + 1) (by omega) hle).injective heq
        exact congrArg Subtype.val hinj
      · intro q hq
        let e := Nat.Partition.partitionWithPartEquiv (n := n) (a := N + 1) (by omega) hle
        refine ⟨(e.symm q).1, ?_, ?_⟩
        · simp only [q10, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
            true_and] at hq ⊢
          refine ⟨?_, (e.symm q).2⟩
          intro i hi
          have hparts : (e.symm q).1.parts = (N + 1) ::ₘ q.parts := rfl
          rw [hparts, Multiset.mem_cons] at hi
          rcases hi with rfl | hi
          · exact le_rfl
          · exact hq i hi
        · exact e.apply_symm_apply q
    · rw [if_neg hle]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ hmem
      exact hle (Nat.Partition.le_of_mem_parts hmem)

private lemma q27 (N : ℕ) :
    q3 N * q15 N = 1 := by
  induction N with
  | zero =>
    ext n
    simp [q3, q15, q41, PowerSeries.coeff_one]
  | succ N ih =>
    unfold q3 at ih ⊢
    rw [Finset.prod_range_succ, mul_assoc]
    have hstep : (1 - PowerSeries.X ^ (N + 1)) * q15 (N + 1) = q15 N := by
      ext n
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
      simp only [q15, PowerSeries.coeff_mk]
      have hcard := q42 N n
      split_ifs with hle
      · rw [if_pos hle] at hcard
        omega
      · rw [if_neg hle] at hcard
        omega
    rw [hstep, ih]

private lemma q48 {N n : ℕ} (h : n ≤ N) :
    (q10 N n).card = Fintype.card (Nat.Partition n) := by
  have huniv : q10 N n = Finset.univ := by
    ext p
    simp only [q10, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    intro i hi
    exact le_trans (Nat.Partition.le_of_mem_parts hi) h
  rw [huniv, Finset.card_univ]

private noncomputable def q16 : PowerSeries ℤ :=
  PowerSeries.mk fun n => (Fintype.card (Nat.Partition n) : ℤ)

private lemma q31 : q2 * q16 = 1 := by
  ext n
  have hN := congrArg (PowerSeries.coeff n) (q27 n)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (q3 n) * PowerSeries.coeff j (q15 n))] at hN
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i q2 * PowerSeries.coeff j q16)]
  rw [← hN]
  apply Finset.sum_congr rfl
  intro i hi
  have hi1 : i ≤ n := by simp only [Finset.mem_range] at hi; omega
  have hi2 : n - i ≤ n := by omega
  rw [q25 i n hi1]
  simp only [q16, q15, PowerSeries.coeff_mk, q48 hi2]

private lemma q43 : q6 = q16 := by
  calc
    q6 = 1 * q6 := (one_mul _).symm
    _ = (q16 * q2) * q6 := by rw [mul_comm q16, q31]
    _ = q16 * (q2 * q6) := mul_assoc _ _ _
    _ = q16 * 1 := by rw [q30]
    _ = q16 := mul_one _

private lemma q32 (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), T376586 (n - k) k =
      (Fintype.card (Nat.Partition n) : ℤ) := by
  have h := congrArg (PowerSeries.coeff n) q43
  simpa [q6, q16] using h

end OMA.P_oeis_a376586

open OMA.S_oeis_a376586 OMA.P_oeis_a376586 in
theorem OMA.solution : type_of% @OMA.S_oeis_a376586.main := by
  refine ⟨q32, q40, q45,
    q37, q19⟩
