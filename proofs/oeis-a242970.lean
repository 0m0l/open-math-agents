import OMAStatements.S_oeis_a242970

open OMA.S_oeis_a242970
open scoped BigOperators Topology

namespace OMA.P_oeis_a242970

/-! ### Part 1: Recurrence and elementary exponential bound -/

noncomputable def g (n : ℕ) : ℕ :=
  if n ≤ 1 then 0
  else ((Nat.divisors n).filter fun d => 1 < d ∧ d < n).sum fun d => f d * f (n / d)

lemma f_unfold (n : ℕ) :
    f n =
      if n = 0 then 0
      else if n = 1 then 1
      else
        ((Finset.Icc 1 (n - 1)).sum fun i => f i * f (n - i)) +
          ((Nat.divisors n).filter fun d => 1 < d ∧ d < n).sum fun d => f d * f (n / d) := by
  conv_lhs => rw [f, Nat.strongRecOn_eq]
  split_ifs with h0 h1
  · rfl
  · rfl
  · congr 1
    · exact Finset.sum_attach (Finset.Icc 1 (n - 1)) (fun i => f i * f (n - i))
    · exact Finset.sum_attach ((Nat.divisors n).filter fun d => 1 < d ∧ d < n)
        (fun d => f d * f (n / d))

lemma f_zero : f 0 = 0 := by rw [f_unfold]; rfl

lemma f_one : f 1 = 1 := by rw [f_unfold]; rfl

lemma g_zero : g 0 = 0 := rfl

lemma g_one : g 1 = 0 := rfl

lemma f_eq_add (n : ℕ) (hn : 2 ≤ n) :
    f n = (∑ i ∈ Finset.Icc 1 (n - 1), f i * f (n - i)) + g n := by
  rw [f_unfold, g]
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  have hle : ¬ n ≤ 1 := by omega
  simp [h0, h1, hle]

lemma f_eq_antidiagonal (n : ℕ) (hn : 2 ≤ n) :
    f n = (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, f ij.1 * f ij.2) + g n := by
  rw [f_eq_add n hn]
  congr 1
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f i * f j) n]
  apply Finset.sum_subset
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    simp only [Finset.mem_range]
    omega
  · intro i hi hni
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_Icc, not_and, not_le] at hni
    have hcase : i = 0 ∨ i = n := by omega
    rcases hcase with h | h
    · subst h; simp [f_zero]
    · subst h; simp [f_zero]

lemma g_le_f (n : ℕ) : g n ≤ f n := by
  by_cases hn : n ≤ 1
  · simp [g, hn]
  · rw [f_eq_add n (by omega)]
    omega

lemma f_two : f 2 = 1 := by
  rw [f_eq_add 2 le_rfl, g]
  have hdiv : ((Nat.divisors 2).filter fun d => 1 < d ∧ d < 2) = ∅ := by
    ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.notMem_empty,
                  iff_false, not_and]; rintro ⟨hd, _⟩ h1 h2; interval_cases d <;> omega
  simp [hdiv, f_one]

lemma f_three : f 3 = 2 := by
  rw [f_eq_add 3 (by omega), g]
  have hdiv : ((Nat.divisors 3).filter fun d => 1 < d ∧ d < 3) = ∅ := by
    ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.notMem_empty,
                  iff_false, not_and]; rintro ⟨hd, _⟩ h1 h2; interval_cases d <;> omega
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  simp [hdiv, hIcc, f_one, f_two]

lemma g_four : g 4 = 1 := by
  rw [g]
  have hdiv : ((Nat.divisors 4).filter fun d => 1 < d ∧ d < 4) = {2} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd, _⟩, h1, h2⟩
      interval_cases d
      · rfl
      · omega
    · rintro rfl
      exact ⟨⟨by decide, by omega⟩, by omega, by omega⟩
  simp [hdiv, f_two]

lemma g_six : g 6 = 4 := by
  rw [g]
  have hdiv : ((Nat.divisors 6).filter fun d => 1 < d ∧ d < 6) = {2, 3} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd, _⟩, h1, h2⟩
      interval_cases d
      · left; rfl
      · right; rfl
      · omega
      · omega
    · rintro (rfl | rfl)
      · exact ⟨⟨by decide, by omega⟩, by omega, by omega⟩
      · exact ⟨⟨by decide, by omega⟩, by omega, by omega⟩
  simp [hdiv, f_two, f_three]

lemma sum_inv_sq_le_two_sub (m : ℕ) (hm : 1 ≤ m) :
    ∑ i ∈ Finset.Icc 1 m, (1 : ℝ) / (i : ℝ) ^ 2 ≤ 2 - 1 / (m : ℝ) := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; norm_num
    · have hk1 : 1 ≤ k := by omega
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hih := ih hk1
      have hkpos : (0 : ℝ) < k := by positivity
      have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hstep : (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
        rw [div_sub_div _ _ hkpos.ne' hk1pos.ne']
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      push_cast
      linarith

lemma sum_conv_inv_sq_le (n : ℕ) (hn : 2 ≤ n) :
    ∑ i ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / ((i : ℝ) ^ 2 * ((n - i : ℕ) : ℝ) ^ 2) ≤
      16 / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hterm : ∀ i ∈ Finset.Icc 1 (n - 1),
      (1 : ℝ) / ((i : ℝ) ^ 2 * ((n - i : ℕ) : ℝ) ^ 2) ≤
        (4 / (n : ℝ) ^ 2) * (1 / (i : ℝ) ^ 2 + 1 / ((n - i : ℕ) : ℝ) ^ 2) := by
    intro i hi
    simp only [Finset.mem_Icc] at hi
    have hi_pos : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
    have hni_pos : (0 : ℝ) < (n - i : ℕ) := by
      have : 0 < n - i := by omega
      exact_mod_cast this
    have hsum_eq : (i : ℝ) + ((n - i : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le (by omega : i ≤ n)
    have hcase : (n : ℝ) ≤ 2 * (i : ℝ) ∨ (n : ℝ) ≤ 2 * ((n - i : ℕ) : ℝ) := by
      rcases le_total (((n - i : ℕ) : ℝ)) (i : ℝ) with h | h
      · left; linarith
      · right; linarith
    rcases hcase with h1 | h2
    · have h1' : (n : ℝ) ^ 2 ≤ 4 * (i : ℝ) ^ 2 := by nlinarith
      have hle : (1 : ℝ) / ((i : ℝ) ^ 2 * ((n - i : ℕ) : ℝ) ^ 2) ≤
          (4 / (n : ℝ) ^ 2) * (1 / ((n - i : ℕ) : ℝ) ^ 2) := by
        rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hnn : (0 : ℝ) ≤ (4 / (n : ℝ) ^ 2) * (1 / (i : ℝ) ^ 2) := by positivity
      linarith
    · have h2' : (n : ℝ) ^ 2 ≤ 4 * ((n - i : ℕ) : ℝ) ^ 2 := by nlinarith
      have hle : (1 : ℝ) / ((i : ℝ) ^ 2 * ((n - i : ℕ) : ℝ) ^ 2) ≤
          (4 / (n : ℝ) ^ 2) * (1 / (i : ℝ) ^ 2) := by
        rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hnn : (0 : ℝ) ≤ (4 / (n : ℝ) ^ 2) * (1 / ((n - i : ℕ) : ℝ) ^ 2) := by positivity
      linarith
  calc ∑ i ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / ((i : ℝ) ^ 2 * ((n - i : ℕ) : ℝ) ^ 2)
      ≤ ∑ i ∈ Finset.Icc 1 (n - 1),
          (4 / (n : ℝ) ^ 2) * (1 / (i : ℝ) ^ 2 + 1 / ((n - i : ℕ) : ℝ) ^ 2) :=
        Finset.sum_le_sum hterm
    _ = (4 / (n : ℝ) ^ 2) *
          ((∑ i ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / (i : ℝ) ^ 2) +
           (∑ i ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / ((n - i : ℕ) : ℝ) ^ 2)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = (4 / (n : ℝ) ^ 2) * (2 * ∑ i ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / (i : ℝ) ^ 2) := by
        have hrev : (∑ i ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / ((n - i : ℕ) : ℝ) ^ 2) =
            ∑ i ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / (i : ℝ) ^ 2 := by
          refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
          · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_Icc] at hi₁ hi₂; omega
          · intro j hj; simp only [Finset.mem_Icc] at hj
            exact ⟨n - j, by simp only [Finset.mem_Icc]; omega, by omega⟩
          · intro i _; rfl
        rw [hrev]; ring
    _ ≤ (4 / (n : ℝ) ^ 2) * (2 * 2) := by
        have hle := sum_inv_sq_le_two_sub (n - 1) (by omega)
        have hpos : (0 : ℝ) ≤ 1 / ((n - 1 : ℕ) : ℝ) := by positivity
        have hle2 : ∑ i ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / (i : ℝ) ^ 2 ≤ 2 := by linarith
        gcongr
    _ = 16 / (n : ℝ) ^ 2 := by ring

lemma linear_le_pow64 (k : ℕ) (hk : 1 ≤ k) : (2 * k + 5 : ℝ) ≤ 16 * (64 : ℝ) ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; norm_num
    · have hih := ih (by omega)
      have hpow : (1 : ℝ) ≤ (64 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      push_cast
      rw [pow_succ]
      nlinarith

lemma divisor_add_le (n d : ℕ) (hd : d ∣ n) (h1 : 1 < d) (h2 : d < n) :
    d + n / d ≤ n / 2 + 2 := by
  have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd
  have hq : 2 ≤ n / d := by
    by_contra hlt
    push_neg at hlt
    interval_cases (n / d)
    · simp at hmul; omega
    · simp at hmul; omega
  have hprod : (d - 2) * (n / d - 2) ≥ 0 := Nat.zero_le _
  have hexp : 2 * (d + n / d) ≤ n + 4 := by
    have h1' : 2 ≤ d := by omega
    zify [h1', hq] at hprod ⊢
    nlinarith
  omega

lemma f_le_exp (n : ℕ) (hn : 1 ≤ n) :
    (f n : ℝ) ≤ (1 / 32 : ℝ) * (64 : ℝ) ^ n / (n : ℝ) ^ 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · subst hn1; rw [f_one]; norm_num
    · have hn2 : 2 ≤ n := by omega
      rw [f_eq_add n hn2]
      push_cast
      have hsum1 :
          (∑ i ∈ Finset.Icc 1 (n - 1), (f i : ℝ) * (f (n - i) : ℝ)) ≤
            (1 / 64 : ℝ) * (64 : ℝ) ^ n / (n : ℝ) ^ 2 := by
        have hterm : ∀ i ∈ Finset.Icc 1 (n - 1),
            (f i : ℝ) * (f (n - i) : ℝ) ≤
              ((1 / 32 : ℝ) ^ 2 * (64 : ℝ) ^ n) *
                (1 / ((i : ℝ) ^ 2 * ((n - i : ℕ) : ℝ) ^ 2)) := by
          intro i hi
          simp only [Finset.mem_Icc] at hi
          have h1 := ih i (by omega) (by omega)
          have h2 := ih (n - i) (by omega) (by omega)
          have hpow : (64 : ℝ) ^ i * (64 : ℝ) ^ (n - i) = (64 : ℝ) ^ n := by
            rw [← pow_add, Nat.add_sub_of_le (by omega)]
          have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
          calc (f i : ℝ) * (f (n - i) : ℝ)
              ≤ ((1 / 32 : ℝ) * (64 : ℝ) ^ i / (i : ℝ) ^ 2) *
                  ((1 / 32 : ℝ) * (64 : ℝ) ^ (n - i) / ((n - i : ℕ) : ℝ) ^ 2) := hmul
            _ = ((1 / 32 : ℝ) ^ 2 * ((64 : ℝ) ^ i * (64 : ℝ) ^ (n - i))) *
                  (1 / ((i : ℝ) ^ 2 * ((n - i : ℕ) : ℝ) ^ 2)) := by ring
            _ = ((1 / 32 : ℝ) ^ 2 * (64 : ℝ) ^ n) *
                  (1 / ((i : ℝ) ^ 2 * ((n - i : ℕ) : ℝ) ^ 2)) := by rw [hpow]
        calc ∑ i ∈ Finset.Icc 1 (n - 1), (f i : ℝ) * (f (n - i) : ℝ)
            ≤ ∑ i ∈ Finset.Icc 1 (n - 1),
                ((1 / 32 : ℝ) ^ 2 * (64 : ℝ) ^ n) *
                  (1 / ((i : ℝ) ^ 2 * ((n - i : ℕ) : ℝ) ^ 2)) :=
              Finset.sum_le_sum hterm
          _ = ((1 / 32 : ℝ) ^ 2 * (64 : ℝ) ^ n) *
                ∑ i ∈ Finset.Icc 1 (n - 1),
                  (1 : ℝ) / ((i : ℝ) ^ 2 * ((n - i : ℕ) : ℝ) ^ 2) := by
              rw [← Finset.mul_sum]
          _ ≤ ((1 / 32 : ℝ) ^ 2 * (64 : ℝ) ^ n) * (16 / (n : ℝ) ^ 2) := by
              gcongr; exact sum_conv_inv_sq_le n hn2
          _ = (1 / 64 : ℝ) * (64 : ℝ) ^ n / (n : ℝ) ^ 2 := by ring
      have hsum2 : (g n : ℝ) ≤ (1 / 64 : ℝ) * (64 : ℝ) ^ n / (n : ℝ) ^ 2 := by
        by_cases hn6 : n < 6
        · interval_cases n
          · have : g 2 = 0 := by
              rw [g]; have hdiv : ((Nat.divisors 2).filter fun d => 1 < d ∧ d < 2) = ∅ := by
                ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.notMem_empty,
                  iff_false, not_and]; rintro ⟨hd, _⟩ h1 h2; interval_cases d <;> omega
              simp [hdiv]
            rw [this]; norm_num
          · have : g 3 = 0 := by
              rw [g]; have hdiv : ((Nat.divisors 3).filter fun d => 1 < d ∧ d < 3) = ∅ := by
                ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.notMem_empty,
                  iff_false, not_and]; rintro ⟨hd, _⟩ h1 h2; interval_cases d <;> omega
              simp [hdiv]
            rw [this]; norm_num
          · rw [g_four]; norm_num
          · have : g 5 = 0 := by
              rw [g]; have hdiv : ((Nat.divisors 5).filter fun d => 1 < d ∧ d < 5) = ∅ := by
                ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.notMem_empty,
                  iff_false, not_and]; rintro ⟨hd, _⟩ h1 h2; interval_cases d <;> omega
              simp [hdiv]
            rw [this]; norm_num
        · push_neg at hn6
          rw [g]
          have hle1 : ¬ n ≤ 1 := by omega
          simp only [hle1, ↓reduceIte, Nat.cast_sum, Nat.cast_mul]
          have hterm : ∀ d ∈ (Nat.divisors n).filter (fun d => 1 < d ∧ d < n),
              (f d : ℝ) * (f (n / d) : ℝ) ≤
                (1 / 32 : ℝ) ^ 2 * (64 : ℝ) ^ (n / 2 + 2) / (n : ℝ) ^ 2 := by
            intro d hd
            simp only [Finset.mem_filter, Nat.mem_divisors] at hd
            rcases hd with ⟨⟨hdvd, _⟩, h1, h2⟩
            have hq_pos : 1 ≤ n / d := Nat.div_pos (by omega) (by omega)
            have hq_lt : n / d < n := Nat.div_lt_self (by omega) h1
            have hfd := ih d h2 (by omega)
            have hfq := ih (n / d) hq_lt hq_pos
            have hmul := mul_le_mul hfd hfq (by positivity) (by positivity)
            have hdn : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
              exact_mod_cast Nat.mul_div_cancel' hdvd
            have hpow_le : (64 : ℝ) ^ (d + n / d) ≤ (64 : ℝ) ^ (n / 2 + 2) := by
              exact pow_le_pow_right₀ (by norm_num) (divisor_add_le n d hdvd h1 h2)
            calc (f d : ℝ) * (f (n / d) : ℝ)
                ≤ ((1 / 32 : ℝ) * (64 : ℝ) ^ d / (d : ℝ) ^ 2) *
                    ((1 / 32 : ℝ) * (64 : ℝ) ^ (n / d) / ((n / d : ℕ) : ℝ) ^ 2) := hmul
              _ = (1 / 32 : ℝ) ^ 2 * (64 : ℝ) ^ (d + n / d) /
                    ((d : ℝ) * ((n / d : ℕ) : ℝ)) ^ 2 := by
                  rw [pow_add]; ring
              _ = (1 / 32 : ℝ) ^ 2 * (64 : ℝ) ^ (d + n / d) / (n : ℝ) ^ 2 := by rw [hdn]
              _ ≤ (1 / 32 : ℝ) ^ 2 * (64 : ℝ) ^ (n / 2 + 2) / (n : ℝ) ^ 2 := by gcongr
          have hcard : (((Nat.divisors n).filter fun d => 1 < d ∧ d < n).card : ℝ) ≤ (n : ℝ) := by
            have hsub : ((Nat.divisors n).filter fun d => 1 < d ∧ d < n) ⊆ Finset.range n := by
              intro d hd
              simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢
              exact hd.2.2
            exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
          have hk : 1 ≤ n - (n / 2 + 2) := by omega
          have hlin : (n : ℝ) ≤ 16 * (64 : ℝ) ^ (n - (n / 2 + 2)) := by
            have hle : (n : ℝ) ≤ (2 * ((n - (n / 2 + 2) : ℕ) : ℝ) + 5 : ℝ) := by
              have : n ≤ 2 * (n - (n / 2 + 2)) + 5 := by omega
              exact_mod_cast this
            exact hle.trans (linear_le_pow64 (n - (n / 2 + 2)) hk)
          have hpow_split : (64 : ℝ) ^ (n - (n / 2 + 2)) * (64 : ℝ) ^ (n / 2 + 2) = (64 : ℝ) ^ n := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          calc ∑ d ∈ (Nat.divisors n).filter (fun d => 1 < d ∧ d < n), (f d : ℝ) * (f (n / d) : ℝ)
              ≤ ∑ _d ∈ (Nat.divisors n).filter (fun d => 1 < d ∧ d < n),
                  (1 / 32 : ℝ) ^ 2 * (64 : ℝ) ^ (n / 2 + 2) / (n : ℝ) ^ 2 :=
                Finset.sum_le_sum hterm
            _ = (((Nat.divisors n).filter fun d => 1 < d ∧ d < n).card : ℝ) *
                  ((1 / 32 : ℝ) ^ 2 * (64 : ℝ) ^ (n / 2 + 2) / (n : ℝ) ^ 2) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (n : ℝ) * ((1 / 32 : ℝ) ^ 2 * (64 : ℝ) ^ (n / 2 + 2) / (n : ℝ) ^ 2) := by
                gcongr
            _ ≤ (16 * (64 : ℝ) ^ (n - (n / 2 + 2))) *
                  ((1 / 32 : ℝ) ^ 2 * (64 : ℝ) ^ (n / 2 + 2) / (n : ℝ) ^ 2) := by
                gcongr
            _ = (1 / 64 : ℝ) * ((64 : ℝ) ^ (n - (n / 2 + 2)) * (64 : ℝ) ^ (n / 2 + 2)) /
                  (n : ℝ) ^ 2 := by ring
            _ = (1 / 64 : ℝ) * (64 : ℝ) ^ n / (n : ℝ) ^ 2 := by rw [hpow_split]
      have hfin : (1 / 64 : ℝ) * (64 : ℝ) ^ n / (n : ℝ) ^ 2 +
          (1 / 64 : ℝ) * (64 : ℝ) ^ n / (n : ℝ) ^ 2 = (1 / 32 : ℝ) * (64 : ℝ) ^ n / (n : ℝ) ^ 2 := by
        ring
      exact (add_le_add hsum1 hsum2).trans (le_of_eq hfin)

lemma f_le_pow64 (n : ℕ) : (f n : ℝ) ≤ (64 : ℝ) ^ n := by
  by_cases hn : n = 0
  · subst hn; rw [f_zero]; norm_num
  · have h := f_le_exp n (by omega)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      nlinarith
    have h1 : (1 / 32 : ℝ) * (64 : ℝ) ^ n / (n : ℝ) ^ 2 ≤ (1 / 32 : ℝ) * (64 : ℝ) ^ n :=
      div_le_self (by positivity) hn1
    linarith [show (0 : ℝ) ≤ (64 : ℝ) ^ n by positivity]

/-! ### Part 2: Radius of convergence R, 0 < R < 1/4, H(R) = 1/4, F(R) = 1/2 -/

noncomputable def F_R (x : ℝ) : ℝ := ∑' n : ℕ, (f n : ℝ) * x ^ n
noncomputable def G_R (x : ℝ) : ℝ := ∑' n : ℕ, (g n : ℝ) * x ^ n
noncomputable def H_R (x : ℝ) : ℝ := x + G_R x

lemma summable_g_of_summable_f {x : ℝ} (hx : 0 ≤ x)
    (hf : Summable fun n => (f n : ℝ) * x ^ n) :
    Summable fun n => (g n : ℝ) * x ^ n :=
  hf.of_nonneg_of_le (fun n => by positivity) (fun n => by
    gcongr; exact_mod_cast g_le_f n)

lemma F_R_eq {x : ℝ} (hx : 0 ≤ x) (hf : Summable fun n => (f n : ℝ) * x ^ n) :
    F_R x = x + (F_R x) ^ 2 + G_R x := by
  have hg := summable_g_of_summable_f hx hf
  have hfnorm : Summable fun n => ‖(f n : ℝ) * x ^ n‖ := by
    refine hf.congr fun n => ?_
    exact (Real.norm_of_nonneg (by positivity)).symm
  have hsq : (F_R x) ^ 2 =
      ∑' n : ℕ, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, ((f ij.1 : ℝ) * x ^ ij.1) * ((f ij.2 : ℝ) * x ^ ij.2) := by
    rw [sq, F_R, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfnorm hfnorm]
  have hsq_sum : Summable fun n : ℕ =>
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, ((f ij.1 : ℝ) * x ^ ij.1) * ((f ij.2 : ℝ) * x ^ ij.2) :=
    (summable_norm_sum_mul_antidiagonal_of_summable_norm hfnorm hfnorm).of_norm
  have hsq_eq : (fun n : ℕ => ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      ((f ij.1 : ℝ) * x ^ ij.1) * ((f ij.2 : ℝ) * x ^ ij.2)) =
      (fun n : ℕ => (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, (f ij.1 : ℝ) * (f ij.2 : ℝ)) * x ^ n) := by
    ext n
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rw [← hij, pow_add]; ring
  rw [hsq_eq] at hsq hsq_sum
  have hcomb : Summable fun n =>
      ((∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, (f ij.1 : ℝ) * (f ij.2 : ℝ)) * x ^ n) + (g n : ℝ) * x ^ n :=
    hsq_sum.add hg
  have hshift_f : F_R x = x + ∑' n : ℕ, (f (n + 2) : ℝ) * x ^ (n + 2) := by
    rw [F_R, ← hf.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ, f_zero, f_one]
  have hshift_c : (F_R x) ^ 2 + G_R x =
      ∑' n : ℕ, (((∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (n + 2), (f ij.1 : ℝ) * (f ij.2 : ℝ)) * x ^ (n + 2)) +
        (g (n + 2) : ℝ) * x ^ (n + 2)) := by
    rw [hsq, G_R, ← hsq_sum.tsum_add hg, ← hcomb.sum_add_tsum_nat_add 2]
    have h0 : Finset.HasAntidiagonal.antidiagonal 0 = {(0, 0)} := by decide
    have h1 : Finset.HasAntidiagonal.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    simp [Finset.sum_range_succ, h0, h1, f_zero, g_zero, g_one]
  have key : ∑' n : ℕ, (f (n + 2) : ℝ) * x ^ (n + 2) = (F_R x) ^ 2 + G_R x := by
    rw [hshift_c]
    refine tsum_congr fun n => ?_
    have hrec := f_eq_antidiagonal (n + 2) (by omega)
    have hrecR : (f (n + 2) : ℝ) =
        (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (n + 2), (f ij.1 : ℝ) * (f ij.2 : ℝ)) + (g (n + 2) : ℝ) := by
      exact_mod_cast hrec
    rw [hrecR, add_mul]
  rw [add_assoc, ← key]
  exact hshift_f

lemma partial_sum_le_half {x : ℝ} (hx : 0 ≤ x)
    (hg : Summable fun n => (g n : ℝ) * x ^ n) (hH : H_R x ≤ 1 / 4) (N : ℕ) :
    ∑ n ∈ Finset.range N, (f n : ℝ) * x ^ n ≤ 1 / 2 := by
  induction N with
  | zero => simp
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp [f_zero]
    · have hk1 : 1 ≤ k := by omega
      have hdecomp : ∑ n ∈ Finset.range (k + 1), (f n : ℝ) * x ^ n =
          x + (∑ n ∈ Finset.Icc 2 k,
              (∑ i ∈ Finset.Icc 1 (n - 1), (f i : ℝ) * (f (n - i) : ℝ)) * x ^ n) +
            ∑ n ∈ Finset.Icc 2 k, (g n : ℝ) * x ^ n := by
        have hrange : Finset.range (k + 1) = insert 0 (insert 1 (Finset.Icc 2 k)) := by
          ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        simp only [f_zero, Nat.cast_zero, zero_mul, zero_add, f_one, Nat.cast_one, pow_one, one_mul]
        rw [add_assoc, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun n hn => ?_
        simp only [Finset.mem_Icc] at hn
        have hrec : (f n : ℝ) =
            (∑ i ∈ Finset.Icc 1 (n - 1), (f i : ℝ) * (f (n - i) : ℝ)) + (g n : ℝ) := by
          exact_mod_cast f_eq_add n hn.1
        rw [hrec, add_mul]
      have hconv_le :
          ∑ n ∈ Finset.Icc 2 k,
              (∑ i ∈ Finset.Icc 1 (n - 1), (f i : ℝ) * (f (n - i) : ℝ)) * x ^ n ≤
            (∑ i ∈ Finset.range k, (f i : ℝ) * x ^ i) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
        have hrewrite :
            ∑ n ∈ Finset.Icc 2 k,
                (∑ i ∈ Finset.Icc 1 (n - 1), (f i : ℝ) * (f (n - i) : ℝ)) * x ^ n =
              ∑ p ∈ (Finset.Icc 2 k).sigma (fun n => Finset.Icc 1 (n - 1)),
                ((f p.2 : ℝ) * x ^ p.2) * ((f (p.1 - p.2) : ℝ) * x ^ (p.1 - p.2)) := by
          rw [Finset.sum_sigma]
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi => ?_
          simp only [Finset.mem_Icc] at hi
          have hpow : x ^ i * x ^ (n - i) = x ^ n := by
            rw [← pow_add, Nat.add_sub_of_le (by omega)]
          calc (f i : ℝ) * (f (n - i) : ℝ) * x ^ n
              = (f i : ℝ) * (f (n - i) : ℝ) * (x ^ i * x ^ (n - i)) := by rw [hpow]
            _ = ((f i : ℝ) * x ^ i) * ((f (n - i) : ℝ) * x ^ (n - i)) := by ring
        rw [hrewrite]
        -- Use injection into range k ×ˢ range k
        have hinj : ∀ p ∈ (Finset.Icc 2 k).sigma (fun n => Finset.Icc 1 (n - 1)),
            (p.2, p.1 - p.2) ∈ Finset.range k ×ˢ Finset.range k := by
          intro p hp
          simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
          simp only [Finset.mem_product, Finset.mem_range]
          omega
        have := Finset.sum_le_sum_of_subset_of_nonneg
          (s := ((Finset.Icc 2 k).sigma (fun n => Finset.Icc 1 (n - 1))).image (fun p => (p.2, p.1 - p.2)))
          (t := Finset.range k ×ˢ Finset.range k)
          (f := fun q : ℕ × ℕ => ((f q.1 : ℝ) * x ^ q.1) * ((f q.2 : ℝ) * x ^ q.2))
          (fun q hq => by
            rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
            exact hinj p hp)
          (fun q _ _ => by positivity)
        rw [Finset.sum_image] at this
        · exact this
        · intro p₁ hp₁ p₂ hp₂ heq
          have hp₁' := Finset.mem_sigma.mp (Finset.mem_coe.mp hp₁)
          have hp₂' := Finset.mem_sigma.mp (Finset.mem_coe.mp hp₂)
          rcases p₁ with ⟨a, b⟩
          rcases p₂ with ⟨c, d⟩
          simp only [Finset.mem_Icc] at hp₁' hp₂'
          simp only [Prod.mk.injEq] at heq
          obtain ⟨hbd, hsub⟩ := heq
          subst hbd
          have hac : a = c := by omega
          subst hac
          rfl
      have hg_le : x + ∑ n ∈ Finset.Icc 2 k, (g n : ℝ) * x ^ n ≤ H_R x := by
        rw [H_R, G_R]
        have := hg.sum_le_tsum (Finset.Icc 2 k) (fun n _ => by positivity)
        linarith
      have hsq_le : (∑ i ∈ Finset.range k, (f i : ℝ) * x ^ i) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        have hnn : 0 ≤ ∑ i ∈ Finset.range k, (f i : ℝ) * x ^ i :=
          Finset.sum_nonneg fun i _ => by positivity
        nlinarith
      linarith

def convSet : Set ℝ := {x : ℝ | 0 ≤ x ∧ Summable fun n => (f n : ℝ) * x ^ n}

noncomputable def R : ℝ := sSup convSet

lemma mem_convSet_inv128 : (1 / 128 : ℝ) ∈ convSet := by
  refine ⟨by norm_num, ?_⟩
  have hgeom : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine hgeom.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
  calc (f n : ℝ) * (1 / 128 : ℝ) ^ n
      ≤ (64 : ℝ) ^ n * (1 / 128 : ℝ) ^ n := by gcongr; exact f_le_pow64 n
    _ = (1 / 2 : ℝ) ^ n := by rw [← mul_pow]; norm_num

lemma convSet_le_quarter {x : ℝ} (hx : x ∈ convSet) : x ≤ 1 / 4 := by
  have heq := F_R_eq hx.1 hx.2
  have hg := summable_g_of_summable_f hx.1 hx.2
  have hGnn : 0 ≤ G_R x := tsum_nonneg fun n => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1 n)
  have hH : x + G_R x = F_R x - (F_R x) ^ 2 := by linarith
  have hquad : F_R x - (F_R x) ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (F_R x - 1 / 2)]
  linarith

lemma convSet_bddAbove : BddAbove convSet := ⟨1 / 4, fun _ hx => convSet_le_quarter hx⟩

lemma R_ge_inv128 : (1 / 128 : ℝ) ≤ R :=
  le_csSup convSet_bddAbove mem_convSet_inv128

lemma R_pos : 0 < R := lt_of_lt_of_le (by norm_num) R_ge_inv128

lemma R_le_quarter : R ≤ 1 / 4 :=
  csSup_le ⟨1 / 128, mem_convSet_inv128⟩ (fun _ hx => convSet_le_quarter hx)

lemma partial_sum_R_le_half (N : ℕ) :
    ∑ n ∈ Finset.range N, (f n : ℝ) * R ^ n ≤ 1 / 2 := by
  by_contra hgt
  push_neg at hgt
  set S : ℝ → ℝ := fun x => ∑ n ∈ Finset.range N, (f n : ℝ) * x ^ n
  have hcont : Continuous S := by
    refine continuous_finset_sum _ fun n _ => ?_
    exact continuous_const.mul (continuous_pow n)
  have hopen : IsOpen {x : ℝ | 1 / 2 < S x} := isOpen_lt continuous_const hcont
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen R hgt
  obtain ⟨x, hxS, hlt⟩ := exists_lt_of_lt_csSup ⟨1 / 128, mem_convSet_inv128⟩
    (show R - ε < R by linarith)
  have hxR : x ≤ R := le_csSup convSet_bddAbove hxS
  have hdist : dist x R < ε := by
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    linarith
  have hSx_gt : 1 / 2 < S x := hball hdist
  have hHeq := F_R_eq hxS.1 hxS.2
  have hg := summable_g_of_summable_f hxS.1 hxS.2
  have hHx : H_R x ≤ 1 / 4 := by rw [H_R]; nlinarith [sq_nonneg (F_R x - 1 / 2)]
  have hSx_le : S x ≤ 1 / 2 := partial_sum_le_half hxS.1 hg hHx N
  linarith

lemma summable_f_R : Summable fun n => (f n : ℝ) * R ^ n :=
  summable_of_sum_range_le (fun n => by positivity [R_pos.le]) partial_sum_R_le_half

lemma F_R_R_le_half : F_R R ≤ 1 / 2 :=
  Real.tsum_le_of_sum_range_le (fun n => by positivity [R_pos.le]) partial_sum_R_le_half

lemma f_mul_R_pow_le_half (n : ℕ) : (f n : ℝ) * R ^ n ≤ 1 / 2 := by
  have h1 := summable_f_R.le_tsum n (fun k _ => by positivity [R_pos.le])
  exact h1.trans F_R_R_le_half

lemma f_le_half_inv_R_pow (n : ℕ) : (f n : ℝ) ≤ (1 / 2 : ℝ) * (R⁻¹) ^ n := by
  have h := f_mul_R_pow_le_half n
  have hRpow : 0 < R ^ n := pow_pos R_pos n
  calc (f n : ℝ) = ((f n : ℝ) * R ^ n) * (R⁻¹) ^ n := by
        rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ R_pos.ne', one_pow, mul_one]
    _ ≤ (1 / 2 : ℝ) * (R⁻¹) ^ n :=
        mul_le_mul_of_nonneg_right h (pow_nonneg (inv_nonneg.mpr R_pos.le) n)

lemma inv_R_ge_four : 4 ≤ R⁻¹ := by
  rw [le_inv_comm₀ (by norm_num) R_pos]
  have h4 : (4 : ℝ)⁻¹ = 1 / 4 := by norm_num
  rw [h4]
  exact R_le_quarter

lemma g_le_bound (n : ℕ) (hn : 2 ≤ n) :
    (g n : ℝ) ≤ (n : ℝ) / 4 * (R⁻¹) ^ (n / 2 + 2) := by
  rw [g]
  have hle1 : ¬ n ≤ 1 := by omega
  simp only [hle1, ↓reduceIte, Nat.cast_sum, Nat.cast_mul]
  have hinv_ge1 : (1 : ℝ) ≤ R⁻¹ := by linarith [inv_R_ge_four]
  have hterm : ∀ d ∈ (Nat.divisors n).filter (fun d => 1 < d ∧ d < n),
      (f d : ℝ) * (f (n / d) : ℝ) ≤ (1 / 4 : ℝ) * (R⁻¹) ^ (n / 2 + 2) := by
    intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rcases hd with ⟨⟨hdvd, _⟩, h1, h2⟩
    have h1' := f_le_half_inv_R_pow d
    have h2' := f_le_half_inv_R_pow (n / d)
    have hmul := mul_le_mul h1' h2' (by positivity) (by positivity)
    calc (f d : ℝ) * (f (n / d) : ℝ)
        ≤ ((1 / 2 : ℝ) * (R⁻¹) ^ d) * ((1 / 2 : ℝ) * (R⁻¹) ^ (n / d)) := hmul
      _ = (1 / 4 : ℝ) * (R⁻¹) ^ (d + n / d) := by rw [pow_add]; ring
      _ ≤ (1 / 4 : ℝ) * (R⁻¹) ^ (n / 2 + 2) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hinv_ge1 (divisor_add_le n d hdvd h1 h2)) (by norm_num)
  have hcard : (((Nat.divisors n).filter fun d => 1 < d ∧ d < n).card : ℝ) ≤ (n : ℝ) := by
    have hsub : ((Nat.divisors n).filter fun d => 1 < d ∧ d < n) ⊆ Finset.range n := by
      intro d hd; simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢; exact hd.2.2
    exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
  calc ∑ d ∈ (Nat.divisors n).filter (fun d => 1 < d ∧ d < n), (f d : ℝ) * (f (n / d) : ℝ)
      ≤ ∑ _d ∈ (Nat.divisors n).filter (fun d => 1 < d ∧ d < n),
          (1 / 4 : ℝ) * (R⁻¹) ^ (n / 2 + 2) := Finset.sum_le_sum hterm
    _ = (((Nat.divisors n).filter fun d => 1 < d ∧ d < n).card : ℝ) *
          ((1 / 4 : ℝ) * (R⁻¹) ^ (n / 2 + 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * ((1 / 4 : ℝ) * (R⁻¹) ^ (n / 2 + 2)) := by gcongr
    _ = (n : ℝ) / 4 * (R⁻¹) ^ (n / 2 + 2) := by ring

lemma R_lt_sqrt_R : R < Real.sqrt R := by
  have h1 : R < 1 := by linarith [R_le_quarter]
  have h2 : R ^ 2 < R := by nlinarith [R_pos]
  calc R = Real.sqrt (R ^ 2) := (Real.sqrt_sq R_pos.le).symm
    _ < Real.sqrt R := Real.sqrt_lt_sqrt (sq_nonneg R) h2

lemma inv_R_pow_half_le (n : ℕ) : (R⁻¹) ^ (n / 2) ≤ (Real.sqrt R)⁻¹ ^ n := by
  have hs_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr R_pos
  have hs_le : Real.sqrt R ≤ 1 := by
    have h := Real.sqrt_le_sqrt (show R ≤ 1 by linarith [R_le_quarter])
    rwa [Real.sqrt_one] at h
  have h1 : (1 : ℝ) ≤ (Real.sqrt R)⁻¹ := (one_le_inv₀ hs_pos).mpr hs_le
  have hRinv : R⁻¹ = ((Real.sqrt R)⁻¹) ^ 2 := by
    rw [inv_pow, Real.sq_sqrt R_pos.le]
  rw [hRinv, ← pow_mul]
  exact pow_le_pow_right₀ h1 (Nat.mul_div_le n 2)

lemma summable_pow_mul_g_mul_pow (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Real.sqrt R) :
    Summable fun n : ℕ => (n : ℝ) ^ k * (g n : ℝ) * r ^ n := by
  have hq0 : 0 ≤ r / Real.sqrt R := by positivity
  have hq1 : r / Real.sqrt R < 1 := (div_lt_one (Real.sqrt_pos.mpr R_pos)).mpr hr
  have hbase : Summable fun n : ℕ => (n : ℝ) ^ (k + 1) * (r / Real.sqrt R) ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one (k + 1) (by
      rw [Real.norm_of_nonneg hq0]; exact hq1)
  have hscaled := hbase.mul_left ((1 / 4 : ℝ) * (R⁻¹) ^ 2)
  refine hscaled.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
  by_cases hn : n ≤ 1
  · have hg0 : g n = 0 := by simp [g, hn]
    rw [hg0]; simp; positivity
  · have hn2 : 2 ≤ n := by omega
    have hgb := g_le_bound n hn2
    have hhalf := inv_R_pow_half_le n
    calc (n : ℝ) ^ k * (g n : ℝ) * r ^ n
        ≤ (n : ℝ) ^ k * ((n : ℝ) / 4 * (R⁻¹) ^ (n / 2 + 2)) * r ^ n := by gcongr
      _ = ((1 / 4 : ℝ) * (R⁻¹) ^ 2) * ((n : ℝ) ^ (k + 1) * ((R⁻¹) ^ (n / 2) * r ^ n)) := by
          rw [pow_add, pow_succ]; ring
      _ ≤ ((1 / 4 : ℝ) * (R⁻¹) ^ 2) * ((n : ℝ) ^ (k + 1) * ((Real.sqrt R)⁻¹ ^ n * r ^ n)) := by
          gcongr
      _ = ((1 / 4 : ℝ) * (R⁻¹) ^ 2) * ((n : ℝ) ^ (k + 1) * (r / Real.sqrt R) ^ n) := by
          have hdp : (r / Real.sqrt R) ^ n = (Real.sqrt R)⁻¹ ^ n * r ^ n := by
            rw [div_eq_mul_inv, mul_pow, mul_comm]
          rw [hdp]

lemma summable_g_of_lt_sqrt_R {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Real.sqrt R) :
    Summable fun n => (g n : ℝ) * r ^ n := by
  simpa using summable_pow_mul_g_mul_pow 0 hr0 hr

lemma continuousOn_H_R {r₀ : ℝ} (hr0 : 0 ≤ r₀) (hr : r₀ < Real.sqrt R) :
    ContinuousOn H_R (Set.Icc 0 r₀) := by
  refine continuousOn_id.add ?_
  refine continuousOn_tsum (u := fun n => (g n : ℝ) * r₀ ^ n)
    (fun n => (continuous_const.mul (continuous_pow n)).continuousOn)
    (summable_g_of_lt_sqrt_R hr0 hr)
    (fun n x hx => ?_)
  have hx0 : 0 ≤ x := hx.1
  rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 n))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx.2 n) (Nat.cast_nonneg _)

lemma H_R_R_eq_quarter : H_R R = 1 / 4 := by
  have heq := F_R_eq R_pos.le summable_f_R
  have hle : H_R R ≤ 1 / 4 := by rw [H_R]; nlinarith [sq_nonneg (F_R R - 1 / 2)]
  by_contra hne
  have hlt : H_R R < 1 / 4 := lt_of_le_of_ne hle hne
  set r₀ : ℝ := (R + Real.sqrt R) / 2 with hr0_def
  have hR_lt_r0 : R < r₀ := by linarith [R_lt_sqrt_R]
  have hr0_lt : r₀ < Real.sqrt R := by linarith [R_lt_sqrt_R]
  have hcont := continuousOn_H_R (by linarith [R_pos]) hr0_lt
  have hmem : R ∈ Set.Icc 0 r₀ := ⟨R_pos.le, hR_lt_r0.le⟩
  have hnhds : {x ∈ Set.Icc 0 r₀ | H_R x < 1 / 4} ∈ nhdsWithin R (Set.Icc 0 r₀) := by
    have hpre : H_R ⁻¹' Set.Iio (1 / 4) ∈ nhdsWithin R (Set.Icc 0 r₀) :=
      hcont.continuousWithinAt hmem (Iio_mem_nhds hlt)
    filter_upwards [hpre, self_mem_nhdsWithin] with y hy1 hy2
    exact ⟨hy2, hy1⟩
  rw [Metric.mem_nhdsWithin_iff] at hnhds
  obtain ⟨ε, hε, hsub⟩ := hnhds
  set x : ℝ := min (R + ε / 2) r₀
  have hRx : R < x := lt_min (by linarith) hR_lt_r0
  have hx_mem : x ∈ Set.Icc 0 r₀ := ⟨by linarith [R_pos], min_le_right _ _⟩
  have hx_ball : x ∈ Metric.ball R ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
    linarith [min_le_left (R + ε / 2) r₀]
  have hHx : H_R x < 1 / 4 := (hsub ⟨hx_ball, hx_mem⟩).2
  have hgx : Summable fun n => (g n : ℝ) * x ^ n :=
    summable_g_of_lt_sqrt_R hx_mem.1 (lt_of_le_of_lt hx_mem.2 hr0_lt)
  have hfx : Summable fun n => (f n : ℝ) * x ^ n :=
    summable_of_sum_range_le (fun n => by positivity [hx_mem.1])
      (partial_sum_le_half hx_mem.1 hgx hHx.le)
  have hx_le_R : x ≤ R := le_csSup convSet_bddAbove ⟨hx_mem.1, hfx⟩
  linarith

lemma R_lt_quarter : R < 1 / 4 := by
  have hg := summable_g_of_summable_f R_pos.le summable_f_R
  have h4 : (g 4 : ℝ) * R ^ 4 ≤ G_R R := hg.le_tsum 4 (fun n _ => by positivity [R_pos.le])
  rw [g_four, Nat.cast_one, one_mul] at h4
  have hR4 : 0 < R ^ 4 := pow_pos R_pos 4
  have hHR := H_R_R_eq_quarter
  rw [H_R] at hHR
  linarith

lemma F_R_R_eq_half : F_R R = 1 / 2 := by
  have heq := F_R_eq R_pos.le summable_f_R
  have hHR := H_R_R_eq_quarter
  rw [H_R] at hHR
  nlinarith

lemma F_R_lt_half {x : ℝ} (hx0 : 0 ≤ x) (hx : x < R) : F_R x < 1 / 2 := by
  have hfx : Summable fun n => (f n : ℝ) * x ^ n :=
    summable_f_R.of_nonneg_of_le (fun n => by positivity) (fun n => by gcongr)
  have hdiff : 0 < (f 1 : ℝ) * R ^ 1 - (f 1 : ℝ) * x ^ 1 := by
    simp [f_one]; linarith
  have hlt : F_R x < F_R R := by
    rw [F_R, F_R]
    exact Summable.tsum_lt_tsum (i := 1) (fun n => by gcongr)
      (by simp [f_one]; exact hx) hfx summable_f_R
  linarith [F_R_R_eq_half]

/-! ### Part 3: Complex power series F_C, H_C, H'_C, H''_C, W_C, Q_C -/

noncomputable def F_C (z : ℂ) : ℂ := ∑' n : ℕ, (f n : ℂ) * z ^ n
noncomputable def F'_C (z : ℂ) : ℂ := ∑' n : ℕ, (n : ℂ) * (f n : ℂ) * z ^ (n - 1)
noncomputable def F''_C (z : ℂ) : ℂ := ∑' n : ℕ, (n : ℂ) * ((n - 1 : ℕ) : ℂ) * (f n : ℂ) * z ^ (n - 2)

noncomputable def G_C (z : ℂ) : ℂ := ∑' n : ℕ, (g n : ℂ) * z ^ n
noncomputable def H_C (z : ℂ) : ℂ := z + G_C z
noncomputable def H'_C (z : ℂ) : ℂ := 1 + ∑' n : ℕ, (n : ℂ) * (g n : ℂ) * z ^ (n - 1)
noncomputable def H''_C (z : ℂ) : ℂ := ∑' n : ℕ, (n : ℂ) * ((n - 1 : ℕ) : ℂ) * (g n : ℂ) * z ^ (n - 2)

noncomputable def W_C (z : ℂ) : ℂ := 1 - 2 * F_C z

noncomputable def Q_C (z : ℂ) : ℂ :=
  1 + ∑' n : ℕ, (g n : ℂ) * ∑ k ∈ Finset.range n, (R : ℂ) ^ k * z ^ (n - 1 - k)

noncomputable def H'_R_val : ℝ := 1 + ∑' n : ℕ, (n : ℝ) * (g n : ℝ) * R ^ (n - 1)
noncomputable def H''_R_val : ℝ := ∑' n : ℕ, (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (g n : ℝ) * R ^ (n - 2)

lemma summable_f_norm_of_lt_R {z : ℂ} (hz : ‖z‖ < R) :
    Summable fun n => ‖(f n : ℂ) * z ^ n‖ := by
  refine summable_f_R.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  gcongr

lemma summable_pow_f_of_lt_R (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < R) :
    Summable fun n : ℕ => (n : ℝ) ^ k * (f n : ℝ) * r ^ n := by
  have hq0 : 0 ≤ r / R := by positivity [R_pos]
  have hq1 : r / R < 1 := (div_lt_one R_pos).mpr hr
  have hbase : Summable fun n : ℕ => (n : ℝ) ^ k * (r / R) ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one k (by rw [Real.norm_of_nonneg hq0]; exact hq1)
  refine (hbase.mul_left (1 / 2 : ℝ)).of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
  calc (n : ℝ) ^ k * (f n : ℝ) * r ^ n
      ≤ (n : ℝ) ^ k * ((1 / 2 : ℝ) * (R⁻¹) ^ n) * r ^ n := by
        gcongr; exact f_le_half_inv_R_pow n
    _ = (1 / 2 : ℝ) * ((n : ℝ) ^ k * (r / R) ^ n) := by
        have hdp : (r / R) ^ n = r ^ n * (R⁻¹) ^ n := by rw [div_eq_mul_inv, mul_pow]
        rw [hdp]; ring

lemma summable_g_deriv_norm {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Real.sqrt R) :
    Summable fun n : ℕ => (n : ℝ) * (g n : ℝ) * r ^ (n - 1) := by
  by_cases hr' : r = 0
  · subst hr'
    have h0 : (fun n : ℕ => (n : ℝ) * (g n : ℝ) * (0 : ℝ) ^ (n - 1)) = 0 := by
      ext n
      rcases n with _ | _ | k
      · simp [g_zero]
      · simp [g_one]
      · simp
    rw [h0]; exact summable_zero
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr')
    have h := (summable_pow_mul_g_mul_pow 1 hr0 hr).mul_right r⁻¹
    refine h.congr fun n => ?_
    rcases n with _ | k
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]
      field_simp

lemma summable_g_deriv2_norm {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Real.sqrt R) :
    Summable fun n : ℕ => (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (g n : ℝ) * r ^ (n - 2) := by
  by_cases hr' : r = 0
  · subst hr'
    have h0 : ∀ n : ℕ, 3 ≤ n →
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (g n : ℝ) * (0 : ℝ) ^ (n - 2) = 0 := by
      intro n hn
      have : n - 2 ≠ 0 := by omega
      simp [zero_pow this]
    exact summable_of_ne_finset_zero (s := Finset.range 3) fun n hn => by
      simp only [Finset.mem_range, not_lt] at hn
      exact h0 n hn
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr')
    have h := (summable_pow_mul_g_mul_pow 2 hr0 hr).mul_right (r⁻¹ ^ 2)
    refine h.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    rcases n with _ | _ | k
    · simp [g_zero]
    · simp [g_one]
    · have hle : ((k + 2 - 1 : ℕ) : ℝ) ≤ (k + 2 : ℝ) := by exact_mod_cast (by omega : k + 2 - 1 ≤ k + 2)
      have hpow : r ^ k = r ^ (k + 2) * r⁻¹ ^ 2 := by
        rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hrpos.ne', one_pow, mul_one]
      calc ((k + 2 : ℕ) : ℝ) * ((k + 2 - 1 : ℕ) : ℝ) * (g (k + 2) : ℝ) * r ^ (k + 2 - 2)
          ≤ ((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * (g (k + 2) : ℝ) * r ^ k := by
            simp only [Nat.add_sub_cancel]; gcongr; omega
        _ = ((k + 2 : ℕ) : ℝ) ^ 2 * (g (k + 2) : ℝ) * r ^ (k + 2) * r⁻¹ ^ 2 := by
            rw [hpow, sq]; ring

lemma summable_g_sq_mul_R_pow :
    Summable fun n : ℕ => (n : ℝ) ^ 2 * (g n : ℝ) * R ^ (n - 2) := by
  have h := (summable_pow_mul_g_mul_pow 2 R_pos.le R_lt_sqrt_R).mul_right (R⁻¹ ^ 2)
  refine h.of_nonneg_of_le
    (fun n => mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (pow_nonneg R_pos.le _))
    (fun n => ?_)
  rcases n with _ | _ | k
  · simp [g_zero]
  · simp [g_one]
  · have hk : k + 1 + 1 - 2 = k := by omega
    rw [hk]
    have hpow : R ^ (k + 1 + 1) * R⁻¹ ^ 2 = R ^ k := by
      have hRR := mul_inv_cancel₀ R_pos.ne'
      calc R ^ (k + 1 + 1) * R⁻¹ ^ 2 = R ^ k * (R * R⁻¹) ^ 2 := by ring
        _ = R ^ k := by rw [hRR, one_pow, mul_one]
    exact le_of_eq (by rw [← hpow]; ring)

lemma hasDerivAt_H_C {z : ℂ} (hz : ‖z‖ < Real.sqrt R) :
    HasDerivAt H_C (H'_C z) z := by
  set r₀ : ℝ := (max ‖z‖ R + Real.sqrt R) / 2 with hr0_def
  have hz_lt_r0 : ‖z‖ < r₀ := by
    have : max ‖z‖ R < Real.sqrt R := max_lt hz R_lt_sqrt_R
    linarith [le_max_left ‖z‖ R]
  have hr0_pos : 0 < r₀ := lt_of_le_of_lt (norm_nonneg z) hz_lt_r0
  have hr0_lt : r₀ < Real.sqrt R := by
    have : max ‖z‖ R < Real.sqrt R := max_lt hz R_lt_sqrt_R
    linarith
  have hG : HasDerivAt G_C (∑' n : ℕ, (n : ℂ) * (g n : ℂ) * z ^ (n - 1)) z := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (n : ℕ) (w : ℂ) => (g n : ℂ) * w ^ n)
      (g' := fun (n : ℕ) (w : ℂ) => (n : ℂ) * (g n : ℂ) * w ^ (n - 1))
      (u := fun n : ℕ => (n : ℝ) * (g n : ℝ) * r₀ ^ (n - 1))
      (t := Metric.ball (0 : ℂ) r₀) (y₀ := 0)
      (summable_g_deriv_norm hr0_pos.le hr0_lt)
      Metric.isOpen_ball (convex_ball (0 : ℂ) r₀).isPreconnected
      (fun n y _ => ?_) (fun n y hy => ?_)
      (Metric.mem_ball_self hr0_pos)
      (by
        refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
        simp only [Finset.mem_singleton] at hn
        simp [zero_pow hn])
      (by simpa [Metric.mem_ball] using hz_lt_r0)
    · have hd := (hasDerivAt_pow n y).const_mul (g n : ℂ)
      exact hd.congr_deriv (by ring)
    · rw [Metric.mem_ball, dist_zero_right] at hy
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
      gcongr
  exact (hasDerivAt_id z).fun_add hG

lemma hasDerivAt_H'_C {z : ℂ} (hz : ‖z‖ < Real.sqrt R) :
    HasDerivAt H'_C (H''_C z) z := by
  set r₀ : ℝ := (max ‖z‖ R + Real.sqrt R) / 2 with hr0_def
  have hz_lt_r0 : ‖z‖ < r₀ := by
    have : max ‖z‖ R < Real.sqrt R := max_lt hz R_lt_sqrt_R
    linarith [le_max_left ‖z‖ R]
  have hr0_pos : 0 < r₀ := lt_of_le_of_lt (norm_nonneg z) hz_lt_r0
  have hr0_lt : r₀ < Real.sqrt R := by
    have : max ‖z‖ R < Real.sqrt R := max_lt hz R_lt_sqrt_R
    linarith
  have hsum : HasDerivAt (fun w => ∑' n : ℕ, (n : ℂ) * (g n : ℂ) * w ^ (n - 1)) (H''_C z) z := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (n : ℕ) (w : ℂ) => (n : ℂ) * (g n : ℂ) * w ^ (n - 1))
      (g' := fun (n : ℕ) (w : ℂ) => (n : ℂ) * ((n - 1 : ℕ) : ℂ) * (g n : ℂ) * w ^ (n - 2))
      (u := fun n : ℕ => (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (g n : ℝ) * r₀ ^ (n - 2))
      (t := Metric.ball (0 : ℂ) r₀) (y₀ := 0)
      (summable_g_deriv2_norm hr0_pos.le hr0_lt)
      Metric.isOpen_ball (convex_ball (0 : ℂ) r₀).isPreconnected
      (fun n y _ => ?_) (fun n y hy => ?_)
      (Metric.mem_ball_self hr0_pos)
      (by
        refine summable_of_ne_finset_zero (s := Finset.range 2) fun n hn => ?_
        simp only [Finset.mem_range, not_lt] at hn
        have : n - 1 ≠ 0 := by omega
        simp [zero_pow this])
      (by simpa [Metric.mem_ball] using hz_lt_r0)
    · have hd := (hasDerivAt_pow (n - 1) y).const_mul ((n : ℂ) * (g n : ℂ))
      exact hd.congr_deriv (by rw [show n - 1 - 1 = n - 2 by omega]; ring)
    · rw [Metric.mem_ball, dist_zero_right] at hy
      rw [norm_mul, norm_mul, norm_mul, norm_pow,
        Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
      gcongr
  have hfin := (hasDerivAt_const z (1 : ℂ)).fun_add hsum
  rw [zero_add] at hfin
  exact hfin

lemma hasDerivAt_F_C {z : ℂ} (hz : ‖z‖ < R) : HasDerivAt F_C (F'_C z) z := by
  set r₀ : ℝ := (‖z‖ + R) / 2 with hr0_def
  have hz_lt_r0 : ‖z‖ < r₀ := by linarith
  have hr0_pos : 0 < r₀ := lt_of_le_of_lt (norm_nonneg z) hz_lt_r0
  have hr0_lt : r₀ < R := by linarith
  have hu : Summable fun n : ℕ => (n : ℝ) * (f n : ℝ) * r₀ ^ (n - 1) := by
    have h := (summable_pow_f_of_lt_R 1 hr0_pos.le hr0_lt).mul_right r₀⁻¹
    refine h.congr fun n => ?_
    rcases n with _ | k
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ, pow_one]
      field_simp
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : ℕ) (w : ℂ) => (f n : ℂ) * w ^ n)
    (g' := fun (n : ℕ) (w : ℂ) => (n : ℂ) * (f n : ℂ) * w ^ (n - 1))
    (u := fun n : ℕ => (n : ℝ) * (f n : ℝ) * r₀ ^ (n - 1))
    (t := Metric.ball (0 : ℂ) r₀) (y₀ := 0) hu
    Metric.isOpen_ball (convex_ball (0 : ℂ) r₀).isPreconnected
    (fun n y _ => ?_) (fun n y hy => ?_)
    (Metric.mem_ball_self hr0_pos)
    (by
      refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
      simp only [Finset.mem_singleton] at hn; simp [zero_pow hn])
    (by simpa [Metric.mem_ball] using hz_lt_r0)
  · have hd := (hasDerivAt_pow n y).const_mul (f n : ℂ)
    exact hd.congr_deriv (by ring)
  · rw [Metric.mem_ball, dist_zero_right] at hy
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    gcongr

lemma hasDerivAt_F'_C {z : ℂ} (hz : ‖z‖ < R) : HasDerivAt F'_C (F''_C z) z := by
  set r₀ : ℝ := (‖z‖ + R) / 2 with hr0_def
  have hz_lt_r0 : ‖z‖ < r₀ := by linarith
  have hr0_pos : 0 < r₀ := lt_of_le_of_lt (norm_nonneg z) hz_lt_r0
  have hr0_lt : r₀ < R := by linarith
  have hu : Summable fun n : ℕ => (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (f n : ℝ) * r₀ ^ (n - 2) := by
    have h := (summable_pow_f_of_lt_R 2 hr0_pos.le hr0_lt).mul_right (r₀⁻¹ ^ 2)
    refine h.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    rcases n with _ | _ | k
    · simp
    · simp; positivity
    · have hle : ((k + 2 - 1 : ℕ) : ℝ) ≤ (k + 2 : ℝ) := by exact_mod_cast (by omega : k + 2 - 1 ≤ k + 2)
      have hpow : r₀ ^ k = r₀ ^ (k + 2) * r₀⁻¹ ^ 2 := by
        rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hr0_pos.ne', one_pow, mul_one]
      calc ((k + 2 : ℕ) : ℝ) * ((k + 2 - 1 : ℕ) : ℝ) * (f (k + 2) : ℝ) * r₀ ^ (k + 2 - 2)
          ≤ ((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * (f (k + 2) : ℝ) * r₀ ^ k := by
            simp only [Nat.add_sub_cancel]; gcongr; omega
        _ = ((k + 2 : ℕ) : ℝ) ^ 2 * (f (k + 2) : ℝ) * r₀ ^ (k + 2) * r₀⁻¹ ^ 2 := by
            rw [hpow, sq]; ring
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : ℕ) (w : ℂ) => (n : ℂ) * (f n : ℂ) * w ^ (n - 1))
    (g' := fun (n : ℕ) (w : ℂ) => (n : ℂ) * ((n - 1 : ℕ) : ℂ) * (f n : ℂ) * w ^ (n - 2))
    (u := fun n : ℕ => (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (f n : ℝ) * r₀ ^ (n - 2))
    (t := Metric.ball (0 : ℂ) r₀) (y₀ := 0) hu
    Metric.isOpen_ball (convex_ball (0 : ℂ) r₀).isPreconnected
    (fun n y _ => ?_) (fun n y hy => ?_)
    (Metric.mem_ball_self hr0_pos)
    (by
      refine summable_of_ne_finset_zero (s := Finset.range 2) fun n hn => ?_
      simp only [Finset.mem_range, not_lt] at hn
      have : n - 1 ≠ 0 := by omega
      simp [zero_pow this])
    (by simpa [Metric.mem_ball] using hz_lt_r0)
  · have hd := (hasDerivAt_pow (n - 1) y).const_mul ((n : ℂ) * (f n : ℂ))
    exact hd.congr_deriv (by rw [show n - 1 - 1 = n - 2 by omega]; ring)
  · rw [Metric.mem_ball, dist_zero_right] at hy
    rw [norm_mul, norm_mul, norm_mul, norm_pow,
      Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
    gcongr

lemma F_C_eq {z : ℂ} (hz : ‖z‖ < R) : F_C z = z + (F_C z) ^ 2 + G_C z := by
  have hfnorm := summable_f_norm_of_lt_R hz
  have hf := hfnorm.of_norm
  have hgnorm : Summable fun n => ‖(g n : ℂ) * z ^ n‖ := by
    refine hfnorm.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    gcongr; exact_mod_cast g_le_f n
  have hg := hgnorm.of_norm
  have hsq : (F_C z) ^ 2 =
      ∑' n : ℕ, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, ((f ij.1 : ℂ) * z ^ ij.1) * ((f ij.2 : ℂ) * z ^ ij.2) := by
    rw [sq, F_C, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfnorm hfnorm]
  have hsq_sum : Summable fun n : ℕ =>
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, ((f ij.1 : ℂ) * z ^ ij.1) * ((f ij.2 : ℂ) * z ^ ij.2) :=
    (summable_norm_sum_mul_antidiagonal_of_summable_norm hfnorm hfnorm).of_norm
  have hsq_eq : (fun n : ℕ => ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      ((f ij.1 : ℂ) * z ^ ij.1) * ((f ij.2 : ℂ) * z ^ ij.2)) =
      (fun n : ℕ => (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, (f ij.1 : ℂ) * (f ij.2 : ℂ)) * z ^ n) := by
    ext n
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rw [← hij, pow_add]; ring
  rw [hsq_eq] at hsq hsq_sum
  have hcomb := hsq_sum.add hg
  have hshift_f : F_C z = z + ∑' n : ℕ, (f (n + 2) : ℂ) * z ^ (n + 2) := by
    rw [F_C, ← hf.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ, f_zero, f_one]
  have hshift_c : (F_C z) ^ 2 + G_C z =
      ∑' n : ℕ, (((∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (n + 2), (f ij.1 : ℂ) * (f ij.2 : ℂ)) * z ^ (n + 2)) +
        (g (n + 2) : ℂ) * z ^ (n + 2)) := by
    rw [hsq, G_C, ← hsq_sum.tsum_add hg, ← hcomb.sum_add_tsum_nat_add 2]
    have h0 : Finset.HasAntidiagonal.antidiagonal 0 = {(0, 0)} := by decide
    have h1 : Finset.HasAntidiagonal.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    simp [Finset.sum_range_succ, h0, h1, f_zero, g_zero, g_one]
  have key : ∑' n : ℕ, (f (n + 2) : ℂ) * z ^ (n + 2) = (F_C z) ^ 2 + G_C z := by
    rw [hshift_c]
    refine tsum_congr fun n => ?_
    have hrecC : (f (n + 2) : ℂ) =
        (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (n + 2), (f ij.1 : ℂ) * (f ij.2 : ℂ)) + (g (n + 2) : ℂ) := by
      exact_mod_cast f_eq_antidiagonal (n + 2) (by omega)
    rw [hrecC, add_mul]
  rw [add_assoc, ← key]
  exact hshift_f

lemma W_C_sq {z : ℂ} (hz : ‖z‖ < R) : (W_C z) ^ 2 = 1 - 4 * H_C z := by
  have h := F_C_eq hz
  rw [W_C, H_C]
  linear_combination (-4 : ℂ) * h

lemma W_C_ne_zero {z : ℂ} (hz : ‖z‖ < R) : W_C z ≠ 0 := by
  intro h0
  have hsq := W_C_sq hz
  rw [h0, zero_pow two_ne_zero] at hsq
  have hH : H_C z = 1 / 4 := by linear_combination (1 / 4 : ℂ) * hsq
  have hgnorm : Summable fun n => ‖(g n : ℂ) * z ^ n‖ := by
    refine (summable_g_of_lt_sqrt_R R_pos.le R_lt_sqrt_R).of_nonneg_of_le
      (fun n => norm_nonneg _) (fun n => ?_)
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    gcongr
  have hleG : ‖G_C z‖ ≤ G_R R := by
    calc ‖G_C z‖ ≤ ∑' n : ℕ, ‖(g n : ℂ) * z ^ n‖ := norm_tsum_le_tsum_norm hgnorm
      _ ≤ ∑' n : ℕ, (g n : ℝ) * R ^ n := by
          refine Summable.tsum_le_tsum (fun n => ?_) hgnorm
            (summable_g_of_lt_sqrt_R R_pos.le R_lt_sqrt_R)
          rw [norm_mul, norm_pow, Complex.norm_natCast]
          gcongr
  have hnorm : ‖H_C z‖ < H_R R := by
    rw [H_C, H_R]
    calc ‖z + G_C z‖ ≤ ‖z‖ + ‖G_C z‖ := norm_add_le _ _
      _ < R + G_R R := by linarith
  rw [hH, H_R_R_eq_quarter] at hnorm
  norm_num at hnorm

lemma F'_C_eq {z : ℂ} (hz : ‖z‖ < R) : F'_C z = H'_C z / W_C z := by
  have hW : HasDerivAt W_C (-2 * F'_C z) z := by
    have h1 := (hasDerivAt_const z (1 : ℂ)).fun_sub ((hasDerivAt_F_C hz).const_mul (2 : ℂ))
    exact h1.congr_deriv (by ring)
  have hsq1 : HasDerivAt (fun w => (W_C w) ^ 2) (2 * W_C z * (-2 * F'_C z)) z := by
    have h := hW.fun_mul hW
    have hsq : (fun w => (W_C w) ^ 2) = fun w => W_C w * W_C w := by ext w; rw [sq]
    rw [hsq]
    exact h.congr_deriv (by ring)
  have hsq2 : HasDerivAt (fun w => 1 - 4 * H_C w) (-4 * H'_C z) z := by
    have h1 := (hasDerivAt_const z (1 : ℂ)).fun_sub ((hasDerivAt_H_C (hz.trans R_lt_sqrt_R)).const_mul (4 : ℂ))
    exact h1.congr_deriv (by ring)
  have heq_ev : (fun w => (W_C w) ^ 2) =ᶠ[𝓝 z] (fun w => 1 - 4 * H_C w) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (show z ∈ Metric.ball (0 : ℂ) R by simpa [Metric.mem_ball] using hz)] with w hw
    exact W_C_sq (by simpa [Metric.mem_ball] using hw)
  have hderiv := (hsq1.congr_of_eventuallyEq heq_ev.symm).unique hsq2
  have hWne := W_C_ne_zero hz
  rw [eq_div_iff hWne]
  linear_combination -hderiv / 4

lemma F''_C_eq {z : ℂ} (hz : ‖z‖ < R) :
    F''_C z = H''_C z / W_C z + 2 * (H'_C z) ^ 2 / (W_C z) ^ 3 := by
  have hW : HasDerivAt W_C (-2 * F'_C z) z := by
    have h1 := (hasDerivAt_const z (1 : ℂ)).fun_sub ((hasDerivAt_F_C hz).const_mul (2 : ℂ))
    exact h1.congr_deriv (by ring)
  have hprod : HasDerivAt (fun w => W_C w * F'_C w) ((-2 * F'_C z) * F'_C z + W_C z * F''_C z) z :=
    hW.fun_mul (hasDerivAt_F'_C hz)
  have hH' := hasDerivAt_H'_C (hz.trans R_lt_sqrt_R)
  have heq_ev : (fun w => W_C w * F'_C w) =ᶠ[𝓝 z] H'_C := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (show z ∈ Metric.ball (0 : ℂ) R by simpa [Metric.mem_ball] using hz)] with w hw
    have hw' : ‖w‖ < R := by simpa [Metric.mem_ball] using hw
    have hWw := W_C_ne_zero hw'
    rw [F'_C_eq hw']
    field_simp
  have hderiv := (hprod.congr_of_eventuallyEq heq_ev.symm).unique hH'
  have hWne := W_C_ne_zero hz
  have hF' := F'_C_eq hz
  rw [hF'] at hderiv
  have h1 : W_C z * F''_C z = H''_C z + 2 * (H'_C z / W_C z) ^ 2 := by
    linear_combination hderiv
  have h2 : F''_C z = (H''_C z + 2 * (H'_C z / W_C z) ^ 2) / W_C z := by
    rw [eq_div_iff hWne, mul_comm]; exact h1
  rw [h2]
  field_simp

lemma geom_sum_sub_eq (a b : ℂ) (n : ℕ) :
    (a - b) * ∑ k ∈ Finset.range n, a ^ k * b ^ (n - 1 - k) = a ^ n - b ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hsplit : ∑ k ∈ Finset.range m, a ^ k * b ^ (m - k) =
        b * ∑ k ∈ Finset.range m, a ^ k * b ^ (m - 1 - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_range] at hk
      have hsub : m - k = (m - 1 - k) + 1 := by omega
      rw [hsub, pow_succ]; ring
    rw [mul_add, hsplit, ← mul_assoc, mul_comm (a - b) b, mul_assoc, ih]
    ring

lemma summable_Q_terms {z : ℂ} (hz : ‖z‖ ≤ R) :
    Summable fun n => ‖(g n : ℂ) * ∑ k ∈ Finset.range n, (R : ℂ) ^ k * z ^ (n - 1 - k)‖ := by
  have hR0 : 0 ≤ R := R_pos.le
  refine (summable_g_deriv_norm R_pos.le R_lt_sqrt_R).of_nonneg_of_le
    (fun n => norm_nonneg _) (fun n => ?_)
  rw [norm_mul, Complex.norm_natCast]
  have hsum : ‖∑ k ∈ Finset.range n, (R : ℂ) ^ k * z ^ (n - 1 - k)‖ ≤ (n : ℝ) * R ^ (n - 1) := by
    calc ‖∑ k ∈ Finset.range n, (R : ℂ) ^ k * z ^ (n - 1 - k)‖
        ≤ ∑ k ∈ Finset.range n, ‖(R : ℂ) ^ k * z ^ (n - 1 - k)‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range n, R ^ (n - 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          simp only [Finset.mem_range] at hk
          rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg R_pos.le]
          have hle : R ^ k * ‖z‖ ^ (n - 1 - k) ≤ R ^ k * R ^ (n - 1 - k) := by gcongr
          rw [← pow_add, Nat.add_sub_of_le (by omega)] at hle
          exact hle
      _ = (n : ℝ) * R ^ (n - 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc (g n : ℝ) * ‖∑ k ∈ Finset.range n, (R : ℂ) ^ k * z ^ (n - 1 - k)‖
      ≤ (g n : ℝ) * ((n : ℝ) * R ^ (n - 1)) := by gcongr
    _ = (n : ℝ) * (g n : ℝ) * R ^ (n - 1) := by ring

lemma continuousOn_Q_C : ContinuousOn Q_C (Metric.closedBall (0 : ℂ) R) := by
  have hR0 : 0 ≤ R := R_pos.le
  refine continuousOn_const.add ?_
  refine continuousOn_tsum (u := fun n : ℕ => (n : ℝ) * (g n : ℝ) * R ^ (n - 1))
    (fun n => by
      refine continuousOn_const.mul (continuousOn_finset_sum _ fun k _ => ?_)
      exact continuousOn_const.mul (continuous_pow _).continuousOn)
    (summable_g_deriv_norm R_pos.le R_lt_sqrt_R)
    (fun n z hz => ?_)
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  rw [norm_mul, Complex.norm_natCast]
  have hsum : ‖∑ k ∈ Finset.range n, (R : ℂ) ^ k * z ^ (n - 1 - k)‖ ≤ (n : ℝ) * R ^ (n - 1) := by
    calc ‖∑ k ∈ Finset.range n, (R : ℂ) ^ k * z ^ (n - 1 - k)‖
        ≤ ∑ k ∈ Finset.range n, ‖(R : ℂ) ^ k * z ^ (n - 1 - k)‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range n, R ^ (n - 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          simp only [Finset.mem_range] at hk
          rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg R_pos.le]
          have hle : R ^ k * ‖z‖ ^ (n - 1 - k) ≤ R ^ k * R ^ (n - 1 - k) := by gcongr
          rw [← pow_add, Nat.add_sub_of_le (by omega)] at hle
          exact hle
      _ = (n : ℝ) * R ^ (n - 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc (g n : ℝ) * ‖∑ k ∈ Finset.range n, (R : ℂ) ^ k * z ^ (n - 1 - k)‖
      ≤ (g n : ℝ) * ((n : ℝ) * R ^ (n - 1)) := by gcongr
    _ = (n : ℝ) * (g n : ℝ) * R ^ (n - 1) := by ring

lemma H_C_R_eq : H_C (R : ℂ) = 1 / 4 := by
  have hG : G_C (R : ℂ) = (G_R R : ℂ) := by
    rw [G_C, G_R, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_; push_cast; rfl
  rw [H_C, hG]
  have hHR := H_R_R_eq_quarter
  rw [H_R] at hHR
  rw [← Complex.ofReal_add, hHR]
  norm_num

lemma one_sub_four_H_C {z : ℂ} (hz : ‖z‖ ≤ R) :
    1 - 4 * H_C z = 4 * ((R : ℂ) - z) * Q_C z := by
  have hQsum := (summable_Q_terms hz).of_norm
  have hGR : Summable fun n => (g n : ℂ) * (R : ℂ) ^ n := by
    refine Summable.of_norm ?_
    simpa [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg R_pos.le] using summable_g_of_lt_sqrt_R R_pos.le R_lt_sqrt_R
  have hGz : Summable fun n => (g n : ℂ) * z ^ n := by
    refine Summable.of_norm ?_
    refine (summable_g_of_lt_sqrt_R R_pos.le R_lt_sqrt_R).of_nonneg_of_le
      (fun n => norm_nonneg _) (fun n => ?_)
    rw [norm_mul, norm_pow, Complex.norm_natCast]; gcongr
  have hdiff : ((R : ℂ) - z) * Q_C z = H_C (R : ℂ) - H_C z := by
    rw [Q_C, mul_add, mul_one, ← tsum_mul_left]
    have hterm : (fun n => ((R : ℂ) - z) * ((g n : ℂ) *
        ∑ k ∈ Finset.range n, (R : ℂ) ^ k * z ^ (n - 1 - k))) =
        (fun n => (g n : ℂ) * (R : ℂ) ^ n - (g n : ℂ) * z ^ n) := by
      ext n
      rw [← mul_assoc, mul_comm ((R : ℂ) - z) (g n : ℂ), mul_assoc, geom_sum_sub_eq]
      ring
    rw [hterm, hGR.tsum_sub hGz, H_C, H_C, G_C, G_C]
    ring
  rw [mul_assoc, hdiff, H_C_R_eq]
  ring

lemma Q_C_R_eq : Q_C (R : ℂ) = H'_C (R : ℂ) := by
  rw [Q_C, H'_C]
  congr 1
  refine tsum_congr fun n => ?_
  have hsum : ∑ k ∈ Finset.range n, (R : ℂ) ^ k * (R : ℂ) ^ (n - 1 - k) =
      (n : ℂ) * (R : ℂ) ^ (n - 1) := by
    calc ∑ k ∈ Finset.range n, (R : ℂ) ^ k * (R : ℂ) ^ (n - 1 - k)
        = ∑ _k ∈ Finset.range n, (R : ℂ) ^ (n - 1) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          simp only [Finset.mem_range] at hk
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
      _ = (n : ℂ) * (R : ℂ) ^ (n - 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum]; ring

lemma H'_C_R_eq_ofReal : H'_C (R : ℂ) = (H'_R_val : ℂ) := by
  rw [H'_C, H'_R_val, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_tsum]
  congr 1
  refine tsum_congr fun n => ?_; push_cast; rfl

lemma H'_R_val_ge_one : 1 ≤ H'_R_val := by
  rw [H'_R_val]
  have hnn : 0 ≤ ∑' n : ℕ, (n : ℝ) * (g n : ℝ) * R ^ (n - 1) :=
    tsum_nonneg fun n => by positivity [R_pos.le]
  linarith

lemma H'_R_val_pos : 0 < H'_R_val := lt_of_lt_of_le zero_lt_one H'_R_val_ge_one

lemma norm_pow_sub_le {z : ℂ} (hz : ‖z‖ ≤ R) (m : ℕ) :
    ‖(R : ℂ) ^ m - z ^ m‖ ≤ (m : ℝ) * R ^ (m - 1) * ‖(R : ℂ) - z‖ := by
  have hR0 : 0 ≤ R := R_pos.le
  rw [← geom_sum_sub_eq (R : ℂ) z m, norm_mul]
  have hsum : ‖∑ k ∈ Finset.range m, (R : ℂ) ^ k * z ^ (m - 1 - k)‖ ≤ (m : ℝ) * R ^ (m - 1) := by
    calc ‖∑ k ∈ Finset.range m, (R : ℂ) ^ k * z ^ (m - 1 - k)‖
        ≤ ∑ k ∈ Finset.range m, ‖(R : ℂ) ^ k * z ^ (m - 1 - k)‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range m, R ^ (m - 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          simp only [Finset.mem_range] at hk
          rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg R_pos.le]
          have hle : R ^ k * ‖z‖ ^ (m - 1 - k) ≤ R ^ k * R ^ (m - 1 - k) := by gcongr
          rw [← pow_add, Nat.add_sub_of_le (by omega)] at hle
          exact hle
      _ = (m : ℝ) * R ^ (m - 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc ‖(R : ℂ) - z‖ * ‖∑ k ∈ Finset.range m, (R : ℂ) ^ k * z ^ (m - 1 - k)‖
      ≤ ‖(R : ℂ) - z‖ * ((m : ℝ) * R ^ (m - 1)) := by gcongr
    _ = (m : ℝ) * R ^ (m - 1) * ‖(R : ℂ) - z‖ := by ring

lemma norm_Q_C_sub_R_le {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖Q_C (R : ℂ) - Q_C z‖ ≤ (∑' n : ℕ, (n : ℝ) ^ 2 * (g n : ℝ) * R ^ (n - 2)) * ‖(R : ℂ) - z‖ := by
  have hR0 : 0 ≤ R := R_pos.le
  have hQR := (summable_Q_terms (by rw [Complex.norm_real, Real.norm_of_nonneg R_pos.le])).of_norm
  have hQz := (summable_Q_terms hz).of_norm
  rw [Q_C, Q_C, add_sub_add_left_eq_sub, ← hQR.tsum_sub hQz]
  have hterm : ∀ n,
      ‖(g n : ℂ) * (∑ k ∈ Finset.range n, (R : ℂ) ^ k * (R : ℂ) ^ (n - 1 - k)) -
        (g n : ℂ) * (∑ k ∈ Finset.range n, (R : ℂ) ^ k * z ^ (n - 1 - k))‖ ≤
      ((n : ℝ) ^ 2 * (g n : ℝ) * R ^ (n - 2)) * ‖(R : ℂ) - z‖ := by
    intro n
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_natCast]
    rcases n with _ | _ | m
    · simp [g_zero]
    · simp [g_one]
    · have hsum : ‖∑ k ∈ Finset.range (m + 2),
          ((R : ℂ) ^ k * (R : ℂ) ^ (m + 1 - k) - (R : ℂ) ^ k * z ^ (m + 1 - k))‖ ≤
          ((m + 2 : ℕ) : ℝ) ^ 2 * R ^ m * ‖(R : ℂ) - z‖ := by
        calc ‖∑ k ∈ Finset.range (m + 2),
              ((R : ℂ) ^ k * (R : ℂ) ^ (m + 1 - k) - (R : ℂ) ^ k * z ^ (m + 1 - k))‖
            ≤ ∑ k ∈ Finset.range (m + 2),
                ‖(R : ℂ) ^ k * ((R : ℂ) ^ (m + 1 - k) - z ^ (m + 1 - k))‖ := by
              refine (norm_sum_le _ _).trans_eq ?_
              refine Finset.sum_congr rfl fun k _ => by rw [mul_sub]
          _ ≤ ∑ _k ∈ Finset.range (m + 2),
                ((m + 2 : ℕ) : ℝ) * R ^ m * ‖(R : ℂ) - z‖ := by
              refine Finset.sum_le_sum fun k hk => ?_
              simp only [Finset.mem_range] at hk
              rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg R_pos.le]
              by_cases hkm : m + 1 - k = 0
              · rw [hkm]; simp; positivity [R_pos.le]
              · have hsub := norm_pow_sub_le hz (m + 1 - k)
                have hpow : R ^ k * R ^ (m + 1 - k - 1) = R ^ m := by
                  rw [← pow_add]; congr 1; omega
                have hle : ((m + 1 - k : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by
                  exact_mod_cast (by omega : m + 1 - k ≤ m + 2)
                calc R ^ k * ‖(R : ℂ) ^ (m + 1 - k) - z ^ (m + 1 - k)‖
                    ≤ R ^ k * (((m + 1 - k : ℕ) : ℝ) * R ^ (m + 1 - k - 1) * ‖(R : ℂ) - z‖) := by
                      gcongr
                  _ = ((m + 1 - k : ℕ) : ℝ) * (R ^ k * R ^ (m + 1 - k - 1)) * ‖(R : ℂ) - z‖ := by
                      ring
                  _ = ((m + 1 - k : ℕ) : ℝ) * R ^ m * ‖(R : ℂ) - z‖ := by rw [hpow]
                  _ ≤ ((m + 2 : ℕ) : ℝ) * R ^ m * ‖(R : ℂ) - z‖ := by gcongr
          _ = ((m + 2 : ℕ) : ℝ) ^ 2 * R ^ m * ‖(R : ℂ) - z‖ := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq]; ring
      simp only [Nat.add_sub_cancel] at hsum ⊢
      have hm2 : m + 1 + 1 - 2 = m := by omega
      rw [hm2]
      calc (g (m + 2) : ℝ) * ‖∑ k ∈ Finset.range (m + 2),
              ((R : ℂ) ^ k * (R : ℂ) ^ (m + 1 - k) - (R : ℂ) ^ k * z ^ (m + 1 - k))‖
          ≤ (g (m + 2) : ℝ) * (((m + 2 : ℕ) : ℝ) ^ 2 * R ^ m * ‖(R : ℂ) - z‖) := by
            gcongr
        _ = ((m + 2 : ℕ) : ℝ) ^ 2 * (g (m + 2) : ℝ) * R ^ m * ‖(R : ℂ) - z‖ := by ring
  have hsum_bd : Summable fun n : ℕ => ((n : ℝ) ^ 2 * (g n : ℝ) * R ^ (n - 2)) * ‖(R : ℂ) - z‖ :=
    summable_g_sq_mul_R_pow.mul_right _
  have hnorm_sum := hsum_bd.of_nonneg_of_le (fun n => norm_nonneg _) hterm
  calc ‖∑' n : ℕ, ((g n : ℂ) * ∑ k ∈ Finset.range n, (R : ℂ) ^ k * (R : ℂ) ^ (n - 1 - k) -
          (g n : ℂ) * ∑ k ∈ Finset.range n, (R : ℂ) ^ k * z ^ (n - 1 - k))‖
      ≤ ∑' n : ℕ, ‖(g n : ℂ) * ∑ k ∈ Finset.range n, (R : ℂ) ^ k * (R : ℂ) ^ (n - 1 - k) -
          (g n : ℂ) * ∑ k ∈ Finset.range n, (R : ℂ) ^ k * z ^ (n - 1 - k)‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, ((n : ℝ) ^ 2 * (g n : ℝ) * R ^ (n - 2)) * ‖(R : ℂ) - z‖ :=
        Summable.tsum_le_tsum hterm hnorm_sum hsum_bd
    _ = (∑' n : ℕ, (n : ℝ) ^ 2 * (g n : ℝ) * R ^ (n - 2)) * ‖(R : ℂ) - z‖ := tsum_mul_right

lemma norm_H'_C_le {z : ℂ} (hz : ‖z‖ ≤ R) : ‖H'_C z‖ ≤ H'_R_val := by
  have hsum : Summable fun n : ℕ => ‖(n : ℂ) * (g n : ℂ) * z ^ (n - 1)‖ := by
    refine (summable_g_deriv_norm R_pos.le R_lt_sqrt_R).of_nonneg_of_le
      (fun n => norm_nonneg _) (fun n => ?_)
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    gcongr
  rw [H'_C, H'_R_val]
  calc ‖1 + ∑' n : ℕ, (n : ℂ) * (g n : ℂ) * z ^ (n - 1)‖
      ≤ ‖(1 : ℂ)‖ + ‖∑' n : ℕ, (n : ℂ) * (g n : ℂ) * z ^ (n - 1)‖ := norm_add_le _ _
    _ ≤ 1 + ∑' n : ℕ, ‖(n : ℂ) * (g n : ℂ) * z ^ (n - 1)‖ := by
        rw [norm_one]; exact add_le_add le_rfl (norm_tsum_le_tsum_norm hsum)
    _ ≤ 1 + ∑' n : ℕ, (n : ℝ) * (g n : ℝ) * R ^ (n - 1) := by
        refine add_le_add le_rfl (Summable.tsum_le_tsum (fun n => ?_) hsum
          (summable_g_deriv_norm R_pos.le R_lt_sqrt_R))
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
        gcongr

lemma norm_H''_C_le {z : ℂ} (hz : ‖z‖ ≤ R) : ‖H''_C z‖ ≤ H''_R_val := by
  have hsum : Summable fun n : ℕ => ‖(n : ℂ) * ((n - 1 : ℕ) : ℂ) * (g n : ℂ) * z ^ (n - 2)‖ := by
    refine (summable_g_deriv2_norm R_pos.le R_lt_sqrt_R).of_nonneg_of_le
      (fun n => norm_nonneg _) (fun n => ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_pow,
      Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
    gcongr
  rw [H''_C, H''_R_val]
  calc ‖∑' n : ℕ, (n : ℂ) * ((n - 1 : ℕ) : ℂ) * (g n : ℂ) * z ^ (n - 2)‖
      ≤ ∑' n : ℕ, ‖(n : ℂ) * ((n - 1 : ℕ) : ℂ) * (g n : ℂ) * z ^ (n - 2)‖ :=
        norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' n : ℕ, (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (g n : ℝ) * R ^ (n - 2) := by
        refine Summable.tsum_le_tsum (fun n => ?_) hsum (summable_g_deriv2_norm R_pos.le R_lt_sqrt_R)
        rw [norm_mul, norm_mul, norm_mul, norm_pow,
          Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
        gcongr

lemma norm_H'_C_sub_R_le {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖H'_C (R : ℂ) - H'_C z‖ ≤ H''_R_val * ‖(R : ℂ) - z‖ := by
  have hsumR : Summable fun n : ℕ => (n : ℂ) * (g n : ℂ) * (R : ℂ) ^ (n - 1) := by
    refine Summable.of_norm ?_
    simpa [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg R_pos.le] using summable_g_deriv_norm R_pos.le R_lt_sqrt_R
  have hsumz : Summable fun n : ℕ => (n : ℂ) * (g n : ℂ) * z ^ (n - 1) := by
    refine Summable.of_norm ?_
    refine (summable_g_deriv_norm R_pos.le R_lt_sqrt_R).of_nonneg_of_le
      (fun n => norm_nonneg _) (fun n => ?_)
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]; gcongr
  rw [H'_C, H'_C, add_sub_add_left_eq_sub, ← hsumR.tsum_sub hsumz]
  have hterm : ∀ n : ℕ, ‖(n : ℂ) * (g n : ℂ) * (R : ℂ) ^ (n - 1) -
      (n : ℂ) * (g n : ℂ) * z ^ (n - 1)‖ ≤
      ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * (g n : ℝ) * R ^ (n - 2)) * ‖(R : ℂ) - z‖ := by
    intro n
    rw [← mul_sub, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    have hpow := norm_pow_sub_le hz (n - 1)
    have hsub : n - 1 - 1 = n - 2 := by omega
    rw [hsub] at hpow
    calc (n : ℝ) * (g n : ℝ) * ‖(R : ℂ) ^ (n - 1) - z ^ (n - 1)‖
        ≤ (n : ℝ) * (g n : ℝ) * (((n - 1 : ℕ) : ℝ) * R ^ (n - 2) * ‖(R : ℂ) - z‖) := by gcongr
      _ = ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * (g n : ℝ) * R ^ (n - 2)) * ‖(R : ℂ) - z‖ := by ring
  have hbd : Summable fun n : ℕ =>
      ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * (g n : ℝ) * R ^ (n - 2)) * ‖(R : ℂ) - z‖ :=
    (summable_g_deriv2_norm R_pos.le R_lt_sqrt_R).mul_right _
  have hnorm_sum := hbd.of_nonneg_of_le (fun n => norm_nonneg _) hterm
  calc ‖∑' n : ℕ, ((n : ℂ) * (g n : ℂ) * (R : ℂ) ^ (n - 1) - (n : ℂ) * (g n : ℂ) * z ^ (n - 1))‖
      ≤ ∑' n : ℕ, ‖(n : ℂ) * (g n : ℂ) * (R : ℂ) ^ (n - 1) - (n : ℂ) * (g n : ℂ) * z ^ (n - 1)‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * (g n : ℝ) * R ^ (n - 2)) * ‖(R : ℂ) - z‖ :=
        Summable.tsum_le_tsum hterm hnorm_sum hbd
    _ = H''_R_val * ‖(R : ℂ) - z‖ := by rw [tsum_mul_right, H''_R_val]

/-! ### Part 4: Non-vanishing of Q_C on closedBall 0 R -/

lemma complex_norm_add_eq_iff {u v : ℂ} (h : ‖u + v‖ = ‖u‖ + ‖v‖) :
    u * starRingEnd ℂ v = ((‖u‖ * ‖v‖ : ℝ) : ℂ) := by
  have hsq : ‖u + v‖ ^ 2 = (‖u‖ + ‖v‖) ^ 2 := by rw [h]
  have hre : (u * starRingEnd ℂ v).re = ‖u‖ * ‖v‖ := by
    have h1 : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * (u * starRingEnd ℂ v).re + ‖v‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    linarith
  have hnorm : ‖u * starRingEnd ℂ v‖ = ‖u‖ * ‖v‖ := by
    rw [norm_mul, Complex.norm_conj]
  have him : (u * starRingEnd ℂ v).im = 0 := by
    have hsq' : (u * starRingEnd ℂ v).re ^ 2 + (u * starRingEnd ℂ v).im ^ 2 =
        ‖u * starRingEnd ℂ v‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hre, hnorm] at hsq'
    nlinarith
  apply Complex.ext
  · simp [hre]
  · simp [him]

lemma Q_C_ne_zero_on_closedBall {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) R) :
    Q_C z ≠ 0 := by
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  by_cases hzR : z = (R : ℂ)
  · subst hzR
    rw [Q_C_R_eq, H'_C_R_eq_ofReal]
    exact_mod_cast H'_R_val_pos.ne'
  · intro hQ0
    have hH : H_C z = 1 / 4 := by
      have h := one_sub_four_H_C hz
      rw [hQ0, mul_zero] at h
      linear_combination -h / 4
    have hgnorm : Summable fun n => ‖(g n : ℂ) * z ^ n‖ := by
      refine (summable_g_of_lt_sqrt_R R_pos.le R_lt_sqrt_R).of_nonneg_of_le
        (fun n => norm_nonneg _) (fun n => ?_)
      rw [norm_mul, norm_pow, Complex.norm_natCast]; gcongr
    have hgsum := hgnorm.of_norm
    set S46 : Finset ℕ := {4, 6}
    have hsplit_R : G_R R =
        ((g 4 : ℝ) * R ^ 4 + (g 6 : ℝ) * R ^ 6) +
          ∑' n : (S46ᶜ : Set ℕ), (g n.1 : ℝ) * R ^ n.1 := by
      have hgR := summable_g_of_lt_sqrt_R R_pos.le R_lt_sqrt_R
      rw [G_R, ← hgR.sum_add_tsum_compl (s := S46)]
      congr 1
      rw [show S46 = {4, 6} from rfl, Finset.sum_pair (by decide)]
    have hsplit_z' : G_C z =
        ((g 4 : ℂ) * z ^ 4 + (g 6 : ℂ) * z ^ 6) +
          ∑' n : (S46ᶜ : Set ℕ), (g n.1 : ℂ) * z ^ n.1 := by
      rw [G_C, ← hgsum.sum_add_tsum_compl (s := S46)]
      congr 1
      rw [show S46 = {4, 6} from rfl, Finset.sum_pair (by decide)]
    have htail_le : ‖∑' n : (S46ᶜ : Set ℕ), (g n.1 : ℂ) * z ^ n.1‖ ≤
        ∑' n : (S46ᶜ : Set ℕ), (g n.1 : ℝ) * R ^ n.1 := by
      have hgR_sub : Summable fun n : (S46ᶜ : Set ℕ) => (g n.1 : ℝ) * R ^ n.1 :=
        (summable_g_of_lt_sqrt_R R_pos.le R_lt_sqrt_R).subtype _
      have hgnorm_sub : Summable fun n : (S46ᶜ : Set ℕ) => ‖(g n.1 : ℂ) * z ^ n.1‖ :=
        hgnorm.subtype _
      calc ‖∑' n : (S46ᶜ : Set ℕ), (g n.1 : ℂ) * z ^ n.1‖
          ≤ ∑' n : (S46ᶜ : Set ℕ), ‖(g n.1 : ℂ) * z ^ n.1‖ :=
            norm_tsum_le_tsum_norm hgnorm_sub
        _ ≤ ∑' n : (S46ᶜ : Set ℕ), (g n.1 : ℝ) * R ^ n.1 := by
            refine Summable.tsum_le_tsum (fun n => ?_) hgnorm_sub hgR_sub
            rw [norm_mul, norm_pow, Complex.norm_natCast]; gcongr
    have hHR_eq : (R + (g 4 : ℝ) * R ^ 4 + (g 6 : ℝ) * R ^ 6) +
        ∑' n : (S46ᶜ : Set ℕ), (g n.1 : ℝ) * R ^ n.1 = 1 / 4 := by
      have h := H_R_R_eq_quarter
      rw [H_R, hsplit_R] at h
      linarith
    have hHz_eq : H_C z = (z + (g 4 : ℂ) * z ^ 4 + (g 6 : ℂ) * z ^ 6) +
        ∑' n : (S46ᶜ : Set ℕ), (g n.1 : ℂ) * z ^ n.1 := by
      rw [H_C, hsplit_z']; ring
    have htri : 1 / 4 ≤ ‖z + (g 4 : ℂ) * z ^ 4 + (g 6 : ℂ) * z ^ 6‖ +
        ∑' n : (S46ᶜ : Set ℕ), (g n.1 : ℝ) * R ^ n.1 := by
      have h1 : (1 / 4 : ℝ) = ‖H_C z‖ := by rw [hH]; norm_num
      rw [h1, hHz_eq]
      exact (norm_add_le _ _).trans (by gcongr)
    have h3_ge : R + R ^ 4 + 4 * R ^ 6 ≤ ‖z + z ^ 4 + 4 * z ^ 6‖ := by
      rw [g_four, g_six] at hHR_eq htri
      push_cast at hHR_eq htri
      simp only [one_mul] at hHR_eq htri
      linarith
    have h3_le : ‖z + z ^ 4 + 4 * z ^ 6‖ ≤ ‖z‖ + ‖z‖ ^ 4 + 4 * ‖z‖ ^ 6 := by
      calc ‖z + z ^ 4 + 4 * z ^ 6‖
          ≤ ‖z + z ^ 4‖ + ‖4 * z ^ 6‖ := norm_add_le _ _
        _ ≤ (‖z‖ + ‖z ^ 4‖) + ‖4 * z ^ 6‖ := by gcongr; exact norm_add_le _ _
        _ = ‖z‖ + ‖z‖ ^ 4 + 4 * ‖z‖ ^ 6 := by
            rw [norm_pow, norm_mul, norm_pow]; norm_num
    have hnorm_z : ‖z‖ = R := by
      by_contra hne
      have hlt : ‖z‖ < R := lt_of_le_of_ne hz hne
      have h4 : ‖z‖ ^ 4 ≤ R ^ 4 := by gcongr
      have h6 : ‖z‖ ^ 6 ≤ R ^ 6 := by gcongr
      linarith
    have heq4 : ‖z + z ^ 4‖ = ‖z‖ + ‖z ^ 4‖ := by
      have hle : ‖z + z ^ 4‖ ≤ ‖z‖ + ‖z ^ 4‖ := norm_add_le _ _
      have hge : ‖z + z ^ 4 + 4 * z ^ 6‖ ≤ ‖z + z ^ 4‖ + ‖4 * z ^ 6‖ := norm_add_le _ _
      rw [norm_mul, norm_pow, hnorm_z] at hge
      rw [norm_pow, hnorm_z] at hle ⊢
      norm_num at hge
      linarith
    have heq6 : ‖z + 4 * z ^ 6‖ = ‖z‖ + ‖4 * z ^ 6‖ := by
      have hle : ‖z + 4 * z ^ 6‖ ≤ ‖z‖ + ‖4 * z ^ 6‖ := norm_add_le _ _
      have hge : ‖(z + 4 * z ^ 6) + z ^ 4‖ ≤ ‖z + 4 * z ^ 6‖ + ‖z ^ 4‖ := norm_add_le _ _
      have hcomm : (z + 4 * z ^ 6) + z ^ 4 = z + z ^ 4 + 4 * z ^ 6 := by ring
      rw [hcomm, norm_pow, hnorm_z] at hge
      rw [norm_mul, norm_pow, hnorm_z] at hle ⊢
      norm_num at hle ⊢
      linarith
    have hmul4 := complex_norm_add_eq_iff heq4
    have hmul6 := complex_norm_add_eq_iff heq6
    have hz_ne : z ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hnorm_z; linarith [R_pos]
    have hmul_conj : z * starRingEnd ℂ z = ((R ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_z]
    have hz3 : z ^ 3 = (R : ℂ) ^ 3 := by
      have h1 : z * starRingEnd ℂ (z ^ 4) = ((R * R ^ 4 : ℝ) : ℂ) := by
        simpa [norm_pow, hnorm_z] using hmul4
      rw [map_pow, show (4 : ℕ) = 1 + 3 from rfl, pow_add, pow_one, ← mul_assoc, hmul_conj] at h1
      have hR2 : ((R ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos R_pos 2).ne'
      have h2 : starRingEnd ℂ z ^ 3 = (R : ℂ) ^ 3 := by
        apply mul_left_cancel₀ hR2
        rw [h1]; push_cast; ring
      have h3 := congr_arg (starRingEnd ℂ) h2
      simpa [map_pow, Complex.conj_ofReal] using h3
    have hz5 : z ^ 5 = (R : ℂ) ^ 5 := by
      have h1 : z * starRingEnd ℂ (4 * z ^ 6) = ((R * (4 * R ^ 6) : ℝ) : ℂ) := by
        simpa [norm_mul, norm_pow, hnorm_z] using hmul6
      rw [map_mul, map_ofNat, map_pow, show (6 : ℕ) = 1 + 5 from rfl, pow_add, pow_one] at h1
      have h1' : (4 * ((R ^ 2 : ℝ) : ℂ)) * (starRingEnd ℂ z ^ 5) =
          (4 * ((R ^ 2 : ℝ) : ℂ)) * ((R : ℂ) ^ 5) := by
        calc (4 * ((R ^ 2 : ℝ) : ℂ)) * (starRingEnd ℂ z ^ 5)
            = 4 * ((z * starRingEnd ℂ z) * starRingEnd ℂ z ^ 5) := by rw [hmul_conj]; ring
          _ = z * (4 * (starRingEnd ℂ z * starRingEnd ℂ z ^ 5)) := by ring
          _ = ((R * (4 * R ^ 6) : ℝ) : ℂ) := h1
          _ = (4 * ((R ^ 2 : ℝ) : ℂ)) * ((R : ℂ) ^ 5) := by push_cast; ring
      have h4R2 : (4 * ((R ^ 2 : ℝ) : ℂ)) ≠ 0 := by
        exact mul_ne_zero (by norm_num) (by exact_mod_cast (pow_pos R_pos 2).ne')
      have h2 := mul_left_cancel₀ h4R2 h1'
      have h3 := congr_arg (starRingEnd ℂ) h2
      simpa [map_pow, Complex.conj_ofReal] using h3
    have hz_eq_R : z = (R : ℂ) := by
      have hR5 : (R : ℂ) ^ 5 ≠ 0 := pow_ne_zero 5 (by exact_mod_cast R_pos.ne')
      apply mul_right_cancel₀ hR5
      calc z * (R : ℂ) ^ 5 = z * z ^ 5 := by rw [hz5]
        _ = (z ^ 3) ^ 2 := by ring
        _ = ((R : ℂ) ^ 3) ^ 2 := by rw [hz3]
        _ = (R : ℂ) * (R : ℂ) ^ 5 := by ring
    exact hzR hz_eq_R

lemma exists_cQ_pos : ∃ c_Q : ℝ, 0 < c_Q ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) R, c_Q ≤ ‖Q_C z‖ := by
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
  have hne : (Metric.closedBall (0 : ℂ) R).Nonempty := ⟨0, Metric.mem_closedBall_self R_pos.le⟩
  obtain ⟨z₀, hz₀, hmin⟩ := hcomp.exists_isMinOn hne continuousOn_Q_C.norm
  refine ⟨‖Q_C z₀‖, norm_pos_iff.mpr (Q_C_ne_zero_on_closedBall hz₀), fun z hz => hmin hz⟩

/-! ### Part 5: Catalan square-root series S_C -/

noncomputable def s_coeff (n : ℕ) : ℝ :=
  if n = 0 then 1 else -(2 * (catalan (n - 1) : ℝ) / (4 : ℝ) ^ n)

lemma abs_s_coeff_le_one (n : ℕ) : |s_coeff n| ≤ 1 := by
  rw [s_coeff]
  split_ifs with hn
  · norm_num
  · rw [abs_neg, abs_of_nonneg (by positivity)]
    have hcat : catalan (n - 1) ≤ 4 ^ (n - 1) := by
      rw [catalan_eq_centralBinom_div]
      exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow (n - 1))
    have hcatR : (catalan (n - 1) : ℝ) ≤ (4 : ℝ) ^ (n - 1) := by exact_mod_cast hcat
    have hpow : (4 : ℝ) ^ n = 4 * (4 : ℝ) ^ (n - 1) := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    rw [hpow, div_le_one (by positivity)]
    linarith

noncomputable def S_C (z : ℂ) : ℂ := ∑' n : ℕ, (s_coeff n : ℂ) * (R⁻¹ : ℂ) ^ n * z ^ n
noncomputable def S'_C (z : ℂ) : ℂ := ∑' n : ℕ, (n : ℂ) * (s_coeff n : ℂ) * (R⁻¹ : ℂ) ^ n * z ^ (n - 1)
noncomputable def S''_C (z : ℂ) : ℂ :=
  ∑' n : ℕ, (n : ℂ) * ((n - 1 : ℕ) : ℂ) * (s_coeff n : ℂ) * (R⁻¹ : ℂ) ^ n * z ^ (n - 2)

lemma summable_S_norm {z : ℂ} (hz : ‖z‖ < R) :
    Summable fun n => ‖(s_coeff n : ℂ) * (R⁻¹ : ℂ) ^ n * z ^ n‖ := by
  have hq0 : 0 ≤ ‖z‖ / R := by positivity [R_pos]
  have hq1 : ‖z‖ / R < 1 := (div_lt_one R_pos).mpr hz
  refine (summable_geometric_of_lt_one hq0 hq1).of_nonneg_of_le
    (fun n => norm_nonneg _) (fun n => ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_of_nonneg R_pos.le]
  calc |s_coeff n| * (R⁻¹) ^ n * ‖z‖ ^ n
      ≤ 1 * (R⁻¹) ^ n * ‖z‖ ^ n := by
        have h1 := abs_s_coeff_le_one n
        have h2 : 0 ≤ (R⁻¹) ^ n := pow_nonneg (inv_nonneg.mpr R_pos.le) n
        have h3 : 0 ≤ ‖z‖ ^ n := pow_nonneg (norm_nonneg z) n
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 h2) h3
    _ = (‖z‖ / R) ^ n := by rw [one_mul, div_eq_mul_inv, mul_pow, mul_comm]

lemma s_coeff_antidiagonal (n : ℕ) (hn : 2 ≤ n) :
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, s_coeff ij.1 * s_coeff ij.2 = 0 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => s_coeff i * s_coeff j) n]
  rw [Finset.sum_range_succ, Nat.sub_self]
  have hn1 : n = (n - 1) + 1 := by omega
  have hsplit : ∑ x ∈ Finset.range n, s_coeff x * s_coeff (n - x) =
      ∑ k ∈ Finset.range (n - 1), s_coeff (k + 1) * s_coeff (n - (k + 1)) +
        s_coeff 0 * s_coeff n := by
    have h := Finset.sum_range_succ' (fun x => s_coeff x * s_coeff (n - x)) (n - 1)
    rw [← hn1] at h
    simp only [Nat.sub_zero] at h
    exact h
  rw [hsplit]
  have h0 : s_coeff 0 = 1 := by simp [s_coeff]
  have hn0 : n ≠ 0 := by omega
  have hsn : s_coeff n = -(2 * (catalan (n - 1) : ℝ) / (4 : ℝ) ^ n) := by
    simp [s_coeff, hn0]
  have hmid : ∑ k ∈ Finset.range (n - 1), s_coeff (k + 1) * s_coeff (n - (k + 1)) =
      (4 / (4 : ℝ) ^ n) * ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (n - 2),
        (catalan ij.1 : ℝ) * (catalan ij.2 : ℝ) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (catalan i : ℝ) * (catalan j : ℝ)) (n - 2)]
    rw [show (n - 2).succ = n - 1 by omega, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_range] at hk
    have h1 : k + 1 ≠ 0 := by omega
    have h2 : n - (k + 1) ≠ 0 := by omega
    have hsub1 : n - (k + 1) - 1 = n - 2 - k := by omega
    have hpow : (4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (n - (k + 1)) = (4 : ℝ) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    simp only [s_coeff, h1, h2, ↓reduceIte, Nat.add_sub_cancel, hsub1]
    rw [neg_mul_neg, div_mul_div_comm, hpow]
    ring
  rw [h0, hsn, one_mul, mul_one, hmid]
  have hcat : (catalan (n - 1) : ℝ) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (n - 2), (catalan ij.1 : ℝ) * (catalan ij.2 : ℝ) := by
    have : n - 1 = (n - 2) + 1 := by omega
    rw [this, catalan_succ']
    push_cast; rfl
  rw [← hcat]; ring

lemma S_C_sq {z : ℂ} (hz : ‖z‖ < R) : (S_C z) ^ 2 = 1 - z / (R : ℂ) := by
  have hnorm := summable_S_norm hz
  rw [sq, S_C, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnorm hnorm]
  have hsum : Summable fun n : ℕ =>
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        ((s_coeff ij.1 : ℂ) * (R⁻¹ : ℂ) ^ ij.1 * z ^ ij.1) *
        ((s_coeff ij.2 : ℂ) * (R⁻¹ : ℂ) ^ ij.2 * z ^ ij.2) :=
    (summable_norm_sum_mul_antidiagonal_of_summable_norm hnorm hnorm).of_norm
  have hsimp : (fun n : ℕ => ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      ((s_coeff ij.1 : ℂ) * (R⁻¹ : ℂ) ^ ij.1 * z ^ ij.1) *
      ((s_coeff ij.2 : ℂ) * (R⁻¹ : ℂ) ^ ij.2 * z ^ ij.2)) =
      (fun n => ((∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, s_coeff ij.1 * s_coeff ij.2 : ℝ) : ℂ) *
        (R⁻¹ : ℂ) ^ n * z ^ n) := by
    ext n
    push_cast
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rw [← hij, pow_add, pow_add]; ring
  rw [hsimp] at hsum ⊢
  have htail : (∑' n : ℕ, ((∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (n + 2), s_coeff ij.1 * s_coeff ij.2 : ℝ) : ℂ) *
      (R⁻¹ : ℂ) ^ (n + 2) * z ^ (n + 2)) = 0 := by
    have hz0 : ∀ n : ℕ, ((∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (n + 2),
        s_coeff ij.1 * s_coeff ij.2 : ℝ) : ℂ) * (R⁻¹ : ℂ) ^ (n + 2) * z ^ (n + 2) = 0 := by
      intro n
      rw [s_coeff_antidiagonal (n + 2) (by omega)]; simp
    simp only [hz0, tsum_zero]
  rw [← hsum.sum_add_tsum_nat_add 2, htail, add_zero]
  have h0 : Finset.HasAntidiagonal.antidiagonal 0 = {(0, 0)} := by decide
  have h1 : Finset.HasAntidiagonal.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have hs0 : s_coeff 0 = 1 := by simp [s_coeff]
  have hs1 : s_coeff 1 = -(1 / 2 : ℝ) := by rw [s_coeff]; norm_num [catalan_zero]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, Finset.sum_singleton,
    Finset.sum_pair (by decide : ((0 : ℕ), (1 : ℕ)) ≠ (1, 0)),
    hs0, hs1, pow_zero, pow_one, mul_one, one_mul]
  push_cast
  ring

lemma S_C_ne_zero {z : ℂ} (hz : ‖z‖ < R) : S_C z ≠ 0 := by
  intro h0
  have hsq := S_C_sq hz
  rw [h0, zero_pow two_ne_zero] at hsq
  have hzR : z = (R : ℂ) := by
    have hRne : (R : ℂ) ≠ 0 := by exact_mod_cast R_pos.ne'
    have : z / (R : ℂ) = 1 := by linear_combination hsq
    rwa [div_eq_one_iff_eq hRne] at this
  rw [hzR, Complex.norm_real, Real.norm_of_nonneg R_pos.le] at hz
  exact lt_irrefl R hz

lemma hasDerivAt_S_C {z : ℂ} (hz : ‖z‖ < R) : HasDerivAt S_C (S'_C z) z := by
  set r₀ : ℝ := (‖z‖ + R) / 2 with hr0_def
  have hz_lt_r0 : ‖z‖ < r₀ := by linarith
  have hr0_pos : 0 < r₀ := lt_of_le_of_lt (norm_nonneg z) hz_lt_r0
  have hr0_lt : r₀ < R := by linarith
  have hu : Summable fun n : ℕ => (n : ℝ) * (R⁻¹) ^ n * r₀ ^ (n - 1) := by
    have hq0 : 0 ≤ r₀ / R := by positivity [R_pos]
    have hq1 : r₀ / R < 1 := (div_lt_one R_pos).mpr hr0_lt
    have hbase := (summable_pow_mul_geometric_of_norm_lt_one 1
      (by rw [Real.norm_of_nonneg hq0]; exact hq1)).mul_right r₀⁻¹
    refine hbase.congr fun n => ?_
    rcases n with _ | k
    · simp
    · simp only [Nat.add_sub_cancel, pow_one, div_eq_mul_inv, mul_pow, pow_succ]
      field_simp
  have hR0 : 0 ≤ R := R_pos.le
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : ℕ) (w : ℂ) => (s_coeff n : ℂ) * (R⁻¹ : ℂ) ^ n * w ^ n)
    (g' := fun (n : ℕ) (w : ℂ) => (n : ℂ) * (s_coeff n : ℂ) * (R⁻¹ : ℂ) ^ n * w ^ (n - 1))
    (u := fun n : ℕ => (n : ℝ) * (R⁻¹) ^ n * r₀ ^ (n - 1))
    (t := Metric.ball (0 : ℂ) r₀) (y₀ := 0) hu
    Metric.isOpen_ball (convex_ball (0 : ℂ) r₀).isPreconnected
    (fun n y _ => ?_) (fun n y hy => ?_)
    (Metric.mem_ball_self hr0_pos)
    (by
      refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
      simp only [Finset.mem_singleton] at hn; simp [zero_pow hn])
    (by simpa [Metric.mem_ball] using hz_lt_r0)
  · have hd := (hasDerivAt_pow n y).const_mul ((s_coeff n : ℂ) * (R⁻¹ : ℂ) ^ n)
    exact hd.congr_deriv (by ring)
  · rw [Metric.mem_ball, dist_zero_right] at hy
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
      Complex.norm_natCast, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg R_pos.le]
    calc (n : ℝ) * |s_coeff n| * (R⁻¹) ^ n * ‖y‖ ^ (n - 1)
        ≤ (n : ℝ) * 1 * (R⁻¹) ^ n * r₀ ^ (n - 1) := by
          gcongr; exact abs_s_coeff_le_one n
      _ = (n : ℝ) * (R⁻¹) ^ n * r₀ ^ (n - 1) := by ring

lemma hasDerivAt_S'_C {z : ℂ} (hz : ‖z‖ < R) : HasDerivAt S'_C (S''_C z) z := by
  set r₀ : ℝ := (‖z‖ + R) / 2 with hr0_def
  have hz_lt_r0 : ‖z‖ < r₀ := by linarith
  have hr0_pos : 0 < r₀ := lt_of_le_of_lt (norm_nonneg z) hz_lt_r0
  have hr0_lt : r₀ < R := by linarith
  have hR0 : 0 ≤ R := R_pos.le
  have hu : Summable fun n : ℕ => (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (R⁻¹) ^ n * r₀ ^ (n - 2) := by
    have hq0 : 0 ≤ r₀ / R := by positivity [R_pos]
    have hq1 : r₀ / R < 1 := (div_lt_one R_pos).mpr hr0_lt
    have hbase := (summable_pow_mul_geometric_of_norm_lt_one 2
      (by rw [Real.norm_of_nonneg hq0]; exact hq1)).mul_right (r₀⁻¹ ^ 2)
    refine hbase.of_nonneg_of_le (fun n => by positivity [R_pos]) (fun n => ?_)
    rcases n with _ | _ | k
    · simp
    · simp; positivity
    · simp only [Nat.add_sub_cancel]
      have hpow : r₀ ^ k = r₀ ^ (k + 2) * r₀⁻¹ ^ 2 := by
        rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hr0_pos.ne', one_pow, mul_one]
      calc ((k + 2 : ℕ) : ℝ) * ((k + 2 - 1 : ℕ) : ℝ) * (R⁻¹) ^ (k + 2) * r₀ ^ k
          ≤ ((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * (R⁻¹) ^ (k + 2) * r₀ ^ k := by
            gcongr; omega
        _ = ((k + 2 : ℕ) : ℝ) ^ 2 * (r₀ / R) ^ (k + 2) * r₀⁻¹ ^ 2 := by
            rw [hpow, div_eq_mul_inv, mul_pow, sq]; ring
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : ℕ) (w : ℂ) => (n : ℂ) * (s_coeff n : ℂ) * (R⁻¹ : ℂ) ^ n * w ^ (n - 1))
    (g' := fun (n : ℕ) (w : ℂ) => (n : ℂ) * ((n - 1 : ℕ) : ℂ) * (s_coeff n : ℂ) * (R⁻¹ : ℂ) ^ n * w ^ (n - 2))
    (u := fun n : ℕ => (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (R⁻¹) ^ n * r₀ ^ (n - 2))
    (t := Metric.ball (0 : ℂ) r₀) (y₀ := 0) hu
    Metric.isOpen_ball (convex_ball (0 : ℂ) r₀).isPreconnected
    (fun n y _ => ?_) (fun n y hy => ?_)
    (Metric.mem_ball_self hr0_pos)
    (by
      refine summable_of_ne_finset_zero (s := Finset.range 2) fun n hn => ?_
      simp only [Finset.mem_range, not_lt] at hn
      have : n - 1 ≠ 0 := by omega
      simp [zero_pow this])
    (by simpa [Metric.mem_ball] using hz_lt_r0)
  · have hd := (hasDerivAt_pow (n - 1) y).const_mul ((n : ℂ) * (s_coeff n : ℂ) * (R⁻¹ : ℂ) ^ n)
    exact hd.congr_deriv (by rw [show n - 1 - 1 = n - 2 by omega]; ring)
  · rw [Metric.mem_ball, dist_zero_right] at hy
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
      Complex.norm_natCast, Complex.norm_natCast, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg R_pos.le]
    calc (n : ℝ) * ((n - 1 : ℕ) : ℝ) * |s_coeff n| * (R⁻¹) ^ n * ‖y‖ ^ (n - 2)
        ≤ (n : ℝ) * ((n - 1 : ℕ) : ℝ) * 1 * (R⁻¹) ^ n * r₀ ^ (n - 2) := by
          gcongr; exact abs_s_coeff_le_one n
      _ = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (R⁻¹) ^ n * r₀ ^ (n - 2) := by ring

lemma S'_C_eq {z : ℂ} (hz : ‖z‖ < R) : S'_C z = -1 / (2 * (R : ℂ) * S_C z) := by
  have hsq1 : HasDerivAt (fun w => (S_C w) ^ 2) (2 * S_C z * S'_C z) z := by
    have h := (hasDerivAt_S_C hz).fun_mul (hasDerivAt_S_C hz)
    have hsq : (fun w => (S_C w) ^ 2) = fun w => S_C w * S_C w := by ext w; rw [sq]
    rw [hsq]
    simpa [show S'_C z * S_C z + S_C z * S'_C z = 2 * S_C z * S'_C z by ring] using h
  have hsq2 : HasDerivAt (fun w => 1 - w / (R : ℂ)) (-(1 / (R : ℂ))) z := by
    simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub ((hasDerivAt_id z).div_const (R : ℂ))
  have heq_ev : (fun w => (S_C w) ^ 2) =ᶠ[𝓝 z] (fun w => 1 - w / (R : ℂ)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (show z ∈ Metric.ball (0 : ℂ) R by simpa [Metric.mem_ball] using hz)] with w hw
    exact S_C_sq (by simpa [Metric.mem_ball] using hw)
  have hderiv := (hsq1.congr_of_eventuallyEq heq_ev.symm).unique hsq2
  have hSne := S_C_ne_zero hz
  have hRne : (R : ℂ) ≠ 0 := by exact_mod_cast R_pos.ne'
  field_simp [hSne, hRne] at hderiv ⊢
  linear_combination hderiv

lemma S''_C_eq {z : ℂ} (hz : ‖z‖ < R) : S''_C z = -1 / (4 * (R : ℂ) ^ 2 * (S_C z) ^ 3) := by
  have hprod : HasDerivAt (fun w => S_C w * S'_C w) (S'_C z * S'_C z + S_C z * S''_C z) z :=
    (hasDerivAt_S_C hz).fun_mul (hasDerivAt_S'_C hz)
  have hconst : HasDerivAt (fun _ => -1 / (2 * (R : ℂ))) 0 z := hasDerivAt_const z _
  have heq_ev : (fun w => S_C w * S'_C w) =ᶠ[𝓝 z] (fun _ => -1 / (2 * (R : ℂ))) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (show z ∈ Metric.ball (0 : ℂ) R by simpa [Metric.mem_ball] using hz)] with w hw
    have hw' : ‖w‖ < R := by simpa [Metric.mem_ball] using hw
    rw [S'_C_eq hw']
    have hSne := S_C_ne_zero hw'
    have hRne : (R : ℂ) ≠ 0 := by exact_mod_cast R_pos.ne'
    field_simp [hSne, hRne]
  have hderiv := (hprod.congr_of_eventuallyEq heq_ev.symm).unique hconst
  rw [S'_C_eq hz] at hderiv
  have hSne := S_C_ne_zero hz
  have hRne : (R : ℂ) ≠ 0 := by exact_mod_cast R_pos.ne'
  field_simp [hSne, hRne] at hderiv ⊢
  linear_combination hderiv

lemma S_C_ofReal_pos {x : ℝ} (hx0 : 0 ≤ x) (hx : x < R) : 0 < (S_C (x : ℂ)).re := by
  set S_real : ℝ → ℝ := fun t => (S_C (t : ℂ)).re
  have hcont : ContinuousOn S_real (Set.Icc 0 x) := by
    refine Complex.continuous_re.comp_continuousOn ?_
    refine ContinuousOn.comp (g := S_C) (t := Metric.ball (0 : ℂ) R) ?_ Complex.continuous_ofReal.continuousOn ?_
    · intro z hz
      exact (hasDerivAt_S_C (by simpa [Metric.mem_ball] using hz)).continuousAt.continuousWithinAt
    · intro t ht
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact lt_of_le_of_lt ht.2 hx
  have h0 : S_real 0 = 1 := by
    simp only [S_real, Complex.ofReal_zero, S_C]
    rw [tsum_eq_single 0]
    · simp [s_coeff]
    · intro n hn; simp [zero_pow hn]
  have hne : ∀ t ∈ Set.Icc 0 x, S_real t ≠ 0 := by
    intro t ht
    have ht_lt : ‖(t : ℂ)‖ < R := by
      rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact lt_of_le_of_lt ht.2 hx
    have hreal : S_C (t : ℂ) = ((∑' n : ℕ, s_coeff n * (R⁻¹) ^ n * t ^ n : ℝ) : ℂ) := by
      rw [S_C, Complex.ofReal_tsum]
      refine tsum_congr fun n => ?_; push_cast; rfl
    have hSne := S_C_ne_zero ht_lt
    intro hre0
    apply hSne
    dsimp only [S_real] at hre0
    rw [hreal] at hre0 ⊢
    simp only [Complex.ofReal_re] at hre0
    rw [hre0, Complex.ofReal_zero]
  by_contra hle
  push_neg at hle
  have hlt0 : S_real x < 0 := lt_of_le_of_ne hle (hne x ⟨hx0, le_rfl⟩)
  have h0mem : (0 : ℝ) ∈ Set.Icc (S_real x) (S_real 0) := ⟨hlt0.le, by linarith⟩
  obtain ⟨t, ht, hSt⟩ := intermediate_value_Icc' hx0 hcont h0mem
  exact hne t ht hSt

/-! ### Part 6: Connectedness near R and uniform bound on E''_C -/

noncomputable def A_const : ℝ := Real.sqrt (R * H'_R_val)

lemma A_const_pos : 0 < A_const := Real.sqrt_pos.mpr (mul_pos R_pos H'_R_val_pos)

lemma A_const_sq : A_const ^ 2 = R * H'_R_val :=
  Real.sq_sqrt (mul_pos R_pos H'_R_val_pos).le

noncomputable def E_C (z : ℂ) : ℂ := F_C z + (A_const : ℂ) * S_C z
noncomputable def E''_C (z : ℂ) : ℂ := F''_C z + (A_const : ℂ) * S''_C z

noncomputable def e_coeff (n : ℕ) : ℝ := (f n : ℝ) + A_const * s_coeff n * (R⁻¹) ^ n

lemma E''_C_tsum {z : ℂ} (hz : ‖z‖ < R) :
    E''_C z = ∑' k : ℕ, (((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) * (e_coeff (k + 2) : ℂ)) * z ^ k := by
  have hF : Summable fun n : ℕ => (n : ℂ) * ((n - 1 : ℕ) : ℂ) * (f n : ℂ) * z ^ (n - 2) := by
    refine Summable.of_norm ?_
    set r₀ : ℝ := (‖z‖ + R) / 2 with hr0_def
    have hr0_pos : 0 < r₀ := lt_of_le_of_lt (norm_nonneg z) (by linarith)
    have hr0_lt : r₀ < R := by linarith
    have h := (summable_pow_f_of_lt_R 2 hr0_pos.le hr0_lt).mul_right (r₀⁻¹ ^ 2)
    refine h.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    rcases n with _ | _ | k
    · simp
    · simp; positivity
    · simp only [Nat.add_sub_cancel]
      rw [norm_mul, norm_mul, norm_mul, norm_pow,
        Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
      have hle : ((k + 2 - 1 : ℕ) : ℝ) ≤ (k + 2 : ℝ) := by exact_mod_cast (by omega : k + 2 - 1 ≤ k + 2)
      have hpow : r₀ ^ k = r₀ ^ (k + 2) * r₀⁻¹ ^ 2 := by
        rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hr0_pos.ne', one_pow, mul_one]
      calc ((k + 2 : ℕ) : ℝ) * ((k + 2 - 1 : ℕ) : ℝ) * (f (k + 2) : ℝ) * ‖z‖ ^ k
          ≤ ((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * (f (k + 2) : ℝ) * r₀ ^ k := by
            gcongr
            · omega
            · linarith
        _ = ((k + 2 : ℕ) : ℝ) ^ 2 * (f (k + 2) : ℝ) * r₀ ^ (k + 2) * r₀⁻¹ ^ 2 := by
            rw [hpow, sq]; ring
  have hS : Summable fun n : ℕ =>
      (A_const : ℂ) * ((n : ℂ) * ((n - 1 : ℕ) : ℂ) * (s_coeff n : ℂ) * (R⁻¹ : ℂ) ^ n * z ^ (n - 2)) := by
    refine Summable.mul_left _ (Summable.of_norm ?_)
    have hR0 : 0 ≤ R := R_pos.le
    set r₀ : ℝ := (‖z‖ + R) / 2 with hr0_def
    have hr0_pos : 0 < r₀ := lt_of_le_of_lt (norm_nonneg z) (by linarith)
    have hr0_lt : r₀ < R := by linarith
    have hq0 : 0 ≤ r₀ / R := by positivity [R_pos]
    have hq1 : r₀ / R < 1 := (div_lt_one R_pos).mpr hr0_lt
    have hbase := (summable_pow_mul_geometric_of_norm_lt_one 2
      (by rw [Real.norm_of_nonneg hq0]; exact hq1)).mul_right (r₀⁻¹ ^ 2)
    refine hbase.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    rcases n with _ | _ | k
    · simp
    · simp; positivity
    · simp only [Nat.add_sub_cancel]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
        Complex.norm_natCast, Complex.norm_natCast, norm_inv, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg R_pos.le]
      have hle : ((k + 2 - 1 : ℕ) : ℝ) ≤ (k + 2 : ℝ) := by exact_mod_cast (by omega : k + 2 - 1 ≤ k + 2)
      have hpow : r₀ ^ k = r₀ ^ (k + 2) * r₀⁻¹ ^ 2 := by
        rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hr0_pos.ne', one_pow, mul_one]
      calc ((k + 2 : ℕ) : ℝ) * ((k + 2 - 1 : ℕ) : ℝ) * |s_coeff (k + 2)| * (R⁻¹) ^ (k + 2) * ‖z‖ ^ k
          ≤ ((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * 1 * (R⁻¹) ^ (k + 2) * r₀ ^ k := by
            gcongr
            · omega
            · exact abs_s_coeff_le_one _
            · linarith
        _ = ((k + 2 : ℕ) : ℝ) ^ 2 * (r₀ / R) ^ (k + 2) * r₀⁻¹ ^ 2 := by
            rw [hpow, div_eq_mul_inv, mul_pow, sq]; ring
  rw [E''_C, F''_C, S''_C, ← tsum_mul_left, ← hF.tsum_add hS]
  have hcomb := hF.add hS
  have hcomb1 : Summable (fun b : ℕ =>
      ((b + 1 : ℕ) : ℂ) * ((b + 1 - 1 : ℕ) : ℂ) * (f (b + 1) : ℂ) * z ^ (b + 1 - 2) +
      (A_const : ℂ) * (((b + 1 : ℕ) : ℂ) * ((b + 1 - 1 : ℕ) : ℂ) * (s_coeff (b + 1) : ℂ) *
        (R⁻¹ : ℂ) ^ (b + 1) * z ^ (b + 1 - 2))) :=
    hcomb.comp_injective (add_left_injective 1)
  rw [hcomb.tsum_eq_zero_add, hcomb1.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, zero_add, Nat.sub_self, Nat.add_sub_cancel]
  refine tsum_congr fun k => ?_
  rw [e_coeff]
  push_cast
  ring

lemma exists_E''_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Metric.ball (0 : ℂ) R,
      ‖E''_C z‖ ≤ M * (1 + 1 / Real.sqrt ‖(R : ℂ) - z‖) := by
  obtain ⟨c_Q, hcQ_pos, hcQ⟩ := exists_cQ_pos
  -- Choose δ > 0 so that |4 R Q_C z - 4 A^2| < A^2 on ball R δ ∩ closedBall 0 R
  have hQ_cont_R : ContinuousWithinAt Q_C (Metric.closedBall (0 : ℂ) R) (R : ℂ) :=
    continuousOn_Q_C (R : ℂ) (by rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg R_pos.le])
  have h4RQ_R : 4 * (R : ℂ) * Q_C (R : ℂ) = 4 * (A_const : ℂ) ^ 2 := by
    rw [Q_C_R_eq, H'_C_R_eq_ofReal]
    have h := A_const_sq
    exact_mod_cast (by linarith : 4 * R * H'_R_val = 4 * A_const ^ 2)
  have hnhds : {z ∈ Metric.closedBall (0 : ℂ) R | ‖4 * (R : ℂ) * Q_C z - 4 * (A_const : ℂ) ^ 2‖ < A_const ^ 2} ∈
      nhdsWithin (R : ℂ) (Metric.closedBall (0 : ℂ) R) := by
    have hcont : ContinuousWithinAt (fun z => ‖4 * (R : ℂ) * Q_C z - 4 * (A_const : ℂ) ^ 2‖)
        (Metric.closedBall (0 : ℂ) R) (R : ℂ) :=
      ((continuousWithinAt_const.mul hQ_cont_R).sub continuousWithinAt_const).norm
    exact Filter.inter_mem self_mem_nhdsWithin
      (hcont (Iio_mem_nhds (by dsimp only; rw [h4RQ_R, sub_self, norm_zero]; exact pow_pos A_const_pos 2)))
  rw [Metric.mem_nhdsWithin_iff] at hnhds
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := hnhds
  set δ : ℝ := min δ₀ (R / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by linarith [R_pos])
  have hδ_le_R2 : δ ≤ R / 2 := min_le_right _ _
  -- Connectedness on D = ball 0 R ∩ ball R δ
  set D : Set ℂ := Metric.ball (0 : ℂ) R ∩ Metric.ball (R : ℂ) δ
  have hD_preconn : IsPreconnected D :=
    ((convex_ball (0 : ℂ) R).inter (convex_ball (R : ℂ) δ)).isPreconnected
  set U : ℂ → ℂ := fun z => W_C z / S_C z
  have hU_cont : ContinuousOn U D := by
    intro z hz
    have hzR : ‖z‖ < R := by simpa [Metric.mem_ball] using hz.1
    have hWcont : ContinuousAt W_C z :=
      ((hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_F_C hzR).const_mul 2)).continuousAt
    have hScont : ContinuousAt S_C z := (hasDerivAt_S_C hzR).continuousAt
    exact (hWcont.div hScont (S_C_ne_zero hzR)).continuousWithinAt
  have hU_sq : ∀ z ∈ Metric.ball (0 : ℂ) R, (U z) ^ 2 = 4 * (R : ℂ) * Q_C z := by
    intro z hz
    have hzR : ‖z‖ < R := by simpa [Metric.mem_ball] using hz
    dsimp only [U]
    rw [div_pow, W_C_sq hzR, S_C_sq hzR, one_sub_four_H_C hzR.le]
    have hSne : (1 : ℂ) - z / (R : ℂ) ≠ 0 := by
      rw [← S_C_sq hzR]; exact pow_ne_zero 2 (S_C_ne_zero hzR)
    have hRne : (R : ℂ) ≠ 0 := by exact_mod_cast R_pos.ne'
    have hRz_ne : (R : ℂ) - z ≠ 0 := by
      intro h0
      have : z = (R : ℂ) := by linear_combination -h0
      rw [this, Complex.norm_real, Real.norm_of_nonneg R_pos.le] at hzR
      exact lt_irrefl R hzR
    field_simp [hSne, hRne, hRz_ne]
  have hU_in_ball : ∀ z ∈ D, ‖U z - 2 * (A_const : ℂ)‖ < A_const := by
    set V₁ : Set ℂ := {z | ‖U z - 2 * (A_const : ℂ)‖ < A_const}
    set V₂ : Set ℂ := {z | ‖U z + 2 * (A_const : ℂ)‖ < A_const}
    have hD_sub : D ⊆ (D ∩ V₁) ∪ (D ∩ V₂) := by
      intro z hz
      have hzR : ‖z‖ < R := by simpa [Metric.mem_ball] using hz.1
      have hzδ₀ : z ∈ Metric.ball (R : ℂ) δ₀ :=
        Metric.ball_subset_ball (min_le_left _ _) hz.2
      have hdiff : ‖(U z - 2 * (A_const : ℂ)) * (U z + 2 * (A_const : ℂ))‖ < A_const ^ 2 := by
        have hfact : (U z - 2 * (A_const : ℂ)) * (U z + 2 * (A_const : ℂ)) =
            (U z) ^ 2 - 4 * (A_const : ℂ) ^ 2 := by ring
        rw [hfact, hU_sq z hz.1]
        exact (hδ₀_sub ⟨hzδ₀, Metric.ball_subset_closedBall hz.1⟩).2
      rw [norm_mul] at hdiff
      by_cases h1 : ‖U z - 2 * (A_const : ℂ)‖ < A_const
      · exact Or.inl ⟨hz, h1⟩
      · push_neg at h1
        refine Or.inr ⟨hz, ?_⟩
        by_contra h2
        change ¬ ‖U z + 2 * (A_const : ℂ)‖ < A_const at h2
        push_neg at h2
        have hmul : A_const ^ 2 ≤ ‖U z - 2 * (A_const : ℂ)‖ * ‖U z + 2 * (A_const : ℂ)‖ := by
          rw [sq]; exact mul_le_mul h1 h2 A_const_pos.le (norm_nonneg _)
        linarith
    have hdisj : Disjoint (D ∩ V₁) (D ∩ V₂) := by
      rw [Set.disjoint_iff]
      intro z ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
      change ‖U z - 2 * (A_const : ℂ)‖ < A_const at h1
      change ‖U z + 2 * (A_const : ℂ)‖ < A_const at h2
      have htri : ‖4 * (A_const : ℂ)‖ ≤ ‖U z + 2 * (A_const : ℂ)‖ + ‖U z - 2 * (A_const : ℂ)‖ := by
        have : (4 : ℂ) * (A_const : ℂ) = (U z + 2 * (A_const : ℂ)) - (U z - 2 * (A_const : ℂ)) := by ring
        rw [this]; exact norm_sub_le _ _
      have h4A : ‖4 * (A_const : ℂ)‖ = 4 * A_const := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg A_const_pos.le]; norm_num
      linarith [A_const_pos]
    have hx0_mem : ((R - δ / 2 : ℝ) : ℂ) ∈ D := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [R_pos])]
        linarith
      · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real]
        rw [show R - δ / 2 - R = -(δ / 2) by ring, Real.norm_eq_abs, abs_neg,
          abs_of_pos (by linarith)]
        linarith
    have hx0_V1 : ((R - δ / 2 : ℝ) : ℂ) ∈ V₁ := by
      have hx0_nn : 0 ≤ R - δ / 2 := by linarith [R_pos]
      have hx0_lt : R - δ / 2 < R := by linarith
      have hW_pos : 0 < (W_C ((R - δ / 2 : ℝ) : ℂ)).re := by
        have hF_real : F_C ((R - δ / 2 : ℝ) : ℂ) = (F_R (R - δ / 2) : ℂ) := by
          rw [F_C, F_R, Complex.ofReal_tsum]
          refine tsum_congr fun n => ?_; push_cast; rfl
        rw [W_C, hF_real]
        simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
          Complex.im_ofNat, zero_mul, sub_zero, Complex.ofReal_re]
        linarith [F_R_lt_half hx0_nn hx0_lt]
      have hS_pos : 0 < (S_C ((R - δ / 2 : ℝ) : ℂ)).re := S_C_ofReal_pos hx0_nn hx0_lt
      have hW_im : (W_C ((R - δ / 2 : ℝ) : ℂ)).im = 0 := by
        have hF_real : F_C ((R - δ / 2 : ℝ) : ℂ) = (F_R (R - δ / 2) : ℂ) := by
          rw [F_C, F_R, Complex.ofReal_tsum]
          refine tsum_congr fun n => ?_; push_cast; rfl
        rw [W_C, hF_real]; simp
      have hS_im : (S_C ((R - δ / 2 : ℝ) : ℂ)).im = 0 := by
        have hS_real : S_C ((R - δ / 2 : ℝ) : ℂ) =
            ((∑' n : ℕ, s_coeff n * (R⁻¹) ^ n * (R - δ / 2) ^ n : ℝ) : ℂ) := by
          rw [S_C, Complex.ofReal_tsum]
          refine tsum_congr fun n => ?_; push_cast; rfl
        rw [hS_real]; simp
      have hU_re_pos : 0 < (U ((R - δ / 2 : ℝ) : ℂ)).re := by
        dsimp only [U]
        rw [Complex.div_re, hW_im, hS_im]
        have hns : 0 < Complex.normSq (S_C ((R - δ / 2 : ℝ) : ℂ)) :=
          Complex.normSq_pos.mpr (S_C_ne_zero (by simpa [Metric.mem_ball] using hx0_mem.1))
        simp only [mul_zero, zero_div, add_zero]
        exact div_pos (mul_pos hW_pos hS_pos) hns
      have hnotV2 : ((R - δ / 2 : ℝ) : ℂ) ∉ V₂ := by
        intro h2
        change ‖U ((R - δ / 2 : ℝ) : ℂ) + 2 * (A_const : ℂ)‖ < A_const at h2
        have hle := Complex.re_le_norm (U ((R - δ / 2 : ℝ) : ℂ) + 2 * (A_const : ℂ))
        simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
          zero_mul, sub_zero, Complex.ofReal_re] at hle
        linarith [A_const_pos, h2]
      rcases hD_sub hx0_mem with h | h
      · exact h.2
      · exact absurd h.2 hnotV2
    -- Use connectedness: D ∩ V₁ and D ∩ V₂ are open in D
    have hV1_open : IsOpen (D ∩ V₁) := by
      have hD_open : IsOpen D := Metric.isOpen_ball.inter Metric.isOpen_ball
      have hcont : ContinuousOn (fun z => ‖U z - 2 * (A_const : ℂ)‖) D :=
        (hU_cont.sub continuousOn_const).norm
      exact hcont.isOpen_inter_preimage hD_open isOpen_Iio
    have hV2_open : IsOpen (D ∩ V₂) := by
      have hD_open : IsOpen D := Metric.isOpen_ball.inter Metric.isOpen_ball
      have hcont : ContinuousOn (fun z => ‖U z + 2 * (A_const : ℂ)‖) D :=
        (hU_cont.add continuousOn_const).norm
      exact hcont.isOpen_inter_preimage hD_open isOpen_Iio
    have hsub := hD_preconn.subset_left_of_subset_union hV1_open hV2_open
      hdisj hD_sub ⟨((R - δ / 2 : ℝ) : ℂ), hx0_mem, hx0_mem, hx0_V1⟩
    intro z hz
    exact (hsub hz).2
  -- Now bound |E''_C z| on D and on ball 0 R \ D
  -- Constants:
  have hH'_pos : 0 < H'_R_val := H'_R_val_pos
  have hA_pos : 0 < A_const := A_const_pos
  have hR_pos : 0 < R := R_pos
  set C_Q : ℝ := ∑' n : ℕ, (n : ℝ) ^ 2 * (g n : ℝ) * R ^ (n - 2)
  have hCQ_nn : 0 ≤ C_Q := tsum_nonneg fun n => by positivity [R_pos.le]
  have hH''_nn : 0 ≤ H''_R_val := tsum_nonneg fun n => by positivity [R_pos.le]
  have hW_lower : ∀ z ∈ Metric.ball (0 : ℂ) R,
      2 * Real.sqrt c_Q * Real.sqrt ‖(R : ℂ) - z‖ ≤ ‖W_C z‖ := by
    intro z hz
    have hzR : ‖z‖ < R := by simpa [Metric.mem_ball] using hz
    have hsq : (2 * Real.sqrt c_Q * Real.sqrt ‖(R : ℂ) - z‖) ^ 2 ≤ ‖W_C z‖ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hcQ_pos.le, Real.sq_sqrt (norm_nonneg _)]
      rw [← norm_pow, W_C_sq hzR, one_sub_four_H_C hzR.le, norm_mul, norm_mul]
      have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
      rw [h4]
      have hQle := hcQ z (Metric.ball_subset_closedBall hz)
      nlinarith [norm_nonneg ((R : ℂ) - z)]
    have hnn : 0 ≤ 2 * Real.sqrt c_Q * Real.sqrt ‖(R : ℂ) - z‖ := by positivity
    nlinarith [norm_nonneg (W_C z)]
  have hS_norm : ∀ z ∈ Metric.ball (0 : ℂ) R,
      ‖S_C z‖ = Real.sqrt ‖(R : ℂ) - z‖ / Real.sqrt R := by
    intro z hz
    have hzR : ‖z‖ < R := by simpa [Metric.mem_ball] using hz
    have hsq : ‖S_C z‖ ^ 2 = ‖(R : ℂ) - z‖ / R := by
      rw [← norm_pow, S_C_sq hzR]
      have h1 : (1 : ℂ) - z / (R : ℂ) = ((R : ℂ) - z) / (R : ℂ) := by
        have hRne : (R : ℂ) ≠ 0 := by exact_mod_cast R_pos.ne'
        field_simp [hRne]
      rw [h1, norm_div, Complex.norm_real, Real.norm_of_nonneg R_pos.le]
    have hsq' : (Real.sqrt ‖(R : ℂ) - z‖ / Real.sqrt R) ^ 2 = ‖(R : ℂ) - z‖ / R := by
      rw [div_pow, Real.sq_sqrt (norm_nonneg _), Real.sq_sqrt R_pos.le]
    have hnn1 : 0 ≤ ‖S_C z‖ := norm_nonneg _
    have hnn2 : 0 ≤ Real.sqrt ‖(R : ℂ) - z‖ / Real.sqrt R := by positivity
    nlinarith
  set M_in1 : ℝ := H''_R_val / (2 * Real.sqrt c_Q)
  set M_in2 : ℝ := 4 * H''_R_val * H'_R_val / ((2 * Real.sqrt c_Q) ^ 3)
  set M_in3 : ℝ := (19 * A_const ^ 2 * C_Q) / (3 * (2 * Real.sqrt c_Q) ^ 3 * R)
  set M_out : ℝ :=
    H''_R_val / (2 * Real.sqrt c_Q * Real.sqrt δ) +
    2 * H'_R_val ^ 2 / (2 * Real.sqrt c_Q * Real.sqrt δ) ^ 3 +
    A_const / (4 * R ^ 2 * (Real.sqrt δ / Real.sqrt R) ^ 3)
  have hM_out_nn : 0 ≤ M_out := by dsimp only [M_out]; positivity [R_pos, A_const_pos, H'_R_val_pos]
  have hM_in_nn : 0 ≤ M_in1 + M_in2 + M_in3 := by
    dsimp only [M_in1, M_in2, M_in3]; positivity [R_pos, A_const_pos, H'_R_val_pos]
  refine ⟨max (M_in1 + M_in2 + M_in3) M_out, le_trans hM_out_nn (le_max_right _ _), ?_⟩
  intro z hz
  have hzR : ‖z‖ < R := by simpa [Metric.mem_ball] using hz
  have hRz_pos : 0 < ‖(R : ℂ) - z‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    intro heq
    rw [← heq, Complex.norm_real, Real.norm_of_nonneg R_pos.le] at hzR
    exact lt_irrefl R hzR
  have hsqrtRz_pos : 0 < Real.sqrt ‖(R : ℂ) - z‖ := Real.sqrt_pos.mpr hRz_pos
  have hW_ge := hW_lower z hz
  have hS_eq := hS_norm z hz
  have hS_pos : 0 < ‖S_C z‖ := norm_pos_iff.mpr (S_C_ne_zero hzR)
  have hW_pos : 0 < ‖W_C z‖ := norm_pos_iff.mpr (W_C_ne_zero hzR)
  have hE'' : E''_C z =
      H''_C z / W_C z + 2 * (H'_C z) ^ 2 / (W_C z) ^ 3 -
      (A_const : ℂ) / (4 * (R : ℂ) ^ 2 * (S_C z) ^ 3) := by
    rw [E''_C, F''_C_eq hzR, S''_C_eq hzR]
    ring
  by_cases hzD : z ∈ D
  · -- Case 1: z ∈ D = ball 0 R ∩ ball R δ
    have hU_lt := hU_in_ball z hzD
    have hU_norm_le : ‖U z‖ ≤ 3 * A_const := by
      have h1 : ‖U z‖ ≤ ‖U z - 2 * (A_const : ℂ)‖ + ‖2 * (A_const : ℂ)‖ := by
        simpa using norm_add_le (U z - 2 * (A_const : ℂ)) (2 * (A_const : ℂ))
      have h2 : ‖2 * (A_const : ℂ)‖ = 2 * A_const := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg A_const_pos.le]; norm_num
      linarith
    have hU_add_ge : 3 * A_const ≤ ‖U z + 2 * (A_const : ℂ)‖ := by
      have h1 : ‖4 * (A_const : ℂ)‖ ≤ ‖U z + 2 * (A_const : ℂ)‖ + ‖U z - 2 * (A_const : ℂ)‖ := by
        have : (4 : ℂ) * (A_const : ℂ) = (U z + 2 * (A_const : ℂ)) - (U z - 2 * (A_const : ℂ)) := by ring
        rw [this]; exact norm_sub_le _ _
      have h2 : ‖4 * (A_const : ℂ)‖ = 4 * A_const := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg A_const_pos.le]; norm_num
      linarith
    have hW_le_3AS : ‖W_C z‖ ≤ 3 * A_const * ‖S_C z‖ := by
      have : W_C z = U z * S_C z := (div_mul_cancel₀ _ (S_C_ne_zero hzR)).symm
      rw [this, norm_mul]; gcongr
    have hW_add_ge : 3 * A_const * ‖S_C z‖ ≤ ‖W_C z + 2 * (A_const : ℂ) * S_C z‖ := by
      have : W_C z + 2 * (A_const : ℂ) * S_C z = (U z + 2 * (A_const : ℂ)) * S_C z := by
        rw [add_mul]; dsimp only [U]; rw [div_mul_cancel₀ _ (S_C_ne_zero hzR)]
      rw [this, norm_mul]; gcongr
    have hW_add_ne : W_C z + 2 * (A_const : ℂ) * S_C z ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hW_add_ge
      linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 3) A_const_pos) hS_pos]
    -- Algebraic rewrite of E''_C z
    have h8A4 : (8 : ℂ) * (R : ℂ) ^ 2 * (H'_C (R : ℂ)) ^ 2 = (A_const : ℂ) * (2 * (A_const : ℂ)) ^ 3 := by
      rw [H'_C_R_eq_ofReal]
      have h := A_const_sq
      have hR : 8 * R ^ 2 * H'_R_val ^ 2 = A_const * (2 * A_const) ^ 3 := by
        calc 8 * R ^ 2 * H'_R_val ^ 2 = 8 * (R * H'_R_val) ^ 2 := by ring
          _ = 8 * (A_const ^ 2) ^ 2 := by rw [h]
          _ = A_const * (2 * A_const) ^ 3 := by ring
      exact_mod_cast hR
    have hsplit : 2 * (H'_C z) ^ 2 / (W_C z) ^ 3 - (A_const : ℂ) / (4 * (R : ℂ) ^ 2 * (S_C z) ^ 3) =
        (8 * (R : ℂ) ^ 2 * ((H'_C z) ^ 2 - (H'_C (R : ℂ)) ^ 2) * (S_C z) ^ 3) /
          (4 * (R : ℂ) ^ 2 * (W_C z) ^ 3 * (S_C z) ^ 3) +
        ((A_const : ℂ) * ((2 * (A_const : ℂ) * S_C z) ^ 3 - (W_C z) ^ 3)) /
          (4 * (R : ℂ) ^ 2 * (W_C z) ^ 3 * (S_C z) ^ 3) := by
      have hRne : (R : ℂ) ≠ 0 := by exact_mod_cast R_pos.ne'
      have hWne := W_C_ne_zero hzR
      have hSne := S_C_ne_zero hzR
      field_simp [hRne, hWne, hSne]
      linear_combination (S_C z) ^ 3 * h8A4
    -- Term 1: ‖H''_C z / W_C z‖ ≤ M_in1 / √‖R - z‖
    have hT1 : ‖H''_C z / W_C z‖ ≤ M_in1 / Real.sqrt ‖(R : ℂ) - z‖ := by
      dsimp only [M_in1]
      rw [norm_div, div_div]
      exact div_le_div₀ hH''_nn (norm_H''_C_le hzR.le) (by positivity) hW_ge
    -- Term 2: ‖8 R^2 (H'^2 - H'(R)^2) S^3 / (4 R^2 W^3 S^3)‖ ≤ M_in2 / √‖R - z‖
    have hT2 : ‖(8 * (R : ℂ) ^ 2 * ((H'_C z) ^ 2 - (H'_C (R : ℂ)) ^ 2) * (S_C z) ^ 3) /
        (4 * (R : ℂ) ^ 2 * (W_C z) ^ 3 * (S_C z) ^ 3)‖ ≤ M_in2 / Real.sqrt ‖(R : ℂ) - z‖ := by
      have hRne : (R : ℂ) ≠ 0 := by exact_mod_cast R_pos.ne'
      have hSne := S_C_ne_zero hzR
      have hsimp : (8 * (R : ℂ) ^ 2 * ((H'_C z) ^ 2 - (H'_C (R : ℂ)) ^ 2) * (S_C z) ^ 3) /
          (4 * (R : ℂ) ^ 2 * (W_C z) ^ 3 * (S_C z) ^ 3) =
          2 * ((H'_C z) ^ 2 - (H'_C (R : ℂ)) ^ 2) / (W_C z) ^ 3 := by
        field_simp [hRne, hSne]; ring
      rw [hsimp, norm_div, norm_mul, norm_pow]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2]
      have hdiff_sq : ‖(H'_C z) ^ 2 - (H'_C (R : ℂ)) ^ 2‖ ≤
          2 * H'_R_val * H''_R_val * ‖(R : ℂ) - z‖ := by
        have hfact : (H'_C z) ^ 2 - (H'_C (R : ℂ)) ^ 2 =
            -(H'_C (R : ℂ) - H'_C z) * (H'_C z + H'_C (R : ℂ)) := by ring
        rw [hfact, norm_mul, norm_neg]
        have hadd : ‖H'_C z + H'_C (R : ℂ)‖ ≤ 2 * H'_R_val := by
          calc ‖H'_C z + H'_C (R : ℂ)‖ ≤ ‖H'_C z‖ + ‖H'_C (R : ℂ)‖ := norm_add_le _ _
            _ ≤ H'_R_val + H'_R_val := add_le_add (norm_H'_C_le hzR.le)
                (norm_H'_C_le (by rw [Complex.norm_real, Real.norm_of_nonneg R_pos.le]))
            _ = 2 * H'_R_val := by ring
        calc ‖H'_C (R : ℂ) - H'_C z‖ * ‖H'_C z + H'_C (R : ℂ)‖
            ≤ (H''_R_val * ‖(R : ℂ) - z‖) * (2 * H'_R_val) :=
              mul_le_mul (norm_H'_C_sub_R_le hzR.le) hadd (norm_nonneg _) (by positivity)
          _ = 2 * H'_R_val * H''_R_val * ‖(R : ℂ) - z‖ := by ring
      have hW3 : (2 * Real.sqrt c_Q) ^ 3 * (Real.sqrt ‖(R : ℂ) - z‖) ^ 3 ≤ ‖W_C z‖ ^ 3 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hW_ge 3
      calc 2 * ‖(H'_C z) ^ 2 - (H'_C (R : ℂ)) ^ 2‖ / ‖W_C z‖ ^ 3
          ≤ (2 * (2 * H'_R_val * H''_R_val * ‖(R : ℂ) - z‖)) /
              ((2 * Real.sqrt c_Q) ^ 3 * (Real.sqrt ‖(R : ℂ) - z‖) ^ 3) := by
            exact div_le_div₀ (by positivity) (by gcongr) (by positivity) hW3
        _ = M_in2 / Real.sqrt ‖(R : ℂ) - z‖ := by
            dsimp only [M_in2]
            rw [show (Real.sqrt ‖(R : ℂ) - z‖) ^ 3 =
              (Real.sqrt ‖(R : ℂ) - z‖) ^ 2 * Real.sqrt ‖(R : ℂ) - z‖ by ring,
              Real.sq_sqrt (norm_nonneg _)]
            field_simp [hRz_pos.ne', hsqrtRz_pos.ne', (Real.sqrt_pos.mpr hcQ_pos).ne']
            ring
    -- Term 3: ‖A ((2 A S)^3 - W^3) / (4 R^2 W^3 S^3)‖ ≤ M_in3 / √‖R - z‖
    have hT3 : ‖((A_const : ℂ) * ((2 * (A_const : ℂ) * S_C z) ^ 3 - (W_C z) ^ 3)) /
        (4 * (R : ℂ) ^ 2 * (W_C z) ^ 3 * (S_C z) ^ 3)‖ ≤ M_in3 / Real.sqrt ‖(R : ℂ) - z‖ := by
      have hsq_diff : (2 * (A_const : ℂ) * S_C z) ^ 2 - (W_C z) ^ 2 =
          4 * ((R : ℂ) - z) * (Q_C (R : ℂ) - Q_C z) := by
        rw [mul_pow, S_C_sq hzR, W_C_sq hzR, one_sub_four_H_C hzR.le, Q_C_R_eq, H'_C_R_eq_ofReal]
        have hA2 : (2 * (A_const : ℂ)) ^ 2 = 4 * (R : ℂ) * (H'_R_val : ℂ) := by
          have := A_const_sq
          exact_mod_cast (by linarith : (2 * A_const) ^ 2 = 4 * R * H'_R_val)
        rw [hA2]
        have hRne : (R : ℂ) ≠ 0 := by exact_mod_cast R_pos.ne'
        field_simp [hRne]
      have hlin_diff : 2 * (A_const : ℂ) * S_C z - W_C z =
          (4 * ((R : ℂ) - z) * (Q_C (R : ℂ) - Q_C z)) / (W_C z + 2 * (A_const : ℂ) * S_C z) := by
        rw [eq_div_iff hW_add_ne]
        linear_combination hsq_diff
      have hlin_bd : ‖2 * (A_const : ℂ) * S_C z - W_C z‖ ≤
          (4 * C_Q * ‖(R : ℂ) - z‖ ^ 2) / (3 * A_const * ‖S_C z‖) := by
        rw [hlin_diff, norm_div, norm_mul, norm_mul]
        have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
        rw [h4]
        refine div_le_div₀ (by positivity) ?_ (by positivity) hW_add_ge
        calc 4 * ‖(R : ℂ) - z‖ * ‖Q_C (R : ℂ) - Q_C z‖
            ≤ 4 * ‖(R : ℂ) - z‖ * (C_Q * ‖(R : ℂ) - z‖) := by
              gcongr; exact norm_Q_C_sub_R_le hzR.le
          _ = 4 * C_Q * ‖(R : ℂ) - z‖ ^ 2 := by ring
      have hquad_bd : ‖(2 * (A_const : ℂ) * S_C z) ^ 2 +
          (2 * (A_const : ℂ) * S_C z) * W_C z + (W_C z) ^ 2‖ ≤ 19 * A_const ^ 2 * ‖S_C z‖ ^ 2 := by
        have h2AS : ‖2 * (A_const : ℂ) * S_C z‖ = 2 * A_const * ‖S_C z‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg A_const_pos.le]; norm_num
        calc ‖(2 * (A_const : ℂ) * S_C z) ^ 2 + (2 * (A_const : ℂ) * S_C z) * W_C z + (W_C z) ^ 2‖
            ≤ ‖(2 * (A_const : ℂ) * S_C z) ^ 2 + (2 * (A_const : ℂ) * S_C z) * W_C z‖ + ‖(W_C z) ^ 2‖ :=
              norm_add_le _ _
          _ ≤ (‖(2 * (A_const : ℂ) * S_C z) ^ 2‖ + ‖(2 * (A_const : ℂ) * S_C z) * W_C z‖) + ‖(W_C z) ^ 2‖ := by
              gcongr; exact norm_add_le _ _
          _ = (2 * A_const * ‖S_C z‖) ^ 2 + (2 * A_const * ‖S_C z‖) * ‖W_C z‖ + ‖W_C z‖ ^ 2 := by
              rw [norm_pow, norm_pow, norm_mul (2 * (A_const : ℂ) * S_C z) (W_C z), h2AS]
          _ ≤ (2 * A_const * ‖S_C z‖) ^ 2 + (2 * A_const * ‖S_C z‖) * (3 * A_const * ‖S_C z‖) +
                (3 * A_const * ‖S_C z‖) ^ 2 := by gcongr
          _ = 19 * A_const ^ 2 * ‖S_C z‖ ^ 2 := by ring
      have hcube : (2 * (A_const : ℂ) * S_C z) ^ 3 - (W_C z) ^ 3 =
          (2 * (A_const : ℂ) * S_C z - W_C z) *
            ((2 * (A_const : ℂ) * S_C z) ^ 2 + (2 * (A_const : ℂ) * S_C z) * W_C z + (W_C z) ^ 2) := by
        ring
      rw [norm_div, norm_mul, hcube, norm_mul, norm_mul, norm_mul, norm_mul,
        norm_pow, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg A_const_pos.le, Real.norm_of_nonneg R_pos.le]
      have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
      rw [h4]
      have hnum : A_const * (‖2 * (A_const : ℂ) * S_C z - W_C z‖ *
          ‖(2 * (A_const : ℂ) * S_C z) ^ 2 + (2 * (A_const : ℂ) * S_C z) * W_C z + (W_C z) ^ 2‖) ≤
          (76 / 3 : ℝ) * A_const ^ 2 * C_Q * ‖(R : ℂ) - z‖ ^ 2 * ‖S_C z‖ := by
        calc A_const * (‖2 * (A_const : ℂ) * S_C z - W_C z‖ *
              ‖(2 * (A_const : ℂ) * S_C z) ^ 2 + (2 * (A_const : ℂ) * S_C z) * W_C z + (W_C z) ^ 2‖)
            ≤ A_const * (((4 * C_Q * ‖(R : ℂ) - z‖ ^ 2) / (3 * A_const * ‖S_C z‖)) *
                (19 * A_const ^ 2 * ‖S_C z‖ ^ 2)) := by
              gcongr
          _ = (76 / 3 : ℝ) * A_const ^ 2 * C_Q * ‖(R : ℂ) - z‖ ^ 2 * ‖S_C z‖ := by
              field_simp [A_const_pos.ne', hS_pos.ne']; ring
      have hden : 4 * R ^ 2 * ((2 * Real.sqrt c_Q) ^ 3 * (Real.sqrt ‖(R : ℂ) - z‖) ^ 3) * ‖S_C z‖ ^ 3 ≤
          4 * R ^ 2 * ‖W_C z‖ ^ 3 * ‖S_C z‖ ^ 3 := by
        have hW3 : (2 * Real.sqrt c_Q) ^ 3 * (Real.sqrt ‖(R : ℂ) - z‖) ^ 3 ≤ ‖W_C z‖ ^ 3 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hW_ge 3
        gcongr
      calc A_const * (‖2 * (A_const : ℂ) * S_C z - W_C z‖ *
              ‖(2 * (A_const : ℂ) * S_C z) ^ 2 + (2 * (A_const : ℂ) * S_C z) * W_C z + (W_C z) ^ 2‖) /
            (4 * R ^ 2 * ‖W_C z‖ ^ 3 * ‖S_C z‖ ^ 3)
          ≤ ((76 / 3 : ℝ) * A_const ^ 2 * C_Q * ‖(R : ℂ) - z‖ ^ 2 * ‖S_C z‖) /
              (4 * R ^ 2 * ((2 * Real.sqrt c_Q) ^ 3 * (Real.sqrt ‖(R : ℂ) - z‖) ^ 3) * ‖S_C z‖ ^ 3) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = M_in3 / Real.sqrt ‖(R : ℂ) - z‖ := by
            dsimp only [M_in3]
            rw [hS_eq]
            have hsq1 : (Real.sqrt ‖(R : ℂ) - z‖) ^ 2 = ‖(R : ℂ) - z‖ := Real.sq_sqrt (norm_nonneg _)
            have hsq2 : (Real.sqrt R) ^ 2 = R := Real.sq_sqrt R_pos.le
            have hRsqrt : 0 < Real.sqrt R := Real.sqrt_pos.mpr R_pos
            field_simp [hRsqrt.ne', hsqrtRz_pos.ne', (Real.sqrt_pos.mpr hcQ_pos).ne', R_pos.ne']
            rw [show (Real.sqrt ‖(R : ℂ) - z‖) ^ 4 =
              ((Real.sqrt ‖(R : ℂ) - z‖) ^ 2) ^ 2 by ring, hsq1, hsq2]
            ring
    -- Combine T1, T2, T3
    have hE_le : ‖E''_C z‖ ≤ (M_in1 + M_in2 + M_in3) * (1 / Real.sqrt ‖(R : ℂ) - z‖) := by
      rw [hE'', add_sub_assoc, hsplit]
      calc ‖H''_C z / W_C z + ((8 * (R : ℂ) ^ 2 * ((H'_C z) ^ 2 - (H'_C (R : ℂ)) ^ 2) * (S_C z) ^ 3) /
              (4 * (R : ℂ) ^ 2 * (W_C z) ^ 3 * (S_C z) ^ 3) +
            ((A_const : ℂ) * ((2 * (A_const : ℂ) * S_C z) ^ 3 - (W_C z) ^ 3)) /
              (4 * (R : ℂ) ^ 2 * (W_C z) ^ 3 * (S_C z) ^ 3))‖
          ≤ ‖H''_C z / W_C z‖ +
              (‖(8 * (R : ℂ) ^ 2 * ((H'_C z) ^ 2 - (H'_C (R : ℂ)) ^ 2) * (S_C z) ^ 3) /
                (4 * (R : ℂ) ^ 2 * (W_C z) ^ 3 * (S_C z) ^ 3)‖ +
               ‖((A_const : ℂ) * ((2 * (A_const : ℂ) * S_C z) ^ 3 - (W_C z) ^ 3)) /
                (4 * (R : ℂ) ^ 2 * (W_C z) ^ 3 * (S_C z) ^ 3)‖) :=
            (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
        _ ≤ M_in1 / Real.sqrt ‖(R : ℂ) - z‖ +
              (M_in2 / Real.sqrt ‖(R : ℂ) - z‖ + M_in3 / Real.sqrt ‖(R : ℂ) - z‖) := by
            linarith
        _ = (M_in1 + M_in2 + M_in3) * (1 / Real.sqrt ‖(R : ℂ) - z‖) := by ring
    have hM_nn : 0 ≤ M_in1 + M_in2 + M_in3 := hM_in_nn
    calc ‖E''_C z‖
        ≤ (M_in1 + M_in2 + M_in3) * (1 / Real.sqrt ‖(R : ℂ) - z‖) := hE_le
      _ ≤ (M_in1 + M_in2 + M_in3) * (1 + 1 / Real.sqrt ‖(R : ℂ) - z‖) := by
          gcongr; linarith
      _ ≤ max (M_in1 + M_in2 + M_in3) M_out * (1 + 1 / Real.sqrt ‖(R : ℂ) - z‖) := by
          gcongr; exact le_max_left _ _
  · -- Case 2: z ∈ ball 0 R \ D, so δ ≤ ‖z - R‖ = ‖R - z‖
    have hδ_le : δ ≤ ‖(R : ℂ) - z‖ := by
      have hnot : z ∉ Metric.ball (R : ℂ) δ := fun h => hzD ⟨hz, h⟩
      rw [Metric.mem_ball, not_lt, Complex.dist_eq, norm_sub_rev] at hnot
      exact hnot
    have hsqrt_le : Real.sqrt δ ≤ Real.sqrt ‖(R : ℂ) - z‖ := Real.sqrt_le_sqrt hδ_le
    have hW_ge_δ : 2 * Real.sqrt c_Q * Real.sqrt δ ≤ ‖W_C z‖ :=
      le_trans (by gcongr) hW_ge
    have hS_ge_δ : Real.sqrt δ / Real.sqrt R ≤ ‖S_C z‖ := by
      rw [hS_eq]; gcongr
    have h1 : ‖H''_C z / W_C z‖ ≤ H''_R_val / (2 * Real.sqrt c_Q * Real.sqrt δ) := by
      rw [norm_div]
      exact div_le_div₀ hH''_nn (norm_H''_C_le hzR.le) (by positivity) hW_ge_δ
    have h2 : ‖2 * (H'_C z) ^ 2 / (W_C z) ^ 3‖ ≤ 2 * H'_R_val ^ 2 / (2 * Real.sqrt c_Q * Real.sqrt δ) ^ 3 := by
      rw [norm_div, norm_mul, norm_pow, norm_pow]
      have h2' : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2']
      exact div_le_div₀ (by positivity)
        (by gcongr; exact norm_H'_C_le hzR.le) (by positivity)
        (pow_le_pow_left₀ (by positivity) hW_ge_δ 3)
    have h3 : ‖(A_const : ℂ) / (4 * (R : ℂ) ^ 2 * (S_C z) ^ 3)‖ ≤
        A_const / (4 * R ^ 2 * (Real.sqrt δ / Real.sqrt R) ^ 3) := by
      rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg A_const_pos.le,
        Real.norm_of_nonneg R_pos.le]
      have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
      rw [h4]
      exact div_le_div₀ A_const_pos.le le_rfl (by positivity) (by gcongr)
    have hE_le : ‖E''_C z‖ ≤ M_out := by
      rw [hE'']
      calc ‖H''_C z / W_C z + 2 * (H'_C z) ^ 2 / (W_C z) ^ 3 -
              (A_const : ℂ) / (4 * (R : ℂ) ^ 2 * (S_C z) ^ 3)‖
          ≤ ‖H''_C z / W_C z + 2 * (H'_C z) ^ 2 / (W_C z) ^ 3‖ +
              ‖(A_const : ℂ) / (4 * (R : ℂ) ^ 2 * (S_C z) ^ 3)‖ := norm_sub_le _ _
        _ ≤ (‖H''_C z / W_C z‖ + ‖2 * (H'_C z) ^ 2 / (W_C z) ^ 3‖) +
              ‖(A_const : ℂ) / (4 * (R : ℂ) ^ 2 * (S_C z) ^ 3)‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ M_out := by dsimp only [M_out]; linarith
    have hnn : 0 ≤ 1 / Real.sqrt ‖(R : ℂ) - z‖ := by positivity
    calc ‖E''_C z‖ ≤ M_out := hE_le
      _ ≤ M_out * (1 + 1 / Real.sqrt ‖(R : ℂ) - z‖) := by nlinarith [hM_out_nn]
      _ ≤ max (M_in1 + M_in2 + M_in3) M_out * (1 + 1 / Real.sqrt ‖(R : ℂ) - z‖) := by
          gcongr; exact le_max_right _ _

/-! ### Part 7: Fourier coefficient extraction and O(ρ^n / n^2) bound on e_coeff -/

lemma integral_exp_I_mul_int (k : ℤ) :
    (∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) =
      if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      Complex.real_smul, mul_one]
    push_cast; ring
  · have hkC : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    have hd : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) / (Complex.I * (k : ℂ)))
          (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => Complex.I * (k : ℂ) * (t : ℂ)) (Complex.I * (k : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (k : ℂ))
      have h2 := (h1.cexp).div_const (Complex.I * (k : ℂ))
      simpa [mul_div_cancel_right₀ _ hkC] using h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
    · have hexp_eq : Complex.exp (Complex.I * (k : ℂ) * (Real.pi : ℂ)) =
          Complex.exp (Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
        rw [Complex.exp_eq_exp_iff_exists_int]
        refine ⟨k, ?_⟩
        push_cast; ring
      rw [hexp_eq, sub_self]
    · exact ((continuous_const.mul Complex.continuous_ofReal).cexp).intervalIntegrable _ _

lemma norm_R_sub_circle_ge {r θ : ℝ} (hr : R / 2 ≤ r) (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    (R / Real.pi) * |θ| ≤ ‖(R : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ := by
  have hhalf : |θ| / Real.pi ≤ |Real.sin (θ / 2)| := by
    have habs_le : |θ / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have : |θ| ≤ Real.pi := abs_le.mpr ⟨hθ.1.le, hθ.2⟩
      linarith
    have hsin := Real.mul_le_sin (abs_nonneg (θ / 2)) habs_le
    have hsin_eq : Real.sin |θ / 2| = |Real.sin (θ / 2)| := by
      rcases le_total 0 (θ / 2) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [hθ.2]))]
      · rw [abs_of_nonpos h, Real.sin_neg, abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h (by linarith [hθ.1]))]
    rw [hsin_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
    have hmul_eq : 2 / Real.pi * (|θ| / 2) = |θ| / Real.pi := by ring
    linarith
  have hsq : ((R / Real.pi) * |θ|) ^ 2 ≤
      ‖(R : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 := by
    have hnorm_sq : ‖(R : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 =
        (R - r) ^ 2 + 4 * R * r * (Real.sin (θ / 2)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hexp : Complex.exp (Complex.I * (θ : ℂ)) =
          (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
        rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      rw [hexp]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.add_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.mul_im,
        Complex.add_im, mul_zero, sub_zero, zero_mul, add_zero, mul_one]
      have hcos : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
        have := Real.cos_two_mul' (θ / 2)
        have hsc := Real.sin_sq_add_cos_sq (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring] at this
        linarith
      have hsc2 := Real.sin_sq_add_cos_sq θ
      linear_combination r ^ 2 * hsc2 - 2 * R * r * hcos
    rw [hnorm_sq]
    have h1 : (|θ| / Real.pi) ^ 2 ≤ (Real.sin (θ / 2)) ^ 2 := by
      have : |Real.sin (θ / 2)| ^ 2 = (Real.sin (θ / 2)) ^ 2 := sq_abs _
      rw [← this]
      exact pow_le_pow_left₀ (by positivity) hhalf 2
    have h2 : 2 * R ^ 2 ≤ 4 * R * r := by nlinarith [R_pos]
    have h3 : (R / Real.pi * |θ|) ^ 2 = R ^ 2 * (|θ| / Real.pi) ^ 2 := by ring
    nlinarith [sq_nonneg (R - r), sq_nonneg (Real.sin (θ / 2))]
  have hnn : 0 ≤ (R / Real.pi) * |θ| := by positivity [R_pos]
  nlinarith [norm_nonneg ((R : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))]

lemma integral_inv_sqrt_abs :
    MeasureTheory.IntegrableOn (fun θ : ℝ => 1 / Real.sqrt |θ|) (Set.Ioc (-Real.pi) Real.pi) ∧
    (∫ θ in Set.Ioc (-Real.pi) Real.pi, (1 / Real.sqrt |θ|)) = 4 * Real.sqrt Real.pi := by
  have hpos_int : IntervalIntegrable (fun θ : ℝ => θ ^ (-(1 / 2 : ℝ))) MeasureTheory.volume 0 Real.pi :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hpos_eq : (∫ θ in (0 : ℝ)..Real.pi, θ ^ (-(1 / 2 : ℝ))) = 2 * Real.sqrt Real.pi := by
    rw [integral_rpow (Or.inl (by norm_num))]
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num), sub_zero,
      Real.sqrt_eq_rpow]
    ring
  have hpos_ae : ∀ θ ∈ Set.Ioc (0 : ℝ) Real.pi, 1 / Real.sqrt |θ| = θ ^ (-(1 / 2 : ℝ)) := by
    intro θ hθ
    rw [abs_of_pos hθ.1, Real.sqrt_eq_rpow, one_div, Real.rpow_neg hθ.1.le]
  have hneg_ae : ∀ θ ∈ Set.Ioc (-Real.pi) 0, 1 / Real.sqrt |θ| = (-θ) ^ (-(1 / 2 : ℝ)) := by
    intro θ hθ
    rw [abs_of_nonpos hθ.2, Real.sqrt_eq_rpow, one_div, Real.rpow_neg (by linarith [hθ.2])]
  have hint_pos : IntervalIntegrable (fun θ : ℝ => 1 / Real.sqrt |θ|) MeasureTheory.volume 0 Real.pi := by
    refine hpos_int.congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with θ hθ
    rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
    exact (hpos_ae θ hθ).symm
  have hint_neg : IntervalIntegrable (fun θ : ℝ => 1 / Real.sqrt |θ|) MeasureTheory.volume (-Real.pi) 0 := by
    have hcomp : IntervalIntegrable (fun θ : ℝ => (-θ) ^ (-(1 / 2 : ℝ))) MeasureTheory.volume (-Real.pi) 0 := by
      rw [IntervalIntegrable.iff_comp_neg]
      simpa using hpos_int.symm
    refine hcomp.congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with θ hθ
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
    exact (hneg_ae θ hθ).symm
  have hint_full := hint_neg.trans hint_pos
  constructor
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])).mp hint_full
  · rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos]
    have h1 : (∫ θ in (0 : ℝ)..Real.pi, 1 / Real.sqrt |θ|) = 2 * Real.sqrt Real.pi := by
      rw [← hpos_eq]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with θ hθ
      rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
      exact hpos_ae θ hθ
    have h2 : (∫ θ in (-Real.pi)..0, 1 / Real.sqrt |θ|) = 2 * Real.sqrt Real.pi := by
      have h2' : (∫ θ in (-Real.pi)..0, 1 / Real.sqrt |θ|) =
          ∫ θ in (-Real.pi)..0, (-θ) ^ (-(1 / 2 : ℝ)) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with θ hθ
        rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
        exact hneg_ae θ hθ
      rw [h2', intervalIntegral.integral_comp_neg (fun θ : ℝ => θ ^ (-(1 / 2 : ℝ)))]
      simpa using hpos_eq
    linarith

lemma exists_e_coeff_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 2 ≤ n →
      |e_coeff n| * R ^ n ≤ K / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) := by
  obtain ⟨M, hM_nn, hM⟩ := exists_E''_bound
  obtain ⟨hint_inv, hval_inv⟩ := integral_inv_sqrt_abs
  have hR_pos : 0 < R := R_pos
  have hA_pos : 0 < A_const := A_const_pos
  set K₀ : ℝ := (M * (2 * Real.pi + Real.sqrt (Real.pi / R) * (4 * Real.sqrt Real.pi))) / (2 * Real.pi)
  have hK₀_nn : 0 ≤ K₀ := by dsimp only [K₀]; positivity
  -- First prove for every m : ℕ and r ∈ (R/2, R):
  -- ((m + 2) * (m + 1) * |e_coeff (m + 2)| * r ^ m) ≤ K₀
  have hbound_r : ∀ (m : ℕ) (r : ℝ), R / 2 < r → r < R →
      ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * |e_coeff (m + 2)| * r ^ m ≤ K₀ := by
    intro m r hr_lo hr_hi
    have hr_pos : 0 < r := lt_trans (by linarith [R_pos]) hr_lo
    set μ := MeasureTheory.volume.restrict (Set.Ioc (-Real.pi) Real.pi)
    have hμ_pi : μ.real Set.univ = 2 * Real.pi := by
      rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
      ring
    -- Term-by-term integration of E''_C (r * exp (I * θ)) * exp (-I * m * θ)
    set b : ℕ → ℂ := fun k => (((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) * (e_coeff (k + 2) : ℂ))
    set F_term : ℕ → ℝ → ℂ := fun k θ =>
      b k * (r : ℂ) ^ k * Complex.exp (Complex.I * ((k : ℤ) - (m : ℤ) : ℤ) * (θ : ℂ))
    have hF_eq : ∀ θ : ℝ,
        E''_C ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
          Complex.exp (-(Complex.I * (m : ℂ) * (θ : ℂ))) = ∑' k : ℕ, F_term k θ := by
      intro θ
      have hz_lt : ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ < R := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          Complex.norm_exp_I_mul_ofReal, mul_one]
        exact hr_hi
      rw [E''_C_tsum hz_lt, ← tsum_mul_right]
      refine tsum_congr fun k => ?_
      dsimp only [F_term]
      rw [mul_pow, ← Complex.exp_nat_mul]
      have hmul_exp : Complex.exp ((k : ℂ) * (Complex.I * (θ : ℂ))) *
          Complex.exp (-(Complex.I * (m : ℂ) * (θ : ℂ))) =
          Complex.exp (Complex.I * ((k : ℤ) - (m : ℤ) : ℤ) * (θ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc b k * ((r : ℂ) ^ k * Complex.exp ((k : ℂ) * (Complex.I * (θ : ℂ)))) *
              Complex.exp (-(Complex.I * (m : ℂ) * (θ : ℂ)))
          = b k * (r : ℂ) ^ k * (Complex.exp ((k : ℂ) * (Complex.I * (θ : ℂ))) *
              Complex.exp (-(Complex.I * (m : ℂ) * (θ : ℂ)))) := by ring
        _ = b k * (r : ℂ) ^ k * Complex.exp (Complex.I * ((k : ℤ) - (m : ℤ) : ℤ) * (θ : ℂ)) := by
            rw [hmul_exp]
    have hF_int : ∀ k, MeasureTheory.Integrable (F_term k) μ := by
      intro k
      have hcont : Continuous (F_term k) :=
        continuous_const.mul ((continuous_const.mul Complex.continuous_ofReal).cexp)
      exact hcont.integrableOn_Ioc
    have hb_summable : Summable fun k => ‖b k‖ * r ^ k := by
      have h1 := (summable_pow_f_of_lt_R 2 hr_pos.le hr_hi).mul_right (r⁻¹ ^ 2)
      have hq0 : 0 ≤ r / R := by positivity [R_pos]
      have hq1 : r / R < 1 := (div_lt_one R_pos).mpr hr_hi
      have h2 := ((summable_pow_mul_geometric_of_norm_lt_one 2
        (by rw [Real.norm_of_nonneg hq0]; exact hq1)).mul_right (r⁻¹ ^ 2)).mul_left A_const
      refine (h1.add h2).comp_injective (add_left_injective 2) |>.of_nonneg_of_le
        (fun k => by positivity) (fun k => ?_)
      simp only [Function.comp_apply, Pi.add_apply]
      have hb_norm : ‖b k‖ ≤ ((k + 2 : ℕ) : ℝ) ^ 2 * ((f (k + 2) : ℝ) + A_const * (R⁻¹) ^ (k + 2)) := by
        dsimp only [b]
        rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_real,
          Real.norm_eq_abs, e_coeff]
        have h1' : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ k + 2)
        have he_le : |(f (k + 2) : ℝ) + A_const * s_coeff (k + 2) * (R⁻¹) ^ (k + 2)| ≤
            (f (k + 2) : ℝ) + A_const * (R⁻¹) ^ (k + 2) := by
          calc |(f (k + 2) : ℝ) + A_const * s_coeff (k + 2) * (R⁻¹) ^ (k + 2)|
              ≤ |(f (k + 2) : ℝ)| + |A_const * s_coeff (k + 2) * (R⁻¹) ^ (k + 2)| := abs_add_le _ _
            _ = (f (k + 2) : ℝ) + A_const * |s_coeff (k + 2)| * (R⁻¹) ^ (k + 2) := by
                rw [abs_of_nonneg (Nat.cast_nonneg _), abs_mul, abs_mul,
                  abs_of_pos A_const_pos, abs_of_pos (pow_pos (inv_pos.mpr R_pos) _)]
            _ ≤ (f (k + 2) : ℝ) + A_const * 1 * (R⁻¹) ^ (k + 2) := by
                gcongr; exact abs_s_coeff_le_one _
            _ = (f (k + 2) : ℝ) + A_const * (R⁻¹) ^ (k + 2) := by ring
        calc ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) *
              |(f (k + 2) : ℝ) + A_const * s_coeff (k + 2) * (R⁻¹) ^ (k + 2)|
            ≤ ((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) *
              ((f (k + 2) : ℝ) + A_const * (R⁻¹) ^ (k + 2)) := by gcongr
          _ = ((k + 2 : ℕ) : ℝ) ^ 2 * ((f (k + 2) : ℝ) + A_const * (R⁻¹) ^ (k + 2)) := by rw [sq]
      have hpow : r ^ k = r ^ (k + 2) * r⁻¹ ^ 2 := by
        rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hr_pos.ne', one_pow, mul_one]
      calc ‖b k‖ * r ^ k
          ≤ ((k + 2 : ℕ) : ℝ) ^ 2 * ((f (k + 2) : ℝ) + A_const * (R⁻¹) ^ (k + 2)) * r ^ k := by
            gcongr
        _ = ((k + 2 : ℕ) : ℝ) ^ 2 * (f (k + 2) : ℝ) * r ^ (k + 2) * r⁻¹ ^ 2 +
            A_const * (((k + 2 : ℕ) : ℝ) ^ 2 * (r / R) ^ (k + 2) * r⁻¹ ^ 2) := by
            rw [hpow, div_eq_mul_inv, mul_pow]; ring
    have hF_sum : Summable fun k => ∫ θ, ‖F_term k θ‖ ∂μ := by
      have heq : (fun k => ∫ θ, ‖F_term k θ‖ ∂μ) = (fun k => (2 * Real.pi) * (‖b k‖ * r ^ k)) := by
        ext k
        have hnorm_const : ∀ θ : ℝ, ‖F_term k θ‖ = ‖b k‖ * r ^ k := by
          intro θ
          dsimp only [F_term]
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
          have hexp1 : ‖Complex.exp (Complex.I * (((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ))‖ = 1 := by
            rw [show Complex.I * (((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) =
              ((((k : ℤ) - (m : ℤ) : ℤ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
            exact Complex.norm_exp_ofReal_mul_I _
          rw [hexp1, mul_one]
        simp_rw [hnorm_const, MeasureTheory.integral_const, smul_eq_mul, hμ_pi]
      rw [heq]
      exact hb_summable.mul_left _
    have hint_eq : (∫ θ, E''_C ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
        Complex.exp (-(Complex.I * (m : ℂ) * (θ : ℂ))) ∂μ) =
        ((2 * Real.pi : ℝ) : ℂ) * (b m * (r : ℂ) ^ m) := by
      simp_rw [hF_eq]
      rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
      rw [tsum_eq_single m]
      · simp only [F_term, sub_self, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
        rw [MeasureTheory.integral_const, Complex.real_smul, hμ_pi]
      · intro k hk
        simp only [F_term]
        rw [MeasureTheory.integral_const_mul]
        have hIoc : (∫ θ, Complex.exp (Complex.I * (((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ)) ∂μ) =
            ∫ θ in (-Real.pi)..Real.pi,
              Complex.exp (Complex.I * (((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ)) :=
          (intervalIntegral.integral_of_le (by linarith [Real.pi_pos])).symm
        rw [hIoc, integral_exp_I_mul_int ((k : ℤ) - (m : ℤ))]
        have hne : (k : ℤ) - (m : ℤ) ≠ 0 := by omega
        simp [hne]
    -- Now take norms!
    have hnorm_lhs : 2 * Real.pi * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * |e_coeff (m + 2)| * r ^ m) ≤
        ∫ θ, ‖E''_C ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ∂μ := by
      have h1 : ‖((2 * Real.pi : ℝ) : ℂ) * (b m * (r : ℂ) ^ m)‖ =
          2 * Real.pi * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * |e_coeff (m + 2)| * r ^ m) := by
        dsimp only [b]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
          Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hr_pos.le]
      rw [← h1, ← hint_eq]
      calc ‖∫ θ, E''_C ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
              Complex.exp (-(Complex.I * (m : ℂ) * (θ : ℂ))) ∂μ‖
          ≤ ∫ θ, ‖E''_C ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
              Complex.exp (-(Complex.I * (m : ℂ) * (θ : ℂ)))‖ ∂μ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ = ∫ θ, ‖E''_C ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ∂μ := by
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
            dsimp only
            rw [norm_mul]
            have hexp1 : ‖Complex.exp (-(Complex.I * (m : ℂ) * (θ : ℂ)))‖ = 1 := by
              rw [show -(Complex.I * (m : ℂ) * (θ : ℂ)) = ((-(m * θ) : ℝ) : ℂ) * Complex.I by
                push_cast; ring]
              exact Complex.norm_exp_ofReal_mul_I _
            rw [hexp1, mul_one]
    -- Bound the RHS integral by M * (2π + √(π/R) * 4√π)
    have hE''_cont : Continuous (fun θ : ℝ => ‖E''_C ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) := by
      have hcircle : Continuous (fun θ : ℝ => (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) :=
        continuous_const.mul ((continuous_const.mul Complex.continuous_ofReal).cexp)
      have hE_cont : ContinuousOn E''_C (Metric.ball (0 : ℂ) R) := by
        intro z hz
        have hzR : ‖z‖ < R := by simpa [Metric.mem_ball] using hz
        have hF'' : ContinuousAt F''_C z := by
          have heq_ev : F''_C =ᶠ[𝓝 z] (fun w => H''_C w / W_C w + 2 * (H'_C w) ^ 2 / (W_C w) ^ 3) := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
            exact F''_C_eq (by simpa [Metric.mem_ball] using hw)
          have hW : ContinuousAt W_C z :=
            ((hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_F_C hzR).const_mul 2)).continuousAt
          have hH' : ContinuousAt H'_C z := (hasDerivAt_H'_C (hzR.trans R_lt_sqrt_R)).continuousAt
          have hH'' : ContinuousAt H''_C z := by
            -- H''_C is a convergent power series on ball 0 √R
            set r₁ : ℝ := (R + Real.sqrt R) / 2 with hr1_def
            have hr1_lt : r₁ < Real.sqrt R := by linarith [R_lt_sqrt_R]
            have hr1_pos : 0 < r₁ := by linarith [R_pos, R_lt_sqrt_R]
            have hcontOn : ContinuousOn H''_C (Metric.closedBall (0 : ℂ) r₁) := by
              refine continuousOn_tsum
                (u := fun n : ℕ => (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (g n : ℝ) * r₁ ^ (n - 2))
                (fun n => (continuous_const.mul (continuous_pow _)).continuousOn)
                (summable_g_deriv2_norm hr1_pos.le hr1_lt)
                (fun n w hw => ?_)
              rw [Metric.mem_closedBall, dist_zero_right] at hw
              rw [norm_mul, norm_mul, norm_mul, norm_pow,
                Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
              gcongr
            exact hcontOn.continuousAt (Metric.closedBall_mem_nhds_of_mem (by
              rw [Metric.mem_ball, dist_zero_right]; linarith [R_lt_sqrt_R]))
          have hWne := W_C_ne_zero hzR
          exact ((hH''.div hW hWne).add ((continuousAt_const.mul (hH'.pow 2)).div (hW.pow 3)
            (pow_ne_zero 3 hWne))).congr heq_ev.symm
        have hS'' : ContinuousAt S''_C z := by
          have heq_ev : S''_C =ᶠ[𝓝 z] (fun w => -1 / (4 * (R : ℂ) ^ 2 * (S_C w) ^ 3)) := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
            exact S''_C_eq (by simpa [Metric.mem_ball] using hw)
          have hS : ContinuousAt S_C z := (hasDerivAt_S_C hzR).continuousAt
          have hRne : (R : ℂ) ≠ 0 := by exact_mod_cast R_pos.ne'
          exact (continuousAt_const.div (continuousAt_const.mul (hS.pow 3))
            (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hRne))
              (pow_ne_zero 3 (S_C_ne_zero hzR)))).congr heq_ev.symm
        exact (hF''.add (continuousAt_const.mul hS'')).continuousWithinAt
      exact (hE_cont.comp_continuous hcircle (fun θ => by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr_pos.le, Complex.norm_exp_I_mul_ofReal, mul_one]
        exact hr_hi)).norm
    have hE''_int : MeasureTheory.Integrable
        (fun θ : ℝ => ‖E''_C ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) μ :=
      hE''_cont.integrableOn_Ioc
    have hdom_int : MeasureTheory.Integrable
        (fun θ : ℝ => M * (1 + Real.sqrt (Real.pi / R) * (1 / Real.sqrt |θ|))) μ :=
      ((MeasureTheory.integrable_const (1 : ℝ)).add (hint_inv.const_mul _)).const_mul M
    have hle_ae : ∀ᵐ θ : ℝ ∂μ,
        ‖E''_C ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤
        M * (1 + Real.sqrt (Real.pi / R) * (1 / Real.sqrt |θ|)) := by
      have h0_ae : ∀ᵐ θ : ℝ ∂μ, θ ≠ 0 := by
        rw [MeasureTheory.ae_iff]
        have : {θ : ℝ | ¬ θ ≠ 0} = {0} := by ext θ; simp
        rw [this]
        exact le_antisymm ((MeasureTheory.Measure.restrict_apply_le _ _).trans_eq (by simp)) bot_le
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc, h0_ae] with θ hθ hθ0
      have hz_mem : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr_pos.le, Complex.norm_exp_I_mul_ofReal, mul_one]
        exact hr_hi
      have h1 := hM _ hz_mem
      have h2 := norm_R_sub_circle_ge hr_lo.le hθ
      have habs_pos : 0 < |θ| := abs_pos.mpr hθ0
      have hinv_le : 1 / Real.sqrt ‖(R : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ≤
          Real.sqrt (Real.pi / R) * (1 / Real.sqrt |θ|) := by
        have hsqrt_le : Real.sqrt ((R / Real.pi) * |θ|) ≤
            Real.sqrt ‖(R : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ :=
          Real.sqrt_le_sqrt h2
        calc 1 / Real.sqrt ‖(R : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖
            ≤ 1 / Real.sqrt ((R / Real.pi) * |θ|) :=
              one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity [R_pos])) hsqrt_le
          _ = Real.sqrt (Real.pi / R) * (1 / Real.sqrt |θ|) := by
              rw [Real.sqrt_mul (by positivity [R_pos]), Real.sqrt_div Real.pi_pos.le,
                Real.sqrt_div R_pos.le]
              field_simp [(Real.sqrt_pos.mpr R_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
                (Real.sqrt_pos.mpr habs_pos).ne']
      exact h1.trans (by gcongr)
    have hint_le : (∫ θ, ‖E''_C ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ∂μ) ≤
        M * (2 * Real.pi + Real.sqrt (Real.pi / R) * (4 * Real.sqrt Real.pi)) := by
      calc ∫ θ, ‖E''_C ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ∂μ
          ≤ ∫ θ, M * (1 + Real.sqrt (Real.pi / R) * (1 / Real.sqrt |θ|)) ∂μ :=
            MeasureTheory.integral_mono_ae hE''_int hdom_int hle_ae
        _ = M * ((∫ _θ, (1 : ℝ) ∂μ) + Real.sqrt (Real.pi / R) * ∫ θ, (1 / Real.sqrt |θ|) ∂μ) := by
            rw [MeasureTheory.integral_const_mul,
              MeasureTheory.integral_add (MeasureTheory.integrable_const _) (hint_inv.const_mul _),
              MeasureTheory.integral_const_mul]
        _ = M * (2 * Real.pi + Real.sqrt (Real.pi / R) * (4 * Real.sqrt Real.pi)) := by
            rw [MeasureTheory.integral_const, smul_eq_mul, mul_one, hμ_pi, hval_inv]
    have hfin := hnorm_lhs.trans hint_le
    dsimp only [K₀]
    rw [le_div_iff₀ (by positivity)]
    linarith
  -- Take r → R⁻
  refine ⟨K₀ * R ^ 2, by positivity, ?_⟩
  intro n hn
  have hlim : Filter.Tendsto
      (fun r : ℝ => (n : ℝ) * ((n - 1 : ℕ) : ℝ) * |e_coeff n| * r ^ (n - 2))
      (nhdsWithin R (Set.Iio R))
      (𝓝 ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * |e_coeff n| * R ^ (n - 2))) :=
    ((continuous_const.mul (continuous_pow (n - 2))).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ r in nhdsWithin R (Set.Iio R),
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * |e_coeff n| * r ^ (n - 2) ≤ K₀ := by
    have hIoo : Set.Ioo (R / 2) R ∈ nhdsWithin R (Set.Iio R) := by
      refine Filter.mem_of_superset
        (Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith [R_pos] : R / 2 < R)))
          self_mem_nhdsWithin)
        (fun r hr => ⟨hr.1, hr.2⟩)
    filter_upwards [hIoo] with r hr
    have h := hbound_r (n - 2) r hr.1 hr.2
    have h1 : n - 2 + 2 = n := by omega
    have h2 : n - 2 + 1 = n - 1 := by omega
    simpa [h1, h2] using h
  have hR_bd : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * |e_coeff n| * R ^ (n - 2) ≤ K₀ :=
    le_of_tendsto hlim hev
  have hpow : R ^ n = R ^ (n - 2) * R ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  have hpos_den : 0 < (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
    have : 0 < n - 1 := by omega
    positivity
  rw [hpow, le_div_iff₀ hpos_den]
  calc |e_coeff n| * (R ^ (n - 2) * R ^ 2) * ((n : ℝ) * ((n - 1 : ℕ) : ℝ))
      = ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * |e_coeff n| * R ^ (n - 2)) * R ^ 2 := by ring
    _ ≤ K₀ * R ^ 2 := by gcongr

/-! ### Part 8: Stirling asymptotic for Catalan numbers and final theorem -/

lemma tendsto_catalan_asymptotic :
    Filter.Tendsto
      (fun n : ℕ => 2 * Real.sqrt Real.pi * (n : ℝ) ^ (3 / 2 : ℝ) *
        (2 * (catalan (n - 1) : ℝ) / (4 : ℝ) ^ n))
      Filter.atTop (𝓝 1) := by
  have hst := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hst2 : Filter.Tendsto (fun k : ℕ => Stirling.stirlingSeq (2 * k)) Filter.atTop (𝓝 (Real.sqrt Real.pi)) :=
    hst.comp (Filter.tendsto_id.const_mul_atTop' two_pos)
  have hratio : Filter.Tendsto
      (fun k : ℕ => Stirling.stirlingSeq (2 * k) / (Stirling.stirlingSeq k) ^ 2)
      Filter.atTop (𝓝 (1 / Real.sqrt Real.pi)) := by
    have hsq : Filter.Tendsto (fun k : ℕ => (Stirling.stirlingSeq k) ^ 2)
        Filter.atTop (𝓝 ((Real.sqrt Real.pi) ^ 2)) := hst.pow 2
    have h := hst2.div hsq (pow_ne_zero 2 (Real.sqrt_pos.mpr Real.pi_pos).ne')
    have heq : Real.sqrt Real.pi / (Real.sqrt Real.pi) ^ 2 = 1 / Real.sqrt Real.pi := by
      rw [Real.sq_sqrt Real.pi_pos.le]
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
      exact Real.sq_sqrt Real.pi_pos.le
    rwa [heq] at h
  -- Relate centralBinom k to stirlingSeq
  have hcb_eq : ∀ k : ℕ, 1 ≤ k →
      (Nat.centralBinom k : ℝ) / (4 : ℝ) ^ k * Real.sqrt (k : ℝ) =
      Stirling.stirlingSeq (2 * k) / (Stirling.stirlingSeq k) ^ 2 := by
    intro k hk
    have hkpos : (0 : ℝ) < k := by positivity
    have hcb : (Nat.centralBinom k : ℝ) = ((2 * k).factorial : ℝ) / ((k.factorial : ℝ) ^ 2) := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      have hmul := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)
      rw [show 2 * k - k = k by omega] at hmul
      have hmulR : ((2 * k).choose k : ℝ) * (k.factorial : ℝ) * (k.factorial : ℝ) =
          ((2 * k).factorial : ℝ) := by exact_mod_cast hmul
      have hfac_ne : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      field_simp [hfac_ne]
      linarith
    rw [hcb, Stirling.stirlingSeq, Stirling.stirlingSeq]
    have h2k : (2 * k : ℕ) = (2 * (k : ℝ)) := by push_cast; rfl
    have hsqrt2k : Real.sqrt (2 * (2 * (k : ℝ))) = 2 * Real.sqrt (k : ℝ) := by
      rw [show 2 * (2 * (k : ℝ)) = 2 ^ 2 * (k : ℝ) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hsqrt_sq : (Real.sqrt (2 * (k : ℝ))) ^ 2 = 2 * (k : ℝ) := Real.sq_sqrt (by positivity)
    have hpow2 : (2 * (k : ℝ) / Real.exp 1) ^ (2 * k) =
        (4 : ℝ) ^ k * ((k : ℝ) / Real.exp 1) ^ k * ((k : ℝ) / Real.exp 1) ^ k := by
      rw [show (2 * (k : ℝ) / Real.exp 1) = 2 * ((k : ℝ) / Real.exp 1) by ring,
        mul_pow, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, two_mul, pow_add]; ring
    have hfac_ne : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hexp_ne : ((k : ℝ) / Real.exp 1) ^ k ≠ 0 :=
      pow_ne_zero k (div_ne_zero hkpos.ne' (Real.exp_pos 1).ne')
    have hsqrt_ne : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hkpos).ne'
    have hsqrt2_ne : Real.sqrt (2 * (k : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    push_cast
    rw [hsqrt2k, hpow2]
    field_simp [hfac_ne, hexp_ne, hsqrt_ne, hsqrt2_ne]
    rw [hsqrt_sq]
    have : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt hkpos.le
    nlinarith
  have hcb_lim : Filter.Tendsto
      (fun k : ℕ => Real.sqrt Real.pi * ((Nat.centralBinom k : ℝ) / (4 : ℝ) ^ k * Real.sqrt (k : ℝ)))
      Filter.atTop (𝓝 1) := by
    have h1 : Filter.Tendsto
        (fun k : ℕ => Real.sqrt Real.pi * (Stirling.stirlingSeq (2 * k) / (Stirling.stirlingSeq k) ^ 2))
        Filter.atTop (𝓝 (Real.sqrt Real.pi * (1 / Real.sqrt Real.pi))) :=
      hratio.const_mul (Real.sqrt Real.pi)
    rw [mul_one_div_cancel (Real.sqrt_pos.mpr Real.pi_pos).ne'] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    rw [hcb_eq k hk]
  -- Shift k = n - 1 and multiply by √(n / (n - 1)) → 1
  have hshift : Filter.Tendsto
      (fun n : ℕ => Real.sqrt Real.pi * ((Nat.centralBinom (n - 1) : ℝ) / (4 : ℝ) ^ (n - 1) * Real.sqrt ((n - 1 : ℕ) : ℝ)))
      Filter.atTop (𝓝 1) :=
    hcb_lim.comp (Filter.tendsto_sub_atTop_nat 1)
  have hsqrt_ratio : Filter.Tendsto
      (fun n : ℕ => Real.sqrt ((n : ℝ) / ((n - 1 : ℕ) : ℝ)))
      Filter.atTop (𝓝 1) := by
    have hdiv : Filter.Tendsto (fun n : ℕ => (n : ℝ) / ((n - 1 : ℕ) : ℝ)) Filter.atTop (𝓝 1) := by
      have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n - 1 : ℕ) : ℝ)) Filter.atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add ((tendsto_one_div_atTop_nhds_zero_nat).comp (Filter.tendsto_sub_atTop_nat 1))
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hne : ((n - 1 : ℕ) : ℝ) ≠ 0 := by
        have : 0 < n - 1 := by omega
        positivity
      have hadd : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n)
      field_simp [hne]
      linarith
    have h := (Real.continuous_sqrt.tendsto 1).comp hdiv
    rw [Real.sqrt_one] at h
    exact h
  have hprod := hshift.mul hsqrt_ratio
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hcat : (n : ℝ) * (catalan (n - 1) : ℝ) = (Nat.centralBinom (n - 1) : ℝ) := by
    have h := succ_mul_catalan_eq_centralBinom (n - 1)
    rw [show n - 1 + 1 = n by omega] at h
    exact_mod_cast h
  have hpow4 : (4 : ℝ) ^ n = 4 * (4 : ℝ) ^ (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < (n - 1 : ℕ) := by
    have : 0 < n - 1 := by omega
    positivity
  have hrpow : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn_pos,
      Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hrpow, hpow4, Real.sqrt_div hn_pos.le]
  have hcat' : (catalan (n - 1) : ℝ) = (Nat.centralBinom (n - 1) : ℝ) / (n : ℝ) := by
    rw [eq_div_iff hn_pos.ne', mul_comm]; exact hcat
  rw [hcat']
  field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn1_pos).ne']
  ring

theorem solution_main :
    ∃ c ρ : ℝ, 0 < c ∧ 4 < ρ ∧
      Filter.Tendsto
        (fun n : ℕ => (f n : ℝ) / (c * ρ ^ n / (n : ℝ) ^ (3 / 2 : ℝ)))
        Filter.atTop (𝓝 1) := by
  refine ⟨A_const / (2 * Real.sqrt Real.pi), R⁻¹, by positivity [A_const_pos], ?_, ?_⟩
  · rw [lt_inv_comm₀ (by norm_num) R_pos]
    simpa [one_div] using R_lt_quarter
  · obtain ⟨K, hK_nn, hK⟩ := exists_e_coeff_bound
    set c : ℝ := A_const / (2 * Real.sqrt Real.pi)
    have hc_pos : 0 < c := by positivity [A_const_pos]
    have herr_zero : Filter.Tendsto
        (fun n : ℕ => (e_coeff n * R ^ n) * (n : ℝ) ^ (3 / 2 : ℝ) / c)
        Filter.atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun n : ℕ => (K / c) * (2 / Real.sqrt (n : ℝ))) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
        have hn_pos : (0 : ℝ) < n := by positivity
        have hn1_ge : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
          have : n ≤ 2 * (n - 1) := by omega
          have : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        have hbd := hK n hn
        have hrpow : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn_pos,
            Real.rpow_one, Real.sqrt_eq_rpow]
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos hc_pos,
          abs_of_pos (pow_pos R_pos n), abs_of_pos (Real.rpow_pos_of_pos hn_pos _), hrpow]
        have hden : (n : ℝ) * ((n : ℝ) / 2) ≤ (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by gcongr
        have hbd2 : |e_coeff n| * R ^ n ≤ 2 * K / (n : ℝ) ^ 2 := by
          calc |e_coeff n| * R ^ n ≤ K / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) := hbd
            _ ≤ K / ((n : ℝ) * ((n : ℝ) / 2)) :=
                div_le_div_of_nonneg_left hK_nn (by positivity) hden
            _ = 2 * K / (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']
        calc |e_coeff n| * R ^ n * ((n : ℝ) * Real.sqrt (n : ℝ)) / c
            ≤ (2 * K / (n : ℝ) ^ 2) * ((n : ℝ) * Real.sqrt (n : ℝ)) / c := by gcongr
          _ = (K / c) * (2 / Real.sqrt (n : ℝ)) := by
              have hsq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
              field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne', hc_pos.ne']
              nlinarith
      · have hsqrt_top : Filter.Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) Filter.atTop Filter.atTop :=
          (Real.tendsto_sqrt_atTop).comp tendsto_natCast_atTop_atTop
        have hinv0 : Filter.Tendsto (fun n : ℕ => 2 / Real.sqrt (n : ℝ)) Filter.atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hsqrt_top
        simpa using hinv0.const_mul (K / c)
    have hsum := tendsto_catalan_asymptotic.add herr_zero
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn0 : n ≠ 0 := by omega
    have hf_eq : (f n : ℝ) =
        A_const * (2 * (catalan (n - 1) : ℝ) / (4 : ℝ) ^ n) * (R⁻¹) ^ n + e_coeff n := by
      rw [e_coeff, s_coeff]
      simp only [hn0, ↓reduceIte]
      ring
    have hRne : (R⁻¹) ^ n ≠ 0 := pow_ne_zero n (inv_ne_zero R_pos.ne')
    have hpow_mul : (R⁻¹) ^ n * R ^ n = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ R_pos.ne', one_pow]
    have hsqrtpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hA_ne : A_const ≠ 0 := A_const_pos.ne'
    have hrpow_ne : (n : ℝ) ^ (3 / 2 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < n) _).ne'
    rw [hf_eq]
    dsimp only [c]
    field_simp [hRne, hsqrtpi_ne, hA_ne, hrpow_ne, R_pos.ne']
    rw [one_div]
    linear_combination (4 : ℝ) ^ n * e_coeff n * hpow_mul

end OMA.P_oeis_a242970

theorem OMA.solution : type_of% @OMA.S_oeis_a242970.main :=
  OMA.P_oeis_a242970.solution_main
