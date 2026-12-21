import OMAStatements.S_oeis_a350127

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

private lemma a_le_self {a : ℕ → ℕ} (ha : OMA.S_oeis_a350127.IsA350127 a) :
    ∀ n : ℕ, a n ≤ n := by
  rcases ha with ⟨ha0, ha1, hrec⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with rfl | rfl | hn2
    · omega
    · omega
    · have hprev : a (n - 2) ≤ n - 2 := ih (n - 2) (by omega)
      have hmod : a (a (n - 1)) % 3 < 3 := Nat.mod_lt _ (by omega)
      rw [hrec n hn2]
      omega

private lemma a_lt_self {a : ℕ → ℕ} (ha : OMA.S_oeis_a350127.IsA350127 a) :
    ∀ n : ℕ, 2 ≤ n → a n < n := by
  have hle := a_le_self ha
  rcases ha with ⟨ha0, ha1, hrec⟩
  have ha2 : a 2 = 1 := by
    rw [hrec 2 (by omega)]
    simp [ha0, ha1]
  have ha3 : a 3 = 2 := by
    rw [hrec 3 (by omega)]
    simp [ha1, ha2]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn2
    rcases (show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl | rfl | hn4
    · omega
    · omega
    · have hprev : a (n - 2) < n - 2 := ih (n - 2) (by omega) (by omega)
      have hmod : a (a (n - 1)) % 3 < 3 := Nat.mod_lt _ (by omega)
      rw [hrec n hn2]
      omega

private lemma isA350127_unique {a b : ℕ → ℕ}
    (ha : OMA.S_oeis_a350127.IsA350127 a)
    (hb : OMA.S_oeis_a350127.IsA350127 b) :
    ∀ n : ℕ, a n = b n := by
  have ha_le := a_le_self ha
  rcases ha with ⟨ha0, ha1, harec⟩
  rcases hb with ⟨hb0, hb1, hbrec⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with rfl | rfl | hn2
    · exact ha0.trans hb0.symm
    · exact ha1.trans hb1.symm
    · have h1 : a (n - 1) = b (n - 1) := ih (n - 1) (by omega)
      have h2 : a (n - 2) = b (n - 2) := ih (n - 2) (by omega)
      have h_inner_lt : a (n - 1) < n := lt_of_le_of_lt (ha_le (n - 1)) (by omega)
      have h_inner : a (a (n - 1)) = b (b (n - 1)) := by
        rw [ih (a (n - 1)) h_inner_lt, h1]
      rw [harec n hn2, hbrec n hn2, h_inner, h2]

private lemma adj_mod3_sum_pos {a : ℕ → ℕ} (ha : OMA.S_oeis_a350127.IsA350127 a) :
    ∀ k : ℕ, 1 ≤ k → 1 ≤ a (a (k - 1)) % 3 + a (a k) % 3 := by
  rcases ha with ⟨ha0, ha1, hrec⟩
  intro k
  induction k with
  | zero => intro h; omega
  | succ m ih =>
    intro _
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
    · simp [ha0, ha1]
    · by_contra hzero
      simp only [Nat.add_sub_cancel] at hzero
      have h0_left : a (a m) % 3 = 0 := by omega
      have h0_right : a (a (m + 1)) % 3 = 0 := by omega
      have h_eq : a (m + 1) = a (m - 1) := by
        rw [hrec (m + 1) (by omega)]
        simp [h0_left]
      have h0_prev : a (a (m - 1)) % 3 = 0 := by
        rwa [← h_eq]
      have hprev_pos := ih (by omega)
      omega

private lemma pair_sum_linear_lower {a : ℕ → ℕ} (ha : OMA.S_oeis_a350127.IsA350127 a) :
    ∀ m : ℕ, m + 1 ≤ a (2 * m) + a (2 * m + 1) := by
  have hadj := adj_mod3_sum_pos ha
  rcases ha with ⟨ha0, ha1, hrec⟩
  intro m
  induction m with
  | zero => simp [ha0, ha1]
  | succ m ih =>
    have hev : a (2 * (m + 1)) = a (a (2 * m + 1)) % 3 + a (2 * m) :=
      hrec (2 * (m + 1)) (by omega)
    have hodd : a (2 * (m + 1) + 1) = a (a (2 * (m + 1))) % 3 + a (2 * m + 1) :=
      hrec (2 * (m + 1) + 1) (by omega)
    have hstep : 1 ≤ a (a (2 * m + 1)) % 3 + a (a (2 * (m + 1))) % 3 := by
      have h := hadj (2 * (m + 1)) (by omega)
      simpa [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] using h
    omega

private lemma indicator_even_eq_sign (k : ℕ) :
    (if Even k then (1 : ℝ) else 0) = (1 + (-1 : ℝ) ^ k) / 2 := by
  by_cases hk : Even k
  · rw [if_pos hk, Even.neg_one_pow hk]
    ring
  · have ho : Odd k := Nat.not_even_iff_odd.mp hk
    rw [if_neg hk, Odd.neg_one_pow ho]
    ring

private lemma even_card_eq_half_add_sign_sum (a : ℕ → ℕ) (N : ℕ) :
    (((Finset.range N).filter fun n => Even (a n)).card : ℝ) =
      (N : ℝ) / 2 + (∑ n ∈ Finset.range N, (-1 : ℝ) ^ (a n)) / 2 := by
  have hcard :
      (((Finset.range N).filter fun n => Even (a n)).card : ℝ) =
        ∑ n ∈ Finset.range N, (if Even (a n) then (1 : ℝ) else 0) := by
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro n _
    by_cases hev : Even (a n) <;> simp [hev]
  rw [hcard]
  have hsum :
      ∑ n ∈ Finset.range N, (if Even (a n) then (1 : ℝ) else 0) =
        ∑ n ∈ Finset.range N, ((1 : ℝ) / 2 + ((-1 : ℝ) ^ (a n)) / 2) := by
    apply Finset.sum_congr rfl
    intro n _
    rw [indicator_even_eq_sign (a n)]
    ring
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.sum_div]
  ring

private lemma abs_neg_one_pow_eq_one (k : ℕ) : |(-1 : ℝ) ^ k| = 1 := by
  by_cases hk : Even k
  · rw [Even.neg_one_pow hk, abs_one]
  · rw [Odd.neg_one_pow (Nat.not_even_iff_odd.mp hk), abs_neg, abs_one]

private lemma mod3_neg_one_pow_avg (x : ℕ) :
    ((1 : ℝ) + (-1 : ℝ) ^ (x % 3)) / 2 = if x % 3 ≠ 1 then 1 else 0 := by
  have hlt : x % 3 < 3 := Nat.mod_lt x (by omega)
  rcases (show x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 by omega) with h0 | h1 | h2
  · rw [h0]; norm_num
  · rw [h1]; norm_num
  · rw [h2]; norm_num

private lemma parity_pair_avg {a : ℕ → ℕ} (ha : OMA.S_oeis_a350127.IsA350127 a) (n : ℕ) :
    ((-1 : ℝ) ^ (a n) + (-1 : ℝ) ^ (a (n + 2))) / 2 =
      if a (a (n + 1)) % 3 ≠ 1 then (-1 : ℝ) ^ (a n) else 0 := by
  rcases ha with ⟨_, _, hrec⟩
  have hstep : a (n + 2) = a (a (n + 1)) % 3 + a n := by
    simpa using hrec (n + 2) (by omega)
  rw [hstep, pow_add]
  have hfactor :
      ((-1 : ℝ) ^ (a n) + (-1 : ℝ) ^ (a (a (n + 1)) % 3) * (-1 : ℝ) ^ (a n)) / 2 =
        (-1 : ℝ) ^ (a n) * (((1 : ℝ) + (-1 : ℝ) ^ (a (a (n + 1)) % 3)) / 2) := by
    ring
  rw [hfactor, mod3_neg_one_pow_avg]
  by_cases hne : a (a (n + 1)) % 3 ≠ 1 <;> simp [hne]

private lemma char_sum_telescope {a : ℕ → ℕ} (ha : OMA.S_oeis_a350127.IsA350127 a) (N : ℕ) :
    ∑ n ∈ Finset.range N, (-1 : ℝ) ^ (a n) +
        ((-1 : ℝ) ^ (a N) + (-1 : ℝ) ^ (a (N + 1))) / 2 =
      ∑ n ∈ (Finset.range N).filter (fun n => a (a (n + 1)) % 3 ≠ 1), (-1 : ℝ) ^ (a n) := by
  induction N with
  | zero =>
    rcases ha with ⟨ha0, ha1, _⟩
    simp [ha0, ha1]
  | succ N ih =>
    have hp := parity_pair_avg ha N
    rw [Finset.sum_range_succ, Finset.range_add_one, Finset.filter_insert]
    have hstep :
        ∑ n ∈ Finset.range N, (-1 : ℝ) ^ (a n) + (-1 : ℝ) ^ (a N) +
            ((-1 : ℝ) ^ (a (N + 1)) + (-1 : ℝ) ^ (a (N + 2))) / 2 =
          (∑ n ∈ Finset.range N, (-1 : ℝ) ^ (a n) +
            ((-1 : ℝ) ^ (a N) + (-1 : ℝ) ^ (a (N + 1))) / 2) +
            ((-1 : ℝ) ^ (a N) + (-1 : ℝ) ^ (a (N + 2))) / 2 := by
      ring
    rw [hstep, ih, hp]
    by_cases hne : a (a (N + 1)) % 3 ≠ 1
    · rw [if_pos hne, if_pos hne,
        Finset.sum_insert (by simp [Finset.mem_filter, Finset.mem_range])]
      ring
    · rw [if_neg hne, if_neg hne]
      ring

private lemma abs_boundary_avg_le_one (a : ℕ → ℕ) (N : ℕ) :
    |((-1 : ℝ) ^ (a N) + (-1 : ℝ) ^ (a (N + 1))) / 2| ≤ 1 := by
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri : |(-1 : ℝ) ^ (a N) + (-1 : ℝ) ^ (a (N + 1))| ≤
      |(-1 : ℝ) ^ (a N)| + |(-1 : ℝ) ^ (a (N + 1))| := abs_add_le _ _
  rw [abs_neg_one_pow_eq_one, abs_neg_one_pow_eq_one] at htri
  linarith

private lemma main_from_hyps
    (h1 : ∀ a : ℕ → ℕ, OMA.S_oeis_a350127.IsA350127 a →
      ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
        ∑ n ∈ (Finset.range (2 * M)).filter (fun n => a (a (n + 1)) % 3 ≠ 1),
          (-1 : ℝ) ^ (a n) ≤ ε * (2 * M : ℝ))
    (h2 : ∀ a : ℕ → ℕ, OMA.S_oeis_a350127.IsA350127 a →
      ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
        - (ε * (2 * M : ℝ)) ≤
          ∑ n ∈ (Finset.range (2 * M)).filter (fun n => a (a (n + 1)) % 3 ≠ 1),
            (-1 : ℝ) ^ (a n)) :
    type_of% @OMA.S_oeis_a350127.main := by
  intro a ha
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := h1 a ha (ε / 2) (by linarith)
  obtain ⟨M₂, hM₂⟩ := h2 a ha (ε / 2) (by linarith)
  set K := Nat.ceil (4 / ε) + 1
  refine ⟨max (2 * max M₁ M₂ + 2) K, ?_⟩
  intro N hN
  have hN_pos_nat : 2 ≤ N := by
    have : 2 ≤ 2 * max M₁ M₂ + 2 := by omega
    have : 2 * max M₁ M₂ + 2 ≤ N := le_trans (le_max_left _ _) hN
    omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hK_le : K ≤ N := le_trans (le_max_right _ _) hN
  have h2_lt : (2 : ℝ) < (ε / 2) * (N : ℝ) := by
    have hceil : (4 / ε : ℝ) ≤ (Nat.ceil (4 / ε) : ℝ) := Nat.le_ceil _
    have hlt_N : (Nat.ceil (4 / ε) : ℝ) < (N : ℝ) := by
      exact_mod_cast (show Nat.ceil (4 / ε) < N by omega)
    have h4_lt : (4 / ε : ℝ) < (N : ℝ) := lt_of_le_of_lt hceil hlt_N
    have hmul := (div_lt_iff₀ hε).mp h4_lt
    linarith
  have habs_2M : ∀ M : ℕ, max M₁ M₂ ≤ M →
      |∑ n ∈ Finset.range (2 * M), (-1 : ℝ) ^ (a n)| ≤ (ε / 2) * (2 * (M : ℝ)) + 1 := by
    intro M hM
    have hu := hM₁ M (le_trans (le_max_left _ _) hM)
    have hl := hM₂ M (le_trans (le_max_right _ _) hM)
    have habs_filt :
        |∑ n ∈ (Finset.range (2 * M)).filter (fun n => a (a (n + 1)) % 3 ≠ 1),
          (-1 : ℝ) ^ (a n)| ≤ (ε / 2) * (2 * (M : ℝ)) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have htel := char_sum_telescope ha (2 * M)
    have hbd := abs_boundary_avg_le_one a (2 * M)
    have heq :
        ∑ n ∈ Finset.range (2 * M), (-1 : ℝ) ^ (a n) =
          (∑ n ∈ (Finset.range (2 * M)).filter (fun n => a (a (n + 1)) % 3 ≠ 1),
            (-1 : ℝ) ^ (a n)) -
            ((-1 : ℝ) ^ (a (2 * M)) + (-1 : ℝ) ^ (a (2 * M + 1))) / 2 := by
      linarith
    rw [heq]
    have htri := abs_sub (∑ n ∈ (Finset.range (2 * M)).filter (fun n => a (a (n + 1)) % 3 ≠ 1),
      (-1 : ℝ) ^ (a n)) (((-1 : ℝ) ^ (a (2 * M)) + (-1 : ℝ) ^ (a (2 * M + 1))) / 2)
    linarith
  have habs_sum : |∑ n ∈ Finset.range N, (-1 : ℝ) ^ (a n)| < (2 * ε) * (N : ℝ) := by
    rcases (show N % 2 = 0 ∨ N % 2 = 1 by omega) with hev | hodd
    · obtain ⟨M, rfl⟩ : ∃ M, N = 2 * M := ⟨N / 2, by omega⟩
      have hM_ge : max M₁ M₂ ≤ M := by
        have : 2 * max M₁ M₂ + 2 ≤ 2 * M := le_trans (le_max_left _ _) hN
        omega
      have hbd := habs_2M M hM_ge
      push_cast at h2_lt ⊢
      linarith
    · obtain ⟨M, rfl⟩ : ∃ M, N = 2 * M + 1 := ⟨N / 2, by omega⟩
      have hM_ge : max M₁ M₂ ≤ M := by
        have : 2 * max M₁ M₂ + 2 ≤ 2 * M + 1 := le_trans (le_max_left _ _) hN
        omega
      have hbd := habs_2M M hM_ge
      rw [Finset.sum_range_succ]
      have htri : |∑ x ∈ Finset.range (2 * M), (-1 : ℝ) ^ (a x) + (-1 : ℝ) ^ (a (2 * M))| ≤
          |∑ x ∈ Finset.range (2 * M), (-1 : ℝ) ^ (a x)| + |(-1 : ℝ) ^ (a (2 * M))| :=
        abs_add_le _ _
      rw [abs_neg_one_pow_eq_one] at htri
      push_cast at h2_lt ⊢
      linarith
  rw [Real.dist_eq, even_card_eq_half_add_sign_sum a N]
  have hdiff : ((N : ℝ) / 2 + (∑ n ∈ Finset.range N, (-1 : ℝ) ^ (a n)) / 2) / (N : ℝ) - 1 / 2 =
      (∑ n ∈ Finset.range N, (-1 : ℝ) ^ (a n)) / (2 * (N : ℝ)) := by
    field_simp
    ring
  rw [hdiff, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * (N : ℝ))]
  exact (div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (N : ℝ))).mpr (by linarith)

namespace OMA.R_oeis_a350127_R1

/-- Sublinear upper bound on the reduced non-canceling (`a(a(n+1)) % 3 ≠ 1`) parity sum along `2M`. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, OMA.S_oeis_a350127.IsA350127 a →
    ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∑ n ∈ (Finset.range (2 * M)).filter (fun n => a (a (n + 1)) % 3 ≠ 1),
        (-1 : ℝ) ^ (a n) ≤ ε * (2 * M : ℝ)

/-- Sublinear lower bound on the reduced non-canceling (`a(a(n+1)) % 3 ≠ 1`) parity sum along `2M`. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, OMA.S_oeis_a350127.IsA350127 a →
    ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      - (ε * (2 * M : ℝ)) ≤
        ∑ n ∈ (Finset.range (2 * M)).filter (fun n => a (a (n + 1)) % 3 ≠ 1),
          (-1 : ℝ) ^ (a n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a350127.main :=
  main_from_hyps

private lemma necessity_of_hyps
    (hmain : type_of% @OMA.S_oeis_a350127.main) :
    H1 ∧ H2 := by
  have hbound : ∀ a : ℕ → ℕ, OMA.S_oeis_a350127.IsA350127 a →
      ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
        |∑ n ∈ (Finset.range (2 * M)).filter (fun n => a (a (n + 1)) % 3 ≠ 1),
          (-1 : ℝ) ^ (a n)| ≤ ε * (2 * M : ℝ) := by
    intro a ha ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hmain a ha) (ε / 4) (by linarith)
    refine ⟨max (N₀ + 1) (Nat.ceil (1 / ε) + 1), ?_⟩
    intro M hM
    have hM1 : N₀ + 1 ≤ M := le_trans (le_max_left _ _) hM
    have hM2 : Nat.ceil (1 / ε) + 1 ≤ M := le_trans (le_max_right _ _) hM
    set N := 2 * M
    have hN_ge : N₀ ≤ N := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have h1_lt : (1 : ℝ) < (ε / 2) * (N : ℝ) := by
      have hceil : (1 / ε : ℝ) ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
      have hlt_M : (Nat.ceil (1 / ε) : ℝ) < (M : ℝ) := by
        exact_mod_cast (show Nat.ceil (1 / ε) < M by omega)
      have h1_lt_M : (1 / ε : ℝ) < (M : ℝ) := lt_of_le_of_lt hceil hlt_M
      have hmul := (div_lt_iff₀ hε).mp h1_lt_M
      have hN_eq : (N : ℝ) = 2 * (M : ℝ) := by unfold N; push_cast; rfl
      nlinarith
    have hdist := hN₀ N hN_ge
    rw [Real.dist_eq, even_card_eq_half_add_sign_sum a N] at hdist
    have hdiff : ((N : ℝ) / 2 + (∑ n ∈ Finset.range N, (-1 : ℝ) ^ (a n)) / 2) / (N : ℝ) - 1 / 2 =
        (∑ n ∈ Finset.range N, (-1 : ℝ) ^ (a n)) / (2 * (N : ℝ)) := by
      field_simp
      ring
    rw [hdiff, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * (N : ℝ)),
      div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (N : ℝ))] at hdist
    have htel := char_sum_telescope ha N
    have hbd := abs_boundary_avg_le_one a N
    have htri :
        |∑ n ∈ (Finset.range N).filter (fun n => a (a (n + 1)) % 3 ≠ 1), (-1 : ℝ) ^ (a n)| ≤
          |∑ n ∈ Finset.range N, (-1 : ℝ) ^ (a n)| +
            |((-1 : ℝ) ^ (a N) + (-1 : ℝ) ^ (a (N + 1))) / 2| := by
      rw [← htel]
      exact abs_add_le _ _
    have hN_cast : (N : ℝ) = (2 * M : ℝ) := by unfold N; push_cast; rfl
    nlinarith
  refine ⟨?_, ?_⟩
  · intro a ha ε hε
    obtain ⟨M₀, hM₀⟩ := hbound a ha ε hε
    exact ⟨M₀, fun M hM => (abs_le.mp (hM₀ M hM)).2⟩
  · intro a ha ε hε
    obtain ⟨M₀, hM₀⟩ := hbound a ha ε hε
    exact ⟨M₀, fun M hM => (abs_le.mp (hM₀ M hM)).1⟩

end OMA.R_oeis_a350127_R1
