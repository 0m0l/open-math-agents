import OMAStatements.S_oeis_a242194

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

private def eulerSecant : ℕ → ℤ
  | 0 => 1
  | n + 1 =>
    - ∑ k : Fin (n + 1), (Nat.choose (2 * (n + 1)) (2 * k.val) : ℤ) * eulerSecant k.val
decreasing_by exact k.isLt

private lemma eulerSecant_zero : eulerSecant 0 = 1 := by
  rw [eulerSecant]

private lemma eulerSecant_succ (n : ℕ) :
    eulerSecant (n + 1) =
      - ∑ k ∈ Finset.range (n + 1), (Nat.choose (2 * (n + 1)) (2 * k) : ℤ) * eulerSecant k := by
  rw [eulerSecant, ← Fin.sum_univ_eq_sum_range]

private lemma eulerSecant_sum_eq_zero (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (Nat.choose (2 * n) (2 * k) : ℤ) * eulerSecant k = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, eulerSecant_succ]
  ring

private lemma secant_eq_eulerSecant (e : ℕ → ℤ) (he0 : e 0 = 1)
    (he_rec : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.range (n + 1), (Nat.choose (2 * n) (2 * k) : ℤ) * e k = 0) :
    ∀ n : ℕ, e n = eulerSecant n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | m
    · rw [he0, eulerSecant_zero]
    · have hrec := he_rec (m + 1) (by omega)
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul] at hrec
      have hcongr :
          (∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * (m + 1)) (2 * k) : ℤ) * e k) =
          ∑ k ∈ Finset.range (m + 1),
            (Nat.choose (2 * (m + 1)) (2 * k) : ℤ) * eulerSecant k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [ih k (Finset.mem_range.mp hk)]
      rw [eulerSecant_succ, ← hcongr]
      linarith

private lemma even_sum_even_choose {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.range (n + 1), Nat.choose (2 * n) (2 * k)) % 2 = 0 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm1 : 1 ≤ m := by omega
    have hsplit : 2 * m + 1 = (m + 1) + m := by omega
    rw [hsplit, Finset.sum_range_add, Finset.sum_range_succ]
    have hrefl :
        (∑ x ∈ Finset.range m, Nat.choose (2 * (2 * m)) (2 * (m + 1 + x))) =
        ∑ k ∈ Finset.range m, Nat.choose (2 * (2 * m)) (2 * k) := by
      rw [← Finset.sum_range_reflect (fun x => Nat.choose (2 * (2 * m)) (2 * (m + 1 + x))) m]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k < m := Finset.mem_range.mp hk
      have hidx : 2 * (m + 1 + (m - 1 - k)) = 2 * (2 * m) - 2 * k := by omega
      rw [hidx, Nat.choose_symm (by omega)]
    have hmid : Nat.choose (2 * (2 * m)) (2 * m) % 2 = 0 := by
      have hmul := Nat.add_one_mul_choose_eq (4 * m - 1) (2 * m - 1)
      have h1 : 4 * m - 1 + 1 = 2 * (2 * m) := by omega
      have h2 : 2 * m - 1 + 1 = 2 * m := by omega
      rw [h1, h2] at hmul
      have hdiv : Nat.choose (2 * (2 * m)) (2 * m) =
          2 * Nat.choose (4 * m - 1) (2 * m - 1) := by
        refine Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * m) ?_
        linarith
      omega
    rw [hrefl]
    omega
  · have hsplit : 2 * m + 1 + 1 = (m + 1) + (m + 1) := by omega
    rw [hsplit, Finset.sum_range_add]
    have hrefl :
        (∑ x ∈ Finset.range (m + 1), Nat.choose (2 * (2 * m + 1)) (2 * (m + 1 + x))) =
        ∑ k ∈ Finset.range (m + 1), Nat.choose (2 * (2 * m + 1)) (2 * k) := by
      rw [← Finset.sum_range_reflect
        (fun x => Nat.choose (2 * (2 * m + 1)) (2 * (m + 1 + x))) (m + 1)]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k < m + 1 := Finset.mem_range.mp hk
      have hidx : 2 * (m + 1 + (m + 1 - 1 - k)) = 2 * (2 * m + 1) - 2 * k := by omega
      rw [hidx, Nat.choose_symm (by omega)]
    rw [hrefl]
    omega

private lemma eulerSecant_emod_two (n : ℕ) : eulerSecant n % 2 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | m
    · rw [eulerSecant_zero]; norm_num
    · have hsum_choose := even_sum_even_choose (n := m + 1) (by omega)
      rw [Finset.sum_range_succ, Nat.choose_self] at hsum_choose
      have hodd_init : (∑ k ∈ Finset.range (m + 1), Nat.choose (2 * (m + 1)) (2 * k)) % 2 = 1 := by
        omega
      rw [eulerSecant_succ]
      have hmod_eq :
          (∑ k ∈ Finset.range (m + 1),
            (Nat.choose (2 * (m + 1)) (2 * k) : ℤ) * eulerSecant k) % 2 =
          ((∑ k ∈ Finset.range (m + 1), Nat.choose (2 * (m + 1)) (2 * k) : ℕ) : ℤ) % 2 := by
        conv_lhs => rw [Finset.sum_int_mod]
        conv_rhs => rw [Nat.cast_sum, Finset.sum_int_mod]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Int.mul_emod, ih k (Finset.mem_range.mp hk), mul_one, Int.emod_emod]
      have hcast_odd :
          ((∑ k ∈ Finset.range (m + 1), Nat.choose (2 * (m + 1)) (2 * k) : ℕ) : ℤ) % 2 = 1 := by
        exact_mod_cast hodd_init
      have h1 : (∑ k ∈ Finset.range (m + 1),
          (Nat.choose (2 * (m + 1)) (2 * k) : ℤ) * eulerSecant k) % 2 = 1 := by
        rw [hmod_eq, hcast_odd]
      omega

private lemma not_two_dvd_natAbs_eulerSecant (n : ℕ) :
    ¬ (2 ∣ (eulerSecant n).natAbs) := by
  intro hdvd
  have h1 : ((2 : ℕ) : ℤ) ∣ eulerSecant n := Int.ofNat_dvd_left.mpr hdvd
  have hmod := eulerSecant_emod_two n
  omega

private lemma prime_a_iff (e : ℕ → ℤ) (n : ℕ) :
    Nat.Prime (OMA.S_oeis_a242194.a e n) ↔
      ∃ p : ℕ, p.Prime ∧ p ∣ (e n).natAbs ∧ ∀ k < n, ¬ p ∣ (e k).natAbs := by
  classical
  rw [OMA.S_oeis_a242194.a]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => (Nat.find_spec h).1⟩
  · exact ⟨fun hp1 => False.elim (Nat.not_prime_one hp1), fun hex => False.elim (h hex)⟩

private lemma eulerSecant_small_values :
    eulerSecant 0 = 1 ∧
    eulerSecant 1 = -1 ∧
    eulerSecant 2 = 5 ∧
    eulerSecant 3 = -61 ∧
    eulerSecant 4 = 1385 ∧
    eulerSecant 5 = -50521 ∧
    eulerSecant 6 = 2702765 ∧
    eulerSecant 7 = -199360981 := by
  have h0 : eulerSecant 0 = 1 := eulerSecant_zero
  have h1 : eulerSecant 1 = -1 := by
    rw [eulerSecant_succ 0]; simp [h0]
  have h2 : eulerSecant 2 = 5 := by
    rw [eulerSecant_succ 1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1]
    decide
  have h3 : eulerSecant 3 = -61 := by
    rw [eulerSecant_succ 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2]
    decide
  have h4 : eulerSecant 4 = 1385 := by
    rw [eulerSecant_succ 3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3]
    decide
  have h5 : eulerSecant 5 = -50521 := by
    rw [eulerSecant_succ 4]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3, h4]
    decide
  have h6 : eulerSecant 6 = 2702765 := by
    rw [eulerSecant_succ 5]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3, h4, h5]
    decide
  have h7 : eulerSecant 7 = -199360981 := by
    rw [eulerSecant_succ 6]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      h0, h1, h2, h3, h4, h5, h6]
    decide
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

private lemma primitive_prime_small {n : ℕ} (hn2 : 2 ≤ n) (hn7 : n ≤ 7) :
    ∃ p : ℕ, p.Prime ∧ p ∣ (eulerSecant n).natAbs ∧
      ∀ k < n, ¬ p ∣ (eulerSecant k).natAbs := by
  have hv := eulerSecant_small_values
  interval_cases n
  · refine ⟨5, by norm_num, ?_, fun k hk => ?_⟩
    · rw [hv.2.2.1]; decide
    · interval_cases k <;> [rw [hv.1]; rw [hv.2.1]] <;> decide
  · refine ⟨61, by norm_num, ?_, fun k hk => ?_⟩
    · rw [hv.2.2.2.1]; decide
    · interval_cases k <;> [rw [hv.1]; rw [hv.2.1]; rw [hv.2.2.1]] <;> decide
  · refine ⟨277, by norm_num, ?_, fun k hk => ?_⟩
    · rw [hv.2.2.2.2.1]; decide
    · interval_cases k <;> [rw [hv.1]; rw [hv.2.1]; rw [hv.2.2.1]; rw [hv.2.2.2.1]] <;> decide
  · refine ⟨19, by norm_num, ?_, fun k hk => ?_⟩
    · rw [hv.2.2.2.2.2.1]; decide
    · interval_cases k <;>
        [rw [hv.1]; rw [hv.2.1]; rw [hv.2.2.1]; rw [hv.2.2.2.1]; rw [hv.2.2.2.2.1]] <;> decide
  · refine ⟨13, by norm_num, ?_, fun k hk => ?_⟩
    · rw [hv.2.2.2.2.2.2.1]; decide
    · interval_cases k <;>
        [rw [hv.1]; rw [hv.2.1]; rw [hv.2.2.1]; rw [hv.2.2.2.1];
         rw [hv.2.2.2.2.1]; rw [hv.2.2.2.2.2.1]] <;> decide
  · refine ⟨47, by norm_num, ?_, fun k hk => ?_⟩
    · rw [hv.2.2.2.2.2.2.2]; decide
    · interval_cases k <;>
        [rw [hv.1]; rw [hv.2.1]; rw [hv.2.2.1]; rw [hv.2.2.2.1];
         rw [hv.2.2.2.2.1]; rw [hv.2.2.2.2.2.1]; rw [hv.2.2.2.2.2.2.1]] <;> decide

private lemma main_from_hyps
    (h₁ : ∀ e : ℕ → ℤ, e 0 = 1 →
      (∀ m : ℕ, 1 ≤ m →
        ∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * m) (2 * k) : ℤ) * e k = 0) →
      ∀ n : ℕ, 8 ≤ n → Even n →
        ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ (e n).natAbs ∧ ∀ k < n, ¬ p ∣ (e k).natAbs)
    (h₂ : ∀ e : ℕ → ℤ, e 0 = 1 →
      (∀ m : ℕ, 1 ≤ m →
        ∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * m) (2 * k) : ℤ) * e k = 0) →
      ∀ n : ℕ, 8 ≤ n → Odd n →
        ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ (e n).natAbs ∧ ∀ k < n, ¬ p ∣ (e k).natAbs) :
    type_of% @OMA.S_oeis_a242194.main := by
  intro e he0 he_rec n hn2
  have he_eq := secant_eq_eulerSecant e he0 he_rec
  rw [prime_a_iff]
  by_cases hn7 : n ≤ 7
  · obtain ⟨p, hp, hdvd, hprev⟩ := primitive_prime_small hn2 hn7
    refine ⟨p, hp, ?_, fun k hk => ?_⟩
    · rwa [he_eq n]
    · rw [he_eq k]; exact hprev k hk
  · have hn8 : 8 ≤ n := by omega
    rcases Nat.even_or_odd n with hev | hodd
    · obtain ⟨p, hp, _, hdvd, hprev⟩ := h₁ e he0 he_rec n hn8 hev
      exact ⟨p, hp, hdvd, hprev⟩
    · obtain ⟨p, hp, _, hdvd, hprev⟩ := h₂ e he0 he_rec n hn8 hodd
      exact ⟨p, hp, hdvd, hprev⟩

namespace OMA.R_oeis_a242194_R1

/-- Existence of an odd primitive prime divisor of E_{2n} for even indices n ≥ 8 (the positive secant subsequence E_{4m}). -/
def H1 : Prop :=
  ∀ e : ℕ → ℤ, e 0 = 1 →
    (∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * m) (2 * k) : ℤ) * e k = 0) →
    ∀ n : ℕ, 8 ≤ n → Even n →
      ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ (e n).natAbs ∧ ∀ k < n, ¬ p ∣ (e k).natAbs

/-- Existence of an odd primitive prime divisor of E_{2n} for odd indices n ≥ 8 (the negative secant subsequence E_{4m+2}). -/
def H2 : Prop :=
  ∀ e : ℕ → ℤ, e 0 = 1 →
    (∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * m) (2 * k) : ℤ) * e k = 0) →
    ∀ n : ℕ, 8 ≤ n → Odd n →
      ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ (e n).natAbs ∧ ∀ k < n, ¬ p ∣ (e k).natAbs

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242194.main :=
  main_from_hyps

private lemma necessity_of_hyps
    (hmain : type_of% @OMA.S_oeis_a242194.main) :
    H1 ∧ H2 := by
  have _hcanonical := @eulerSecant_sum_eq_zero
  have haux : ∀ e : ℕ → ℤ, e 0 = 1 →
      (∀ m : ℕ, 1 ≤ m →
        ∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * m) (2 * k) : ℤ) * e k = 0) →
      ∀ n : ℕ, 8 ≤ n →
        ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ (e n).natAbs ∧ ∀ k < n, ¬ p ∣ (e k).natAbs := by
    intro e he0 he_rec n hn8
    have he_eq := secant_eq_eulerSecant e he0 he_rec
    have hpa := hmain e he0 he_rec n (by omega)
    obtain ⟨p, hp, hdvd, hprev⟩ := (prime_a_iff e n).mp hpa
    have hp_ne_two : p ≠ 2 := by
      rintro rfl
      rw [he_eq n] at hdvd
      exact not_two_dvd_natAbs_eulerSecant n hdvd
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    exact ⟨p, hp, hp3, hdvd, hprev⟩
  exact ⟨fun e he0 hr n hn8 _ => haux e he0 hr n hn8,
         fun e he0 hr n hn8 _ => haux e he0 hr n hn8⟩

end OMA.R_oeis_a242194_R1
