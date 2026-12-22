import OMAStatements.S_oeis_a259503

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

private lemma not_four_dvd_sq_add_one (k : ℕ) : ¬ 4 ∣ k ^ 2 + 1 := by
  intro hdvd
  have hmod : (k ^ 2 + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hk with h | h | h | h <;> simp [Nat.add_mod, Nat.pow_mod, h] at hmod

private lemma exists_prime_dvd_mod_four_eq_three :
    ∀ m : ℕ, m % 4 = 3 → ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    rcases hpm with ⟨q, rfl⟩
    have hp_odd : p % 4 = 1 ∨ p % 4 = 3 := by
      have hp_not_2 : ¬ 2 ∣ p := by
        intro h2
        have : 2 ∣ p * q := dvd_mul_of_dvd_left h2 q
        omega
      omega
    rcases hp_odd with hp1 | hp3
    · have hq3 : q % 4 = 3 := by
        have hm' : (p * q) % 4 = 3 := hm
        rw [Nat.mul_mod, hp1] at hm'
        omega
      have hp2 : 2 ≤ p := hp.two_le
      have hq_pos : 0 < q := by omega
      have hq_lt : q < p * q := by nlinarith
      obtain ⟨r, hr, hr3, hrq⟩ := ih q hq_lt hq3
      exact ⟨r, hr, hr3, dvd_mul_of_dvd_right hrq p⟩
    · exact ⟨p, hp, hp3, ⟨q, rfl⟩⟩

private lemma not_dvd_sq_add_one_of_mod_four_eq_three {m k : ℕ} (hm : m % 4 = 3) :
    ¬ m ∣ k ^ 2 + 1 := by
  intro hdvd
  obtain ⟨p, hp, hp3, hpm⟩ := exists_prime_dvd_mod_four_eq_three m hm
  have hpk : p ∣ k ^ 2 + 1 := dvd_trans hpm hdvd
  have : Fact p.Prime := ⟨hp⟩
  have hsq : IsSquare (-1 : ZMod p) := by
    refine ⟨(k : ZMod p), ?_⟩
    have hz : ((k ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (k ^ 2 + 1) p).mpr hpk
    push_cast at hz
    linear_combination -hz
  have hne3 : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq
  exact hne3 hp3

private lemma lucas_add_fib (n : ℕ) :
    OMA.S_oeis_a259503.lucas n + Nat.fib n = 2 * Nat.fib (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | m
    · decide
    · decide
    · have ih0 := ih m (by omega)
      have ih1 := ih (m + 1) (by omega)
      rw [OMA.S_oeis_a259503.lucas, Nat.fib_add_two, Nat.fib_add_two (n := m + 1)]
      omega

private lemma lucas_cast_int (n : ℕ) :
    (OMA.S_oeis_a259503.lucas n : ℤ) = 2 * (Nat.fib (n + 1) : ℤ) - (Nat.fib n : ℤ) := by
  have h := lucas_add_fib n
  omega

private lemma fib_two_mul_eq_fib_mul_lucas (n : ℕ) :
    Nat.fib (2 * n) = Nat.fib n * OMA.S_oeis_a259503.lucas n := by
  rw [Nat.fib_two_mul]
  have h := lucas_add_fib n
  have hsub : 2 * Nat.fib (n + 1) - Nat.fib n = OMA.S_oeis_a259503.lucas n := by omega
  rw [hsub]

private lemma fib_cassini (m : ℕ) :
    (Nat.fib (m + 1) : ℤ) ^ 2 - (Nat.fib m : ℤ) * (Nat.fib (m + 1) : ℤ) - (Nat.fib m : ℤ) ^ 2 =
      (-1 : ℤ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.fib_add_two, pow_succ]
    push_cast
    linear_combination -ih

private lemma lucas_two_mul (m : ℕ) :
    (OMA.S_oeis_a259503.lucas (2 * m) : ℤ) + 2 * (-1 : ℤ) ^ m =
      (OMA.S_oeis_a259503.lucas m : ℤ) ^ 2 := by
  rw [lucas_cast_int (2 * m), lucas_cast_int m, Nat.fib_two_mul_add_one,
      fib_two_mul_eq_fib_mul_lucas, Nat.cast_mul, lucas_cast_int m]
  push_cast
  linear_combination -2 * fib_cassini m

private lemma lucas_two_mul_add_one (m : ℕ) :
    (OMA.S_oeis_a259503.lucas (2 * m + 1) : ℤ) + (-1 : ℤ) ^ m =
      (OMA.S_oeis_a259503.lucas m : ℤ) * (OMA.S_oeis_a259503.lucas (m + 1) : ℤ) := by
  have hf2 : Nat.fib (2 * m + 2) = Nat.fib (2 * m) + Nat.fib (2 * m + 1) := by
    simpa [add_comm] using Nat.fib_add_two (n := 2 * m)
  rw [lucas_cast_int (2 * m + 1), hf2, lucas_cast_int m, lucas_cast_int (m + 1),
      Nat.fib_add_two, Nat.fib_two_mul_add_one, fib_two_mul_eq_fib_mul_lucas]
  push_cast
  rw [lucas_cast_int m]
  linear_combination -fib_cassini m

private lemma lucas_add_two_mul (a m : ℕ) :
    (OMA.S_oeis_a259503.lucas (a + 2 * m) : ℤ) + (-1 : ℤ) ^ m * (OMA.S_oeis_a259503.lucas a : ℤ) =
      (OMA.S_oeis_a259503.lucas m : ℤ) * (OMA.S_oeis_a259503.lucas (a + m) : ℤ) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    rcases a with _ | _ | b
    · simp only [zero_add]
      have h0 : OMA.S_oeis_a259503.lucas 0 = 2 := rfl
      rw [h0]
      push_cast
      linear_combination lucas_two_mul m
    · simp only [zero_add]
      have h1 : OMA.S_oeis_a259503.lucas 1 = 1 := rfl
      rw [h1, add_comm 1 (2 * m), add_comm 1 m]
      push_cast
      linear_combination lucas_two_mul_add_one m
    · have ih0 := ih b (by omega)
      have ih1 := ih (b + 1) (by omega)
      have hl1 : OMA.S_oeis_a259503.lucas (b + 2 + 2 * m) =
          OMA.S_oeis_a259503.lucas (b + 1 + 2 * m) + OMA.S_oeis_a259503.lucas (b + 2 * m) := by
        have heq : b + 2 + 2 * m = (b + 2 * m) + 2 := by omega
        have heq1 : b + 1 + 2 * m = (b + 2 * m) + 1 := by omega
        rw [heq, heq1, OMA.S_oeis_a259503.lucas]
      have hl2 : OMA.S_oeis_a259503.lucas (b + 2) =
          OMA.S_oeis_a259503.lucas (b + 1) + OMA.S_oeis_a259503.lucas b := rfl
      have hl3 : OMA.S_oeis_a259503.lucas (b + 2 + m) =
          OMA.S_oeis_a259503.lucas (b + 1 + m) + OMA.S_oeis_a259503.lucas (b + m) := by
        have heq : b + 2 + m = (b + m) + 2 := by omega
        have heq1 : b + 1 + m = (b + m) + 1 := by omega
        rw [heq, heq1, OMA.S_oeis_a259503.lucas]
      rw [hl1, hl2, hl3]
      push_cast
      linear_combination ih1 + ih0

private lemma lucas_dvd_lucas_mul_odd (m : ℕ) {u : ℕ} (hu : Odd u) :
    OMA.S_oeis_a259503.lucas m ∣ OMA.S_oeis_a259503.lucas (m * u) := by
  rcases hu with ⟨t, rfl⟩
  induction t with
  | zero =>
    simp
  | succ t ih =>
    have hexp : m * (2 * (t + 1) + 1) = m * (2 * t + 1) + 2 * m := by ring
    rw [hexp]
    have hid := lucas_add_two_mul (m * (2 * t + 1)) m
    have hz : (OMA.S_oeis_a259503.lucas m : ℤ) ∣
        (OMA.S_oeis_a259503.lucas (m * (2 * t + 1) + 2 * m) : ℤ) := by
      rcases ih with ⟨q, hq⟩
      refine ⟨(OMA.S_oeis_a259503.lucas (m * (2 * t + 1) + m) : ℤ) - (-1 : ℤ) ^ m * (q : ℤ), ?_⟩
      have hqz : (OMA.S_oeis_a259503.lucas (m * (2 * t + 1)) : ℤ) =
          (OMA.S_oeis_a259503.lucas m : ℤ) * (q : ℤ) := by exact_mod_cast hq
      linear_combination hid - (-1 : ℤ) ^ m * hqz
    exact Int.ofNat_dvd.mp hz

private lemma lucas_two_pow_mod_four :
    ∀ r : ℕ, 1 ≤ r → OMA.S_oeis_a259503.lucas (2 ^ r) % 4 = 3 := by
  intro r hr
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  induction s with
  | zero =>
    decide
  | succ s ih =>
    have hpow : 2 ^ (s + 2) = 2 * 2 ^ (s + 1) := by ring
    rw [hpow]
    have hid := lucas_two_mul (2 ^ (s + 1))
    have heven : (-1 : ℤ) ^ (2 ^ (s + 1)) = 1 := by
      have : Even (2 ^ (s + 1)) := ⟨2 ^ s, by ring⟩
      exact this.neg_one_pow
    rw [heven] at hid
    have ihs := ih (by omega)
    have hnat : OMA.S_oeis_a259503.lucas (2 * 2 ^ (s + 1)) + 2 =
        OMA.S_oeis_a259503.lucas (2 ^ (s + 1)) ^ 2 := by
      exact_mod_cast hid
    have hsq : OMA.S_oeis_a259503.lucas (2 ^ (s + 1)) ^ 2 % 4 = 1 := by
      rw [Nat.pow_mod, ihs]
    omega

private lemma lucas_mod_four_period (j : ℕ) :
    OMA.S_oeis_a259503.lucas (j + 6) % 4 = OMA.S_oeis_a259503.lucas j % 4 := by
  have hl : ∀ k : ℕ, OMA.S_oeis_a259503.lucas (k + 2) =
      OMA.S_oeis_a259503.lucas (k + 1) + OMA.S_oeis_a259503.lucas k := fun _ => rfl
  have h2 := hl j
  have h3 : OMA.S_oeis_a259503.lucas (j + 3) = OMA.S_oeis_a259503.lucas (j + 2) + OMA.S_oeis_a259503.lucas (j + 1) := hl (j + 1)
  have h4 : OMA.S_oeis_a259503.lucas (j + 4) = OMA.S_oeis_a259503.lucas (j + 3) + OMA.S_oeis_a259503.lucas (j + 2) := hl (j + 2)
  have h5 : OMA.S_oeis_a259503.lucas (j + 5) = OMA.S_oeis_a259503.lucas (j + 4) + OMA.S_oeis_a259503.lucas (j + 3) := hl (j + 3)
  have h6 : OMA.S_oeis_a259503.lucas (j + 6) = OMA.S_oeis_a259503.lucas (j + 5) + OMA.S_oeis_a259503.lucas (j + 4) := hl (j + 4)
  omega

private lemma lucas_mod_four_by_mod_six (j : ℕ) :
    (j % 6 = 3 → OMA.S_oeis_a259503.lucas j % 4 = 0) ∧
    (j % 6 = 5 → OMA.S_oeis_a259503.lucas j % 4 = 3) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj6 : j < 6
    · interval_cases j <;> decide
    · obtain ⟨h3, h5⟩ := ih (j - 6) (by omega)
      have hp := lucas_mod_four_period (j - 6)
      have hsub : j - 6 + 6 = j := by omega
      rw [hsub] at hp
      refine ⟨fun hm => ?_, fun hm => ?_⟩
      · rw [hp]
        exact h3 (by omega)
      · rw [hp]
        exact h5 (by omega)

private lemma fib_mod_four_period (i : ℕ) :
    Nat.fib (i + 6) % 4 = Nat.fib i % 4 := by
  have h2 : Nat.fib (i + 2) = Nat.fib i + Nat.fib (i + 1) := Nat.fib_add_two
  have h3 : Nat.fib (i + 3) = Nat.fib (i + 1) + Nat.fib (i + 2) := Nat.fib_add_two
  have h4 : Nat.fib (i + 4) = Nat.fib (i + 2) + Nat.fib (i + 3) := Nat.fib_add_two
  have h5 : Nat.fib (i + 5) = Nat.fib (i + 3) + Nat.fib (i + 4) := Nat.fib_add_two
  have h6 : Nat.fib (i + 6) = Nat.fib (i + 4) + Nat.fib (i + 5) := Nat.fib_add_two
  omega

private lemma lucas_dvd_sq_add_one_imp {j k : ℕ}
    (hdvd : OMA.S_oeis_a259503.lucas j ∣ k ^ 2 + 1) :
    j = 0 ∨ j % 6 = 1 := by
  by_cases hj0 : j = 0
  · exact Or.inl hj0
  · right
    rcases Nat.even_or_odd j with heven | hodd
    · exfalso
      obtain ⟨r, u, hu_odd, hj_eq⟩ := Nat.exists_eq_two_pow_mul_odd hj0
      have hr1 : 1 ≤ r := by
        by_contra hr0
        have hr_zero : r = 0 := by omega
        rw [hr_zero, pow_zero, one_mul] at hj_eq
        subst hj_eq
        rcases heven with ⟨a, ha⟩
        rcases hu_odd with ⟨b, hb⟩
        omega
      have hdvd1 : OMA.S_oeis_a259503.lucas (2 ^ r) ∣ OMA.S_oeis_a259503.lucas j := by
        rw [hj_eq]
        exact lucas_dvd_lucas_mul_odd (2 ^ r) hu_odd
      have hdvd2 : OMA.S_oeis_a259503.lucas (2 ^ r) ∣ k ^ 2 + 1 := dvd_trans hdvd1 hdvd
      exact not_dvd_sq_add_one_of_mod_four_eq_three (lucas_two_pow_mod_four r hr1) hdvd2
    · rcases hodd with ⟨t, rfl⟩
      have hmod : (2 * t + 1) % 6 = 1 ∨ (2 * t + 1) % 6 = 3 ∨ (2 * t + 1) % 6 = 5 := by omega
      rcases hmod with h1 | h3 | h5
      · exact h1
      · exfalso
        have h4l : 4 ∣ OMA.S_oeis_a259503.lucas (2 * t + 1) :=
          Nat.dvd_of_mod_eq_zero ((lucas_mod_four_by_mod_six (2 * t + 1)).1 h3)
        exact not_four_dvd_sq_add_one k (dvd_trans h4l hdvd)
      · exfalso
        exact not_dvd_sq_add_one_of_mod_four_eq_three
          ((lucas_mod_four_by_mod_six (2 * t + 1)).2 h5) hdvd

private lemma fib_dvd_sq_add_one_imp {i k : ℕ}
    (hdvd : Nat.fib i ∣ k ^ 2 + 1) :
    i % 12 = 2 ∨ Odd i := by
  rcases Nat.even_or_odd i with ⟨t, rfl⟩ | hodd
  · left
    have htwo : t + t = 2 * t := by ring
    rw [htwo, fib_two_mul_eq_fib_mul_lucas] at hdvd
    have hldvd : OMA.S_oeis_a259503.lucas t ∣ k ^ 2 + 1 :=
      dvd_trans ⟨Nat.fib t, mul_comm _ _⟩ hdvd
    rcases lucas_dvd_sq_add_one_imp hldvd with rfl | ht1
    · exfalso
      simp at hdvd
    · omega
  · exact Or.inr hodd

private lemma known_solutions_mem :
    ({0, 1, 2, 3, 5, 12, 133} : Set ℕ) ⊆
      {k : ℕ | ∃ i j : ℕ, k ^ 2 + 1 = Nat.fib i * OMA.S_oeis_a259503.lucas j} := by
  intro k hk
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 1, by decide⟩
  · exact ⟨1, 0, by decide⟩
  · exact ⟨5, 1, by decide⟩
  · exact ⟨5, 0, by decide⟩
  · exact ⟨7, 0, by decide⟩
  · exact ⟨5, 7, by decide⟩
  · exact ⟨15, 7, by decide⟩

private lemma main_from_hyps
    (h1 : {k : ℕ | ∃ i : ℕ, (i % 12 = 2 ∨ Odd i) ∧
      (k ^ 2 + 1 = 2 * Nat.fib i ∨ k ^ 2 + 1 = Nat.fib i)}.Finite)
    (h2 : {k : ℕ | ∃ i m : ℕ, 1 ≤ m ∧ (i % 12 = 2 ∨ Odd i) ∧
      k ^ 2 + 1 = Nat.fib i * OMA.S_oeis_a259503.lucas (6 * m + 1)}.Finite) :
    type_of% @OMA.S_oeis_a259503.main := by
  refine (h1.union h2).subset ?_
  rintro k ⟨i, j, hEq⟩
  have hfib_dvd : Nat.fib i ∣ k ^ 2 + 1 := ⟨OMA.S_oeis_a259503.lucas j, hEq⟩
  have hluc_dvd : OMA.S_oeis_a259503.lucas j ∣ k ^ 2 + 1 := ⟨Nat.fib i, by rw [mul_comm]; exact hEq⟩
  have hi_cond := fib_dvd_sq_add_one_imp hfib_dvd
  rcases lucas_dvd_sq_add_one_imp hluc_dvd with rfl | hj1
  · left
    refine ⟨i, hi_cond, Or.inl ?_⟩
    have hl0 : OMA.S_oeis_a259503.lucas 0 = 2 := rfl
    rw [hl0, mul_comm] at hEq
    exact hEq
  · by_cases hj_le1 : j ≤ 1
    · have hj_eq1 : j = 1 := by omega
      subst hj_eq1
      left
      refine ⟨i, hi_cond, Or.inr ?_⟩
      have hl1 : OMA.S_oeis_a259503.lucas 1 = 1 := rfl
      rw [hl1, mul_one] at hEq
      exact hEq
    · right
      refine ⟨i, j / 6, by omega, hi_cond, ?_⟩
      have hj_eq : 6 * (j / 6) + 1 = j := by omega
      rw [hj_eq]
      exact hEq

namespace OMA.R_oeis_a259503_R1

/-- Finiteness of the pure and double Fibonacci regimes k^2 + 1 = 2 F_i and k^2 + 1 = F_i (with i ≡ 2 mod 12 or i odd). -/
def H1 : Prop :=
  {k : ℕ | ∃ i : ℕ, (i % 12 = 2 ∨ Odd i) ∧
    (k ^ 2 + 1 = 2 * Nat.fib i ∨ k ^ 2 + 1 = Nat.fib i)}.Finite

/-- Finiteness of the binary Fibonacci-Lucas product regime k^2 + 1 = F_i * L_{6m + 1} for m ≥ 1 (with i ≡ 2 mod 12 or i odd). -/
def H2 : Prop :=
  {k : ℕ | ∃ i m : ℕ, 1 ≤ m ∧ (i % 12 = 2 ∨ Odd i) ∧
    k ^ 2 + 1 = Nat.fib i * OMA.S_oeis_a259503.lucas (6 * m + 1)}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a259503.main :=
  main_from_hyps

private lemma necessity_of_hyps
    (hmain : type_of% @OMA.S_oeis_a259503.main) :
    H1 ∧ H2 := by
  have _hknown := @known_solutions_mem
  have _hfmod := @fib_mod_four_period
  refine ⟨hmain.subset ?_, hmain.subset ?_⟩
  · rintro k ⟨i, _, h2 | h1⟩
    · refine ⟨i, 0, ?_⟩
      have hl0 : OMA.S_oeis_a259503.lucas 0 = 2 := rfl
      rw [hl0, mul_comm]
      exact h2
    · refine ⟨i, 1, ?_⟩
      have hl1 : OMA.S_oeis_a259503.lucas 1 = 1 := rfl
      rw [hl1, mul_one]
      exact h1
  · rintro k ⟨i, m, _, _, hEq⟩
    exact ⟨i, 6 * m + 1, hEq⟩

end OMA.R_oeis_a259503_R1
