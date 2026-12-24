import OMAStatements.S_oeis_a345877

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

private lemma a_step {i n : ℕ} (hn : 1 ≤ n) :
    OMA.S_oeis_a345877.a i (n + 1) =
      if (i + 1) ∣ OMA.S_oeis_a345877.a i n then
        OMA.S_oeis_a345877.a i n / (i + 1)
      else
        (n + 1) - OMA.S_oeis_a345877.a i n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rfl

private lemma a_bounds {i : ℕ} (hi : 1 ≤ i) :
    ∀ n : ℕ, 1 ≤ n →
      1 ≤ OMA.S_oeis_a345877.a i n ∧ OMA.S_oeis_a345877.a i n ≤ n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
    · exact ⟨le_refl 1, le_refl 1⟩
    · obtain ⟨hge1, hle_n⟩ := ih (by omega)
      rw [a_step (by omega)]
      by_cases hd : (i + 1) ∣ OMA.S_oeis_a345877.a i n
      · rw [if_pos hd]
        refine ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by omega), ?_⟩
        exact le_trans (Nat.div_le_self _ _) (by omega)
      · rw [if_neg hd]
        omega

private lemma a_lt_self {i n : ℕ} (hi : 1 ≤ i) (hn : 2 ≤ n) :
    OMA.S_oeis_a345877.a i n < n := by
  set m := n - 1
  have hm1 : 1 ≤ m := by omega
  have hn_eq : n = m + 1 := by omega
  obtain ⟨hge1, hle_m⟩ := a_bounds hi m hm1
  rw [hn_eq, a_step hm1]
  by_cases hd : (i + 1) ∣ OMA.S_oeis_a345877.a i m
  · rw [if_pos hd]
    exact lt_of_le_of_lt (le_trans (Nat.div_le_self _ _) hle_m) (by omega)
  · rw [if_neg hd]
    omega

private lemma a_add_two_of_not_dvd {i n : ℕ} (hi : 1 ≤ i) (hn : 1 ≤ n)
    (hnd0 : ¬ (i + 1) ∣ OMA.S_oeis_a345877.a i n)
    (hnd1 : ¬ (i + 1) ∣ OMA.S_oeis_a345877.a i (n + 1)) :
    OMA.S_oeis_a345877.a i (n + 2) = OMA.S_oeis_a345877.a i n + 1 := by
  obtain ⟨_, hle⟩ := a_bounds hi n hn
  have h1 : OMA.S_oeis_a345877.a i (n + 1) = (n + 1) - OMA.S_oeis_a345877.a i n := by
    rw [a_step hn, if_neg hnd0]
  have h2 : OMA.S_oeis_a345877.a i (n + 2) = (n + 2) - OMA.S_oeis_a345877.a i (n + 1) := by
    rw [show n + 2 = (n + 1) + 1 by omega, a_step (by omega), if_neg hnd1]
  rw [h2, h1]
  omega

private lemma exists_dvd_in_window {i r : ℕ} (hi : 1 ≤ i) (hr : 1 ≤ r) :
    ∃ n : ℕ, r ≤ n ∧ n ≤ r + 2 * i ∧ (i + 1) ∣ OMA.S_oeis_a345877.a i n := by
  by_contra hno
  have hall : ∀ n : ℕ, r ≤ n → n ≤ r + 2 * i →
      ¬ (i + 1) ∣ OMA.S_oeis_a345877.a i n :=
    fun n h1 h2 hd => hno ⟨n, h1, h2, hd⟩
  have hind : ∀ k : ℕ, k ≤ i →
      OMA.S_oeis_a345877.a i (r + 2 * k) = OMA.S_oeis_a345877.a i r + k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk_le
      have ihk := ih (by omega)
      have hnd0 := hall (r + 2 * k) (by omega) (by omega)
      have hnd1 := hall (r + 2 * k + 1) (by omega) (by omega)
      rw [show r + 2 * (k + 1) = (r + 2 * k) + 2 by omega,
        a_add_two_of_not_dvd hi (by omega) hnd0 hnd1, ihk]
      omega
  set u := OMA.S_oeis_a345877.a i r
  set rem := u % (i + 1)
  have hrem_lt : rem < i + 1 := Nat.mod_lt u (by omega)
  have hdiv_mod : (i + 1) * (u / (i + 1)) + rem = u := Nat.div_add_mod u (i + 1)
  rcases eq_or_lt_of_le (Nat.zero_le rem) with hrem0 | hrem_pos
  · have hdvd_u : (i + 1) ∣ u := ⟨u / (i + 1), by omega⟩
    exact hall r (le_refl r) (by omega) hdvd_u
  · set k₀ := i + 1 - rem
    have hk₀_le : k₀ ≤ i := by omega
    have heq := hind k₀ hk₀_le
    have hdvd_uk : (i + 1) ∣ u + k₀ := ⟨u / (i + 1) + 1, by
      rw [mul_add, mul_one]
      omega⟩
    rw [← heq] at hdvd_uk
    exact hall (r + 2 * k₀) (by omega) (by omega) hdvd_uk

private lemma infinite_dvd_steps {i : ℕ} (hi : 1 ≤ i) :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ (i + 1) ∣ OMA.S_oeis_a345877.a i n} := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hge, _, hdvd⟩ := exists_dvd_in_window (i := i) (r := N + 1) hi (by omega)
  exact ⟨n, ⟨by omega, hdvd⟩, by omega⟩

private lemma a_shift_of_pow_mul {i m : ℕ} (hi : 1 ≤ i) :
    ∀ k n : ℕ, 1 ≤ n →
      OMA.S_oeis_a345877.a i n = (i + 1) ^ k * m →
      OMA.S_oeis_a345877.a i (n + k) = m := by
  intro k
  induction k with
  | zero =>
    intro n _ han
    simpa using han
  | succ k ih =>
    intro n hn1 han
    have hdvd : (i + 1) ∣ OMA.S_oeis_a345877.a i n :=
      ⟨(i + 1) ^ k * m, by rw [han, pow_succ']; ring⟩
    have hnext : OMA.S_oeis_a345877.a i (n + 1) = (i + 1) ^ k * m := by
      rw [a_step hn1, if_pos hdvd, han, pow_succ',
        show (i + 1) * (i + 1) ^ k * m = (i + 1) * ((i + 1) ^ k * m) by ring,
        Nat.mul_div_right _ (by omega)]
    rw [show n + (k + 1) = (n + 1) + k by omega]
    exact ih (n + 1) (by omega) hnext

private lemma infinite_of_pow_mul_infinite {i k m : ℕ} (hi : 1 ≤ i)
    (hinf : Set.Infinite {n : ℕ | 1 ≤ n ∧ OMA.S_oeis_a345877.a i n = (i + 1) ^ k * m}) :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ OMA.S_oeis_a345877.a i n = m} := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, ⟨hn1, han⟩, hn_gt⟩ := hinf.exists_gt N
  refine ⟨n + k, ⟨by omega, a_shift_of_pow_mul hi k n hn1 han⟩, by omega⟩

private lemma main_from_hyps
    (h1 : ∀ q : ℕ, 1 ≤ q →
      Set.Infinite {n : ℕ | 1 ≤ n ∧ OMA.S_oeis_a345877.a 1 n = 8 * q})
    (h2 : ∀ i : ℕ, 2 ≤ i → ∀ q : ℕ, 1 ≤ q →
      Set.Infinite {n : ℕ | 1 ≤ n ∧ OMA.S_oeis_a345877.a i n = (i + 1) ^ 3 * q}) :
    type_of% @OMA.S_oeis_a345877.main := by
  intro i hi m hm
  rcases eq_or_lt_of_le hi with rfl | hgt1
  · apply infinite_of_pow_mul_infinite (i := 1) (k := 3) (m := m) (le_refl 1)
    simpa using h1 m hm
  · apply infinite_of_pow_mul_infinite (i := i) (k := 3) (m := m) hi
    exact h2 i (by omega) m hm

namespace OMA.R_oeis_a345877_R1

/-- Infinitude of hits at multiples 8q (q ≥ 1) for the classical binary sequence a_1(n) (A345877). -/
def H1 : Prop :=
  ∀ q : ℕ, 1 ≤ q →
    Set.Infinite {n : ℕ | 1 ≤ n ∧ OMA.S_oeis_a345877.a 1 n = 8 * q}

/-- Infinitude of hits at cube-scaled multiples (i + 1)^3 * q (q ≥ 1) for higher divisors i ≥ 2. -/
def H2 : Prop :=
  ∀ i : ℕ, 2 ≤ i → ∀ q : ℕ, 1 ≤ q →
    Set.Infinite {n : ℕ | 1 ≤ n ∧ OMA.S_oeis_a345877.a i n = (i + 1) ^ 3 * q}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a345877.main :=
  main_from_hyps

private lemma necessity_of_hyps
    (hmain : type_of% @OMA.S_oeis_a345877.main) :
    H1 ∧ H2 := by
  refine ⟨?_, ?_⟩
  · intro q hq
    exact hmain 1 (le_refl 1) (8 * q) (by omega)
  · intro i hi2 q hq
    have hpos : 1 ≤ (i + 1) ^ 3 * q := by
      have hp : 1 ≤ (i + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    exact hmain i (by omega) ((i + 1) ^ 3 * q) hpos

end OMA.R_oeis_a345877_R1
