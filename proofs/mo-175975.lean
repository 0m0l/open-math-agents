import OMAStatements.S_mo_175975
import Mathlib

open OMA.S_mo_175975

private lemma coeff_one_sub_X_pow_pow_24 (d : ℕ) (hd : 1 ≤ d) :
    ((1 - Polynomial.X ^ d : Polynomial ℤ) ^ 24).coeff 0 = 1 ∧
    ((1 - Polynomial.X ^ d : Polynomial ℤ) ^ 24).coeff d = -24 ∧
    (∀ k : ℕ, 0 < k → k < d → ((1 - Polynomial.X ^ d : Polynomial ℤ) ^ 24).coeff k = 0) := by
  have hexp : (1 - Polynomial.X ^ d : Polynomial ℤ) ^ 24 =
      ∑ i ∈ Finset.range 25, ((-Polynomial.X ^ d : Polynomial ℤ) ^ i * (1 ^ (24 - i)) * ↑(Nat.choose 24 i)) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
  have hterm : ∀ i k : ℕ,
      ((-Polynomial.X ^ d : Polynomial ℤ) ^ i * (1 ^ (24 - i)) * ↑(Nat.choose 24 i)).coeff k =
        if k = d * i then (-1 : ℤ) ^ i * (Nat.choose 24 i : ℤ) else 0 := fun i k ↦ by
    have hpow : (-Polynomial.X ^ d : Polynomial ℤ) ^ i =
        Polynomial.C ((-1 : ℤ) ^ i) * Polynomial.X ^ (d * i) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
      simp [map_pow]
    rw [one_pow, mul_one, hpow, mul_assoc,
      show Polynomial.X ^ (d * i) * (Nat.choose 24 i : Polynomial ℤ) =
        Polynomial.C (Nat.choose 24 i : ℤ) * Polynomial.X ^ (d * i) by simp [mul_comm],
      ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
  have hsum : ∀ k : ℕ, ((1 - Polynomial.X ^ d : Polynomial ℤ) ^ 24).coeff k =
      ∑ i ∈ Finset.range 25, if k = d * i then (-1 : ℤ) ^ i * (Nat.choose 24 i : ℤ) else 0 := fun k ↦ by
    rw [hexp, Polynomial.finsetSum_coeff]
    exact Finset.sum_congr rfl fun i _ ↦ hterm i k
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum 0, Finset.sum_eq_single 0]
    · simp
    · intro i _ hi; have : d * i ≠ 0 := Nat.mul_ne_zero (by omega) hi; simp [this.symm]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [hsum d, Finset.sum_eq_single 1]
    · simp
    · intro i _ hi
      have : d ≠ d * i := fun heq ↦ by
        rcases i with _ | _ | j
        · simp at heq; omega
        · exact hi rfl
        · nlinarith
      simp [this]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · intro k hk0 hkd
    rw [hsum k]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have : k ≠ d * i := fun heq ↦ by
      rcases i with _ | j
      · simp at heq; omega
      · nlinarith
    simp [this]

private lemma delta_trunc_coeffs :
    let P1 : Polynomial ℤ := (1 - Polynomial.X) ^ 24
    let P2 : Polynomial ℤ := (1 - Polynomial.X ^ 2) ^ 24
    let P3 : Polynomial ℤ := (1 - Polynomial.X ^ 3) ^ 24
    let Q : Polynomial ℤ := P1 * P2 * P3
    Q.coeff 0 = 1 ∧ Q.coeff 1 = -24 ∧ Q.coeff 2 = 252 ∧ Q.coeff 3 = -1472 := by
  intro P1 P2 P3 Q
  have hP1 : ∀ k : ℕ, P1.coeff k = if k ≤ 24 then (-1 : ℤ) ^ k * (Nat.choose 24 k : ℤ) else 0 := fun k ↦ by
    have hexp : P1 = ∑ i ∈ Finset.range 25,
        Polynomial.C ((-1 : ℤ) ^ i * (Nat.choose 24 i : ℤ)) * Polynomial.X ^ i := by
      dsimp only [P1]; rw [sub_eq_add_neg, add_comm, add_pow]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have : (-Polynomial.X : Polynomial ℤ) ^ i = Polynomial.C ((-1 : ℤ) ^ i) * Polynomial.X ^ i := by
        rw [neg_eq_neg_one_mul, mul_pow]; simp [map_pow]
      rw [one_pow, mul_one, this, mul_assoc,
        show Polynomial.X ^ i * (Nat.choose 24 i : Polynomial ℤ) =
          Polynomial.C (Nat.choose 24 i : ℤ) * Polynomial.X ^ i by simp [mul_comm],
        ← mul_assoc, ← map_mul]
    rw [hexp, Polynomial.finsetSum_coeff]
    by_cases hk : k ≤ 24
    · rw [if_pos hk, Finset.sum_eq_single k]
      · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
      · intro i _ hi; rw [Polynomial.coeff_C_mul_X_pow, if_neg hi.symm]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [if_neg hk]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have : k ≠ i := by rw [Finset.mem_range] at hi; omega
      rw [Polynomial.coeff_C_mul_X_pow, if_neg this]
  have hp1_0 : P1.coeff 0 = 1 := by rw [hP1 0]; decide
  have hp1_1 : P1.coeff 1 = -24 := by rw [hP1 1]; decide
  have hp1_2 : P1.coeff 2 = 276 := by rw [hP1 2]; decide
  have hp1_3 : P1.coeff 3 = -2024 := by rw [hP1 3]; decide
  obtain ⟨hp2_0, hp2_2, hp2_lt⟩ := coeff_one_sub_X_pow_pow_24 2 (by decide)
  obtain ⟨hp3_0, hp3_3, hp3_lt⟩ := coeff_one_sub_X_pow_pow_24 3 (by decide)
  have hp2_1 : P2.coeff 1 = 0 := hp2_lt 1 (by decide) (by decide)
  have hp3_1 : P3.coeff 1 = 0 := hp3_lt 1 (by decide) (by decide)
  have hp3_2 : P3.coeff 2 = 0 := hp3_lt 2 (by decide) (by decide)
  have hp2_3 : P2.coeff 3 = 0 := by
    have hexp : P2 = ∑ i ∈ Finset.range 25,
        Polynomial.C ((-1 : ℤ) ^ i * (Nat.choose 24 i : ℤ)) * Polynomial.X ^ (2 * i) := by
      dsimp only [P2]; rw [sub_eq_add_neg, add_comm, add_pow]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have : (-Polynomial.X ^ 2 : Polynomial ℤ) ^ i = Polynomial.C ((-1 : ℤ) ^ i) * Polynomial.X ^ (2 * i) := by
        rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]; simp [map_pow]
      rw [one_pow, mul_one, this, mul_assoc,
        show Polynomial.X ^ (2 * i) * (Nat.choose 24 i : Polynomial ℤ) =
          Polynomial.C (Nat.choose 24 i : ℤ) * Polynomial.X ^ (2 * i) by simp [mul_comm],
        ← mul_assoc, ← map_mul]
    rw [hexp, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have : 3 ≠ 2 * i := by omega
    rw [Polynomial.coeff_C_mul_X_pow, if_neg this]
  have hp2_0' : P2.coeff 0 = 1 := hp2_0
  have hp2_2' : P2.coeff 2 = -24 := hp2_2
  have hp3_0' : P3.coeff 0 = 1 := hp3_0
  have hp3_3' : P3.coeff 3 = -24 := hp3_3
  have h12_0 : (P1 * P2).coeff 0 = 1 := by
    rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero]; simp [hp1_0, hp2_0']
  have h12_1 : (P1 * P2).coeff 1 = -24 := by
    rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ]; simp [hp1_0, hp1_1, hp2_0', hp2_1]
  have h12_2 : (P1 * P2).coeff 2 = 252 := by
    rw [Polynomial.coeff_mul]
    simp [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero, hp1_0, hp1_1, hp1_2, hp2_0', hp2_1, hp2_2']
  have h12_3 : (P1 * P2).coeff 3 = -1448 := by
    rw [Polynomial.coeff_mul]
    simp [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero, hp1_0, hp1_1, hp1_2, hp1_3, hp2_0', hp2_1, hp2_2', hp2_3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ((P1 * P2) * P3).coeff 0 = 1
    rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero]; simp [h12_0, hp3_0']
  · change ((P1 * P2) * P3).coeff 1 = -24
    rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ]; simp [h12_0, h12_1, hp3_0', hp3_1]
  · change ((P1 * P2) * P3).coeff 2 = 252
    rw [Polynomial.coeff_mul]
    simp [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero, h12_0, h12_1, h12_2, hp3_0', hp3_1, hp3_2]
  · change ((P1 * P2) * P3).coeff 3 = -1472
    rw [Polynomial.coeff_mul]
    simp [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero, h12_0, h12_1, h12_2, h12_3, hp3_0', hp3_1, hp3_2, hp3_3']

theorem OMA.solution : type_of% @OMA.S_mo_175975.main := by
  have hlt12 : ∀ k : ℕ, Even k → k < 12 → dimS k = 0 := by
    intro k hk hlt
    rcases hk with ⟨m, rfl⟩
    have hm : m < 6 := by omega
    interval_cases m <;> decide
  have h12 : dimS 12 = 1 := by decide
  have h14 : dimS 14 = 0 := by decide
  have hge16 : ∀ k : ℕ, Even k → 16 ≤ k → 1 ≤ dimS k := by
    intro k hk hge
    rcases hk with ⟨m, rfl⟩
    have hnot2 : ¬ m + m ≤ 2 := by omega
    by_cases hmod : (m + m) % 12 = 2
    · simp only [dimS, dimM, if_neg hnot2, if_pos hmod]; omega
    · simp only [dimS, dimM, if_neg hnot2, if_neg hmod]; omega
  refine ⟨⟨hlt12, h12, h14, hge16⟩, ?_, ?_, fun p q m h ↦ by omega⟩
  · refine ⟨⟨12, ⟨6, rfl⟩, by rw [h12], rfl⟩, ?_⟩
    rintro w ⟨k, hk, hpos, rfl⟩
    have hk12 : 12 ≤ k := by
      by_contra hlt; push_neg at hlt
      have := hlt12 k hk hlt; omega
    refine ⟨by omega, ?_⟩
    rcases hk with ⟨m, rfl⟩
    exact ⟨m - 1, by omega⟩
  · intro Δ4
    obtain ⟨c0, c1, c2, c3⟩ := delta_trunc_coeffs
    have hmul : Δ4 = Polynomial.X * ((1 - Polynomial.X) ^ 24 * (1 - Polynomial.X ^ 2) ^ 24 *
        (1 - Polynomial.X ^ 3) ^ 24) := by dsimp only [Δ4]; ring
    rw [hmul]
    exact ⟨by simpa only [Polynomial.coeff_X_mul] using c0, by simpa only [Polynomial.coeff_X_mul] using c1, by simpa only [Polynomial.coeff_X_mul] using c2, by simpa only [Polynomial.coeff_X_mul] using c3⟩
