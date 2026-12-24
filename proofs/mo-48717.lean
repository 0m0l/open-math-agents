import OMAStatements.S_mo_48717

private lemma inv_sum_lt_one_bound (p q r : ℕ) (hp : 2 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r)
    (hlt : (1 : ℚ) / p + 1 / q + 1 / r < 1) :
    (1 : ℚ) / p + 1 / q + 1 / r - 1 ≤ -(1 : ℚ) / 42 ∧
    ((1 : ℚ) / p + 1 / q + 1 / r - 1 = -(1 : ℚ) / 42 ↔ p = 2 ∧ q = 3 ∧ r = 7) := by
  have hp0 : (0 : ℚ) < p := by exact_mod_cast (by omega : 0 < p)
  have hq0 : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  have hr0 : (0 : ℚ) < r := by exact_mod_cast (by omega : 0 < r)
  have h42 : (1 : ℚ) / p + 1 / q + 1 / r - 1 ≤ -(1 : ℚ) / 42 ↔
      (1 : ℚ) / p + 1 / q + 1 / r ≤ 41 / 42 := by
    constructor <;> intro h <;> linarith
  have h42eq : (1 : ℚ) / p + 1 / q + 1 / r - 1 = -(1 : ℚ) / 42 ↔
      (1 : ℚ) / p + 1 / q + 1 / r = 41 / 42 := by
    constructor <;> intro h <;> linarith
  rw [h42, h42eq]
  have hmul : (q : ℚ) * r + p * r + p * q < p * q * r := by
    have h1 : ((1 : ℚ) / p + 1 / q + 1 / r) * (p * q * r) < 1 * (p * q * r) :=
      mul_lt_mul_of_pos_right hlt (by positivity)
    field_simp at h1
    linarith
  have hmulN : q * r + p * r + p * q < p * q * r := by
    exact_mod_cast hmul
  have hle_iff : (1 : ℚ) / p + 1 / q + 1 / r ≤ 41 / 42 ↔
      42 * (q * r + p * r + p * q) ≤ 41 * (p * q * r) := by
    have h1 : ((1 : ℚ) / p + 1 / q + 1 / r) * (42 * (p * q * r)) ≤
        (41 / 42 : ℚ) * (42 * (p * q * r)) ↔
        (1 : ℚ) / p + 1 / q + 1 / r ≤ 41 / 42 :=
      mul_le_mul_iff_left₀ (by positivity)
    rw [← h1]
    have hlhs : ((1 : ℚ) / p + 1 / q + 1 / r) * (42 * (p * q * r)) =
        42 * ((q : ℚ) * r + p * r + p * q) := by
      field_simp
    have hrhs : (41 / 42 : ℚ) * (42 * (p * q * r)) = 41 * ((p : ℚ) * q * r) := by
      ring
    rw [hlhs, hrhs]
    exact_mod_cast Iff.rfl
  have heq_iff : (1 : ℚ) / p + 1 / q + 1 / r = 41 / 42 ↔
      42 * (q * r + p * r + p * q) = 41 * (p * q * r) := by
    have h1 : ((1 : ℚ) / p + 1 / q + 1 / r) * (42 * (p * q * r)) =
        (41 / 42 : ℚ) * (42 * (p * q * r)) ↔
        (1 : ℚ) / p + 1 / q + 1 / r = 41 / 42 :=
      mul_left_inj' (by positivity)
    rw [← h1]
    have hlhs : ((1 : ℚ) / p + 1 / q + 1 / r) * (42 * (p * q * r)) =
        42 * ((q : ℚ) * r + p * r + p * q) := by
      field_simp
    have hrhs : (41 / 42 : ℚ) * (42 * (p * q * r)) = 41 * ((p : ℚ) * q * r) := by
      ring
    rw [hlhs, hrhs]
    exact_mod_cast Iff.rfl
  rw [hle_iff, heq_iff]
  have hmain : 42 * (q * r + p * r + p * q) ≤ 41 * (p * q * r) ∧
      (42 * (q * r + p * r + p * q) = 41 * (p * q * r) ↔ p = 2 ∧ q = 3 ∧ r = 7) := by
    by_cases hp4 : 4 ≤ p
    · have h1 : 4 * (q * r) ≤ p * q * r := by
        calc 4 * (q * r) ≤ p * (q * r) := Nat.mul_le_mul_right _ hp4
        _ = p * q * r := (mul_assoc p q r).symm
      have h2 : p * r ≤ q * r := Nat.mul_le_mul_right _ hpq
      have h3 : p * q ≤ q * r := by
        calc p * q ≤ q * q := Nat.mul_le_mul_right _ hpq
        _ ≤ q * r := Nat.mul_le_mul_left _ hqr
      have hqr_pos : 0 < q * r := Nat.mul_pos (by omega) (by omega)
      constructor
      · omega
      · constructor
        · intro heq; omega
        · rintro ⟨rfl, _, _⟩; omega
    · interval_cases p
      · -- p = 2
        by_cases hq6 : 6 ≤ q
        · have h1 : 6 * r ≤ q * r := by nlinarith
          constructor
          · nlinarith
          · constructor
            · intro heq; exfalso; nlinarith
            · rintro ⟨_, rfl, _⟩; omega
        · interval_cases q
          · -- p = 2, q = 2: impossible since 2r + 2r + 4 < 4r
            omega
          · -- p = 2, q = 3: 5r + 6 < 6r => r ≥ 7
            constructor
            · omega
            · constructor <;> intro h <;> omega
          · -- p = 2, q = 4: 6r + 8 < 8r => r ≥ 5
            constructor
            · omega
            · constructor <;> intro h <;> omega
          · -- p = 2, q = 5: 7r + 10 < 10r => r ≥ 4, and r ≥ 5
            constructor
            · omega
            · constructor <;> intro h <;> omega
      · -- p = 3
        by_cases hq4 : 4 ≤ q
        · have h1 : 4 * r ≤ q * r := by nlinarith
          constructor
          · nlinarith
          · constructor
            · intro heq; exfalso; nlinarith
            · rintro ⟨h, _, _⟩; omega
        · interval_cases q
          · -- p = 3, q = 3: 6r + 9 < 9r => r ≥ 4
            constructor
            · omega
            · constructor <;> intro h <;> omega
  exact hmain

theorem OMA.solution : type_of% @OMA.S_mo_48717.main := by
  refine ⟨fun p q r hp hpq hqr hlt => inv_sum_lt_one_bound p q r hp hpq hqr hlt, ?_⟩
  norm_num
