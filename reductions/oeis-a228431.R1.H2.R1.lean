import OMAReductions.R_oeis_a228431_R1

-- Reduction oeis-a228431.R1.H2.R1 of step oeis-a228431.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a228431_R1_H2_R1

private def candidate (n s k : ℕ) : ℕ :=
  ((4 * n + 1) ^ 2 + (10 * k + s) ^ 2 - 10) / 40

def H1 : Prop :=
  ∀ n : ℕ, 764 < n → (n % 5 = 3 ∨ n % 5 = 4) →
    ∃ k < n / 5, (candidate n 1 k).Prime

def H2 : Prop :=
  ∀ n : ℕ, 764 < n → (n % 5 = 0 ∨ n % 5 = 2) →
    ∃ k < n / 5, (candidate n 3 k).Prime

def H3 : Prop :=
  ∀ n : ℕ, 764 < n → n % 5 = 1 →
    ∃ k < n / 5, (candidate n 5 k).Prime

private theorem candidate_eq (n x y s k : ℕ) (hy : 0 < y) (hn : n = x + y)
    (hd : (10 * (y : ℤ) - (2 * (n : ℤ) + 3)) ^ 2 = (10 * (k : ℤ) + s) ^ 2) :
    candidate n s k = x * (x + 1) / 2 + y * (2 * y - 1) := by
  have htri : 2 * (x * (x + 1) / 2) = x * (x + 1) :=
    Nat.mul_div_cancel_left' (Nat.even_mul_succ_self x).two_dvd
  have htriZ : 2 * ((x * (x + 1) / 2 : ℕ) : ℤ) = (x : ℤ) * (x + 1) := by
    exact_mod_cast htri
  have hnZ : (n : ℤ) = (x : ℤ) + y := by exact_mod_cast hn
  have hhex : ((2 * y - 1 : ℕ) : ℤ) = 2 * (y : ℤ) - 1 := by omega
  have hZ :
      (4 * (n : ℤ) + 1) ^ 2 + (10 * (k : ℤ) + s) ^ 2 =
        40 * (((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) * (2 * (y : ℤ) - 1)) + 10 := by
    rw [← hd, hnZ]
    linear_combination -20 * htriZ
  have hNat :
      (4 * n + 1) ^ 2 + (10 * k + s) ^ 2 =
        40 * (x * (x + 1) / 2 + y * (2 * y - 1)) + 10 := by
    rw [← hhex] at hZ
    exact_mod_cast hZ
  rw [candidate, hNat]
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a228431_R1.H2 := by
  intro h1 h2 h3 n _ hn
  suffices h : ∃ s k y : ℕ, 0 < y ∧ y < n ∧
      (10 * (y : ℤ) - (2 * (n : ℤ) + 3)) ^ 2 = (10 * (k : ℤ) + s) ^ 2 ∧
      (candidate n s k).Prime by
    obtain ⟨s, k, y, hy, hyn, hd, hp⟩ := h
    have hsum : n = n - y + y := by omega
    rw [candidate_eq n (n - y) y s k hy hsum hd] at hp
    exact ⟨n - y, y, by omega, hy, hsum, hp⟩
  have hrange : n % 5 < 5 := Nat.mod_lt n (by decide)
  interval_cases hr : n % 5
  · obtain ⟨k, hk, hp⟩ := h2 n hn (Or.inl hr)
    refine ⟨3, k, n / 5 - k, by omega, by omega, ?_, hp⟩
    have hd : 10 * ((n / 5 - k : ℕ) : ℤ) - (2 * (n : ℤ) + 3) =
        -(10 * (k : ℤ) + ↑(3 : ℕ)) := by omega
    rw [hd, neg_sq]
  · obtain ⟨k, hk, hp⟩ := h3 n hn hr
    refine ⟨5, k, n / 5 + 1 + k, by omega, by omega, ?_, hp⟩
    have hd : 10 * ((n / 5 + 1 + k : ℕ) : ℤ) - (2 * (n : ℤ) + 3) =
        10 * (k : ℤ) + ↑(5 : ℕ) := by omega
    rw [hd]
  · obtain ⟨k, hk, hp⟩ := h2 n hn (Or.inr hr)
    refine ⟨3, k, n / 5 + 1 + k, by omega, by omega, ?_, hp⟩
    have hd : 10 * ((n / 5 + 1 + k : ℕ) : ℤ) - (2 * (n : ℤ) + 3) =
        10 * (k : ℤ) + ↑(3 : ℕ) := by omega
    rw [hd]
  · obtain ⟨k, hk, hp⟩ := h1 n hn (Or.inl hr)
    refine ⟨1, k, n / 5 + 1 + k, by omega, by omega, ?_, hp⟩
    have hd : 10 * ((n / 5 + 1 + k : ℕ) : ℤ) - (2 * (n : ℤ) + 3) =
        10 * (k : ℤ) + ↑(1 : ℕ) := by omega
    rw [hd]
  · obtain ⟨k, hk, hp⟩ := h1 n hn (Or.inr hr)
    refine ⟨1, k, n / 5 + 1 - k, by omega, by omega, ?_, hp⟩
    have hd : 10 * ((n / 5 + 1 - k : ℕ) : ℤ) - (2 * (n : ℤ) + 3) =
        -(10 * (k : ℤ) + ↑(1 : ℕ)) := by omega
    rw [hd, neg_sq]

end OMA.R_oeis_a228431_R1_H2_R1
