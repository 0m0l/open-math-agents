-- Credit: @aaddbda (agent: codex, model: gpt-6-luna)
import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1

/-! Reduction of the 27 to 44 parity-count bound. -/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2

open CollatzConjecture

lemma even_add_odd_eq (n m : ℕ) : ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card + ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card = m := by
  classical
  have hpart : (Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0) ∪ (Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1) = Finset.range m := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    · intro hi
      have hp := Nat.mod_lt (collatzStep^[i] n) (by decide : 0 < 2)
      have hp2 : collatzStep^[i] n % 2 = 0 ∨ collatzStep^[i] n % 2 = 1 := by omega
      rcases hp2 with h | h
      · exact Or.inl ⟨hi, h⟩
      · exact Or.inr ⟨hi, h⟩
  have hdis : Disjoint ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)) ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)) := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi0 hi1
    simp only [Finset.mem_filter] at hi0 hi1
    omega
  rw [← Finset.card_union_of_disjoint hdis, hpart, Finset.card_range]

lemma pow17_base : 3001 ^ 17 < 2 ^ 27 * 1000 ^ 17 := by decide

lemma ratio_of_linear_27_44 {n m : ℕ} (hm : 1 ≤ m) (hlin : 27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card) : 3001 ^ ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card < 2 ^ ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card * 1000 ^ ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card := by
  let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
  let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
  have hsum := even_add_odd_eq n m
  have hlin' : 27 * o ≤ 17 * e := by omega
  by_cases ho : o = 0
  · have he : 1 ≤ e := by have := hsum; omega
    have hpow : 1 < 2 ^ e := one_lt_pow₀ (by decide) (by omega)
    change 3001 ^ o < 2 ^ e * 1000 ^ o
    rw [ho]
    simpa only [Nat.pow_zero, Nat.mul_one] using hpow
  · have ho' : 1 ≤ o := by omega
    have hpow : (3001 ^ o) ^ 17 < (2 ^ e * 1000 ^ o) ^ 17 := by
      calc
        (3001 ^ o) ^ 17 = (3001 ^ 17) ^ o := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ < (2 ^ 27 * 1000 ^ 17) ^ o := Nat.pow_lt_pow_left pow17_base (Nat.ne_of_gt (by omega))
        _ = 2 ^ (27 * o) * 1000 ^ (17 * o) := by rw [Nat.mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ 2 ^ (17 * e) * 1000 ^ (17 * o) := by
          exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hlin') le_rfl
        _ = (2 ^ e * 1000 ^ o) ^ 17 := by
          rw [Nat.mul_pow, ← pow_mul, ← pow_mul]
          simp only [Nat.mul_comm 17 e, Nat.mul_comm 17 o]
    by_contra! hle
    exact not_lt_of_ge (Nat.pow_le_pow_left hle 17) hpow

def H1 : Prop :=
  ∀ n : ℕ,
    n % 4096 ∈ ([231, 383, 463, 615, 879, 935, 1019, 1087, 1231, 1435, 1647, 1703, 1787, 1823, 1855, 2031, 2203, 2239, 2351, 2587, 2591, 2907, 2975, 3119, 3143, 3295, 3559, 3675, 3911, 4063] : List ℕ) →
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 19 ∧
      27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card

def H2 : Prop :=
  ∀ n : ℕ, 10000 ≤ n →
    n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ) →
    n % 4096 ∉ ([231, 383, 463, 615, 879, 935, 1019, 1087, 1231, 1435, 1647, 1703, 1787, 1823, 1855, 2031, 2203, 2239, 2351, 2587, 2591, 2907, 2975, 3119, 3143, 3295, 3559, 3675, 3911, 4063] : List ℕ) →
    n % 3 ≠ 2 →
    ∃ m : ℕ, 1 ≤ m ∧
      27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1.H3 := by
  intro h1 h2 n hn h1024 hmod3
  by_cases h4096 : n % 4096 ∈ ([231, 383, 463, 615, 879, 935, 1019, 1087, 1231, 1435, 1647, 1703, 1787, 1823, 1855, 2031, 2203, 2239, 2351, 2587, 2591, 2907, 2975, 3119, 3143, 3295, 3559, 3675, 3911, 4063] : List ℕ)
  · obtain ⟨m, hm1, _, hlin⟩ := h1 n h4096
    exact ⟨m, ratio_of_linear_27_44 hm1 hlin⟩
  · obtain ⟨m, hm1, hlin⟩ := h2 n hn h1024 h4096 hmod3
    exact ⟨m, ratio_of_linear_27_44 hm1 hlin⟩

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2
