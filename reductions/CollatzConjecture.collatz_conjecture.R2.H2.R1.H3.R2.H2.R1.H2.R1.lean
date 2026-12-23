import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1

-- Reduction CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R2.H2.R1.H2.R1 of step CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R2.H2.R1.H2
-- Credit: @ilakkmanoharan

open Function CollatzConjecture

namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R1


private theorem count_add (x a b : ℕ) :
    ((Finset.range (a + b)).filter (fun i => collatzStep^[i] x % 2 = 0)).card =
      ((Finset.range a).filter (fun i => collatzStep^[i] x % 2 = 0)).card +
      ((Finset.range b).filter (fun i => collatzStep^[i] (collatzStep^[a] x) % 2 = 0)).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_comm a, Function.iterate_add_apply]

private theorem step_even (x : ℕ) (h : x % 2 = 0) : collatzStep x = x / 2 := by
  exact if_pos (Nat.even_iff.mpr h)

private theorem step_odd (x : ℕ) (h : x % 2 = 1) : collatzStep x = 3 * x + 1 := by
  apply if_neg
  rw [Nat.even_iff]
  omega

private theorem even_count_one (x : ℕ) :
    ((Finset.range 1).filter (fun i => collatzStep^[i] x % 2 = 0)).card =
      (if x % 2 = 0 then 1 else 0) := by
  rw [Finset.card_filter, Finset.sum_range_one, Function.iterate_zero_apply]

private theorem odd_pair (x : ℕ) (h : x % 2 = 1) :
    collatzStep^[2] x = (3 * x + 1) / 2 ∧
    ((Finset.range 2).filter (fun i => collatzStep^[i] x % 2 = 0)).card = 1 := by
  have he : (3 * x + 1) % 2 = 0 := by omega
  constructor
  · rw [show 2 = 1 + 1 by decide, Function.iterate_add_apply, Function.iterate_one]
    rw [step_odd x h, step_even _ he]
  · rw [show 2 = 1 + 1 by decide, count_add, even_count_one, even_count_one]
    simp [h, he, step_odd x h]

private theorem short_block (x : ℕ) (h : x % 4 = 1) :
    collatzStep^[3] x = (3 * x + 1) / 4 ∧
    ((Finset.range 3).filter (fun i => collatzStep^[i] x % 2 = 0)).card = 2 := by
  obtain ⟨hstep, hcount⟩ := odd_pair x (by omega)
  have he : ((3 * x + 1) / 2) % 2 = 0 := by omega
  constructor
  · rw [show 3 = 1 + 2 by decide, Function.iterate_add_apply, Function.iterate_one,
      hstep, step_even _ he]
    omega
  · rw [show 3 = 2 + 1 by decide, count_add, hcount, hstep, even_count_one]
    simp [he]

private theorem maximal_block (k u : ℕ) (hu : u % 2 = 1) :
    collatzStep^[2 * k + 1] (2 ^ k * u - 1) = (3 ^ k * u - 1) / 2 ∧
    ((Finset.range (2 * k + 1)).filter
      (fun i => collatzStep^[i] (2 ^ k * u - 1) % 2 = 0)).card = k + 1 := by
  induction k generalizing u with
  | zero =>
    have he : (u - 1) % 2 = 0 := by omega
    simp only [Nat.mul_zero, Nat.zero_add, Nat.pow_zero, Nat.one_mul, Function.iterate_one]
    exact ⟨step_even _ he, (even_count_one _).trans (if_pos he)⟩
  | succ k ih =>
    have hp : 0 < 2 ^ k * u := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    have hx : 2 ^ (k + 1) * u = 2 * (2 ^ k * u) := by rw [Nat.pow_succ]; ac_rfl
    have ho : (2 ^ (k + 1) * u - 1) % 2 = 1 := by rw [hx]; omega
    obtain ⟨hs, hc⟩ := odd_pair (2 ^ (k + 1) * u - 1) ho
    have hn : (3 * (2 ^ (k + 1) * u - 1) + 1) / 2 = 2 ^ k * (3 * u) - 1 := by
      rw [hx, show 2 ^ k * (3 * u) = 3 * (2 ^ k * u) by ac_rfl]
      omega
    rw [hn] at hs
    obtain ⟨ht, he⟩ := ih (3 * u) (by omega)
    have hpow : 3 ^ k * (3 * u) = 3 ^ (k + 1) * u := by rw [Nat.pow_succ, Nat.mul_assoc]
    constructor
    · rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega,
        Function.iterate_add_apply, hs, ht, hpow]
    · rw [show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by omega,
        count_add, hc, hs, he]
      omega

private theorem odd_unit (x : ℕ) (hx : 0 < x) :
    ∃ k u : ℕ, x = 2 ^ k * u ∧ u % 2 = 1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x % 2 = 1
    · exact ⟨0, x, by simp, h⟩
    · obtain ⟨k, u, hk, hu⟩ := ih (x / 2) (by omega) (by omega)
      refine ⟨k + 1, u, ?_, hu⟩
      rw [show 2 ^ (k + 1) * u = 2 * (2 ^ k * u) by rw [Nat.pow_succ]; ac_rfl, ← hk]
      omega

private theorem exponent_ge_two (x k u : ℕ) (hx : x % 4 = 3)
    (h : x + 1 = 2 ^ k * u) (hu : u % 2 = 1) : 2 ≤ k := by
  cases k with
  | zero => simp at h; omega
  | succ k =>
    cases k with
    | zero => simp at h; omega
    | succ k => omega

-- A short block gains seven units, leaving three units to recover.
def H1 : Prop :=
  ∀ n : ℕ, 32768 ≤ n →
    n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ) →
    n % 4096 ∉ ([231, 383, 463, 615, 879, 935, 1019, 1087, 1231, 1435, 1647, 1703, 1787, 1823, 1855, 2031, 2203, 2239, 2351, 2587, 2591, 2907, 2975, 3119, 3143, 3295, 3559, 3675, 3911, 4063] : List ℕ) →
    n % 3 ≠ 2 →
    let x := (3 * n + 1) / 2
    let y := (3 * x + 1) / 4
    x % 4 = 1 →
    ∃ m : ℕ, 27 * m + 3 ≤ 44 *
      ((Finset.range m).filter (fun i => collatzStep^[i] y % 2 = 0)).card

-- A maximal block with k odd shortcuts contributes 17 - 10*k.
def H2 : Prop :=
  ∀ n : ℕ, 32768 ≤ n →
    n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ) →
    n % 4096 ∉ ([231, 383, 463, 615, 879, 935, 1019, 1087, 1231, 1435, 1647, 1703, 1787, 1823, 1855, 2031, 2203, 2239, 2351, 2587, 2591, 2907, 2975, 3119, 3143, 3295, 3559, 3675, 3911, 4063] : List ℕ) →
    n % 3 ≠ 2 →
    let x := (3 * n + 1) / 2
    x % 4 = 3 →
    ∀ k u : ℕ, 2 ≤ k → x + 1 = 2 ^ k * u → u % 2 = 1 →
    ∃ m : ℕ, 27 * m + 10 * k ≤ 44 *
      ((Finset.range m).filter (fun i => collatzStep^[i] ((3 ^ k * u - 1) / 2) % 2 = 0)).card + 7

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1.H2 := by
  intro hshort hlong n hn hr hx h3
  have hr4 : n % 1024 % 4 = 3 := by
    have hall : ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ).all (fun r => decide (r % 4 = 3)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall _ hr)
  let x := (3 * n + 1) / 2
  have hcases : x % 4 = 1 ∨ x % 4 = 3 := by dsimp [x]; omega
  rcases hcases with h | h
  · obtain ⟨hstep, hcount⟩ := short_block x h
    obtain ⟨m, hm⟩ := hshort n hn hr hx h3 h
    refine ⟨3 + m, ?_⟩
    change _ ≤ 44 * ((Finset.range (3 + m)).filter (fun i => collatzStep^[i] x % 2 = 0)).card
    rw [count_add, hstep, hcount]
    dsimp [x]
    omega
  · obtain ⟨k, u, hxu, hu⟩ := odd_unit (x + 1) (by omega)
    have hk := exponent_ge_two x k u h hxu hu
    obtain ⟨m, hm⟩ := hlong n hn hr hx h3 h k u hk hxu hu
    have hstart : 2 ^ k * u - 1 = x := by omega
    obtain ⟨hstep, hcount⟩ := maximal_block k u hu
    rw [hstart] at hstep hcount
    refine ⟨(2 * k + 1) + m, ?_⟩
    change _ ≤ 44 * ((Finset.range ((2 * k + 1) + m)).filter
      (fun i => collatzStep^[i] x % 2 = 0)).card
    rw [count_add, hstep, hcount]
    omega

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R1
