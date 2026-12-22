-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R3

/-! Split off the short residue classes and expand Syracuse steps into shortcut steps. -/

namespace OMA.R_Erdos1135_erdos_1135_R2_H1_R3_H2_R1

open Finset

private lemma count_succ (T : ℕ → ℕ) (k n : ℕ) :
    ((range (k + 1)).filter fun i => T^[i] n % 2 = 1).card =
      ((range k).filter fun i => T^[i] (T n) % 2 = 1).card + (if n % 2 = 1 then 1 else 0) := by
  simp only [card_filter, sum_range_succ', Function.iterate_succ_apply, Function.iterate_zero, id_eq]
  rfl

private lemma strip_even (T : ℕ → ℕ) (hT : T = fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (a q k : ℕ) :
    ((range (k + a)).filter fun i => T^[i] (2 ^ a * q) % 2 = 1).card =
      ((range k).filter fun i => T^[i] q % 2 = 1).card := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.add_succ k a, count_succ T (k + a), pow_succ', mul_assoc]
    have he (v : ℕ) : T (2 * v) = v := by simp [hT]
    simpa [he] using ih

private lemma blocks (s n : ℕ) (hn : n % 2 = 1) :
    let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
    let syr : ℕ → ℕ := fun v => (3 * v + 1) / 2 ^ ((3 * v + 1).factorization 2)
    let k := ∑ i ∈ range s, (3 * syr^[i] n + 1).factorization 2
    ((range k).filter fun i => T^[i] n % 2 = 1).card = s := by
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  let syr : ℕ → ℕ := fun v => (3 * v + 1) / 2 ^ ((3 * v + 1).factorization 2)
  change ((range (∑ i ∈ range s, (3 * syr^[i] n + 1).factorization 2)).filter
    fun i => T^[i] n % 2 = 1).card = s
  induction s generalizing n with
  | zero => simp
  | succ s ih =>
    have hodd : ¬ 2 ∣ syr n := Nat.not_dvd_ordCompl Nat.prime_two (by omega : 3 * n + 1 ≠ 0)
    have hi := ih (syr n) (by omega)
    let k := ∑ i ∈ range s, (3 * syr^[i] (syr n) + 1).factorization 2
    have hp := Nat.ordProj_mul_ordCompl_eq_self (3 * n + 1) 2
    change 2 ^ (3 * n + 1).factorization 2 * syr n = 3 * n + 1 at hp
    rw [sum_range_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
    change ((range (k + (3 * n + 1).factorization 2)).filter fun i => T^[i] n % 2 = 1).card = s + 1
    cases ha : (3 * n + 1).factorization 2 with
    | zero => rw [ha, pow_zero, one_mul] at hp; omega
    | succ a =>
      rw [ha, pow_succ', mul_assoc] at hp
      have ht : T n = 2 ^ a * syr n := by dsimp [T]; rw [if_neg (by omega)]; omega
      rw [Nat.add_succ k a, count_succ T (k + a), ht, strip_even T rfl, if_pos hn]
      exact congrArg (· + 1) hi

def H1 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  ∀ n : ℕ, n % 4096 ∈ ([231, 287, 347, 367, 383, 423, 463, 507, 575, 583, 615, 735, 815, 879, 923, 935, 975, 999, 1019, 1087, 1231, 1311, 1371, 1391, 1435, 1447, 1531, 1599, 1607, 1647, 1703, 1759, 1787, 1823, 1839, 1855, 1947, 1999, 2023, 2031, 2203, 2239, 2335, 2351, 2395, 2415, 2471, 2555, 2587, 2591, 2623, 2631, 2783, 2863, 2907, 2971, 2975, 3023, 3047, 3119, 3143, 3295, 3359, 3419, 3439, 3495, 3559, 3579, 3647, 3655, 3675, 3807, 3887, 3911, 3995, 4047, 4063, 4071] : List ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 12 ∧ 27 * ((Finset.range k).filter fun i => T^[i] n % 2 = 1).card ≤ 17 * k

def H2 : Prop :=
  let syr : ℕ → ℕ := fun v => (3 * v + 1) / 2 ^ ((3 * v + 1).factorization 2)
  ∀ n : ℕ, 2048 < n → n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ) →
    n % 4096 ∉ ([231, 287, 347, 367, 383, 423, 463, 507, 575, 583, 615, 735, 815, 879, 923, 935, 975, 999, 1019, 1087, 1231, 1311, 1371, 1391, 1435, 1447, 1531, 1599, 1607, 1647, 1703, 1759, 1787, 1823, 1839, 1855, 1947, 1999, 2023, 2031, 2203, 2239, 2335, 2351, 2395, 2415, 2471, 2555, 2587, 2591, 2623, 2631, 2783, 2863, 2907, 2971, 2975, 3023, 3047, 3119, 3143, 3295, 3359, 3419, 3439, 3495, 3559, 3579, 3647, 3655, 3675, 3807, 3887, 3911, 3995, 4047, 4063, 4071] : List ℕ) →
    ∃ s : ℕ, 1 ≤ s ∧ 27 * s ≤ 17 * ∑ i ∈ Finset.range s, (3 * syr^[i] n + 1).factorization 2

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R2_H1_R3.H2 := by
  intro h1 h2 n hn hr
  by_cases hm : n % 4096 ∈ ([231, 287, 347, 367, 383, 423, 463, 507, 575, 583, 615, 735, 815, 879, 923, 935, 975, 999, 1019, 1087, 1231, 1311, 1371, 1391, 1435, 1447, 1531, 1599, 1607, 1647, 1703, 1759, 1787, 1823, 1839, 1855, 1947, 1999, 2023, 2031, 2203, 2239, 2335, 2351, 2395, 2415, 2471, 2555, 2587, 2591, 2623, 2631, 2783, 2863, 2907, 2971, 2975, 3023, 3047, 3119, 3143, 3295, 3359, 3419, 3439, 3495, 3559, 3579, 3647, 3655, 3675, 3807, 3887, 3911, 3995, 4047, 4063, 4071] : List ℕ)
  · obtain ⟨k, hk, _, h⟩ := h1 n hm
    exact ⟨k, hk, h⟩
  · obtain ⟨s, hs, h⟩ := h2 n hn hr hm
    have ho : n % 2 = 1 := by
      have hall : ∀ r ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ), r % 2 = 1 := by decide +kernel
      have := hall _ hr
      omega
    have hc := blocks s n ho
    dsimp only at hc
    let syr := fun v : ℕ => (3 * v + 1) / 2 ^ ((3 * v + 1).factorization 2)
    refine ⟨∑ i ∈ range s, (3 * syr^[i] n + 1).factorization 2, ?_, ?_⟩
    · exact Nat.pos_of_ne_zero fun hz => by rw [hz] at h; omega
    · rw [hc]
      exact h

end OMA.R_Erdos1135_erdos_1135_R2_H1_R3_H2_R1
