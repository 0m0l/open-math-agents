-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R3_H2_R1

/-! Certify short witnesses on representatives and lift their parity counts modulo 4096. -/

namespace OMA.P_Erdos1135_erdos_1135_R2_H1_R3_H2_R1_H1

private def T (v : ℕ) := if v % 2 = 0 then v / 2 else (3 * v + 1) / 2

private lemma halve {a b m : ℕ} (h : Nat.ModEq (2 * m) a b) :
    Nat.ModEq m (a / 2) (b / 2) := by
  change a / 2 % m = b / 2 % m
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self]
  exact congrArg (· / 2) h

private lemma parity (i a b : ℕ) (h : Nat.ModEq (2 ^ (i + 1)) a b) :
    T^[i] a % 2 = T^[i] b % 2 := by
  induction i generalizing a b with
  | zero => exact h
  | succ i ih =>
    rw [pow_succ'] at h
    have hp : a % 2 = b % 2 := h.of_dvd (dvd_mul_right 2 _)
    simp only [Function.iterate_succ_apply]
    apply ih
    unfold T
    rw [hp]
    split
    · exact halve h
    · exact halve ((h.mul_left 3).add_right 1)

private def odds (k r : ℕ) := ((Finset.range k).filter fun i => T^[i] r % 2 = 1).card

private lemma lift_count (n k : ℕ) (hk : k ≤ 12) : odds k n = odds k (n % 4096) := by
  unfold odds
  congr 1
  apply Finset.filter_congr
  intro i hi
  have h : Nat.ModEq (2 ^ 12) n (n % 4096) := (Nat.mod_modEq _ _).symm
  have hi' := Finset.mem_range.mp hi
  rw [parity i n (n % 4096) (h.of_dvd (pow_dvd_pow 2 (by omega)))]

private lemma table :
    ∀ r ∈ ([231, 287, 347, 367, 383, 423, 463, 507, 575, 583, 615, 735, 815, 879, 923, 935, 975, 999, 1019, 1087, 1231, 1311, 1371, 1391, 1435, 1447, 1531, 1599, 1607, 1647, 1703, 1759, 1787, 1823, 1839, 1855, 1947, 1999, 2023, 2031, 2203, 2239, 2335, 2351, 2395, 2415, 2471, 2555, 2587, 2591, 2623, 2631, 2783, 2863, 2907, 2971, 2975, 3023, 3047, 3119, 3143, 3295, 3359, 3419, 3439, 3495, 3559, 3579, 3647, 3655, 3675, 3807, 3887, 3911, 3995, 4047, 4063, 4071] : List ℕ),
      27 * odds 10 r ≤ 17 * 10 ∨ 27 * odds 12 r ≤ 17 * 12 := by decide +kernel

private lemma certified : OMA.R_Erdos1135_erdos_1135_R2_H1_R3_H2_R1.H1 := by
  intro n hn
  rcases table _ hn with h | h
  · refine ⟨10, by decide, by decide, ?_⟩
    change 27 * odds 10 n ≤ 17 * 10
    rwa [lift_count n 10 (by decide)]
  · refine ⟨12, by decide, by decide, ?_⟩
    change 27 * odds 12 n ≤ 17 * 12
    rwa [lift_count n 12 (by decide)]

end OMA.P_Erdos1135_erdos_1135_R2_H1_R3_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R3_H2_R1.H1 := by
  exact OMA.P_Erdos1135_erdos_1135_R2_H1_R3_H2_R1_H1.certified
