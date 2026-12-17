import OMAStatements.S_mo_398191
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_398191.main := by
  refine ⟨⟨by omega, fun k => by omega⟩, ⟨by omega, fun k => by omega⟩, ?_, ?_⟩
  · -- Part 3: Divisibility characterization
    intro n a b _ _ _
    constructor
    · rintro ⟨k, hk | hk⟩
      · exact ⟨k, by linarith⟩
      · exact ⟨2 * k, by linarith⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, Or.inl (by linarith)⟩
  · -- Part 4: Infinite family for every n ≥ 3 and m ≥ 3
    intro n m hn hm
    dsimp only
    have hpow8 : 8 ≤ 2 ^ m := by
      have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
      omega
    have hpos : 0 < 2 ^ m * (n - 2) - 1 := by
      have : 1 ≤ n - 2 := by omega
      have : 8 ≤ 2 ^ m * (n - 2) := by nlinarith
      omega
    have hhyp : n * (2 ^ m * (n - 2) - 1) < (n - 2) * (2 ^ m * n) := by
      have h1 : 1 ≤ 2 ^ m * (n - 2) := by omega
      have hmul : n * (2 ^ m * (n - 2) - 1) = n * (2 ^ m * (n - 2)) - n := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      rw [hmul]
      have hcomm : n * (2 ^ m * (n - 2)) = (n - 2) * (2 ^ m * n) := by ring
      rw [hcomm]
      have : n ≤ (n - 2) * (2 ^ m * n) := by nlinarith
      omega
    refine ⟨hpos, hhyp, ?_⟩
    set a : ℕ := 2 ^ m * (n - 2) - 1
    set b : ℕ := 2 ^ m * n
    have ha_odd : a % 2 = 1 := by
      have heven : 2 ∣ 2 ^ m * (n - 2) := by
        have hm1 : 1 ≤ m := by omega
        have h2 : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
        exact dvd_mul_of_dvd_left h2 (n - 2)
      obtain ⟨q, hq⟩ := heven
      have hq1 : 1 ≤ q := by
        have hnm : 1 ≤ n - 2 := by omega
        have : 2 ≤ 2 ^ m * (n - 2) := by nlinarith
        omega
      have haq : a = 2 * q - 1 := by omega
      omega
    have hcop : Nat.Coprime a (2 ^ (m + 1)) := by
      apply Nat.Coprime.pow_right
      show Nat.gcd a 2 = 1
      rw [Nat.gcd_comm, Nat.gcd_rec, ha_odd]
      rfl
    have ha_gt_n : n < a := by
      have : 8 * (n - 2) ≤ 2 ^ m * (n - 2) := Nat.mul_le_mul_right (n - 2) hpow8
      omega
    have hndvd : ¬ a ∣ 2 * b := by
      intro hdvd
      have h2b : 2 * b = 2 ^ (m + 1) * n := by
        dsimp [b]
        rw [pow_succ]
        ring
      rw [h2b] at hdvd
      have hdvd_n : a ∣ n := hcop.dvd_of_dvd_mul_left hdvd
      have hle : a ≤ n := Nat.le_of_dvd (by omega) hdvd_n
      omega
    intro k
    constructor
    · intro hk
      exact hndvd ⟨k, by linarith⟩
    · intro hk
      exact hndvd ⟨2 * k, by linarith⟩
