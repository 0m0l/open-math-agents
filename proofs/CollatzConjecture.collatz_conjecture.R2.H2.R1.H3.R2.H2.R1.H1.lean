import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1
import Mathlib.Tactic.IntervalCases

open Function CollatzConjecture

private def evenCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, n => (if n % 2 = 0 then 1 else 0) + evenCount m (collatzStep n)

private theorem evenCount_eq (m n : ℕ) :
    evenCount m n = ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card := by
  induction m generalizing n with
  | zero => simp [evenCount]
  | succ m ih =>
    rw [evenCount, ih]
    simp only [Finset.card_filter]
    rw [show m + 1 = 1 + m by omega, Finset.sum_range_add, Finset.sum_range_one]
    simp only [Function.iterate_zero_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_one]

private abbrev Certified (n : ℕ) : Prop :=
    n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ) →
    n % 4096 ∉ ([231, 383, 463, 615, 879, 935, 1019, 1087, 1231, 1435, 1647, 1703, 1787, 1823, 1855, 2031, 2203, 2239, 2351, 2587, 2591, 2907, 2975, 3119, 3143, 3295, 3559, 3675, 3911, 4063] : List ℕ) →
    n % 3 ≠ 2 →
    27 * 240 ≤ 44 * evenCount 240 n

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem finite_certificate (n : ℕ) (hlo : 10000 ≤ n) (hhi : n < 32768) :
    Certified n := by
  let q := n / 1024
  let r : Fin 1024 := ⟨n % 1024, Nat.mod_lt _ (by decide)⟩
  have hqlo : 9 ≤ q := by dsimp [q]; omega
  have hqhi : q < 32 := by dsimp [q]; omega
  have hn : 1024 * q + r.val = n := Nat.div_add_mod n 1024
  suffices h : ∀ a : Fin 1024, Certified (1024 * q + a.val) by simpa only [hn] using h r
  interval_cases q <;> decide +kernel

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1.H1 := by
  intro n hlo hhi hr hx h3
  rw [← evenCount_eq]
  exact finite_certificate n hlo hhi hr hx h3
