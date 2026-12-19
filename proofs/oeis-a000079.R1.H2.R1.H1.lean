import OMAReductions.R_oeis_a000079_R1_H2_R1

-- Step oeis-a000079.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a000079.R1.H2.R1
-- Credit: @YevhenDiachenko0
-- Collatz sieve: n = 8192 q + r is tracked symbolically as A q + B while A is even; for each
-- listed residue a kernel-checked run reaches A <= 8192, B < r, so the orbit drops below n.

namespace OMA.F1A000079

open OMA.S_oeis_a000079

/-- Symbolic Collatz run on `n = A * q + B` (`q` unknown): succeeds once `A ≤ M` and `B < r`,
and steps only while `A` is even, so that the parity of `n` is the parity of `B`. -/
def run (M r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, A, B =>
    if A ≤ M ∧ B < r then true
    else if A % 2 = 0 then
      (if B % 2 = 0 then run M r f (A / 2) (B / 2) else run M r f (3 * A) (3 * B + 1))
    else false

theorem run_sound (M r : ℕ) : ∀ f A B, run M r f A B = true →
    ∀ q, ∃ k, hailstoneStep^[k] (A * q + B) < M * q + r := by
  intro f
  induction f with
  | zero => intro A B h; simp [run] at h
  | succ f ih =>
    intro A B h q
    rw [run] at h
    split_ifs at h with h1 h2 h3
    · refine ⟨0, ?_⟩
      have := Nat.mul_le_mul_right q h1.1
      simp only [Function.iterate_zero, id_eq]
      omega
    · obtain ⟨k, hk⟩ := ih _ _ h q
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      obtain ⟨a, rfl⟩ : ∃ a, A = 2 * a := ⟨A / 2, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b, B = 2 * b := ⟨B / 2, by omega⟩
      have e : hailstoneStep (2 * a * q + 2 * b) = 2 * a / 2 * q + 2 * b / 2 := by
        unfold hailstoneStep
        rw [if_pos (by rw [mul_assoc]; omega), Nat.mul_div_cancel_left a (by norm_num : 0 < 2),
          Nat.mul_div_cancel_left b (by norm_num : 0 < 2), mul_assoc]
        omega
      rw [e]
      exact hk
    · obtain ⟨k, hk⟩ := ih _ _ h q
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      obtain ⟨a, rfl⟩ : ∃ a, A = 2 * a := ⟨A / 2, by omega⟩
      have e : hailstoneStep (2 * a * q + B) = 3 * (2 * a) * q + (3 * B + 1) := by
        unfold hailstoneStep
        rw [if_neg (by rw [mul_assoc]; omega)]
        ring
      rw [e]
      exact hk

def L : List ℕ := [231, 423, 583, 615, 679, 935, 999, 1191, 1447, 1607, 1703, 2023, 2471, 2631,
  2663, 3047, 3143, 3495, 3559, 3655, 3687, 3911, 4071, 4199, 4327, 4455, 4519, 4679, 4711, 5031,
  5095, 5191, 5543, 5607, 5703, 5799, 5959, 6119, 6215, 6375, 6567, 6631, 6727, 6983, 7079, 7143,
  7239, 7399, 7495, 7591, 7655, 7751, 7847, 7911, 8007, 8103, 8167]

theorem L_ok : L.all (fun r => run 8192 r 30 8192 r) = true := by decide +kernel

theorem H1_holds : ∀ n : ℕ, 2 ≤ n → (n % 256 = 71 ∨ n % 256 = 103 ∨ n % 256 = 167 ∨ n % 256 = 231) →
    n % 8192 ∈ L → ∃ k : ℕ, hailstoneStep^[k] n < n := by
  intro n _ _ hL
  have hr := List.all_eq_true.1 L_ok _ hL
  obtain ⟨k, hk⟩ := run_sound 8192 (n % 8192) 30 8192 (n % 8192) hr (n / 8192)
  have hn : 8192 * (n / 8192) + n % 8192 = n := Nat.div_add_mod n 8192
  rw [hn] at hk
  exact ⟨k, hk⟩

end OMA.F1A000079

theorem OMA.solution : OMA.R_oeis_a000079_R1_H2_R1.H1 := OMA.F1A000079.H1_holds
