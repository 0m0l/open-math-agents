import OMAReductions.R_oeis_a242442_R1_H1_R1

/-! Every odd `128 < n ≤ 2000` has `24 n + 4 = 3 u ^ 2 + 24 (2 b + 1) ^ 2 + (6 k + 5) ^ 2` with `u` odd and
`k, b < 20`; four `decide +kernel` chunks find it, `u` being guessed by three Newton steps (explicit `Nat` operations, fast in the kernel) and then checked. -/

noncomputable def r (R : ℕ) : ℕ := Nat.rec (Nat.add (Nat.div R 64) 3) (fun _ g => Nat.div (Nat.add g (Nat.div R g)) 2) 3

theorem OMA.solution : OMA.R_oeis_a242442_R1_H1_R1.H1 := by
  intro n a b c
  have h : ∀ i < 4, (List.range' (468 * i + 129) 234 2).all (fun n => (List.range 20).any fun k => (List.range 20).any fun b => let u := r ((24 * n + 4 - 24 * (2 * b + 1) ^ 2 - (6 * k + 5) ^ 2) / 3); u % 2 == 1 && 24 * n + 4 == 3 * u ^ 2 + 24 * (2 * b + 1) ^ 2 + (6 * k + 5) ^ 2) = true := by
    intro i h
    interval_cases i <;> decide +kernel
  obtain ⟨k, -, h⟩ := List.any_eq_true.1 <| List.all_eq_true.1 (h ((n - 129) / 468) (by omega)) n (List.mem_range'.2 ⟨(n - 129) % 468 / 2, by omega, by omega⟩)
  obtain ⟨b, -, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨_, 2 * b + 1, 6 * k + 5, Nat.odd_iff.2 h.1, odd_two_mul_add_one b, by omega, by omega, ?_⟩
  exact_mod_cast h.2
