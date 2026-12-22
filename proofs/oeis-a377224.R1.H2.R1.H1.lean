import OMAReductions.R_oeis_a377224_R1_H2_R1

noncomputable def s (m : ℕ) : ℕ := Nat.rec 128 (fun _ x => Nat.div (Nat.add x (Nat.div m x)) 2) 5

theorem OMA.solution : OMA.R_oeis_a377224_R1_H2_R1.H1 := by
  have h : ∀ c < 37, (List.range' (1 + 27 * c) 27).all fun j => (List.range 40).any fun u => (fun y => (List.range 25).any fun k => 25 * k ^ 2 + y ^ 2 + s (60 * j + 22 - 25 * k ^ 2 - y ^ 2) ^ 2 == 60 * j + 22) ((5 * u + 3) / 2) := by
    intro c _; interval_cases c <;> decide +kernel
  intro n a b c
  obtain ⟨u, -, h⟩ := List.any_eq_true.1 (List.all_eq_true.1 (h ((n / 3 - 1) / 27) (by omega)) (n / 3) (by simp; omega))
  obtain ⟨k, -, h⟩ := List.any_eq_true.1 h
  obtain ⟨k, y, z, h⟩ : ∃ k y z : ℕ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * n + 2 := ⟨_, _, _, (beq_iff_eq.1 h).trans (by omega)⟩
  exact ⟨k, y, z, by exact_mod_cast h⟩
