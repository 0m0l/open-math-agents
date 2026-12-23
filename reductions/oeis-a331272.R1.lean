import OMAStatements.S_oeis_a331272

/-! Reduction oeis-a331272.R1 of A331272.

A331272 lists the numbers `m` with `T m n = 1`, where `T m k` is the `k`-th iterate of the
`m = 5` Bruschi map `f n = n / 5` if `5 ∣ n` and `5 * (n / 5 + n + 1)` otherwise, and the
conjecture of A330073 is that every `m ≥ 1` reaches `1`.

What is proved here: the multiples of `5` are reduced to smaller numbers by strong induction
(`f (5 * c) = c`), so the conjecture is equivalent to its restriction to numbers coprime to `5`.
The remaining four cases `m % 5 = 1, 2, 3, 4` are isolated as `H1`..`H4`.  Each is a proper
sub-case of the target (one residue class of `m mod 5`); none of them is the target restated.

Reduction steps: H1 (residue 1), H2 (residue 2), H3 (residue 3), H4 (residue 4).
-/

namespace OMA.R_oeis_a331272_R1

open OMA.S_oeis_a331272

/-- The conjecture for the residue class `m ≡ 1 (mod 5)`. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → m % 5 = 1 → ∃ n : ℕ, T m n = 1

/-- The conjecture for the residue class `m ≡ 2 (mod 5)`. -/
def H2 : Prop := ∀ m : ℕ, 1 ≤ m → m % 5 = 2 → ∃ n : ℕ, T m n = 1

/-- The conjecture for the residue class `m ≡ 3 (mod 5)`. -/
def H3 : Prop := ∀ m : ℕ, 1 ≤ m → m % 5 = 3 → ∃ n : ℕ, T m n = 1

/-- The conjecture for the residue class `m ≡ 4 (mod 5)`. -/
def H4 : Prop := ∀ m : ℕ, 1 ≤ m → m % 5 = 4 → ∃ n : ℕ, T m n = 1

/-- One iterate of `T`. -/
theorem T_succ (m k : ℕ) : T m (k + 1) = T (f m) k := by
  unfold T
  exact Function.iterate_succ_apply f k m

/-- A multiple of `5` is divided by `5` in one step. -/
theorem f_mul_five (c : ℕ) : f (5 * c) = c := by
  simp [f]

/-- After two steps, a number coprime to `5` is `n / 5 + n + 1`, which is again at least
`n`, so the only descending steps of `T` are divisions by `5`. -/
theorem T_two (m : ℕ) (h : ¬ 5 ∣ m) : T m 2 = m / 5 + m + 1 := by
  have h1 : f m = 5 * (m / 5 + m + 1) := by simp [f, h]
  rw [show T m 2 = T (f m) 1 from T_succ m 1, show T (f m) 1 = f (f m) from rfl, h1,
    f_mul_five]

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a331272.main := by
  intro h1 h2 h3 h4 m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases h5 : 5 ∣ m
    · obtain ⟨c, rfl⟩ := h5
      have hc : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with hc0 | hc
        · subst hc0; simp at hm
        · exact hc
      have hlt : c < 5 * c := by omega
      obtain ⟨n, hn⟩ := ih c hlt hc
      exact ⟨n + 1, by rw [T_succ, f_mul_five]; exact hn⟩
    · have hres : m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by
        have hlt := Nat.mod_lt m (by norm_num : 0 < 5)
        have hne : m % 5 ≠ 0 := fun h => h5 (Nat.dvd_of_mod_eq_zero h)
        omega
      rcases hres with h | h | h | h
      · exact h1 m hm h
      · exact h2 m hm h
      · exact h3 m hm h
      · exact h4 m hm h

end OMA.R_oeis_a331272_R1
