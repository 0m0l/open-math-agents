import OMAReductions.R_oeis_a273432_R1

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-astra)

/-!
Multiplying an integral Hamilton quaternion by `1 + i - j` makes
`x - y + z` its real coordinate. The squared norm is multiplied by three.
Completing the square on the other coordinates gives the diagonal ternary
form ⟨1,3,6⟩. Ordering the two interchangeable signed coordinates leaves
one inequality and a sign choice modulo three.

The three pairs (n,s) correspond to the three progressions of the parent.
In the last progression a solution of height two scales by four to height eight.
-/

namespace OMA.R_oeis_a273432_R1_H4_R1

/-- The remaining ternary representation problem beyond the certified interval. -/
def H1 : Prop :=
  ∀ b : ℕ, 256 ≤ b → ∀ a : ℕ, a < 3 →
    let n := if a = 1 then 4 * (8 * b + 5) else 8 * b + 5
    let s : ℕ := if a = 2 then 2 else 1
    ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * s ^ 2 = 6 * n ∧
      A ≤ B ∧ (A % 3 = s % 3 ∨ A ≤ 2 * s)

/-- The three ternary representations in the initial interval. -/
def H2 : Prop :=
  ∀ b : ℕ, b < 256 → ∀ a : ℕ, a < 3 →
    let n := if a = 1 then 4 * (8 * b + 5) else 8 * b + 5
    let s : ℕ := if a = 2 then 2 else 1
    ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * s ^ 2 = 6 * n ∧
      A ≤ B ∧ (A % 3 = s % 3 ∨ A ≤ 2 * s)

/-- The integral norm-three transformation with its exact ordering and residue conditions. -/
def H3 : Prop :=
  ∀ n s : ℕ, 0 < s → s ≤ 2 →
    ((∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * s ^ 2 = 6 * n ∧
      A ≤ B ∧ (A % 3 = s % 3 ∨ A ≤ 2 * s)) ↔
    ∃ x y z w : ℤ, 0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧
      (n : ℤ) = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ x - y + z = (s : ℤ))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a273432_R1.H4 := by
  intro tail initial transfer a b ha
  let n := if a = 1 then 4 * (8 * b + 5) else 8 * b + 5
  let s : ℕ := if a = 2 then 2 else 1
  have shell : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * s ^ 2 = 6 * n ∧
      A ≤ B ∧ (A % 3 = s % 3 ∨ A ≤ 2 * s) := by
    rcases lt_or_ge b 256 with h | h
    · exact initial b h a ha
    · exact tail b h a ha
  obtain ⟨x, y, z, w, hy, hyx, hz, hnorm, hheight⟩ :=
    (transfer n s (by dsimp [s]; split <;> decide) (by dsimp [s]; split <;> decide)).mp shell
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · exact ⟨x, y, z, w, hy, hyx, hz, by simpa [n] using hnorm, by simpa [s] using hheight⟩
  · exact ⟨x, y, z, w, hy, hyx, hz, by simpa [n] using hnorm, by simpa [s] using hheight⟩
  · refine ⟨4*x, 4*y, 4*z, 4*w, by omega, by omega, ?_, ?_, ?_⟩
    · rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left hz (by decide : (0 : ℤ) ≤ 4)
    · push_cast
      simp [n] at hnorm
      linarith only [hnorm]
    · change 4*x - 4*y + 4*z = 8
      simp [s] at hheight
      linarith only [hheight]

end OMA.R_oeis_a273432_R1_H4_R1
