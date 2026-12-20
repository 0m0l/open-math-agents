import OMAReductions.R_OeisA262824_conjecture_3_R1

/-! Bitmask sumset (the technique of pull request #125265, as in main's proof): bit `i` of `F S g k` is set iff
`i = g a + j` for some `a < k` with bit `j` of `S` set. The kernel checks the bits of the four-fold sumset. -/

def OMA.F (S : ℕ) (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => F S g k ||| S <<< g k

theorem OMA.hF {S g i k} (h : (F S g k).testBit i) : ∃ a, g a ≤ i ∧ S.testBit (i - g a) := by
  induction k <;> simp_all [F] <;> aesop

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA262824_conjecture_3_R1.H1 := by
  intro n hn
  obtain ⟨z, _, h⟩ := hF ((by decide +kernel : ∀ n ≤ 4999,
    (F (F (F (F 1 (· ^ 2) 71) (· ^ 3) 18) (2 * · ^ 3) 14) (3 * · ^ 4) 7).testBit n) n hn)
  obtain ⟨y, _, h⟩ := hF h
  obtain ⟨x, _, h⟩ := hF h
  obtain ⟨w, _, h⟩ := hF h
  exact ⟨w, x, y, z, by rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h; omega⟩
