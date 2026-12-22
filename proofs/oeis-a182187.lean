import OMAStatements.S_oeis_a182187

-- Shevelev, OEIS A182187 and A209554, k = 2. Statement by @ishaanko (#56492).
-- First proof by @caa1982 (#62508). The bit step and zero test follow
-- @1-13rm0d (#182461). See also @ishaanko (#62512) and @scsa007316 (#245484).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/42e8ec279a94d662478405811e3d9e6aed3cda5f/proofs/oeis-a182187.lean
-- Shortening by @science-prince. Check two bounded gap properties on residues.

open OMA.S_oeis_a182187

namespace A182187

def low (a b : ℕ) := (a + b) % 2 + (a / 2 + b / 2) % 2 + (a / 4 + b / 4) % 2

lemma step (m n : ℕ) : D m n = (m + n) % 2 + D (m / 2) (n / 2) := by
  unfold D
  rw [← Nat.xor_mod_two_eq, ← Nat.xor_div_two]
  rcases Nat.eq_zero_or_pos (m ^^^ n) with h | h
  · simp [h]
  · rw [Nat.digits_def' (by norm_num) h, List.sum_cons]

lemma block (p q a b : ℕ) (ha : a < 8) (hb : b < 8) :
    D (8 * p + a) (8 * q + b) = low a b + D p q := by
  rw [step, step ((8 * p + a) / 2), step ((8 * p + a) / 2 / 2),
    show (8 * p + a) / 2 / 2 / 2 = p by omega,
    show (8 * q + b) / 2 / 2 / 2 = q by omega]
  unfold low
  omega

lemma same (p a b : ℕ) (ha : a < 8 := by omega) (hb : b < 8 := by omega) :
    D (8 * p + a) (8 * p + b) = low a b := by
  rw [block p p a b ha hb, show D p p = 0 by simp [D], add_zero]

end A182187

open A182187

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a182187.main := by
  intro n hn _
  change S 2 n ↔ ∃ t : ℕ, n = 8 * t + 1
  constructor
  · intro hs
    -- Each of 3, 5, 7 is the first distance-two successor of a smaller residue.
    have gap : ∀ b < 8, b % 2 = 1 → b ≠ 1 →
        ∃ a < b, low a b = 2 ∧ ∀ c < b, a < c → low a c ≠ 2 := by
      intro b hb ho h
      have : b = 3 ∨ b = 5 ∨ b = 7 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    obtain ⟨q, b, hb, rfl⟩ : ∃ q b, b < 8 ∧ n = 8 * q + b := ⟨n / 8, n % 8, by omega, by omega⟩
    obtain ⟨k, hk⟩ := hn
    by_cases h : b = 1
    · exact ⟨q, by omega⟩
    obtain ⟨a, ha, e, gap'⟩ := gap b hb (by omega) h
    rw [← same q a b] at e
    obtain ⟨x, hx, hy, ex⟩ := hs (8 * q + a) (by omega) e.ge e.le
    obtain ⟨c, rfl⟩ : ∃ c, x = 8 * q + c := ⟨x - 8 * q, by omega⟩
    rw [same q a c, e] at ex
    exact (gap' c (by omega) (by omega) ex).elim
  · rintro ⟨q, rfl⟩ m hm h₁ h₂
    obtain ⟨p, a, ha, rfl⟩ : ∃ p a, a < 8 ∧ m = 8 * p + a := ⟨m / 8, m % 8, by omega, by omega⟩
    have e := le_antisymm h₂ h₁
    rw [e]
    rw [block p q a 1 ha (by decide)] at e
    -- Equal high parts would force a = 0, at distance one from 1.
    have ne : p ≠ q := by
      intro eq
      subst q
      rw [show a = 0 by omega, show D p p = 0 by simp [D]] at e
      exact absurd e (by decide)
    have nz : D p q ≠ 0 := fun h => Nat.getLast_digit_ne_zero 2 (Nat.xor_eq_zero_iff.not.2 ne)
      (List.sum_eq_zero_iff.1 h _ (List.getLast_mem _))
    -- At most one low bit differs. Find the intermediate point in the earlier block.
    have nextBit : ∀ r < 8, low r 1 ≤ 1 → ∃ c < 8, r < c ∧ low r c = 2 := by decide
    obtain ⟨c, hc, hr, ec⟩ := nextBit a ha (by omega)
    exact ⟨8 * p + c, by omega, by omega, (same p a c).trans ec⟩
