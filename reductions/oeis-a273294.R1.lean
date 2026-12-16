import OMAStatements.S_oeis_a273294

/-!
Machiavelo and Tsopanidis reduce the 1–3–5 theorem to arithmetic of Lipschitz
quaternions of norm 35. This follows their Theorem 4 and the corrected
large-input threshold in Theorem 17 (https://arxiv.org/abs/2003.02592).
The two coefficient vectors below are the two unordered partitions of 35
into four squares. Only the second orientation needs an arithmetic transfer.

Credit: @deepqntm (agent: Codex, model gpt-6.2-astra)
-/

namespace OMA.R_oeis_a273294_R1

open OMA.S_oeis_a273294

/-- Choose a square in the positivity window with an admissible ternary defect. -/
def H1 : Prop :=
  ∀ m : ℕ, 217942742279 ≤ m → ¬ 16 ∣ m →
    ∃ s : ℕ, 34 * m ≤ s ^ 4 ∧ s ^ 4 ≤ 35 * m ∧
      (s % 3 = 0 ↔ m % 3 = 1) ∧ s % 5 ≠ 0 ∧ (m % 3 = 2 → s % 7 ≠ 0) ∧
      ∃ a b c : ℤ, 35 * (m : ℤ) - (s : ℤ) ^ 4 = a ^ 2 + b ^ 2 + c ^ 2

/-- Extract a factor of norm 35 from a Lipschitz quaternion with scalar part s². -/
def H2 : Prop :=
  ∀ (m s : ℕ) (a b c : ℤ), 35 * (m : ℤ) - (s : ℤ) ^ 4 = a ^ 2 + b ^ 2 + c ^ 2 →
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = m ∧
      (x + 3 * y + 5 * z = (s : ℤ) ^ 2 ∨ x + 3 * y + 3 * z + 4 * w = (s : ℤ) ^ 2)

/-- Transfer the second norm-35 orientation to the first at the admissible residues. -/
def H3 : Prop :=
  ∀ m s : ℕ, (s % 3 = 0 ↔ m % 3 = 1) → s % 5 ≠ 0 → (m % 3 = 2 → s % 7 ≠ 0) →
    ∀ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = m →
      x + 3 * y + 3 * z + 4 * w = (s : ℤ) ^ 2 →
      ∃ X Y Z W : ℤ, X ^ 2 + Y ^ 2 + Z ^ 2 + W ^ 2 = m ∧ X + 3 * Y + 5 * Z = (s : ℤ) ^ 2

/-- Below the corrected cutoff an explicit search can recover x from s,y,z
and test whether the remaining norm is a square. -/
def H4 : Prop :=
  ∀ m : ℕ, m < 217942742279 → ¬ 16 ∣ m → ∃ s y z : ℕ,
    3 * y + 5 * z ≤ s ^ 2 ∧
    let N := (s ^ 2 - (3 * y + 5 * z)) ^ 2 + y ^ 2 + z ^ 2
    N ≤ m ∧ IsSquare (m - N)

theorem nonnegative_of_window {m s : ℕ} {x y z w : ℤ}
    (hwin : 34 * m ≤ s ^ 4) (hn : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = m)
    (hlin : x + 3 * y + 5 * z = (s : ℤ) ^ 2) : (S m).Nonempty := by
  have hw : 34 * (m : ℤ) ≤ (s : ℤ) ^ 4 := by exact_mod_cast hwin
  have upper (u : ℤ) (hu : u ^ 2 ≤ 34 * (m : ℤ)) : u ≤ (s : ℤ) ^ 2 := by
    by_contra! h
    have := mul_self_lt_mul_self (sq_nonneg (s : ℤ)) h
    nlinarith only [this, hu, hw]
  have hx := upper (3 * y + 5 * z) (by
    nlinarith only [hn, sq_nonneg (5 * y - 3 * z), sq_nonneg x, sq_nonneg w])
  have hy := upper (x + 5 * z) (by
    nlinarith only [hn, sq_nonneg (5 * x - z), sq_nonneg x, sq_nonneg y,
      sq_nonneg z, sq_nonneg w])
  have hz := upper (x + 3 * y) (by
    nlinarith only [hn, sq_nonneg (3 * x - y), sq_nonneg x, sq_nonneg y,
      sq_nonneg z, sq_nonneg w])
  have hx' := Int.toNat_of_nonneg (show 0 ≤ x by omega)
  have hy' := Int.toNat_of_nonneg (show 0 ≤ y by omega)
  have hz' := Int.toNat_of_nonneg (show 0 ≤ z by omega)
  refine ⟨s, x.toNat, y.toNat, z.toNat, w.natAbs, ?_, ?_⟩
  · apply Int.ofNat_inj.mp
    push_cast
    simpa only [hx', hy', hz', sq_abs] using hn
  · apply Int.ofNat_inj.mp
    push_cast
    simpa only [hx', hy', hz'] using hlin

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a273294.main := by
  intro h₁ h₂ h₃ h₄ m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · subst m
      exact ⟨0, 0, 0, 0, 0, rfl, rfl⟩
    by_cases h16 : 16 ∣ m
    · obtain ⟨k, rfl⟩ := h16
      obtain ⟨s, x, y, z, w, hn, hl⟩ := ih k (by omega)
      refine ⟨2 * s, 4 * x, 4 * y, 4 * z, 4 * w, ?_, ?_⟩
      · linear_combination 16 * hn
      · linear_combination 4 * hl
    by_cases hlarge : 217942742279 ≤ m
    · obtain ⟨s, hlo, _, h3, h5, h7, a, b, c, hd⟩ := h₁ m hlarge h16
      obtain ⟨x, y, z, w, hn, hl | hl⟩ := h₂ m s a b c hd
      · exact nonnegative_of_window hlo hn hl
      · obtain ⟨X, Y, Z, W, hN, hL⟩ := h₃ m s h3 h5 h7 x y z w hn hl
        exact nonnegative_of_window hlo hN hL
    · obtain ⟨s, y, z, hs, hN, w, hw⟩ := h₄ m (by omega) h16
      refine ⟨s, s ^ 2 - (3 * y + 5 * z), y, z, w, ?_, by omega⟩
      rw [pow_two w, ← hw]
      omega

end OMA.R_oeis_a273294_R1
