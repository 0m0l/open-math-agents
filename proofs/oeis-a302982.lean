import OMAStatements.S_oeis_a302982

def cs : List ℕ := [11, 13, 17, 19, 31, 37, 53, 59, 151, 191, 271, 337, 617, 739, 797, 2333, 2351, 3593, 6553, 7591, 7639, 11411, 39371, 770417, 1146931, 2522791, 3961393, 69819551, 141446231, 186174551, 186184451, 186185431, 558294277, 558556417]

def rs := [0, 1, 4, 5, 6, 9, 13, 14, 16, 17, 20, 21, 22, 24, 25, 29, 30]

def f (z w : ℕ) := 558556427 - (2 ^ z + 3 * 2 ^ w)

set_option maxRecDepth 8192 in
theorem pr : ∀ p ∈ cs, p.Prime ∧ jacobiSym (-5) p = -1 := fun p h => by
  fin_cases h <;> norm_num

theorem rz : ∀ a b : ZMod 32, (a ^ 2 + 5 * b ^ 2).val ∈ rs := by decide

theorem tb : ∀ z w : Fin 30, 2 ^ (z : ℕ) + 3 * 2 ^ (w : ℕ) ≤ 558556427 → f z w % 32 ∈ rs →
    ∃ p ∈ cs, p ∣ f z w ∧ ¬ p ^ 2 ∣ f z w := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a302982.main) := fun h => by
  obtain ⟨x, y, z, w, e⟩ := h 558556427 (by norm_num)
  have b (i : ℕ) (hi : 2 ^ i ≤ 558556427) : i < 30 := by
    by_contra! hb
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hb
    omega
  have := Nat.two_pow_pos z
  have := Nat.two_pow_pos w
  have hc : 2 ^ z + 3 * 2 ^ w ≤ 558556427 := by omega
  have hm : f z w = x ^ 2 + 5 * y ^ 2 := by unfold f; omega
  obtain ⟨p, hp, h1, h2⟩ := tb ⟨z, b z (by omega)⟩ ⟨w, b w (by omega)⟩ hc (by
    rw [hm, ← ZMod.val_natCast]; push_cast; exact rz _ _)
  rw [hm] at h1 h2
  have := Fact.mk (pr p hp).1
  obtain ⟨hx, hy⟩ := jacobiSym.prime_dvd_of_eq_neg_one (pr p hp).2 (x := x) (y := y)
    (by simpa using Int.natCast_dvd_natCast.2 h1)
  exact h2 (dvd_add (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.1 hx) 2)
    ((pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.1 hy) 2).mul_left 5))
