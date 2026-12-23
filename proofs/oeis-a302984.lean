import OMAStatements.S_oeis_a302984

def cs : List ℕ := [5, 7, 13, 23, 29, 37, 53, 61, 149, 181, 197, 263, 359, 773, 829, 1567, 2357, 2677, 25391, 26293, 1417301]

def rs := [0, 1, 2, 3, 4, 6, 8, 9, 11, 12]

def f (z w : ℕ) := 4375339279 - (2 ^ z + 5 * 2 ^ w)

theorem pr : ∀ p ∈ cs, p.Prime ∧ jacobiSym (-2) p = -1 := fun p h => by
  fin_cases h <;> norm_num

theorem rz : ∀ a b : ZMod 16, (a ^ 2 + 2 * b ^ 2).val ∈ rs := by decide

theorem tb : ∀ z w : Fin 33, 2 ^ (z : ℕ) + 5 * 2 ^ (w : ℕ) ≤ 4375339279 → f z w % 16 ∈ rs →
    ∃ p ∈ cs, p ∣ f z w ∧ ¬ p ^ 2 ∣ f z w := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a302984.main) := fun h => by
  obtain ⟨x, y, z, w, e⟩ := h 4375339279 (by norm_num)
  have b (i : ℕ) (hi : 2 ^ i ≤ 4375339279) : i < 33 := by
    by_contra! hb
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hb
    omega
  have := Nat.two_pow_pos z
  have := Nat.two_pow_pos w
  have hc : 2 ^ z + 5 * 2 ^ w ≤ 4375339279 := by omega
  have hm : f z w = x ^ 2 + 2 * y ^ 2 := by unfold f; omega
  obtain ⟨p, hp, h1, h2⟩ := tb ⟨z, b z (by omega)⟩ ⟨w, b w (by omega)⟩ hc (by
    rw [hm, ← ZMod.val_natCast]; push_cast; exact rz _ _)
  rw [hm] at h1 h2
  have := Fact.mk (pr p hp).1
  obtain ⟨hx, hy⟩ := jacobiSym.prime_dvd_of_eq_neg_one (pr p hp).2 (x := x) (y := y)
    (by simpa using Int.natCast_dvd_natCast.2 h1)
  exact h2 (dvd_add (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.1 hx) 2)
    ((pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.1 hy) 2).mul_left 2))
