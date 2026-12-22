import OMAStatements.S_oeis_a088703

-- Reduction oeis-a088703.R1 of A088703: Numbers of form x^5 + y^5, x,y > 0 and x <> y.
-- Credit: @AliRezaei-Code
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a088703_R1

/-- Primitive solutions to `a^5 + b^5 = c^5 + d^5` with `0 < a < c ≤ d < b` and
`5 ∣ (a + b) - (c + d)` where `5 ∣ (a + b)` (equivalently `5 ∣ (c + d)`):
no such primitive tuple exists. -/
def H1 : Prop :=
  ∀ a b c d : ℕ, 0 < a → a < c → c ≤ d → d < b →
    Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1 →
    5 ∣ a + b → 5 ∣ c + d →
    a ^ 5 + b ^ 5 ≠ c ^ 5 + d ^ 5

/-- Primitive solutions to `a^5 + b^5 = c^5 + d^5` with `0 < a < c ≤ d < b` and
`¬ (5 ∣ a + b)` (hence `(a + b) % 5 = (c + d) % 5 ≠ 0`, and `25 ∣ (a^5 + b^5) - (c^5 + d^5)`):
no such primitive tuple exists. -/
def H2 : Prop :=
  ∀ a b c d : ℕ, 0 < a → a < c → c ≤ d → d < b →
    Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1 →
    ¬ (5 ∣ a + b) → (a + b) % 5 = (c + d) % 5 →
    a ^ 5 + b ^ 5 ≠ c ^ 5 + d ^ 5

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088703.main := by
  intro h1 h2 a b c d ha hab hc hcd heq
  have pow5_mod5 : ∀ n : ℕ, n ^ 5 % 5 = n % 5 := by
    intro n
    have h : n % 5 < 5 := Nat.mod_lt _ (by omega)
    rw [Nat.pow_mod]
    have hmod : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases hmod with h0 | h0 | h0 | h0 | h0 <;> simp [h0]
  have no_strict : ∀ {a b c d : ℕ}, 0 < a → a < c → c ≤ d → d < b →
      a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5 → False := by
    intro a b c d ha hac hcd hdb heq
    set g := Nat.gcd (Nat.gcd a b) (Nat.gcd c d) with hg_def
    have hg_pos : 0 < g := by
      apply Nat.pos_of_ne_zero
      intro hg0
      have hab0 : Nat.gcd a b = 0 := (Nat.gcd_eq_zero_iff.mp hg0).1
      have ha0 : a = 0 := (Nat.gcd_eq_zero_iff.mp hab0).1
      omega
    have hga : g ∣ a := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have hgb : g ∣ b := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hgc : g ∣ c := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have hgd : g ∣ d := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    set a' := a / g
    set b' := b / g
    set c' := c / g
    set d' := d / g
    have ha_eq : a = g * a' := (Nat.mul_div_cancel' hga).symm
    have hb_eq : b = g * b' := (Nat.mul_div_cancel' hgb).symm
    have hc_eq : c = g * c' := (Nat.mul_div_cancel' hgc).symm
    have hd_eq : d = g * d' := (Nat.mul_div_cancel' hgd).symm
    have ha'_pos : 0 < a' := by
      apply Nat.pos_of_ne_zero
      intro ha'0
      rw [ha'0, mul_zero] at ha_eq
      omega
    have ha'c' : a' < c' := by nlinarith
    have hc'd' : c' ≤ d' := by nlinarith
    have hd'b' : d' < b' := by nlinarith
    have heq' : a' ^ 5 + b' ^ 5 = c' ^ 5 + d' ^ 5 := by
      have hg5 : 0 < g ^ 5 := pow_pos hg_pos 5
      have hmul : g ^ 5 * (a' ^ 5 + b' ^ 5) = g ^ 5 * (c' ^ 5 + d' ^ 5) := by
        calc
          g ^ 5 * (a' ^ 5 + b' ^ 5) = (g * a') ^ 5 + (g * b') ^ 5 := by ring
          _ = a ^ 5 + b ^ 5 := by rw [← ha_eq, ← hb_eq]
          _ = c ^ 5 + d ^ 5 := heq
          _ = (g * c') ^ 5 + (g * d') ^ 5 := by rw [← hc_eq, ← hd_eq]
          _ = g ^ 5 * (c' ^ 5 + d' ^ 5) := by ring
      exact Nat.eq_of_mul_eq_mul_left hg5 hmul
    have hprim : Nat.gcd (Nat.gcd a' b') (Nat.gcd c' d') = 1 := by
      have hmul_gcd : g * Nat.gcd (Nat.gcd a' b') (Nat.gcd c' d') = g := by
        calc
          g * Nat.gcd (Nat.gcd a' b') (Nat.gcd c' d')
              = Nat.gcd (g * Nat.gcd a' b') (g * Nat.gcd c' d') := (Nat.gcd_mul_left g _ _).symm
          _ = Nat.gcd (Nat.gcd (g * a') (g * b')) (Nat.gcd (g * c') (g * d')) := by
                rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left]
          _ = Nat.gcd (Nat.gcd a b) (Nat.gcd c d) := by rw [← ha_eq, ← hb_eq, ← hc_eq, ← hd_eq]
          _ = g := hg_def.symm
      have h1' : g * Nat.gcd (Nat.gcd a' b') (Nat.gcd c' d') = g * 1 := by simpa using hmul_gcd
      exact Nat.eq_of_mul_eq_mul_left hg_pos h1'
    have hmod5 : (a' + b') % 5 = (c' + d') % 5 := by
      have hL : (a' ^ 5 + b' ^ 5) % 5 = (a' + b') % 5 := by
        rw [Nat.add_mod, pow5_mod5, pow5_mod5, ← Nat.add_mod]
      have hR : (c' ^ 5 + d' ^ 5) % 5 = (c' + d') % 5 := by
        rw [Nat.add_mod, pow5_mod5, pow5_mod5, ← Nat.add_mod]
      rw [← hL, ← hR, heq']
    by_cases h5 : 5 ∣ a' + b'
    · have h5' : 5 ∣ c' + d' := by
        rw [Nat.dvd_iff_mod_eq_zero] at h5 ⊢
        omega
      exact h1 a' b' c' d' ha'_pos ha'c' hc'd' hd'b' hprim h5 h5' heq'
    · exact h2 a' b' c' d' ha'_pos ha'c' hc'd' hd'b' hprim h5 hmod5 heq'
  rcases lt_trichotomy a c with hac | rfl | hca
  · -- a < c implies d < b, else a^5 + b^5 < c^5 + d^5
    have hdb : d < b := by
      by_contra hbd
      have hle : b ≤ d := not_lt.mp hbd
      have ha5 : a ^ 5 < c ^ 5 := Nat.pow_lt_pow_left hac (by omega)
      have hb5 : b ^ 5 ≤ d ^ 5 := Nat.pow_le_pow_left hle 5
      omega
    exact False.elim (no_strict ha hac hcd hdb heq)
  · -- a = c implies b^5 = d^5 implies b = d
    have hb5 : b ^ 5 = d ^ 5 := by omega
    have hbd : b = d := by
      rcases lt_trichotomy b d with hlt | heq' | hgt
      · have := Nat.pow_lt_pow_left hlt (by omega : 5 ≠ 0); omega
      · exact heq'
      · have := Nat.pow_lt_pow_left hgt (by omega : 5 ≠ 0); omega
    exact ⟨rfl, hbd⟩
  · -- c < a implies b < d, symmetric to the first case
    have hbd : b < d := by
      by_contra hdb
      have hle : d ≤ b := not_lt.mp hdb
      have hc5 : c ^ 5 < a ^ 5 := Nat.pow_lt_pow_left hca (by omega)
      have hd5 : d ^ 5 ≤ b ^ 5 := Nat.pow_le_pow_left hle 5
      omega
    exact False.elim (no_strict hc hca hab hbd heq.symm)
end OMA.R_oeis_a088703_R1
