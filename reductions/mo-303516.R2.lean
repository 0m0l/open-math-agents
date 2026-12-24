import OMAStatements.S_mo_303516

/-!
# Divisors of the denominator in Sun's totient problem

Work with the *reduced* ratio a/b = m/φ(m), even if the odd parts
of m and φ(m) have a large common factor. A large prime in a+b/d
for any divisor d of b suffices. This leaves a problem (H3) purely
about prime factors of a short progression of shifts, without any
totient or quantifier over possible witnesses n.

For instance H3 would follow by excluding simultaneous smoothness
of a + b/2^i at thresholds 16·2^i for i = 0,...,9. These ten odd
numbers have the same residue modulo eight.
-/

namespace OMA.R_mo_303516_R2

def H1 : Prop := ∀ m : ℕ, 0 < m → 8*m.totient ≤ m →
    ∃ a b g : ℕ, 0 < g ∧ m = g*a ∧ m.totient = g*b ∧
      a.Coprime b ∧ Odd a ∧ 4096 ∣ b

def H2 : Prop := ∀ a b g d p : ℕ, 0 < g → 0 < d → d ∣ b →
    p.Prime → p ∣ a+b/d → a < (p-1)*(b/d) →
    ∃ n : ℕ, 0 < n ∧ g*a + n ∣ g*b * n.totient

def H3 : Prop := ∀ a b : ℕ, a.Coprime b → Odd a → 4096 ∣ b →
    8*b ≤ a → a < 16*b →
    ∃ d p : ℕ, 0 < d ∧ d ∣ b ∧ p.Prime ∧ p ∣ a+b/d ∧ 16*d < p

def H4 : Prop := ∀ m : ℕ, 6 < m → (m < 8*m.totient ∨ 16*m.totient ≤ m) →
    ∃ n : ℕ, 0 < n ∧ m+n ∣ m.totient * n.totient

lemma interval (h₁ : H1) (h₂ : H2) (h₃ : H3) (m : ℕ) (pos : 0 < m)
    (lo : 8*m.totient ≤ m) (hi : m < 16*m.totient) :
    ∃ n : ℕ, 0 < n ∧ m+n ∣ m.totient * n.totient := by
  obtain ⟨a,b,g,hg,ma,mb,cop,odd,dv⟩ := h₁ m pos lo
  rw [mb,ma,mul_left_comm] at lo hi
  have ha := Nat.le_of_mul_le_mul_left lo hg
  have hb := lt_of_mul_lt_mul_left hi (Nat.zero_le _)
  obtain ⟨d,p,hd,db,pr,dp,big⟩ := h₃ a b cop odd dv ha hb
  have bound : a < (p-1)*(b/d) := by
    have l := Nat.mul_le_mul_right (b/d) (show 16*d ≤ p-1 by omega)
    rw [mul_assoc,Nat.mul_div_cancel' db] at l
    exact hb.trans_le l
  rw [mb,ma]
  exact h₂ a b g d p hg hd db pr dp bound

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_303516.main := by
  intro h₁ h₂ h₃ h₄ m hm
  rcases lt_or_ge m (8*m.totient) with h|lo
  · exact h₄ _ hm (.inl h)
  rcases lt_or_ge m (16*m.totient) with hi|h
  · exact interval h₁ h₂ h₃ _ (by omega) lo hi
  exact h₄ _ hm (.inr h)

end OMA.R_mo_303516_R2
