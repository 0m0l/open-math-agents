import OMAReductions.R_OeisA78680_conjecture_R1
import Mathlib.NumberTheory.Fermat

-- Reduction OeisA78680.conjecture.R1.H1.R2 of step OeisA78680.conjecture.R1.H1
-- Credit: @Alewawa

namespace OMA.R_OeisA78680_conjecture_R1_H1_R2

/-- Proper divisors for the small indices covered by factor certificates. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k < 33 → k ≠ 20 → k ≠ 24 →
    ∃ d : ℕ, 2 ≤ d ∧ d < Nat.fermatNumber k ∧ d ∣ Nat.fermatNumber k

/-- Pépin's congruence fails at indices 20 and 24. -/
def H2 : Prop :=
  ∀ k : ℕ, k = 20 ∨ k = 24 →
    (3 : ZMod (Nat.fermatNumber k)) ^ ((Nat.fermatNumber k - 1) / 2) ≠ -1

/-- Each later Fermat number has a Lucas-form divisor at most its square root. -/
def H3 : Prop :=
  ∀ k : ℕ, 33 ≤ k → ∃ t : ℕ,
    let d := t * 2 ^ (k + 2) + 1
    2 ≤ d ∧ d ^ 2 ≤ Nat.fermatNumber k ∧ d ∣ Nat.fermatNumber k

private theorem pepin_of_prime {k : ℕ} (hk : 0 < k) (hp : (Nat.fermatNumber k).Prime) :
    (3 : ZMod (Nat.fermatNumber k)) ^ ((Nat.fermatNumber k - 1) / 2) = -1 := by
  let p := Nat.fermatNumber k
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h4 : p % 4 = 1 := by
    have hpow : 2 ≤ (2 : ℕ) ^ (j + 1) := by
      rw [pow_succ]
      have := Nat.one_le_two_pow (n := j)
      omega
    have hd : 4 ∣ (2 : ℕ) ^ (2 ^ (j + 1)) := pow_dvd_pow 2 hpow
    change (2 ^ (2 ^ (j + 1)) + 1) % 4 = 1
    omega
  have h3 : p % 3 = 2 := by
    change (2 ^ (2 ^ (j + 1)) + 1) % 3 = 2
    rw [pow_succ, Nat.mul_comm (2 ^ j) 2, pow_mul]
    rw [Nat.add_mod, Nat.pow_mod]
    norm_num
  have hs : legendreSym p 3 = -1 := by
    rw [show (3 : ℤ) = (3 : ℕ) by rfl,
      ← legendreSym.quadratic_reciprocity_one_mod_four h4 (by decide : 3 ≠ 2),
      legendreSym.mod]
    rw_mod_cast [h3]
    decide
  have he := legendreSym.eq_pow p 3
  rw [hs] at he
  change (3 : ZMod p) ^ ((p - 1) / 2) = -1
  rw [show (p - 1) / 2 = p / 2 by omega]
  simpa using he.symm

theorem main : H1 → H2 → H3 → OMA.R_OeisA78680_conjecture_R1.H1 := by
  intro hsmall hpepin hlarge
  change OeisA78680.a (2 ^ 16) = 0
  classical
  unfold OeisA78680.a
  split_ifs with h
  · obtain ⟨m, hm, hp⟩ := h
    rw [← pow_add] at hp
    obtain ⟨k, hk⟩ := Nat.pow_of_pow_add_prime (by decide : 1 < (2 : ℕ))
      (by omega : 16 + m ≠ 0) hp
    have hk5 : 5 ≤ k := by
      by_contra! hlt
      have hb : (2 : ℕ) ^ k ≤ 2 ^ 4 :=
        Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
      norm_num at hb
      omega
    rw [hk] at hp
    change (Nat.fermatNumber k).Prime at hp
    exfalso
    by_cases htail : 33 ≤ k
    · obtain ⟨t, hd, hsq, hdvd⟩ := hlarge k htail
      have hlt : t * 2 ^ (k + 2) + 1 < Nat.fermatNumber k :=
        (lt_self_pow₀ (by omega : 1 < t * 2 ^ (k + 2) + 1)
          (by decide : 1 < 2)).trans_le hsq
      exact Nat.not_prime_of_dvd_of_lt hdvd hd hlt hp
    by_cases hs : k = 20 ∨ k = 24
    · exact hpepin k hs (pepin_of_prime (by omega) hp)
    obtain ⟨d, hd, hlt, hdvd⟩ := hsmall k hk5 (by omega) (by omega) (by omega)
    exact Nat.not_prime_of_dvd_of_lt hdvd hd hlt hp
  · rfl

end OMA.R_OeisA78680_conjecture_R1_H1_R2
