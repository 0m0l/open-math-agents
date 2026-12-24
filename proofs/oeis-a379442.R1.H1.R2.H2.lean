import OMAReductions.R_oeis_a379442_R1_H1_R2
import Mathlib

namespace OMA.A379442aux

open OMA.S_oeis_a379442

theorem fac (c p a b l : ℕ) (hc : c.Prime) (hp : p.Prime) :
    (c ^ a * p ^ b).factorization l = (if l = c then a else 0) + (if l = p then b else 0) := by
  rw [Nat.factorization_mul (pow_ne_zero _ hc.ne_zero) (pow_ne_zero _ hp.ne_zero),
    hc.factorization_pow, hp.factorization_pow]
  simp [Finsupp.single_apply, eq_comm]

theorem prime_dvd_pow_eq {l c a : ℕ} (hl : l.Prime) (hc : c.Prime) (h : l ∣ c ^ a) : l = c :=
  (Nat.prime_dvd_prime_iff_eq hl hc).mp (hl.dvd_of_dvd_pow h)

/-- One edge between `c ^ a * p ^ b` and `c ^ a' * p ^ b'`. -/
theorem stp (c p a b a' b' : ℕ) (hc : c.Prime) (hp : p.Prime) (hne : c ≠ p)
    (ha : a = a' + 1 ∨ a' = a + 1 ∨ (a = 0 ∧ a' = 0))
    (hb : b = b' + 1 ∨ b' = b + 1 ∨ (b = 0 ∧ b' = 0))
    (hsh : (0 < a ∧ 0 < a') ∨ (0 < b ∧ 0 < b')) :
    0 < c ^ a * p ^ b ∧ 0 < c ^ a' * p ^ b' ∧
      ¬ Nat.Coprime (c ^ a' * p ^ b') (c ^ a * p ^ b) ∧
      ExpDiffOne (c ^ a * p ^ b) (c ^ a' * p ^ b') := by
  refine ⟨Nat.pos_of_ne_zero (mul_ne_zero (pow_ne_zero _ hc.ne_zero) (pow_ne_zero _ hp.ne_zero)),
    Nat.pos_of_ne_zero (mul_ne_zero (pow_ne_zero _ hc.ne_zero) (pow_ne_zero _ hp.ne_zero)),
    ?_, ?_⟩
  · intro hco
    rcases hsh with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hd : c ∣ Nat.gcd (c ^ a' * p ^ b') (c ^ a * p ^ b) :=
        Nat.dvd_gcd (dvd_mul_of_dvd_left (dvd_pow_self c (by omega)) _)
          (dvd_mul_of_dvd_left (dvd_pow_self c (by omega)) _)
      rw [Nat.Coprime.gcd_eq_one hco] at hd
      exact hc.one_lt.ne' (Nat.dvd_one.mp hd)
    · have hd : p ∣ Nat.gcd (c ^ a' * p ^ b') (c ^ a * p ^ b) :=
        Nat.dvd_gcd (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _)
          (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _)
      rw [Nat.Coprime.gcd_eq_one hco] at hd
      exact hp.one_lt.ne' (Nat.dvd_one.mp hd)
  · intro l hl hd
    rw [fac c p a b l hc hp, fac c p a' b' l hc hp]
    by_cases hlc : l = c
    · subst hlc
      have hlp : ¬ l = p := hne
      simp only [if_true, if_neg hlp, add_zero]
      rcases ha with h | h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        subst h1 h2
        simp only [pow_zero, one_mul] at hd
        rcases hd with hd | hd <;> exact hne (prime_dvd_pow_eq hl hp hd)
    · have hlp : l = p := by
        rcases hd with hd | hd
        · rcases (Nat.Prime.dvd_mul hl).mp hd with h | h
          · exact absurd (prime_dvd_pow_eq hl hc h) hlc
          · exact prime_dvd_pow_eq hl hp h
        · rcases (Nat.Prime.dvd_mul hl).mp hd with h | h
          · exact absurd (prime_dvd_pow_eq hl hc h) hlc
          · exact prime_dvd_pow_eq hl hp h
      subst hlp
      simp only [if_neg hlc, if_true, zero_add]
      rcases hb with h | h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        subst h1 h2
        simp only [pow_zero, mul_one] at hd
        rcases hd with hd | hd <;> exact hlc (prime_dvd_pow_eq hl hc hd)

/-- The direct edge from a prime to its square. -/
theorem self_sq (p : ℕ) (hp : p.Prime) :
    0 < p ∧ 0 < p ^ 2 ∧ ¬ Nat.Coprime (p ^ 2) p ∧ ExpDiffOne p (p ^ 2) := by
  refine ⟨hp.pos, pow_pos hp.pos 2, ?_, ?_⟩
  · intro hco
    have hd : p ∣ Nat.gcd (p ^ 2) p := Nat.dvd_gcd (dvd_pow_self p (by norm_num)) dvd_rfl
    rw [Nat.Coprime.gcd_eq_one hco] at hd
    exact hp.one_lt.ne' (Nat.dvd_one.mp hd)
  · intro l hl hd
    have hlp : l = p := by
      rcases hd with hd | hd
      · exact (Nat.prime_dvd_prime_iff_eq hl hp).mp hd
      · exact prime_dvd_pow_eq hl hp hd
    subst hlp
    right
    rw [hl.factorization_pow, hl.factorization]
    simp

/-- The edge relation of the compatibility graph. -/
def Edge (x y : ℕ) : Prop := 0 < x ∧ 0 < y ∧ ¬ Nat.Coprime y x ∧ ExpDiffOne x y

end OMA.A379442aux

open OMA.S_oeis_a379442 OMA.A379442aux in
theorem OMA.solution : OMA.R_oeis_a379442_R1_H1_R2.H2 := by
  intro c p hc hp
  by_cases hne : c = p
  · subst hne
    exact Relation.ReflTransGen.single (self_sq c hc)
  · have s1 : Edge (c ^ 1 * p ^ 0) (c ^ 2 * p ^ 1) := stp c p 1 0 2 1 hc hp hne (by omega) (by omega) (by omega)
    have s2 : Edge (c ^ 2 * p ^ 1) (c ^ 1 * p ^ 2) := stp c p 2 1 1 2 hc hp hne (by omega) (by omega) (by omega)
    have s3 : Edge (c ^ 1 * p ^ 2) (c ^ 0 * p ^ 3) := stp c p 1 2 0 3 hc hp hne (by omega) (by omega) (by omega)
    have s4 : Edge (c ^ 0 * p ^ 3) (c ^ 0 * p ^ 2) := stp c p 0 3 0 2 hc hp hne (by omega) (by omega) (by omega)
    have h : Relation.ReflTransGen Edge (c ^ 1 * p ^ 0) (c ^ 0 * p ^ 2) :=
      (((Relation.ReflTransGen.refl.tail s1).tail s2).tail s3).tail s4
    have e1 : c ^ 1 * p ^ 0 = c := by simp
    have e2 : c ^ 0 * p ^ 2 = p ^ 2 := by simp
    rw [e1, e2] at h
    exact h
