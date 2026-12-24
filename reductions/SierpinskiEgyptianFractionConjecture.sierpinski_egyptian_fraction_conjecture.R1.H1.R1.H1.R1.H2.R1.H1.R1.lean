import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H1_R1_H1_R1_H2_R1

-- Credit: @ledester
/- Three explicit Egyptian fractions eliminate 5, 6 and 11 modulo 13.
Prime and divisor restrictions also sieve modulo 11. -/
open SierpinskiEgyptianFractionConjecture
namespace OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H1_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 16380 = 1 →
    (p%11 = 1 ∨ p%11 = 3 ∨ p%11 = 4 ∨ p%11 = 5 ∨ p%11 = 9 ∨ p%11 = 10) → 18001 < p → ((p + 4) / 5).Prime →
    (∀ d : ℕ, d ∣ p + 5 → d % 5 ≠ 4) →
    (∀ d : ℕ, d ∣ p ^ 2 + 5 → d % 5 ≠ 4) →
    (∀ d : ℕ, d ∣ p + 1 → d % 5 ≠ 4) →
    ((p + 5) / 6).Prime →
    (∀ r : ℕ, r ∣ (p + 9) / 10 → r % 9 = 1) →
    ¬ ((p + 9) / 10).Prime →
    (∀ r : ℕ, r ∣ (p + 14) / 15 → r % 7 = 1) →
    ((p + 14) / 15).Prime → HasSierpinskiDecomposition p

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 1260 = 1 →
    (p%13 = 2 ∨ p%13 = 3 ∨ p%13 = 7 ∨ p%13 = 10) →
    (p%11 = 1 ∨ p%11 = 3 ∨ p%11 = 4 ∨ p%11 = 5 ∨ p%11 = 9 ∨ p%11 = 10) → 18001 < p → ((p + 4) / 5).Prime →
    (∀ d : ℕ, d ∣ p + 5 → d % 5 ≠ 4) →
    (∀ d : ℕ, d ∣ p ^ 2 + 5 → d % 5 ≠ 4) →
    (∀ d : ℕ, d ∣ p + 1 → d % 5 ≠ 4) →
    ((p + 5) / 6).Prime →
    (∀ r : ℕ, r ∣ (p + 9) / 10 → r % 9 = 1) →
    ¬ ((p + 9) / 10).Prime →
    (∀ r : ℕ, r ∣ (p + 14) / 15 → r % 7 = 1) →
    ((p + 14) / 15).Prime → HasSierpinskiDecomposition p

section Proof

private theorem direct {p a b k : ℕ} (hp : 0 < p) (ha : 0 < a) (hb : 0 < b)
    (hk : 0 < k) (e : 5*a*b*k = p+a+b) : HasSierpinskiDecomposition p := by
  refine ⟨a*b*k,p*b*k,p*a*k,by apply Nat.succ_le_of_lt; positivity,by apply Nat.succ_le_of_lt; positivity,by apply Nat.succ_le_of_lt; positivity,?_⟩
  have h : 5*(a:ℚ)*b*k = p+a+b := by exact_mod_cast e
  push_cast
  field_simp
  linarith

private theorem dual {p a b k : ℕ} (hp : 0 < p) (ha : 0 < a) (hb : 0 < b)
    (hk : 0 < k) (e : 5*a*b*k = p*a+1+b) : HasSierpinskiDecomposition p := by
  refine ⟨p*a*b*k,b*k,p*a*k,by apply Nat.succ_le_of_lt; positivity,by apply Nat.succ_le_of_lt; positivity,by apply Nat.succ_le_of_lt; positivity,?_⟩
  have h : 5*(a:ℚ)*b*k = p*a+1+b := by exact_mod_cast e
  push_cast
  field_simp
  linarith

private theorem avoids {q n : ℕ} (hq : q.Prime) (hn : n.Prime) (hl : q < n) :
    ¬ q ∣ n := fun h => hl.ne ((Nat.prime_dvd_prime_iff_eq hq hn).mp h)

private theorem lift_avoid {q n d : ℕ} (hc : q.Coprime d) (e : d*(n/d) = n)
    (h : ¬ q ∣ n/d) : ¬ q ∣ n := by
  intro hn
  exact h (hc.dvd_of_dvd_mul_left (e.symm ▸ hn : q ∣ d*(n/d)))

theorem main : H1 → H2 → OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro A B p hp hm hl h4 h5 hsq h1 h6 h9 hc h14 ht
  have h11 : p%11 = 1 ∨ p%11 = 3 ∨ p%11 = 4 ∨ p%11 = 5 ∨ p%11 = 9 ∨ p%11 = 10 := by
    have q : Nat.Prime 11 := by decide
    have a := avoids q hp (by omega)
    have b := avoids q h4 (by omega)
    have c := avoids q h6 (by omega)
    have d := avoids q ht (by omega)
    have f : ¬ 11 ∣ (p+9)/10 := fun h => (by decide : 11%9 ≠ 1) (h9 11 h)
    have n4 := lift_avoid (n := p+4) (by decide : Nat.Coprime 11 5) (by omega) b
    have n5 := lift_avoid (n := p+5) (by decide : Nat.Coprime 11 6) (by omega) c
    have n14 := lift_avoid (n := p+14) (by decide : Nat.Coprime 11 15) (by omega) d
    have n9 := lift_avoid (n := p+9) (by decide : Nat.Coprime 11 10) (by omega) f
    have nz : p%11 ≠ 0 := fun h => a (Nat.dvd_of_mod_eq_zero h)
    have z4 : p%11 ≠ 7 := fun h => n4 (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod,h]))
    have z5 : p%11 ≠ 6 := fun h => n5 (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod,h]))
    have z14 : p%11 ≠ 8 := fun h => n14 (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod,h]))
    have z9 : p%11 ≠ 2 := fun h => n9 (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod,h]))
    omega
  have q : Nat.Prime 13 := by decide
  have a := avoids q hp (by omega)
  have b := avoids q h4 (by omega)
  have c := avoids q h6 (by omega)
  have d := avoids q ht (by omega)
  have f : ¬ 13 ∣ (p+9)/10 := fun h => (by decide : 13%9 ≠ 1) (h9 13 h)
  have n4 := lift_avoid (n := p+4) (by decide : Nat.Coprime 13 5) (by omega) b
  have n5 := lift_avoid (n := p+5) (by decide : Nat.Coprime 13 6) (by omega) c
  have n14 := lift_avoid (n := p+14) (by decide : Nat.Coprime 13 15) (by omega) d
  have n9 := lift_avoid (n := p+9) (by decide : Nat.Coprime 13 10) (by omega) f
  have nz : p%13 ≠ 0 := fun h => a (Nat.dvd_of_mod_eq_zero h)
  have z4 : p%13 ≠ 9 := fun h => n4 (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod,h]))
  have z5 : p%13 ≠ 8 := fun h => n5 (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod,h]))
  have z14 : p%13 ≠ 12 := fun h => n14 (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod,h]))
  have z9 : p%13 ≠ 4 := fun h => n9 (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod,h]))
  by_cases r5 : p%13 = 5
  · have e : 39*((p+8)/39) = p+8 := by omega
    apply direct (a := 8) (b := (p+8)/39) (k := 1) hp.pos (by decide) (by omega) (by decide)
    omega
  by_cases r6 : p%13 = 6
  · have e : 39*((2*p+1)/39) = 2*p+1 := by omega
    apply dual (a := 2) (b := (2*p+1)/39) (k := 4) hp.pos (by decide) (by omega) (by decide)
    omega
  by_cases r11 : p%13 = 11
  · have e : 39*((p+2)/39) = p+2 := by omega
    apply direct (a := 2) (b := (p+2)/39) (k := 4) hp.pos (by decide) (by omega) (by decide)
    omega
  by_cases r1 : p%13 = 1
  · exact A p hp (by omega) h11 hl h4 h5 hsq h1 h6 h9 hc h14 ht
  exact B p hp hm (by omega) h11 hl h4 h5 hsq h1 h6 h9 hc h14 ht

end Proof
end OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H1_R1_H1_R1_H2_R1_H1_R1
