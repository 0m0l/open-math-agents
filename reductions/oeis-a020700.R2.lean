import OMAStatements.S_oeis_a020700
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Ring

namespace OMA.R_oeis_a020700_R2

/-- Two linear primes and two quadratic values with equal prime-factor deficits. -/
def H1 : Prop :=
  {t : ℕ |
    let r := 24*t^2 + 44*t + 21
    let s := 24*t^2 + 42*t + 19
    (4*t+3).Prime ∧ (6*t+5).Prime ∧
      r + s.primeFactorsList.sum = s + r.primeFactorsList.sum}.Infinite

/-- Prime-factor sum of `3*a*r` for a prime `a` and a positive `r`. -/
def H2 : Prop :=
  ∀ {a r : ℕ}, a.Prime → 0 < r →
    (3*a*r).primeFactorsList.sum = 3 + a + r.primeFactorsList.sum

lemma sopfr_two_mul {b s : ℕ} (hb : b.Prime) (hs : 0 < s) :
    (2*b*s).primeFactorsList.sum = 2 + b + s.primeFactorsList.sum := by
  have hprod : ([2, b] ++ s.primeFactorsList).prod = 2*b*s := by
    rw [List.prod_append]
    simp [Nat.prod_primeFactorsList (by omega : s ≠ 0), mul_assoc]
  have hmem : ∀ p ∈ ([2, b] ++ s.primeFactorsList), p.Prime := by
    intro p hp
    simp at hp
    rcases hp with hp | hp | hp
    · subst p
      norm_num
    · subst p
      exact hb
    · exact hp.1
  have hperm := Nat.primeFactorsList_unique hprod hmem
  have hsum := hperm.sum_eq.symm
  simpa [add_assoc] using hsum

lemma transfer {a b r s : ℕ} (ha : a.Prime) (hb : b.Prime) (hr : 0 < r) (hs : 0 < s)
    (h2 : H2) (hab : a + r = b + s)
    (hdef : r + s.primeFactorsList.sum = s + r.primeFactorsList.sum) :
    (3*a*r).primeFactorsList.sum = (2*b*s).primeFactorsList.sum + 1 := by
  have h3 := h2 ha hr
  have h2' := sopfr_two_mul hb hs
  rw [h3, h2']
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a020700.main := by
  intro h₁ h₂
  let candidate (t : ℕ) := 3*(4*t+3)*(24*t^2+44*t+21)
  have hmono : StrictMono candidate := by
    intro a b hab
    have hlinear : 3*(4*a+3) < 3*(4*b+3) := by omega
    have hsquare : a^2 ≤ b^2 := Nat.pow_le_pow_left hab.le _
    have hquad : 24*a^2+44*a+21 ≤ 24*b^2+44*b+21 := by omega
    exact Nat.mul_lt_mul_of_lt_of_le hlinear hquad (by omega)
  exact (h₁.image hmono.injective.injOn).mono (by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨hp,hq,hdef⟩ := ht
    have hprod : candidate t+1 = 2*(6*t+5)*(24*t^2+42*t+19) := by
      dsimp [candidate]
      ring
    have hsum := transfer hp hq (by omega) (by omega) h₂ (by ring) hdef
    change 1 ≤ candidate t ∧
      OMA.S_oeis_a020700.a075254 (candidate t) =
        OMA.S_oeis_a020700.a075254 (candidate t+1)
    refine ⟨?_, ?_⟩
    · dsimp [candidate]
      exact Nat.mul_pos (by omega) (by omega)
    unfold OMA.S_oeis_a020700.a075254
    rw [← hprod] at hsum
    change (candidate t).primeFactorsList.sum = (candidate t+1).primeFactorsList.sum+1 at hsum
    omega)

end OMA.R_oeis_a020700_R2
