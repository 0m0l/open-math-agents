import OMAReductions.R_mo_481127_R1_H1_R1

-- Reduction mo-481127.R1.H1.R1.H2.R1 of step mo-481127.R1.H1.R1.H2
-- Credit: @mattdax

/-!
# Common divisor `s > 1`: split by the parity of `s`

With `d = s*u`, `k = s^2*v` the hypotheses make `x = w+15d`, `y = w-10d`, `z = w-150k`
a primitive solution of `2x^5 + 3y^5 = 5z^5` (see the sibling `R1.H1.R1.H1`, which proves
the class-group descent for every primitive solution).

* `s` odd: `u` is odd (its prime factors are 1 mod 5), so `x` is even and `y` is odd.
  The residue-31 and 2-adic tests of the descent then close the case.
* `s` even: `w` is odd and `x`, `y`, `z` are all odd, 2-adically close to the genuine
  solution `(1,1,1)`, so the local tests of the descent cannot decide it.
-/

namespace OMA.R_mo_481127_R1_H1_R1_H2_R1

/-- Common divisor `s > 1` odd. -/
def H1 : Prop := ∀ s u v w : ℤ, Odd s → 1 < s → v ≠ 0 → 40000 < |s*u| →
    10*s*|v| < |u| → ¬ 5 ∣ w → IsCoprime s w → IsCoprime u (s*v) →
    (∀ p : ℕ, p.Prime → (p:ℤ) ∣ u → p%5 = 1) →
    w ∣ 325*u^5 + 101250000*s^5*v^5 →
    u^2*(2*w^3+10*(s*u)*w^2+175*(s*u)^2*w+325*(s*u)^3) +
      v*(w^4-300*(s^2*v)*w^3+45000*(s^2*v)^2*w^2-3375000*(s^2*v)^3*w+
        101250000*(s^2*v)^4) ≠ 0

/-- Common divisor `s > 1` even. -/
def H2 : Prop := ∀ s u v w : ℤ, Even s → 1 < s → v ≠ 0 → 40000 < |s*u| →
    10*s*|v| < |u| → ¬ 5 ∣ w → IsCoprime s w → IsCoprime u (s*v) →
    (∀ p : ℕ, p.Prime → (p:ℤ) ∣ u → p%5 = 1) →
    w ∣ 325*u^5 + 101250000*s^5*v^5 →
    u^2*(2*w^3+10*(s*u)*w^2+175*(s*u)^2*w+325*(s*u)^3) +
      v*(w^4-300*(s^2*v)*w^3+45000*(s^2*v)^2*w^2-3375000*(s^2*v)^3*w+
        101250000*(s^2*v)^4) ≠ 0

theorem main : H1 → H2 → OMA.R_mo_481127_R1_H1_R1.H2 := by
  intro h1 h2 s u v w hs hv h4 h10 h5 hsw huv hp hw
  rcases Int.even_or_odd s with he | ho
  · exact h2 s u v w he hs hv h4 h10 h5 hsw huv hp hw
  · exact h1 s u v w ho hs hv h4 h10 h5 hsw huv hp hw

end OMA.R_mo_481127_R1_H1_R1_H2_R1
