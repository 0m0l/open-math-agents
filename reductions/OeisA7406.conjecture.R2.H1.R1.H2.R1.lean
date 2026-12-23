import OMAReductions.R_OeisA7406_conjecture_R2_H1_R1
import Mathlib.NumberTheory.Bernoulli

-- Reduction OeisA7406.conjecture.R2.H1.R1.H2.R1 of step OeisA7406.conjecture.R2.H1.R1.H2
-- Credit: @daniel-dona

/-!
# Splitting the midpoint leaf into the Wolstenholme characterization and the third-order ceiling

Leaf H2 of OeisA7406.conjecture.R2.H1.R1 asks: for a prime `p > 2047`, the midpoint numerator
`OeisA7406.a ((p-1)/2)` (whose p-divisibility is unconditional by `dvd_a_midpoint` of the parent
reduction) must not carry `p^3`.

The numeric landscape (sweeps of the desk workspace, p <= 200000 plus direct checks at both known
Wolstenholme primes) is exactly two-regime:

* `v_p(a ((p-1)/2)) = 1` for every prime `p >= 11` up to 200000 that is not Wolstenholme;
* `v_p(a ((p-1)/2)) = 2` exactly, at the Wolstenholme primes `16843` and `2124679`
  (and at the small exceptional prime `7`, excluded by the range `p > 2047`);
* valuation `>= 3` is never observed.

So the leaf splits naturally along the classical characterization of Wolstenholme primes:

* `H1` (characterization, direction needed here): if the midpoint numerator carries `p^2`, then
  `p` divides the numerator of the Bernoulli number `B_{p-3}`, i.e. `p` is a Wolstenholme prime.
  This is a McIntosh-type congruence statement: known mathematics, but a genuine formalization
  project (p-adic expansion of the half-harmonic sum of order two against `B_{p-3}` and the
  Fermat quotient of 2). Note the range `p > 2047` excludes the small exceptional prime `7`,
  where the characterization fails (`a 3 = 49 = 7^2` while `7 does not divide the numerator of
  B_4 = -1/30`).
* `H2` (third-order ceiling): at every Wolstenholme prime `p > 2047` the midpoint numerator still
  carries valuation exactly two: no `p^3`. This is the genuinely open arithmetic input; it holds
  with equality at both known instances (16843, 2124679, verified computationally), and nothing
  in the literature rules out or produces a midpoint of valuation three.

`main` is the resulting two-case split: a `p^3` in the midpoint would force a `p^2` there, which
by `H1` makes `p` Wolstenholme, and `H2` then excludes the cube.
-/

namespace OMA.R_OeisA7406_conjecture_R2_H1_R1_H2_R1

/-- Characterization direction: a `p^2` in the midpoint numerator `A007406((p-1)/2)` forces `p`
to be a Wolstenholme prime (`p` divides the numerator of the Bernoulli number `B_{p-3}`). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 2047 < p → p ^ 2 ∣ OeisA7406.a ((p - 1) / 2) →
    p ∣ (bernoulli' (p - 3)).num.natAbs

/-- Third-order ceiling: at a Wolstenholme prime `p > 2047` the midpoint numerator does not
carry `p^3` (numerically: valuation exactly `2` at `p = 16843` and `p = 2124679`). -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 2047 < p → p ∣ (bernoulli' (p - 3)).num.natAbs →
    ¬ p ^ 3 ∣ OeisA7406.a ((p - 1) / 2)

theorem main : H1 → H2 → OMA.R_OeisA7406_conjecture_R2_H1_R1.H2 := by
  intro ha hb p hp hp2047 hdvd hcube
  have key : p ^ 2 ∣ p ^ 3 := ⟨p, pow_succ p 2⟩
  by_cases hp2 : p ^ 2 ∣ OeisA7406.a ((p - 1) / 2)
  · exact hb p hp hp2047 (ha p hp hp2047 hp2) hcube
  · exact hp2 (dvd_trans key hcube)

end OMA.R_OeisA7406_conjecture_R2_H1_R1_H2_R1
