import Mathlib

/-!
# Negative Pell equations and half of Littlewood's bound for L(1, chi_d)

Source: https://mathoverflow.net/questions/434445
Credit: @kent234535

Setup of the source. For a squarefree integer `d > 1`, let `K = Q(sqrt(d))` with fundamental
discriminant `Delta = d` if `d ≡ 1 (mod 4)` and `4 * d` otherwise, and let `chi_d` be the
associated Kronecker character of level `Delta`. Littlewood's GRH bound on `L(1, chi_d)` is
`(2 + o(1)) * exp(gamma) * log(log(Delta))`. The question asks whether there exists `d > 1`
for which the negative Pell equation `x^2 - d * y^2 = -1` is solvable in integers while
`L(1, chi_d)` still exceeds half of Littlewood's bound, `exp(gamma) * log(log(Delta))`.

Formalization notes.
* `fundDisc d` gives the discriminant of `Q(sqrt(d))` (`d` when `d ≡ 1 mod 4`, `4 * d` otherwise).
* `kroneckerChar d` constructs the quadratic Dirichlet character modulo `fundDisc d` as the
  product of Legendre symbols at odd prime divisors of `d` and the appropriate 2-primary
  character (`1`, `ZMod.χ₄`, `ZMod.χ₈`, or `ZMod.χ₈ * ZMod.χ₄`).
* `DirichletCharacter.LFunction (kroneckerChar d) 1` is the value `L(1, chi_d)`.
-/

namespace OMA.S_mo_434445

/-- The discriminant of `Q(sqrt(d))` for squarefree `d > 1` (with `1` fallback at `0`). -/
def fundDisc (d : ℕ) : ℕ :=
  if d = 0 then 1 else if d % 4 = 1 then d else 4 * d

instance instNeZeroFundDisc (d : ℕ) : NeZero (fundDisc d) :=
  ⟨by unfold fundDisc; split_ifs <;> omega⟩

/-- The quadratic character modulo `N` induced by an odd prime divisor `p ∣ N` (trivial at `p = 2`). -/
noncomputable def oddPrimeChar (p N : ℕ) (hp : p.Prime) (hdvd : p ∣ N) :
    DirichletCharacter ℤ N :=
  if p = 2 then 1
  else
    haveI : Fact p.Prime := ⟨hp⟩
    DirichletCharacter.changeLevel hdvd (quadraticChar (ZMod p))

/-- The integer-valued Kronecker character modulo `fundDisc d` for squarefree `d > 1`. -/
noncomputable def kroneckerInt (d : ℕ) : DirichletCharacter ℤ (fundDisc d) :=
  let oddPart : DirichletCharacter ℤ (fundDisc d) :=
    ∏ p ∈ d.primeFactors.attach,
      oddPrimeChar p.1 (fundDisc d) (Nat.prime_of_mem_primeFactors p.2)
        (by
          have hpd : p.1 ∣ d := Nat.dvd_of_mem_primeFactors p.2
          have hd0 : d ≠ 0 := by
            intro h
            have hp2 := p.2
            simp [h] at hp2
          unfold fundDisc
          split_ifs
          · contradiction
          · exact hpd
          · exact dvd_mul_of_dvd_right hpd 4)
  let twoPart : DirichletCharacter ℤ (fundDisc d) :=
    if hd0 : d = 0 then 1
    else if hd1 : d % 4 = 1 then 1
    else if hd3 : d % 4 = 3 then
      DirichletCharacter.changeLevel (by unfold fundDisc; simp [hd0, hd1]) ZMod.χ₄
    else if hd2 : d % 4 = 2 then
      let h8 : 8 ∣ fundDisc d := by
        unfold fundDisc
        simp only [hd0, ↓reduceIte, hd1]
        exact ⟨2 * (d / 4) + 1, by omega⟩
      let h4 : 4 ∣ fundDisc d := dvd_trans (by decide : 4 ∣ 8) h8
      if (d / 2) % 4 = 1 then
        DirichletCharacter.changeLevel h8 ZMod.χ₈
      else
        DirichletCharacter.changeLevel h8 ZMod.χ₈ * DirichletCharacter.changeLevel h4 ZMod.χ₄
    else 1
  oddPart * twoPart

/-- The complex-valued Kronecker Dirichlet character of `Q(sqrt(d))`. -/
noncomputable def kroneckerChar (d : ℕ) : DirichletCharacter ℂ (fundDisc d) :=
  (kroneckerInt d).ringHomComp (Int.castRingHom ℂ)

/-- There exists a squarefree `d > 1` for which the negative Pell equation `x^2 - d * y^2 = -1`
is solvable in integers and `L(1, chi_d) > exp(gamma) * log(log(fundDisc d))`. -/
theorem main :
    ∃ d : ℕ, 1 < d ∧ Squarefree d ∧
      (∃ x y : ℤ, x ^ 2 - (d : ℤ) * y ^ 2 = -1) ∧
      Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (fundDisc d : ℝ)) <
        ((kroneckerChar d).LFunction 1).re := by
  sorry

end OMA.S_mo_434445
