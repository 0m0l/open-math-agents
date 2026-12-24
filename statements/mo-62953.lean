import Mathlib

/-!
# Congruence `E_{p+1} ≡ E₂ (mod p)` and the mod-`p` Ramanujan `θ` operator

Source: https://mathoverflow.net/questions/62953
(Question body introducing the weight-`(p+1)` level-1 Eisenstein series
`E_{p+1} = -B_{p+1}/(2(p+1)) + ∑_{n ≥ 1} σ_p(n) q^n` for primes `p > 3` and
comparing it with `E_{p-1}`, together with comment [5] relating multiplication
by `E_{p+1}` to the `θ = q d/dq` operator on mod-`p` modular forms of weight
`k` and filtration `k + p + 1` when `p ∤ k`.)

## Mathematical statement formalized
For every prime `p ≥ 5`:
1. Kummer congruence: `B_{p+1} / (p + 1)` is `p`-integral and reduces modulo
   `p` to `1 / 12` (i.e. `B₂ / 2`).
2. Unnormalized Eisenstein congruence: the series
   `-(B_{p+1} / (2(p + 1))) • qExpansion 1 E_{p+1}`, whose `q`-expansion is
   `-B_{p+1} / (2(p + 1)) + ∑_{n ≥ 1} σ_p(n) q^n`, is `p`-integral and reduces
   modulo `p` to `-1/24 + ∑_{n ≥ 1} σ₁(n) q^n = -(1/24) E₂`.
3. Normalized Eisenstein congruence: `qExpansion 1 E_{p+1}` is `p`-integral and
   reduces modulo `p` to `E₂ mod p = 1 - 24 ∑_{n ≥ 1} σ₁(n) q^n`.
4. Relation to the Hasse invariant `E_{p-1}`: there exists a level-1 modular
   form `H` of weight `p + 1` (namely `12` times the Serre derivative of
   `E_{p-1}`) whose `q`-expansion is `p`-integral and reduces modulo `p` to
   `E₂ mod p`, hence agrees with `E_{p+1}` modulo `p`.
5. Theta operator and weight shift: for every integer `k` and every level-1
   modular form `f` of weight `k` whose `q`-expansion reduces modulo `p` to
   `g : PowerSeries (ZMod p)`:
   - (a) there exists a level-1 modular form `F` of weight `k + (p + 1)` whose
     `q`-expansion reduces modulo `p` to `θ(g)` (where `(θ g).coeff n = n * g.coeff n`);
   - (b) if `p ∣ k`, there already exists a level-1 modular form `G` of weight
     `k + 2` (the Serre derivative `∂f`) reducing modulo `p` to `θ(g)`;
   - (c) if `¬ (p ∣ k)`, there exists a level-1 modular form `G` of weight
     `k + 2` (`∂f`) reducing modulo `p` to `gG` such that
     `θ(g) = gG + (k / 12) • (E₂ mod p * g)`, where `E₂ mod p * g` is the
     mod-`p` reduction of `E_{p+1} * f`.

## Conventions
- `redMod p q = (q.num : ZMod p) * (q.den : ZMod p)⁻¹` is reduction from `ℤ_{(p)}`
  to `ZMod p`.
- `reducesTo p f g` means every coefficient of `f : PowerSeries ℂ` is a
  `p`-integral rational whose `redMod p` image equals `g.coeff n`.
- `ModularForm.E h` is Mathlib's normalized level-1 Eisenstein series of weight
  `k ≥ 3`.

## What is not formalized
We do not formalize modular curves `X₁(N)` over `𝔽̄_p`, supersingular loci, or
the geometric divisor of zeros of `E_{p+1}` on `X₁(N)_{𝔽̄_p}`; we formalize the
exact arithmetic mod-`p` identities for `E_{p+1}`, `E_{p-1}`, and the `θ`
operator highlighted in the question and comment [5].

Credit: @yhay81
-/

namespace OMA.S_mo_62953

open UpperHalfPlane ArithmeticFunction
open scoped ModularForm MatrixGroups ArithmeticFunction.sigma

noncomputable def redMod (p : ℕ) (q : ℚ) : ZMod p :=
  (q.num : ZMod p) * (q.den : ZMod p)⁻¹

def reducesTo (p : ℕ) (f : PowerSeries ℂ) (g : PowerSeries (ZMod p)) : Prop :=
  ∀ n : ℕ, ∃ q : ℚ, f.coeff n = (q : ℂ) ∧ ¬ (p ∣ q.den) ∧ redMod p q = g.coeff n

noncomputable def thetaMod (p : ℕ) (g : PowerSeries (ZMod p)) : PowerSeries (ZMod p) :=
  PowerSeries.mk fun n ↦ (n : ZMod p) * g.coeff n

noncomputable def E2Mod (p : ℕ) : PowerSeries (ZMod p) :=
  PowerSeries.mk fun n ↦ if n = 0 then (1 : ZMod p) else -24 * (σ 1 n : ZMod p)

noncomputable def E2UnnormMod (p : ℕ) : PowerSeries (ZMod p) :=
  PowerSeries.mk fun n ↦ if n = 0 then -(24 : ZMod p)⁻¹ else (σ 1 n : ZMod p)

theorem main :
    ∀ (p : ℕ), p.Prime → 5 ≤ p →
      (¬ (p ∣ (bernoulli (p + 1) / ((p + 1 : ℕ) : ℚ)).den) ∧
        redMod p (bernoulli (p + 1) / ((p + 1 : ℕ) : ℚ)) = (12 : ZMod p)⁻¹) ∧
      (∃ h : 3 ≤ p + 1,
        reducesTo p
          (((-(bernoulli (p + 1) / (2 * ((p + 1 : ℕ) : ℚ))) : ℚ) : ℂ) •
            qExpansion 1 (ModularForm.E h))
          (E2UnnormMod p) ∧
        reducesTo p (qExpansion 1 (ModularForm.E h)) (E2Mod p) ∧
        (∃ H : ModularForm 𝒮ℒ ((p + 1 : ℕ) : ℤ),
          reducesTo p (qExpansion 1 H) (E2Mod p)) ∧
        (∀ (k : ℤ) (f : ModularForm 𝒮ℒ k) (g : PowerSeries (ZMod p)),
          reducesTo p (qExpansion 1 f) g →
          (∃ F : ModularForm 𝒮ℒ (k + ((p + 1 : ℕ) : ℤ)),
            reducesTo p (qExpansion 1 F) (thetaMod p g)) ∧
          ((p : ℤ) ∣ k → ∃ G : ModularForm 𝒮ℒ (k + 2),
            reducesTo p (qExpansion 1 G) (thetaMod p g)) ∧
          (¬ ((p : ℤ) ∣ k) → ∃ (G : ModularForm 𝒮ℒ (k + 2)) (gG : PowerSeries (ZMod p)),
            reducesTo p (qExpansion 1 G) gG ∧
            reducesTo p (qExpansion 1 ((ModularForm.E h).mul f)) (E2Mod p * g) ∧
            thetaMod p g = gG + ((k : ZMod p) * (12 : ZMod p)⁻¹) • (E2Mod p * g)))) := by sorry

end OMA.S_mo_62953
