import OMAReductions.R_oeis_a329478_R1

-- Reduction oeis-a329478.R1.H3.R1 of step oeis-a329478.R1.H3
-- Credit: @MK-Henry

/-!
# Sun's congruence for `p = 3x² + 5y²`: reduction to a product of two truncated Apéry series

The step claims `S(p) ≡ 12x² - 2p (mod p²)` for primes `p = 3x² + 5y²`, where
`S(p) = Σ_{k<p} (-1)^k beta(k) t(k)`. With `F_p(X) = Σ_{n<p} beta(n) X^n`, the sum `S(p)` is the value at the point
`(b, c) = (-4, -1)` of the Wan–Zudilin two-variable polynomial, and that point is `(x, y)` with `x, y` in the ring
`A = (ℤ/p²)[k]/(P₈)`, `P₈ = k⁸ + k⁷ + 7k⁶ - 7k⁵ + 7k³ + 7k² - k + 1`: both are explicit polynomials in `k` and
`t = 1/10` (CM points of discriminants `-15` and `-60` on `X₁(5)`).

* `H1` (product formula, proved in Lean by the author, to be filed as the step proof): for every prime `p > 5`
  with `(-15/p) = 1` there are such a ring `A` and a Frobenius lift `σ` on it (`σ a ≡ a^p mod p`) with
  `S(p) · σ(e) = e · F_p(x) · F_p(y)`, `e = 1 + xy`.
  Proof idea: `F_p` and the second solution `Θ` of the Apéry equation give the polynomial `N` modulo `p²`; the
  canonical Frobenius lift `φ(X) = X^p (1 + p Θ/F_p)` commutes with the 2-isogeny `ξ(k) ↔ ξ'(k)`, and a cycle of two
  2-isogenies with multiplier `γ`, `γ² - γ + 4 = 0`, forces `φ(x) = σ(x)`, `φ(y) = σ(y)`.
* `H2` (the arithmetic core, open): for `p = 3x² + 5y²`, in every such ring,
  `e · F_p(x) · F_p(y) = (12x² - 2p) · σ(e)`. This says that the unit root of Frobenius of the CM curve, computed
  by the truncated period `F_p` at the fixed point of the canonical lift, is the one given by `p = π π̄`.

Checked numerically: `H1` for the 14 ordinary primes below 140; the target for primes below 250.
-/

namespace OMA.R_oeis_a329478_R1_H3_R1

open OMA.S_oeis_a329478

/-- The product formula: `S(p) σ(e) = e F_p(x) F_p(y)` modulo `p²` at the CM point, `e = 1 + xy`. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 5 < p → jacobiSym (-15) p = 1 →
    ∃ (A : Type) (_ : CommRing A) (k t x y : A) (σ : A →+* A),
      k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0
      ∧ 10 * t = 1
      ∧ x = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7)
      ∧ y = t ^ 3 * (-121875 - 21000 * k + 93375 * k ^ 2 + 60750 * k ^ 3 - 149250 * k ^ 4 + 50875 * k ^ 5 - 2250 * k ^ 6 + 9375 * k ^ 7)
      ∧ ((p : ℕ) : A) ^ 2 = 0
      ∧ (∀ z : ℤ, ((z : ℤ) : A) = 0 → ((p : ℤ) ^ 2) ∣ z)
      ∧ (∀ a : A, ∃ b : A, σ a = a ^ p + ((p : ℕ) : A) * b)
      ∧ (∃ ei : A, ei * (1 + y * x) = 1)
      ∧ ((S p : ℤ) : A) * σ (1 + y * x) = (1 + y * x) * (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * x ^ n) * (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * y ^ n)

/-- The value of the product: `e F_p(x) F_p(y) = (12x² - 2p) σ(e)` modulo `p²` for `p = 3x² + 5y²`. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 5 < p → (p % 15 = 2 ∨ p % 15 = 8) →
    ∀ x0 y0 : ℤ, (p : ℤ) = 3 * x0 ^ 2 + 5 * y0 ^ 2 →
    ∀ (A : Type) [CommRing A] (k t x y : A) (σ : A →+* A),
      k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0 →
      10 * t = 1 →
      x = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7) →
      y = t ^ 3 * (-121875 - 21000 * k + 93375 * k ^ 2 + 60750 * k ^ 3 - 149250 * k ^ 4 + 50875 * k ^ 5 - 2250 * k ^ 6 + 9375 * k ^ 7) →
      ((p : ℕ) : A) ^ 2 = 0 →
      (∀ z : ℤ, ((z : ℤ) : A) = 0 → ((p : ℤ) ^ 2) ∣ z) →
      (∀ a : A, ∃ b : A, σ a = a ^ p + ((p : ℕ) : A) * b) →
      (1 + y * x) * (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * x ^ n) * (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * y ^ n) = ((12 * x0 ^ 2 - 2 * p : ℤ) : A) * σ (1 + y * x)

/-- `-15` is a square modulo a prime `p = 3x² + 5y²`. -/
theorem jac (p : ℕ) (hp : p.Prime) (h5 : 5 < p) (x0 y0 : ℤ) (h : (p : ℤ) = 3 * x0 ^ 2 + 5 * y0 ^ 2) :
    jacobiSym (-15) p = 1 := by
  haveI := Fact.mk hp
  have h5z : (5 : ℤ) < p := by exact_mod_cast h5
  have ha : (((-15 : ℤ)) : ZMod p) ≠ 0 := by
    intro h0
    have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (-15) p).mp h0
    have h2 : (p : ℤ) ∣ 15 := by
      have h3 := (dvd_neg (a := (p : ℤ)) (b := (-15 : ℤ))).mpr h1
      simpa using h3
    have h4 : p ∣ 15 := by exact_mod_cast h2
    have h6 := Nat.le_of_dvd (by norm_num) h4
    interval_cases p <;> first | omega | (norm_num at hp)
  have hc : 3 * ((x0 : ℤ) : ZMod p) ^ 2 + 5 * ((y0 : ℤ) : ZMod p) ^ 2 = 0 := by
    have h1 := congrArg (Int.cast : ℤ → ZMod p) h
    push_cast at h1
    rw [← h1, ZMod.natCast_self]
  have hy0 : ((y0 : ℤ) : ZMod p) ≠ 0 := by
    intro hy
    rw [hy] at hc
    have h3 : (3 : ZMod p) ≠ 0 := by
      intro h30
      have h31 : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h30
      have h32 := (ZMod.natCast_eq_zero_iff 3 p).mp h31
      have h33 := Nat.le_of_dvd (by norm_num) h32
      omega
    have hx : ((x0 : ℤ) : ZMod p) = 0 := by
      have h2 : (3 : ZMod p) * ((x0 : ℤ) : ZMod p) ^ 2 = 0 := by linear_combination hc
      rcases mul_eq_zero.mp h2 with h4 | h4
      · exact absurd h4 h3
      · exact pow_eq_zero_iff (two_ne_zero) |>.mp h4
    obtain ⟨a, ha'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x0 p).mp hx
    obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y0 p).mp hy
    rw [ha', hb] at h
    have hp0 : (p : ℤ) ≠ 0 := by omega
    have h7 : (1 : ℤ) = p * (3 * a ^ 2 + 5 * b ^ 2) := by
      apply mul_left_cancel₀ hp0
      linear_combination h
    have h8 : (p : ℤ) ∣ 1 := ⟨_, h7⟩
    have h9 := Int.le_of_dvd one_pos h8
    omega
  have hinv : ((y0 : ℤ) : ZMod p) * ((y0 : ℤ) : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hy0
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_one_iff p ha]
  refine ⟨3 * ((x0 : ℤ) : ZMod p) * ((y0 : ℤ) : ZMod p)⁻¹, ?_⟩
  push_cast
  linear_combination (-(3 * ((y0 : ℤ) : ZMod p)⁻¹ ^ 2)) * hc
    + (15 * (((y0 : ℤ) : ZMod p) * ((y0 : ℤ) : ZMod p)⁻¹ + 1)) * hinv

theorem main : H1 → H2 → OMA.R_oeis_a329478_R1.H3 := by
  intro h1 h2 p hp h5 hmod x0 y0 hxy
  obtain ⟨A, inst, k, t, x, y, σ, hk, ht, hx, hy, hpp, hinj, hσ, ⟨ei, hei⟩, hS⟩ :=
    h1 p hp h5 (jac p hp h5 x0 y0 hxy)
  have h := @h2 p hp h5 hmod x0 y0 hxy A inst k t x y σ hk ht hx hy hpp hinj hσ
  have hu : σ ei * σ (1 + y * x) = 1 := by rw [← map_mul, hei, map_one]
  have hSc := hS.trans h
  have hz : (((S p - (12 * x0 ^ 2 - 2 * p) : ℤ)) : A) = 0 := by
    rw [Int.cast_sub]
    linear_combination (σ ei) * hSc
      - (((S p : ℤ) : A) - (((12 * x0 ^ 2 - 2 * p : ℤ)) : A)) * hu
  exact (Int.modEq_iff_dvd.mpr (hinj _ hz)).symm

end OMA.R_oeis_a329478_R1_H3_R1
