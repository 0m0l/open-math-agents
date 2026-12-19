import Mathlib

/-!
# Measure Theoretic view of Hardy Littlewood Circle Method

Source: https://mathoverflow.net/questions/86833
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:
* The source asks whether the Hardy-Littlewood circle method can be viewed as the Fourier
  transform with respect to Lebesgue measure on `[0,1)` for a generating function defined via
  additive characters, approximated by a product of discrete measures, and whether the choice
  of discrete measures depends on the geometry of the problem. The suggestion quoted there is
  from Vaughan-Wooley, Waring's Problem: A Survey (2002), Section 17: one begins with the
  Fourier transform with respect to Lebesgue measure on `[0,1)` for an appropriate generating
  function in additive characters, and approximates it by a product of discrete measures; when
  few variables are involved the geometry genuinely intrudes, and a measure more closely related
  to the underlying geometry might be more useful.
* The statement below is that measure-theoretic view made precise for Waring's problem, the
  survey's context: with `e(t) = exp(2 pi i t)` the additive character, the generating function
  `f(alpha) = sum_{1 <= x <= P} e(alpha x^k)`, the number of representations `R(n)` of `n` as a
  sum of `s` positive `k`-th powers not exceeding `P^k` is the `n`-th Fourier coefficient
  `(int_0^1 f(alpha)^s e(-alpha n) dalpha)`, by orthogonality of additive characters against
  Lebesgue measure (part one). On major arcs `alpha = a/q + beta` with `(a,q) = 1`, the
  generating function factors approximately as a product of a discrete arithmetic factor
  `q^{-1} S(q,a)`, where `S(q,a) = sum_{r mod q} e(a r^k / q)` is the Fourier transform of the
  counting measure on `Z/q`, and the continuous archimedean factor
  `v(beta) = int_0^P e(beta gamma^k) dgamma` (part two). The choice of discrete measures
  therefore does depend on the geometry: it is determined by the polynomial `x^k` through its
  complete exponential sums modulo `q` (and their prime-power local densities, the singular
  series), as the survey remark and the source second question suggest.
* This is a statement-only formalization: the body of `main` stays `sorry` by design.
  The orthogonality identity in part one is the elementary Fourier-coefficient computation;
  part two is the usual major-arc approximation, whose proof in the generality stated
  (uniformly over arcs with `q` bounded in terms of the data) is analytic number theory
  (partial summation against complete exponential sums) not available in Mathlib.
-/

namespace OMA.S_mo_86833

open MeasureTheory intervalIntegral

/-- The additive character `e(t) = exp(2 pi i t)`. -/
noncomputable def addChar (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

/-- The Waring generating function `f(alpha) = sum_{1 <= x <= P} e(alpha x^k)`. -/
noncomputable def genFun (P k : ℕ) (α : ℝ) : ℂ :=
  ∑ x ∈ Finset.Icc 1 P, addChar (α * (x : ℝ) ^ k)

/-- The complete exponential sum `S(q,a) = sum_{r mod q} e(a r^k / q)`: the discrete
arithmetic factor on the major arc at `a/q`. -/
noncomputable def arithFactor (k q : ℕ) (a : ℤ) : ℂ :=
  ∑ r ∈ Finset.range q, addChar ((a : ℝ) * (r : ℝ) ^ k / q)

/-- The archimedean factor `v(beta) = int_0^P e(beta gamma^k) dgamma`. -/
noncomputable def archFactor (P k : ℕ) (β : ℝ) : ℂ :=
  ∫ γ in (0 : ℝ)..P, addChar (β * γ ^ k)

/-- The number `R(n)` of representations of `n` as a sum of `s` positive `k`-th powers
with bases at most `P`. -/
noncomputable def reprCount (s k P n : ℕ) : ℕ :=
  Nat.card {t : Fin s → Finset.Icc 1 P // ∑ i, ((t i).val) ^ k = n}

theorem main :
    ∀ (k s P n : ℕ),
      (∫ α in (0 : ℝ)..1, (genFun P k α) ^ s * addChar (-α * n) =
        (reprCount s k P n : ℂ)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ (Q : ℕ) (δ : ℝ), 0 < δ ∧
        ∀ (a : ℤ) (q : ℕ) (β : ℝ), q ≤ Q → q ≠ 0 → Nat.Coprime a.natAbs q → |β| ≤ δ →
          ‖genFun P k ((a : ℝ) / q + β) -
            (q : ℂ)⁻¹ * arithFactor k q a * archFactor P k β‖ ≤ ε * P) := by
  sorry

end OMA.S_mo_86833
