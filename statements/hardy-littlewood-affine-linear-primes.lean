import Mathlib

/-!
# Generalized Hardy-Littlewood conjecture for affine-linear forms in primes

Source: https://lefttosolve.com/p/hardy-littlewood-affine-linear-primes (the community proposal's
statement), which cites https://arxiv.org/abs/math/0606088 (Green and Tao, Linear equations in
primes, v2: Conjectures 1.2 and 1.4)

Let `d, t ≥ 1`. For `1 ≤ i ≤ t` let `ψ_i : ℤ^d → ℤ` be distinct non-constant affine-linear forms,
`ψ_i(n) = L_i(n) + b_i` with `L_i : ℤ^d → ℤ` linear and `b_i ∈ ℤ`, and write `Ψ = (ψ_1, …, ψ_t)`.
Let `K ⊂ ℝ^d` be a compact convex set with nonempty interior. For `N ≥ 1` let `R_{Ψ,K}(N)` be the
number of `n ∈ ℤ^d ∩ N K` such that `ψ_i(n)` is a positive prime for every `i`, where
`N K = {N x : x ∈ K}`.

Call `(Ψ, K)` admissible if
1. for every prime `p` there is `n ∈ (ℤ/pℤ)^d` with `ψ_i(n) ≢ 0 (mod p)` for all `i`, and
2. the Archimedean region has positive volume:
   `vol_d(K ∩ {x ∈ ℝ^d : L_i(x) > 0 for all i}) > 0`.

For a prime `p` let `ν_Ψ(p)` be the number of `n ∈ (ℤ/pℤ)^d` with `∏_i ψ_i(n) ≡ 0 (mod p)`, and
define the singular series `𝔖(Ψ) = ∏_p (1 - ν_Ψ(p)/p^d) / (1 - 1/p)^t` (its local factors are
nonzero by admissibility). The problem is to prove that for every admissible `(Ψ, K)`
`R_{Ψ,K}(N) ∼ 𝔖(Ψ) vol_d(K ∩ {x ∈ ℝ^d : L_i(x) > 0 for all i}) N^d / (log N)^t` as `N → ∞`,
where `A_N ∼ B_N` means `A_N / B_N → 1`.

Conventions:
- `ℤ^d`, `ℝ^d` and `(ℤ/pℤ)^d` are `Fin d → ℤ`, `Fin d → ℝ` and `Fin d → ZMod p`; the forms are
  indexed by `Fin t`.
- A system is given by its coefficients `a i j = L_i(e_j)` and `b i = ψ_i(0)`, so that
  `ψ_i(n) = ∑ j, a i j * n j + b i` (`form`). Every affine-linear form `ℤ^d → ℤ` has exactly one
  such description, so non-constant is `a i ≠ 0` and distinct is injectivity of `i ↦ (a i, b i)`.
  `L_i` is extended to `ℝ^d` by the same coefficients (`linearPart`), and `ψ_i` is reduced mod `p`
  coefficientwise (`formMod`).
- `n ∈ N K` is `∃ x ∈ K, n = N x` coordinatewise. `R_{Ψ,K}(N)` (`primePointCount`) is the
  `Set.ncard` of a set that is finite because `K` is bounded. A positive prime is an integer
  `(q : ℤ)` with `q : ℕ` prime.
- `vol_d` is `MeasureTheory.volume` on `Fin d → ℝ` (Lebesgue measure). `K` is compact, so the
  volume of the Archimedean region is finite and `ENNReal.toReal` keeps its value. `ν_Ψ(p)` is a
  `Nat.card`.
- The product over all primes is read as the limit, as `X → ∞`, of the finite products over the
  primes below `X`. `main` asserts that this limit `S` exists and that the asymptotic holds with
  it, so no junk value of an infinite product or of a limit is used. Under the hypotheses no two
  forms are rational multiples of each other (condition 1 rules out a factor that is not an
  integer or is an integer other than ±1, distinctness rules out 1, condition 2 rules out -1), so
  the local factors are `1 + O(p^-2)` (Green and Tao, Lemma 1.3) and the product converges
  absolutely to a positive number.
- `N` runs over the natural numbers, as in Green and Tao, and `N → ∞` is `Filter.atTop`; `log` is
  `Real.log`. Letting `N` run over the reals gives an equivalent statement: for `N ≤ r ≤ N + 1`
  with `N` large, `r K` lies between `N K⁻` and `N K⁺`, where `K⁻ ⊆ K ⊆ K⁺` are admissible bodies
  whose Archimedean regions have almost the same volume as that of `K`. For `N ≥ 2` the right-hand
  side is positive, so the ratio is the genuine one; the values at `N = 0, 1` do not affect the
  limit.
- `d, t ≥ 1` are hypotheses, as in the source.

Not stated here: the uniform form of Green and Tao's Conjecture 1.2 (von Mangoldt weights, an
error `o(N^d)` uniform over convex bodies `K ⊆ [-N, N]^d` and systems of bounded size, vanishing
main terms allowed), of which this fixed-`(Ψ, K)` asymptotic is a consequence; the proposer's
examples (twin primes, a Goldbach-type system) and remarks on why the problem is open.

Credit: @cenyejinxi
-/

namespace OMA.S_hardy_littlewood_affine_linear_primes

/-- The affine-linear form `ψ_i(n) = L_i(n) + b_i` on `ℤ^d`, with `L_i(n) = ∑ j, a i j * n j`. -/
def form {d t : ℕ} (a : Fin t → Fin d → ℤ) (b : Fin t → ℤ) (i : Fin t) (n : Fin d → ℤ) : ℤ :=
  ∑ j, a i j * n j + b i

/-- The reduction of `ψ_i` modulo `p`, a map `(ℤ/pℤ)^d → ℤ/pℤ`. -/
def formMod {d t : ℕ} (a : Fin t → Fin d → ℤ) (b : Fin t → ℤ) (p : ℕ) (i : Fin t)
    (n : Fin d → ZMod p) : ZMod p :=
  ∑ j, (a i j : ZMod p) * n j + (b i : ZMod p)

/-- The linear part `L_i`, extended to `ℝ^d`. -/
def linearPart {d t : ℕ} (a : Fin t → Fin d → ℤ) (i : Fin t) (x : Fin d → ℝ) : ℝ :=
  ∑ j, (a i j : ℝ) * x j

/-- The Archimedean region `K ∩ {x ∈ ℝ^d : L_i(x) > 0 for all i}`. -/
def archimedeanRegion {d t : ℕ} (a : Fin t → Fin d → ℤ) (K : Set (Fin d → ℝ)) :
    Set (Fin d → ℝ) :=
  K ∩ {x | ∀ i, 0 < linearPart a i x}

/-- `R_{Ψ,K}(N)`: the number of `n ∈ ℤ^d ∩ N K` such that every `ψ_i(n)` is a positive prime. -/
noncomputable def primePointCount {d t : ℕ} (a : Fin t → Fin d → ℤ) (b : Fin t → ℤ)
    (K : Set (Fin d → ℝ)) (N : ℕ) : ℕ :=
  Set.ncard {n : Fin d → ℤ | (∃ x ∈ K, ∀ j, (n j : ℝ) = (N : ℝ) * x j) ∧
    ∀ i, ∃ q : ℕ, q.Prime ∧ form a b i n = (q : ℤ)}

/-- `ν_Ψ(p)`: the number of `n ∈ (ℤ/pℤ)^d` with `∏_i ψ_i(n) ≡ 0 (mod p)`. -/
noncomputable def nu {d t : ℕ} (a : Fin t → Fin d → ℤ) (b : Fin t → ℤ) (p : ℕ) : ℕ :=
  Nat.card {n : Fin d → ZMod p // ∏ i, formMod a b p i n = 0}

/-- The local factor `(1 - ν_Ψ(p)/p^d) / (1 - 1/p)^t` of the singular series. -/
noncomputable def localFactor {d t : ℕ} (a : Fin t → Fin d → ℤ) (b : Fin t → ℤ) (p : ℕ) : ℝ :=
  (1 - (nu a b p : ℝ) / (p : ℝ) ^ d) / (1 - 1 / (p : ℝ)) ^ t

/-- `(Ψ, K)` is admissible: no local obstruction at any prime, and an Archimedean region of
positive volume. -/
def Admissible {d t : ℕ} (a : Fin t → Fin d → ℤ) (b : Fin t → ℤ) (K : Set (Fin d → ℝ)) : Prop :=
  (∀ p : ℕ, p.Prime → ∃ n : Fin d → ZMod p, ∀ i, formMod a b p i n ≠ 0) ∧
    0 < MeasureTheory.volume (archimedeanRegion a K)

/-- The generalized Hardy-Littlewood conjecture for an admissible system of distinct non-constant
affine-linear forms and a compact convex set with nonempty interior. -/
theorem main : ∀ (d t : ℕ), 1 ≤ d → 1 ≤ t →
    ∀ (a : Fin t → Fin d → ℤ) (b : Fin t → ℤ), (∀ i, a i ≠ 0) →
      Function.Injective (fun i => (a i, b i)) →
      ∀ K : Set (Fin d → ℝ), IsCompact K → Convex ℝ K → (interior K).Nonempty →
        Admissible a b K →
        ∃ S : ℝ,
          Filter.Tendsto (fun X : ℕ => ∏ p ∈ Nat.primesBelow X, localFactor a b p)
            Filter.atTop (nhds S) ∧
          Filter.Tendsto
            (fun N : ℕ => (primePointCount a b K N : ℝ) /
              (S * (MeasureTheory.volume (archimedeanRegion a K)).toReal * (N : ℝ) ^ d /
                Real.log (N : ℝ) ^ t))
            Filter.atTop (nhds 1) := by
  sorry

end OMA.S_hardy_littlewood_affine_linear_primes
