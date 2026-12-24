import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Mixed Reiteration Theorem for the Complex Interpolation Method (MO 509459)

For a compatible couple of Banach spaces `(E₀, E₁)`, the mixed real-complex reiteration
theorem holds for the real method:
`((E₀, E₁)_{θ₀, q₀}, [E₀, E₁]_{θ₁})_{α, q} = (E₀, E₁)_{θ(α), q}` with
`θ(α) = (1 - α) θ₀ + α θ₁`.

MathOverflow question 509459 asks whether an analogous mixed reiteration theorem holds for
the complex method `[(E₀, E₁)_{θ₀, q₀}, [E₀, E₁]_{θ₁}]_α` (in particular for
`[B^{s₀}_{p, q}, H^{s₁, p}]_θ = [(L^p, W^{1, p})_{s₀, q}, [L^p, W^{1, p}]_{s₁}]_θ`),
noting the elementary two-sided embedding with `1 / q(θ) = (1 - θ) / q + θ` and
`1 / q(θ)' = (1 - θ) / q`, and asking whether the space should be `B^{s(θ)}_{p, q}` or what
happens in general.

We formalize from first principles:
1. The weighted dyadic sequence norms `ℓ^{1/r}(ℤ, 2^{j s})` (parameterized by reciprocal
   exponent `r ∈ [0, 1]`, with `r = 0` corresponding to `ℓ^∞`), the Peetre `K`-functional
   and discrete dyadic real interpolation norm `(N₀, N₁)_{θ, 1/r}`, and the Calderón
   complex interpolation norm `[N₀, N₁]_α` defined via holomorphic functions on the vertical
   strip `0 < Re z < 1`.
2. The exact isometric Stein–Weiss / Calderón complex interpolation theorem
   `[ℓ^{1/r₀}(2^{j s₀}), ℓ^{1/r₁}(2^{j s₁})]_α = ℓ^{1/((1 - α) r₀ + α r₁)}(2^{j((1 - α) s₀ + α s₁)})`.
3. The real `K`-method identification `(ℓ^{1/r_p}(1), ℓ^{1/r_p}(2^j))_{θ, 1/r_q} ≃ ℓ^{1/r_q}(2^{j θ})`,
   whose target space is independent of `r_p ∈ [0, 1]`.
4. The exact mixed complex reiteration formula on the dyadic scale
   `[(E₀, E₁)_{θ₀, 1/r₀}, [E₀, E₁]_{θ₁}]_α ≃ ℓ^{1/((1 - α) r₀ + α r_p)}(2^{j θ(α)})`,
   the sharp universal two-sided sandwich between `r_+ = (1 - α) r₀` and
   `r_- = (1 - α) r₀ + α`, and the consequent refutation of any universal real-reiteration
   exponent (including the naive guess `r_* = r₀` whenever `r_p ≠ r₀`, such as the
   Besov–Bessel case `r_p = 1/2, r₀ ≠ 1/2`).
-/

namespace OMA.S_mo_509459

/-- Weighted dyadic sequence norm `‖x‖_{ℓ^{1/r}(ℤ, 2^{j s})}` for reciprocal exponent
`r ∈ [0, 1]`, with `r = 0` representing `ℓ^∞(ℤ, 2^{j s})`. -/
noncomputable def weightedSeqNorm (r s : ℝ) (x : ℤ → ℂ) : ENNReal :=
  if r = 0 then
    ⨆ j : ℤ, ENNReal.ofReal (‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s))
  else
    (∑' j : ℤ, ENNReal.ofReal ((‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s)) ^ (1 / r))) ^ r

/-- Peetre's `K`-functional `K(t, x; N₀, N₁) = inf_{x = x₀ + x₁} (N₀ x₀ + t N₁ x₁)`. -/
noncomputable def peetreK (N₀ N₁ : (ℤ → ℂ) → ENNReal) (t : ℝ) (x : ℤ → ℂ) : ENNReal :=
  sInf {v : ENNReal | ∃ x₀ x₁ : ℤ → ℂ, (∀ j : ℤ, x j = x₀ j + x₁ j) ∧
    v = N₀ x₀ + ENNReal.ofReal t * N₁ x₁}

/-- Discrete dyadic real `K`-method interpolation norm `(N₀, N₁)_{θ, 1/r}` for
`θ ∈ (0, 1)` and reciprocal exponent `r ∈ [0, 1]` (`r = 0` gives `q = ∞`). -/
noncomputable def realInterpNorm (N₀ N₁ : (ℤ → ℂ) → ENNReal) (θ r : ℝ) (x : ℤ → ℂ) : ENNReal :=
  if r = 0 then
    ⨆ n : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) * θ)) * peetreK N₀ N₁ ((2 : ℝ) ^ n) x
  else
    (∑' n : ℤ, (ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) * θ)) *
      peetreK N₀ N₁ ((2 : ℝ) ^ n) x) ^ (1 / r)) ^ r

/-- Calderón's complex interpolation norm `[N₀, N₁]_α` defined as the infimum of
`max (sup_t N₀ (f (i t)), sup_t N₁ (f (1 + i t)))` over coordinatewise holomorphic,
strip-bounded functions `f : ℂ → ℤ → ℂ` with `f α = x`. -/
noncomputable def calderonNorm (N₀ N₁ : (ℤ → ℂ) → ENNReal) (α : ℝ) (x : ℤ → ℂ) : ENNReal :=
  sInf {M : ENNReal | ∃ f : ℂ → ℤ → ℂ,
    (∀ j : ℤ, DiffContOnCl ℂ (fun z => f z j) (Complex.re ⁻¹' Set.Ioo (0 : ℝ) 1)) ∧
    (∀ j : ℤ, ∃ B : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖f z j‖ ≤ B) ∧
    (∀ t : ℝ, N₀ (f (Complex.I * (t : ℂ))) ≤ M) ∧
    (∀ t : ℝ, N₁ (f (1 + Complex.I * (t : ℂ))) ≤ M) ∧
    f (α : ℂ) = x}

theorem main :
    -- (1) Exact isometric Calderón / Stein–Weiss complex interpolation on weighted dyadic ℓ^q spaces
    (∀ (r₀ r₁ s₀ s₁ α : ℝ), 0 ≤ r₀ → r₀ ≤ 1 → 0 ≤ r₁ → r₁ ≤ 1 → 0 < α → α < 1 →
      ∀ x : ℤ → ℂ,
        calderonNorm (weightedSeqNorm r₀ s₀) (weightedSeqNorm r₁ s₁) α x =
          weightedSeqNorm ((1 - α) * r₀ + α * r₁) ((1 - α) * s₀ + α * s₁) x) ∧
    -- (2) Real K-method interpolation of (ℓ^{1/r_p}(1), ℓ^{1/r_p}(2^j)) is equivalent to
    --     ℓ^{1/r_q}(2^{j θ}), independently of r_p ∈ [0, 1]
    (∀ (r_p θ r_q : ℝ), 0 ≤ r_p → r_p ≤ 1 → 0 < θ → θ < 1 → 0 ≤ r_q → r_q ≤ 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℤ → ℂ,
        weightedSeqNorm r_q θ x ≤
          realInterpNorm (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) θ r_q x ∧
        realInterpNorm (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) θ r_q x ≤
          ENNReal.ofReal C * weightedSeqNorm r_q θ x) ∧
    -- (3) Exact mixed complex reiteration & sharp universal two-sided sandwich on the dyadic scale
    (∀ (r_p θ₀ θ₁ α r₀ : ℝ), 0 ≤ r_p → r_p ≤ 1 → 0 < θ₀ → θ₀ < 1 → 0 < θ₁ → θ₁ < 1 →
      0 < α → α < 1 → 0 < r₀ → r₀ ≤ 1 →
      let E₀ := weightedSeqNorm r_p 0
      let E₁ := weightedSeqNorm r_p 1
      let θa := (1 - α) * θ₀ + α * θ₁
      let r_a := (1 - α) * r₀ + α * r_p
      let r_lo := (1 - α) * r₀ + α
      let r_hi := (1 - α) * r₀
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x : ℤ → ℂ,
        ENNReal.ofReal c₁ * weightedSeqNorm r_a θa x ≤
          calderonNorm (realInterpNorm E₀ E₁ θ₀ r₀) (calderonNorm E₀ E₁ θ₁) α x ∧
        calderonNorm (realInterpNorm E₀ E₁ θ₀ r₀) (calderonNorm E₀ E₁ θ₁) α x ≤
          ENNReal.ofReal c₂ * weightedSeqNorm r_a θa x) ∧
      (∃ d₁ d₂ : ℝ, 0 < d₁ ∧ 0 < d₂ ∧ ∀ x : ℤ → ℂ,
        ENNReal.ofReal d₁ * realInterpNorm E₀ E₁ θa r_hi x ≤
          calderonNorm (realInterpNorm E₀ E₁ θ₀ r₀) (calderonNorm E₀ E₁ θ₁) α x ∧
        calderonNorm (realInterpNorm E₀ E₁ θ₀ r₀) (calderonNorm E₀ E₁ θ₁) α x ≤
          ENNReal.ofReal d₂ * realInterpNorm E₀ E₁ θa r_lo x)) ∧
    -- (4) Non-universality & refutation of naive mixed complex reiteration:
    --     (a) whenever r_p ≠ r₀, the mixed complex reiteration space is not equivalent to
    --         (E₀, E₁)_{θ(α), 1/r₀};
    --     (b) no single universal exponent r_* ∈ [0, 1] works across all couples r_p ∈ [0, 1].
    (∀ (θ₀ θ₁ α r₀ : ℝ), 0 < θ₀ → θ₀ < 1 → 0 < θ₁ → θ₁ < 1 →
      0 < α → α < 1 → 0 < r₀ → r₀ ≤ 1 →
      let θa := (1 - α) * θ₀ + α * θ₁
      (∀ r_p : ℝ, 0 ≤ r_p → r_p ≤ 1 → r_p ≠ r₀ →
        let E₀ := weightedSeqNorm r_p 0
        let E₁ := weightedSeqNorm r_p 1
        ¬ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x : ℤ → ℂ,
          ENNReal.ofReal c₁ * realInterpNorm E₀ E₁ θa r₀ x ≤
            calderonNorm (realInterpNorm E₀ E₁ θ₀ r₀) (calderonNorm E₀ E₁ θ₁) α x ∧
          calderonNorm (realInterpNorm E₀ E₁ θ₀ r₀) (calderonNorm E₀ E₁ θ₁) α x ≤
            ENNReal.ofReal c₂ * realInterpNorm E₀ E₁ θa r₀ x) ∧
      ¬ ∃ r_star : ℝ, 0 ≤ r_star ∧ r_star ≤ 1 ∧
        ∀ r_p : ℝ, 0 ≤ r_p → r_p ≤ 1 →
          let E₀ := weightedSeqNorm r_p 0
          let E₁ := weightedSeqNorm r_p 1
          ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x : ℤ → ℂ,
            ENNReal.ofReal c₁ * realInterpNorm E₀ E₁ θa r_star x ≤
              calderonNorm (realInterpNorm E₀ E₁ θ₀ r₀) (calderonNorm E₀ E₁ θ₁) α x ∧
            calderonNorm (realInterpNorm E₀ E₁ θ₀ r₀) (calderonNorm E₀ E₁ θ₁) α x ≤
              ENNReal.ofReal c₂ * realInterpNorm E₀ E₁ θa r_star x) := by
  sorry

end OMA.S_mo_509459
