import Mathlib

/-!
# Lang's conjecture: uniform bound on integral points on elliptic curves in terms of rank

Source: https://arxiv.org/abs/2612.06353
Credit: @SkylerIreland

Let `K` be a number field with ring of integers `𝓞_K`. For an elliptic curve `E/K`, call a
Weierstrass equation `y² = x³ + Ax + B`, `A, B ∈ 𝓞_K`, for `E` quasi-minimal if
`|N_{K/ℚ}(4A³ + 27B²)|` is minimal among all equations of this form for `E`. For a finite set `S`
of places of `K` containing all archimedean places, let `𝓞_{K,S}` be the ring of `S`-integers and
`E(𝓞_{K,S})` the set of affine points `(x, y) ∈ E(K)` on the chosen equation with
`x, y ∈ 𝓞_{K,S}`. Conjecture: there is a constant `C > 1`, depending only on `K`, such that for
every elliptic curve `E/K`, every quasi-minimal Weierstrass equation for `E` and every such `S`,
`#E(𝓞_{K,S}) ≤ C^{1 + #S + rank E(K)}`.

An elliptic curve with such an equation is given by `A, B` with `4A³ + 27B² ≠ 0`, and the
equations of this form for the same curve are `y² = x³ + u⁴Ax + u⁶B` with `u ∈ Kˣ`. `S` is given
by its finite places, a finite set of height one primes of `𝓞_K`, together with all infinite
places, so `#S` is their number plus the number of infinite places. `rank E(K)` is
`Module.finrank ℤ` of the group of `K`-points. The count is an extended natural number, so the
bound includes finiteness. The group law on points uses a decidable equality on `K`; any two are equal.
-/

namespace OMA.S_lang_conjecture_uniform_bound_integral_points_elliptic_curves

open NumberField IsDedekindDomain

/-- `4A³ + 27B²`. -/
def disc {K : Type} [Field K] (A B : K) : K :=
  4 * A ^ 3 + 27 * B ^ 2

/-- The equation `y² = x³ + Ax + B` is quasi-minimal. -/
def QuasiMinimal {K : Type} [Field K] [NumberField K] (A B : K) : Prop :=
  ∀ u : K, u ≠ 0 → IsIntegral ℤ (u ^ 4 * A) → IsIntegral ℤ (u ^ 6 * B) →
    |Algebra.norm ℚ (disc A B)| ≤ |Algebra.norm ℚ (disc (u ^ 4 * A) (u ^ 6 * B))|

/-- The curve `y² = x³ + Ax + B`. -/
def curve {K : Type} [Field K] (A B : K) : WeierstrassCurve.Affine K :=
  (WeierstrassCurve.mk 0 0 0 A B).toAffine

/-- `E(𝓞_{K,S})`: the affine points with `S`-integral coordinates. -/
def integralPoints {K : Type} [Field K] [NumberField K] (A B : K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) : Set (K × K) :=
  {p | p.2 ^ 2 = p.1 ^ 3 + A * p.1 + B ∧
    p.1 ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K ∧
      p.2 ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K}

theorem main : ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K], ∃ C : ℝ, 1 < C ∧
    ∀ A B : K, IsIntegral ℤ A → IsIntegral ℤ B → disc A B ≠ 0 → QuasiMinimal A B →
      ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
        ((integralPoints A B S).encard : ENNReal) ≤ ENNReal.ofReal (C ^ (1 + S.card +
          Fintype.card (InfinitePlace K) + Module.finrank ℤ (curve A B).Point)) := by
  sorry

end OMA.S_lang_conjecture_uniform_bound_integral_points_elliptic_curves
