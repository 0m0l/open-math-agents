import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Problem `mo-430370`: Anisotropic Calderón–Zygmund decomposition

Source: https://mathoverflow.net/questions/430370

Given `d ≥ 1`, any real anisotropy exponent `p ∈ (0, ∞)` (rational or irrational), an integrable
function `f ∈ L^1(ℝ^d × ℝ)`, and a threshold `α > 0`, does there exist a Calderón–Zygmund
decomposition `f = g + ∑_i b_i` on a countable pairwise disjoint family of anisotropic cylinders
`{Q_i}` with space-time scaling `(r, r^p)`?

The answer is YES for every `p ∈ (0, ∞)`: using the anisotropic dyadic grid with spatial side
`r_k = 2^{-k}` and time height `h_k = 2^{-⌊p k⌋}` (which forms an exact nested tree with
`r_k^p ≤ h_k ≤ 2 r_k^p` and uniform parent-to-child volume ratio at most `2^{d + ⌊p⌋ + 1}`),
every `Q_i` is both an anisotropic dyadic cylinder with `r_i^p ≤ h_i ≤ 2 r_i^p` and is contained
in an exact `(R_i, R_i^p)` cylinder with bounded volume ratio `≤ 2^{d/p + 1}`, while all five
classical Calderón–Zygmund properties hold.
-/

open MeasureTheory Set

namespace OMA.S_mo_430370

/-- Space-time `ℝ^d × ℝ` equipped with product Lebesgue measure. -/
abbrev SpaceTime (d : ℕ) : Type := (Fin d → ℝ) × ℝ

/-- An axis-aligned half-open space-time cylinder `[x₀, x₀ + r_x)^d × [t₀, t₀ + r_t)` in `ℝ^d × ℝ`. -/
structure AnisoCylinder (d : ℕ) where
  x0 : Fin d → ℝ
  t0 : ℝ
  rx : ℝ
  rt : ℝ
  rx_pos : 0 < rx
  rt_pos : 0 < rt

/-- The underlying measurable set `[x₀, x₀ + r_x)^d × [t₀, t₀ + r_t)` of an anisotropic cylinder. -/
def AnisoCylinder.toSet {d : ℕ} (Q : AnisoCylinder d) : Set (SpaceTime d) :=
  (Set.pi Set.univ (fun j : Fin d => Ico (Q.x0 j) (Q.x0 j + Q.rx))) ×ˢ Ico Q.t0 (Q.t0 + Q.rt)

/-- Main theorem establishing the anisotropic Calderón–Zygmund decomposition on `ℝ^d × ℝ` for
every dimension `d ≥ 1`, every real exponent `p > 0`, every `f ∈ L^1(ℝ^d × ℝ)`, and every `α > 0`. -/
theorem main :
    ∀ (d : ℕ) (p α : ℝ), 0 < d → 0 < p → 0 < α →
      ∀ (f : SpaceTime d → ℝ), Integrable f volume →
        ∃ (ι : Type) (_ : Countable ι) (Q : ι → AnisoCylinder d)
          (g : SpaceTime d → ℝ) (b : ι → SpaceTime d → ℝ),
          -- 1. Pairwise disjoint cylinders with `(r, r^p)` anisotropic scaling and exact `(R, R^p)` cover
          Pairwise (fun i j => Disjoint (Q i).toSet (Q j).toSet) ∧
          (∀ i, (Q i).rx ^ p ≤ (Q i).rt ∧ (Q i).rt ≤ 2 * (Q i).rx ^ p) ∧
          (∀ i, ∃ Q_exact : AnisoCylinder d,
            Q_exact.rt = Q_exact.rx ^ p ∧
            (Q i).toSet ⊆ Q_exact.toSet ∧
            volume.real Q_exact.toSet ≤ (2 : ℝ) ^ ((d : ℝ) / p + 1) * volume.real (Q i).toSet) ∧
          -- 2. Pointwise decomposition `f = g + ∑' i, b i`
          (∀ z, f z = g z + ∑' i, b i z) ∧
          -- 3. Good function bounds (`L^∞` a.e. and `L^1`)
          Integrable g volume ∧
          (∀ᵐ z ∂volume, |g z| ≤ (2 : ℝ) ^ (d + Nat.floor p + 1) * α) ∧
          (∫ z, |g z| ≤ ∫ z, |f z|) ∧
          -- 4. Bad function support, zero-mean cancellation, and `L^1` bounds
          (∀ i, Function.support (b i) ⊆ (Q i).toSet) ∧
          (∀ i, Integrable (b i) volume) ∧
          (∀ i, ∫ z, b i z = 0) ∧
          (∀ i, α * volume.real (Q i).toSet < ∫ z in (Q i).toSet, |f z| ∧
            ∫ z in (Q i).toSet, |f z| ≤ (2 : ℝ) ^ (d + Nat.floor p + 1) * α * volume.real (Q i).toSet) ∧
          (∀ i, ∫ z, |b i z| ≤ 2 * ∫ z in (Q i).toSet, |f z|) ∧
          (∑' i, ∫ z, |b i z| ≤ 2 * ∫ z, |f z|) ∧
          -- 5. Weak-type `(1, 1)` measure bound on the union of bad cylinders
          (volume (⋃ i, (Q i).toSet) ≤ ENNReal.ofReal ((∫ z, |f z|) / α)) := by
  sorry

end OMA.S_mo_430370
