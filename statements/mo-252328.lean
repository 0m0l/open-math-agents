import Mathlib

/-!
# Some detail in Fefferman's thesis

Source: https://mathoverflow.net/questions/252328
Credit: @bufoproover

Let `n` be a positive integer, let `0 < θ < 1`, and take an integrable
function `f` on Euclidean `ℝⁿ` and a level `α > 0`. Use the Whitney cubes
of the Calderón–Zygmund decomposition in the proof of Theorem 2′. ([archive.ymsc.tsinghua.edu.cn](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6087-11511_2006_Article_BF02394567.pdf))
The bad open set is taken with the uncentered cube convention: it is the
union of the interiors of all axis-parallel cubes on which the average of
`‖f‖` exceeds `α`. We use complex-valued `f` and a countable index type,
allowing a finite or empty family. The cubes `I j` are closed, have positive
side lengths and disjoint interiors, and cover the bad set. The distance
from any point of `I j` to the complement of the bad set is comparable to
`d j = diam (I j)`, with constants uniform in `j`.

Write `x ∼ I j` if `x` belongs to some `I l` whose intersection with
`I j` is nonempty; this includes coincidence and contact at an edge or a
vertex. The quantitative Whitney separation is recorded explicitly:
there is a single `c > 0` such that `dist (x, I j) ≥ c * d j` whenever
`x ≁ I j`.

Let `φ` be smooth, nonnegative, of integral one, and zero outside the
Euclidean unit ball. Put
`φ_j(z) = (d j)^(-n/(1-θ)) φ((d j)^(-1/(1-θ)) • z)`.
Use the heat-kernel normalization of the Bessel kernel `J^s` for
`(1 − Δ)^(-s/2)`, taking its value at the origin to be zero, which does not
affect convolution. All volumes and convolutions use Lebesgue measure. ([numdam.org](https://www.numdam.org/article/AIF_1961__11__385_0.pdf))

For every `j` with `d j < 1` and every `x ≁ I j`, show that
`K_j(x − y)`, where `K_j = J^(nθ/2) * φ_j`, is roughly constant as
`y` ranges over `I j`: any such value is at most `C` times any other.
The same positive constant `C`, independent of `j` and `x`, then bounds
`sup_{y ∈ I j} |K_j(x − y)| * |I j|` by
`C * ∫_{I j} K_j(x − y) dy`. The supremum is the ordinary pointwise
supremum, and `|I j|` is the volume of the cube. ([mathoverflow.net](https://mathoverflow.net/questions/252328/some-detail-in-feffermans-thesis))
-/

namespace OMA.S_mo_252328

open MeasureTheory Set
open scoped ContDiff

abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

def closedCube {n : ℕ} (a : Rn n) (r : ℝ) : Set (Rn n) :=
  {x | ∀ i : Fin n, x i ∈ Icc (a i) (a i + r)}

def badSet {n : ℕ} (f : Rn n → ℂ) (α : ℝ) : Set (Rn n) :=
  {x | ∃ (a : Rn n) (r : ℝ), 0 < r ∧
    x ∈ interior (closedCube a r) ∧
    α * (volume (closedCube a r)).toReal <
      (∫ y in closedCube a r, ‖f y‖)}

def nearCube {n : ℕ} {ι : Type*} (I : ι → Set (Rn n)) (j : ι) (x : Rn n) :
    Prop :=
  ∃ l : ι, x ∈ I l ∧ (I l ∩ I j).Nonempty

noncomputable def besselKernel {n : ℕ} (s : ℝ) (z : Rn n) : ℝ := by
  classical
  exact if z = 0 then 0 else
    (∫ t in Ioi (0 : ℝ),
      Real.rpow t (s / 2 - 1) *
        Real.rpow (4 * Real.pi * t) (-(n : ℝ) / 2) *
        Real.exp (-t - ‖z‖ ^ (2 : ℕ) / (4 * t))) / Real.Gamma (s / 2)

noncomputable def scaledBump {n : ℕ} (θ d : ℝ) (φ : Rn n → ℝ) (z : Rn n) : ℝ :=
  Real.rpow d (-(n : ℝ) / (1 - θ)) *
    φ (Real.rpow d (-1 / (1 - θ)) • z)

theorem main :
    ∀ (n : ℕ), 0 < n →
    ∀ (θ : ℝ), θ ∈ Ioo (0 : ℝ) 1 →
    ∀ (f : Rn n → ℂ), Integrable f volume →
    ∀ (α : ℝ), 0 < α →
    ∀ (ι : Type*), Countable ι →
    ∀ (I : ι → Set (Rn n)),
    (∀ j, ∃ (a : Rn n) (r : ℝ), 0 < r ∧ I j = closedCube a r) →
    (∀ j l, j ≠ l → Disjoint (interior (I j)) (interior (I l))) →
    (⋃ j, I j) = badSet f α →
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ j, ∀ y ∈ I j,
        a * Metric.diam (I j) ≤ Metric.infDist y ((badSet f α)ᶜ) ∧
        Metric.infDist y ((badSet f α)ᶜ) ≤ b * Metric.diam (I j)) →
    (∃ c : ℝ, 0 < c ∧ ∀ (j : ι) (x : Rn n), ¬ nearCube I j x →
      c * Metric.diam (I j) ≤ Metric.infDist x (I j)) →
    ∀ (φ : Rn n → ℝ), ContDiff ℝ ∞ φ →
    (∀ z, 0 ≤ φ z) →
    (∫ z, φ z) = 1 →
    (∀ z, z ∉ Metric.closedBall (0 : Rn n) 1 → φ z = 0) →
    let K : ι → Rn n → ℝ := fun j =>
      MeasureTheory.convolution (besselKernel ((n : ℝ) * θ / 2))
        (scaledBump θ (Metric.diam (I j)) φ)
        (ContinuousLinearMap.lsmul ℝ ℝ) volume
    ∃ C : ℝ, 0 < C ∧
      ∀ (j : ι) (x : Rn n), Metric.diam (I j) < 1 → ¬ nearCube I j x →
        (∀ y ∈ I j, ∀ z ∈ I j, K j (x - y) ≤ C * K j (x - z)) ∧
        sSup ((fun y : Rn n => |K j (x - y)|) '' (I j)) * (volume (I j)).toReal ≤
          C * (∫ y in I j, K j (x - y)) := by
  sorry

end OMA.S_mo_252328
