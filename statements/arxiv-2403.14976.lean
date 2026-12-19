import Mathlib

/-!
# Mixing and rigidity of the BCZ map

Source: https://arxiv.org/abs/2403.14976

The Boca–Cobeli–Zaharescu (BCZ) map is the map `T(a, b) = (b, ⌊(1 + a)/b⌋ b - a)` of the Farey
triangle `Ω = {(a, b) : 0 < a ≤ 1, 0 < b ≤ 1, a + b > 1}`, which preserves Lebesgue measure. The
paper *BCZ map is weakly mixing* proves that the BCZ map is weakly mixing with respect to the
normalized Lebesgue measure on `Ω` and notes in its abstract: "We note that the questions of mixing
and rigidity remain open." `main` answers both questions: the BCZ map is (strongly) mixing and is
not rigid. Strong mixing is the main theorem of Artiles, Best and Bordignon, *Mixing of the BCZ
Map* (arXiv:2610.07347); a mixing transformation is never rigid.

Conventions:
* `Ω` and `T` are as above; `T` is defined on all of `ℝ × ℝ` by the same formula, which only
  matters on `Ω`, where `b > 0` and `T` maps `Ω` into itself.
* `μ` is Lebesgue measure on `ℝ × ℝ` restricted to `Ω` and divided by the area `1/2` of `Ω`, a
  probability measure.
* Mixing: `μ(T^{-n} A ∩ B) → μ(A) μ(B)` as `n → ∞` for all measurable `A` and `B`.
* Rigidity: there is a strictly increasing sequence `n_k` with `μ(T^{-n_k} A ∆ A) → 0` for every
  measurable `A`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_arxiv_2403_14976

open MeasureTheory Filter Topology
open scoped symmDiff

/-- The Farey triangle `{(a, b) : 0 < a ≤ 1, 0 < b ≤ 1, a + b > 1}`. -/
def fareyTriangle : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2 ∧ p.2 ≤ 1 ∧ 1 < p.1 + p.2}

/-- The BCZ map `T(a, b) = (b, ⌊(1 + a)/b⌋ b - a)`. -/
noncomputable def bcz (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, (⌊(1 + p.1) / p.2⌋ : ℝ) * p.2 - p.1)

/-- The normalized Lebesgue measure on the Farey triangle. -/
noncomputable def μ : Measure (ℝ × ℝ) :=
  (volume fareyTriangle)⁻¹ • volume.restrict fareyTriangle

/-- `T` is mixing for `ν`. -/
def IsMixing (T : ℝ × ℝ → ℝ × ℝ) (ν : Measure (ℝ × ℝ)) : Prop :=
  ∀ A B : Set (ℝ × ℝ), MeasurableSet A → MeasurableSet B →
    Tendsto (fun n : ℕ => ν (T^[n] ⁻¹' A ∩ B)) atTop (𝓝 (ν A * ν B))

/-- `T` is rigid for `ν`. -/
def IsRigid (T : ℝ × ℝ → ℝ × ℝ) (ν : Measure (ℝ × ℝ)) : Prop :=
  ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ A : Set (ℝ × ℝ), MeasurableSet A →
    Tendsto (fun k => ν ((T^[n k] ⁻¹' A) ∆ A)) atTop (𝓝 0)

theorem main : IsMixing bcz μ ∧ ¬ IsRigid bcz μ := by
  sorry

end OMA.S_arxiv_2403_14976
