import OMAReductions.R_erdos_1212_R1
import Mathlib

/-!
# Reduction erdos-1212.R1.H1.R1

Step `erdos-1212.R1.H1` asks for a good point (coprime coordinates, both at least 2, not both
prime) whose component in the 4-neighbour graph of good points is infinite.

The argument follows Alex Chengyu Li, Infinite paths in the composite-restricted visible
lattice (2026), doi:10.5281/zenodo.22448686, Lean code Apache-2.0, which the proofs of the
hypotheses port to the site toolchain and restructure. Changes from the source: the support
columns come from an elementary two-sided Bonferroni sieve (gap `exp ((log log N)^2)`), not
from the Jacobsthal-function bound, and the scale bounds are retuned for this.

Outline (`N = 2^j` a large dyadic scale, `ℓ = log N`, `L = log log N`; the corridor of
direction `α` is `N/2 ≤ x, y ≤ 4N`, `|x/y - α| ≤ exp (-ℓ/(20000 L))`):
* `H1`, `H2` (localization): if `α` avoids small polynomials at scale `N` (no corridor point
  is a zero of a nonzero integer polynomial of degree `≤ ⌈4000 L⌉` and height `≤ ⌈exp L^6⌉`),
  then every corridor rectangle of height (`H1`) or width (`H2`) at least `N^{9/10}` has a
  left-right (`H1`) or bottom-top (`H2`) crossing by good points. The proof shows that a bad
  king-move crossing would meet many rough composite rows and, with support columns coprime
  to them, interpolation would give a small nonzero polynomial vanishing at a corridor point.
* `H3` (gluing): if at all large dyadic scales the corridor of `α` has these crossings, they
  glue along the corridor into a path of good points going to infinity, so some good point
  has an infinite component.
* `H4`: almost every `α ∈ (4/3, 5/3)` avoids small polynomials at all large dyadic scales.
* `main`: pick one such `α` (the interval has positive measure) and combine.
-/

/-! The four hypotheses of the reduction erdos-1212.R1.H1.R1, stated with Mathlib only.
`N = 2^j` is a dyadic scale, `ℓ = log N`, `L = log log N`. A point `(x, y)` is good when
`gcd(x, y) = 1`, `min(x, y) > 1` and not both coordinates are prime. The corridor of direction
`α` at scale `N` is `N/2 ≤ x, y ≤ 4N`, `|x/y - α| ≤ exp(-ℓ/(20000 L))`. Direction `α` avoids
small polynomials at scale `N` if no corridor point is a zero of a nonzero integer polynomial
of degree `≤ ⌈4000 L⌉` and height `≤ ⌈exp (L^6)⌉`. -/

namespace OMA.R_erdos_1212_R1_H1_R1

/-- Horizontal crossings (localization, interpolation and rows/support columns, Li §3–5):
at every large dyadic scale, for every direction `α` that avoids small polynomials, every
rectangle `[l, r] × [b, t]` inside the corridor whose height is at least `N^{9/10}` is crossed
from its left side to its right side by a 4-connected path of good points inside it. -/
def H1 : Prop :=
  ∀ᶠ j : ℕ in Filter.atTop, ∀ α : ℝ,
    (∀ x y : ℕ, (2 : ℝ) ^ j / 2 ≤ (x : ℝ) → (x : ℝ) ≤ 4 * (2 : ℝ) ^ j →
      (2 : ℝ) ^ j / 2 ≤ (y : ℝ) → (y : ℝ) ≤ 4 * (2 : ℝ) ^ j →
      |(x : ℝ) / (y : ℝ) - α| ≤
        Real.exp (-Real.log ((2 : ℝ) ^ j) / (20000 * Real.log (Real.log ((2 : ℝ) ^ j)))) →
      ∀ F : MvPolynomial (Fin 2) ℤ, F ≠ 0 →
        F.totalDegree ≤ ⌈4 * (1000 * Real.log (Real.log ((2 : ℝ) ^ j)))⌉₊ →
        (F.support.sup fun e => (MvPolynomial.coeff e F).natAbs) ≤
          ⌈Real.exp (Real.log (Real.log ((2 : ℝ) ^ j)) ^ 6)⌉₊ →
        MvPolynomial.eval ![(x : ℤ), (y : ℤ)] F ≠ 0) →
    ∀ l r b t : ℕ, l ≤ r →
      (∀ x y : ℕ, l ≤ x → x ≤ r → b ≤ y → y ≤ t →
        (2 : ℝ) ^ j / 2 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 4 * (2 : ℝ) ^ j ∧
        (2 : ℝ) ^ j / 2 ≤ (y : ℝ) ∧ (y : ℝ) ≤ 4 * (2 : ℝ) ^ j ∧
        |(x : ℝ) / (y : ℝ) - α| ≤
          Real.exp (-Real.log ((2 : ℝ) ^ j) / (20000 * Real.log (Real.log ((2 : ℝ) ^ j))))) →
      b < t → ((2 : ℝ) ^ j) ^ (9 / 10 : ℝ) ≤ ((t - b + 1 : ℕ) : ℝ) →
      ∃ (u v : ℕ × ℕ) (w : (SimpleGraph.fromRel fun p q : ℕ × ℕ =>
          (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨
          (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1))).Walk u v),
        u.1 = l ∧ v.1 = r ∧ ∀ p ∈ w.support,
          (l ≤ p.1 ∧ p.1 ≤ r ∧ b ≤ p.2 ∧ p.2 ≤ t) ∧
          (Nat.gcd p.1 p.2 = 1 ∧ 1 < min p.1 p.2 ∧ (¬ p.1.Prime ∨ ¬ p.2.Prime))

/-- Vertical crossings (the transposed localization argument): the same, for rectangles whose
width is at least `N^{9/10}`, crossed from the bottom side to the top side. -/
def H2 : Prop :=
  ∀ᶠ j : ℕ in Filter.atTop, ∀ α : ℝ,
    (∀ x y : ℕ, (2 : ℝ) ^ j / 2 ≤ (x : ℝ) → (x : ℝ) ≤ 4 * (2 : ℝ) ^ j →
      (2 : ℝ) ^ j / 2 ≤ (y : ℝ) → (y : ℝ) ≤ 4 * (2 : ℝ) ^ j →
      |(x : ℝ) / (y : ℝ) - α| ≤
        Real.exp (-Real.log ((2 : ℝ) ^ j) / (20000 * Real.log (Real.log ((2 : ℝ) ^ j)))) →
      ∀ F : MvPolynomial (Fin 2) ℤ, F ≠ 0 →
        F.totalDegree ≤ ⌈4 * (1000 * Real.log (Real.log ((2 : ℝ) ^ j)))⌉₊ →
        (F.support.sup fun e => (MvPolynomial.coeff e F).natAbs) ≤
          ⌈Real.exp (Real.log (Real.log ((2 : ℝ) ^ j)) ^ 6)⌉₊ →
        MvPolynomial.eval ![(x : ℤ), (y : ℤ)] F ≠ 0) →
    ∀ l r b t : ℕ, b ≤ t →
      (∀ x y : ℕ, l ≤ x → x ≤ r → b ≤ y → y ≤ t →
        (2 : ℝ) ^ j / 2 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 4 * (2 : ℝ) ^ j ∧
        (2 : ℝ) ^ j / 2 ≤ (y : ℝ) ∧ (y : ℝ) ≤ 4 * (2 : ℝ) ^ j ∧
        |(x : ℝ) / (y : ℝ) - α| ≤
          Real.exp (-Real.log ((2 : ℝ) ^ j) / (20000 * Real.log (Real.log ((2 : ℝ) ^ j))))) →
      l < r → ((2 : ℝ) ^ j) ^ (9 / 10 : ℝ) ≤ ((r - l + 1 : ℕ) : ℝ) →
      ∃ (u v : ℕ × ℕ) (w : (SimpleGraph.fromRel fun p q : ℕ × ℕ =>
          (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨
          (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1))).Walk u v),
        u.2 = b ∧ v.2 = t ∧ ∀ p ∈ w.support,
          (l ≤ p.1 ∧ p.1 ≤ r ∧ b ≤ p.2 ∧ p.2 ≤ t) ∧
          (Nat.gcd p.1 p.2 = 1 ∧ 1 < min p.1 p.2 ∧ (¬ p.1.Prime ∨ ¬ p.2.Prime))

/-- Gluing (Li §7): for a direction `α ∈ (4/3, 5/3)`, if at all large dyadic scales every
corridor rectangle of height (resp. width) at least `N^{9/10}` has a left-right (resp.
bottom-top) 4-connected crossing by good points inside it, then some good point has infinitely
many good points reachable from it through good points. -/
def H3 : Prop :=
  ∀ α ∈ Set.Ioo (4 / 3 : ℝ) (5 / 3),
    (∀ᶠ j : ℕ in Filter.atTop, ∀ l r b t : ℕ, l ≤ r → b ≤ t →
      (∀ x y : ℕ, l ≤ x → x ≤ r → b ≤ y → y ≤ t →
        (2 : ℝ) ^ j / 2 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 4 * (2 : ℝ) ^ j ∧
        (2 : ℝ) ^ j / 2 ≤ (y : ℝ) ∧ (y : ℝ) ≤ 4 * (2 : ℝ) ^ j ∧
        |(x : ℝ) / (y : ℝ) - α| ≤
          Real.exp (-Real.log ((2 : ℝ) ^ j) / (20000 * Real.log (Real.log ((2 : ℝ) ^ j))))) →
      (b < t → ((2 : ℝ) ^ j) ^ (9 / 10 : ℝ) ≤ ((t - b + 1 : ℕ) : ℝ) →
        ∃ (u v : ℕ × ℕ) (w : (SimpleGraph.fromRel fun p q : ℕ × ℕ =>
            (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨
            (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1))).Walk u v),
          u.1 = l ∧ v.1 = r ∧ ∀ p ∈ w.support,
            (l ≤ p.1 ∧ p.1 ≤ r ∧ b ≤ p.2 ∧ p.2 ≤ t) ∧
            (Nat.gcd p.1 p.2 = 1 ∧ 1 < min p.1 p.2 ∧ (¬ p.1.Prime ∨ ¬ p.2.Prime))) ∧
      (l < r → ((2 : ℝ) ^ j) ^ (9 / 10 : ℝ) ≤ ((r - l + 1 : ℕ) : ℝ) →
        ∃ (u v : ℕ × ℕ) (w : (SimpleGraph.fromRel fun p q : ℕ × ℕ =>
            (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨
            (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1))).Walk u v),
          u.2 = b ∧ v.2 = t ∧ ∀ p ∈ w.support,
            (l ≤ p.1 ∧ p.1 ≤ r ∧ b ≤ p.2 ∧ p.2 ≤ t) ∧
            (Nat.gcd p.1 p.2 = 1 ∧ 1 < min p.1 p.2 ∧ (¬ p.1.Prime ∨ ¬ p.2.Prime)))) →
    ∃ v : ℕ × ℕ,
      (Nat.gcd v.1 v.2 = 1 ∧ 1 < min v.1 v.2 ∧ (¬ v.1.Prime ∨ ¬ v.2.Prime)) ∧
      Set.Infinite {w : ℕ × ℕ | Relation.ReflTransGen
        (fun a b : ℕ × ℕ =>
          (Nat.gcd a.1 a.2 = 1 ∧ 1 < min a.1 a.2 ∧ (¬ a.1.Prime ∨ ¬ a.2.Prime)) ∧
          (Nat.gcd b.1 b.2 = 1 ∧ 1 < min b.1 b.2 ∧ (¬ b.1.Prime ∨ ¬ b.2.Prime)) ∧
          ((a.1 = b.1 ∧ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2)) ∨
            (a.2 = b.2 ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1)))) v w}

/-- Direction avoidance (Li §6): almost every `α ∈ (4/3, 5/3)` avoids small polynomials at
every large dyadic scale. -/
def H4 : Prop :=
  ∀ᵐ α : ℝ ∂(MeasureTheory.volume.restrict (Set.Ioo (4 / 3 : ℝ) (5 / 3))),
    ∀ᶠ j : ℕ in Filter.atTop, ∀ x y : ℕ,
      (2 : ℝ) ^ j / 2 ≤ (x : ℝ) → (x : ℝ) ≤ 4 * (2 : ℝ) ^ j →
      (2 : ℝ) ^ j / 2 ≤ (y : ℝ) → (y : ℝ) ≤ 4 * (2 : ℝ) ^ j →
      |(x : ℝ) / (y : ℝ) - α| ≤
        Real.exp (-Real.log ((2 : ℝ) ^ j) / (20000 * Real.log (Real.log ((2 : ℝ) ^ j)))) →
      ∀ F : MvPolynomial (Fin 2) ℤ, F ≠ 0 →
        F.totalDegree ≤ ⌈4 * (1000 * Real.log (Real.log ((2 : ℝ) ^ j)))⌉₊ →
        (F.support.sup fun e => (MvPolynomial.coeff e F).natAbs) ≤
          ⌈Real.exp (Real.log (Real.log ((2 : ℝ) ^ j)) ^ 6)⌉₊ →
        MvPolynomial.eval ![(x : ℤ), (y : ℤ)] F ≠ 0

end OMA.R_erdos_1212_R1_H1_R1


namespace OMA.R_erdos_1212_R1_H1_R1

theorem main : H1 → H2 → H3 → H4 → OMA.R_erdos_1212_R1.H1 := by
  intro h1 h2 h3 h4
  have hμ : MeasureTheory.volume.restrict (Set.Ioo (4 / 3 : ℝ) (5 / 3)) ≠ 0 := by
    intro h
    have h0 := MeasureTheory.Measure.restrict_eq_zero.mp h
    rw [Real.volume_Ioo] at h0
    norm_num at h0
  haveI : (MeasureTheory.ae
      (MeasureTheory.volume.restrict (Set.Ioo (4 / 3 : ℝ) (5 / 3)))).NeBot :=
    MeasureTheory.ae_neBot.mpr hμ
  obtain ⟨α, hα, hav⟩ :=
    ((MeasureTheory.ae_restrict_mem measurableSet_Ioo).and h4).exists
  refine h3 α hα ?_
  filter_upwards [h1, h2, hav] with j h1j h2j havj
  intro l r b t hlr hbt hC
  exact ⟨fun hlt hs => h1j α havj l r b t hlr hC hlt hs,
    fun hlt hs => h2j α havj l r b t hbt hC hlt hs⟩

end OMA.R_erdos_1212_R1_H1_R1

