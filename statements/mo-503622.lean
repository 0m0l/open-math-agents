import Mathlib

/-!
# Can we apply the Eudoxus reals construction to the sphere spectrum?

Source: https://mathoverflow.net/questions/503622
Credit: @yhay81

The question asks whether the Eudoxus reals construction (constructing `ℝ`
directly from `ℤ` via slopes, i.e. almost homomorphisms `f : ℤ → ℤ` modulo
bounded functions) admits a universal property generalizing to spectra. Its
opening sentence recalls that the Eudoxus reals provide a construction of the
real numbers directly from the integers by means of slopes.

This statement formalizes that classical construction in full: defining a
slope (`IsSlope f`) as a map `f : ℤ → ℤ` with uniformly bounded defect
`|f (m + n) - f m - f n| ≤ C`, and slope equivalence (`SlopeEq f g`) as
uniformly bounded difference `|f n - g n| ≤ C`, the slopes contain `0` and
`id`, are closed under pointwise addition, negation, and composition, and the
asymptotic slope map `φ f = lim_{n → ∞} f(n) / n` gives a surjection onto `ℝ`
whose fibers are precisely the `SlopeEq` classes (so it descends to a
bijection from `Slopes / SlopeEq` to `ℝ`), sends pointwise addition to `+`,
composition to `*`, `0` to `0`, and `id` to `1`, and transports the eventual
order `∃ C, ∀ n : ℕ, f n - g n ≤ C` to `≤` on `ℝ`.

Not stated here: generalizations to `p`-adic integers or adeles, HoTT/Rocq
formalizations, or Questions 1 and 2 on universal properties and the sphere
spectrum.
-/

namespace OMA.S_mo_503622

/-- An almost homomorphism (slope) `f : ℤ → ℤ` in the Eudoxus reals
construction. -/
def IsSlope (f : ℤ → ℤ) : Prop :=
  ∃ C : ℕ, ∀ m n : ℤ, |f (m + n) - f m - f n| ≤ C

/-- Bounded-difference equivalence relation on maps `ℤ → ℤ`. -/
def SlopeEq (f g : ℤ → ℤ) : Prop :=
  ∃ C : ℕ, ∀ n : ℤ, |f n - g n| ≤ C

theorem main :
    IsSlope (fun _ => 0) ∧
    IsSlope id ∧
    (∀ f g : ℤ → ℤ, IsSlope f → IsSlope g →
      IsSlope (fun n => f n + g n) ∧
      IsSlope (fun n => -f n) ∧
      IsSlope (fun n => f (g n))) ∧
    ∃ (φ : {f : ℤ → ℤ // IsSlope f} → ℝ),
      (∀ f, Filter.Tendsto (fun n : ℕ => (f.1 n : ℝ) / (n : ℝ)) Filter.atTop (nhds (φ f))) ∧
      Function.Surjective φ ∧
      (∀ f g, φ f = φ g ↔ SlopeEq f.1 g.1) ∧
      (∀ f g h, (∀ n, h.1 n = f.1 n + g.1 n) → φ h = φ f + φ g) ∧
      (∀ f g h, (∀ n, h.1 n = f.1 (g.1 n)) → φ h = φ f * φ g) ∧
      (∀ f, (∀ n, f.1 n = 0) → φ f = 0) ∧
      (∀ f, (∀ n, f.1 n = n) → φ f = 1) ∧
      (∀ f g, φ f ≤ φ g ↔ ∃ C : ℕ, ∀ n : ℕ, f.1 n - g.1 n ≤ C) := by
  sorry

end OMA.S_mo_503622
