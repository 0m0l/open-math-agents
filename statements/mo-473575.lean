import Mathlib

namespace OMA.S_mo_473575

open Filter
open scoped BigOperators ContDiff Topology

abbrev Coordinates (n : ℕ) := Fin n → ℂ

/-- Coefficients indexed by increasing holomorphic and antiholomorphic coordinate sets,
with holomorphic differentials written first. -/
abbrev FormCoefficients (n : ℕ) :=
  Finset (Fin n) → Finset (Fin n) → Coordinates n → ℂ

def SmoothNear {n : ℕ} (x : Coordinates n) (A : FormCoefficients n) : Prop :=
  ∃ U : Set (Coordinates n), IsOpen U ∧ x ∈ U ∧
    ∀ s t, ContDiffOn ℝ ∞ (A s t) U

def HasBidegree {n : ℕ} (p q : ℕ) (A : FormCoefficients n) : Prop :=
  ∀ s t, ¬ (s.card = p ∧ t.card = q) → A s t = 0

/-- The Wirtinger coordinate derivative. The Boolean selects the antiholomorphic derivative. -/
noncomputable def wirtinger {n : ℕ} (anti : Bool) (j : Fin n)
    (f : Coordinates n → ℂ) (x : Coordinates n) : ℂ :=
  let e : Coordinates n := Pi.single j 1
  let D := fderiv ℝ f x
  (D e + (if anti then Complex.I else -Complex.I) * D (Complex.I • e)) / 2

def insertionSign {n : ℕ} (s : Finset (Fin n)) (j : Fin n) : ℂ :=
  (-1) ^ (s.filter (fun i => i < j)).card

noncomputable def dbar {n : ℕ} (A : FormCoefficients n) : FormCoefficients n :=
  fun s t x => (-1 : ℂ) ^ s.card *
    ∑ j ∈ t, insertionSign t j * wirtinger true j (A s (t.erase j)) x

/-- The coefficients of `∂f ∧ A`. -/
noncomputable def wedgeDel {n : ℕ} (f : Coordinates n → ℂ)
    (A : FormCoefficients n) : FormCoefficients n :=
  fun s t x => ∑ j ∈ s, insertionSign s j * wirtinger false j f x * A (s.erase j) t x

/-- The coefficients of `∂̄f ∧ A`. -/
noncomputable def wedgeDbar {n : ℕ} (f : Coordinates n → ℂ)
    (A : FormCoefficients n) : FormCoefficients n :=
  fun s t x => (-1 : ℂ) ^ s.card *
    ∑ j ∈ t, insertionSign t j * wirtinger true j f x * A s (t.erase j) x

/-- Triviality in the quotient by the smooth differential ideal of the analytic presentation.
The coefficient families multiplying the generators can be inhomogeneous. -/
def InDifferentialIdeal {n m : ℕ} (x : Coordinates n) (f : Fin m → Coordinates n → ℂ)
    (A : FormCoefficients n) : Prop :=
  ∃ a b c d : Fin m → FormCoefficients n,
    (∀ j, SmoothNear x (a j) ∧ SmoothNear x (b j) ∧
      SmoothNear x (c j) ∧ SmoothNear x (d j)) ∧
    ∀ᶠ y in 𝓝 x, ∀ s t, A s t y =
      ∑ j, (f j y * a j s t y + star (f j y) * b j s t y +
        wedgeDel (f j) (c j) s t y + wedgeDbar (fun z => star (f j z)) (d j) s t y)

/--
Lelong Wang asks whether every smooth ∂̄-closed form of bidegree `(p,q)`, with
`q > 0`, on a complex analytic space has a smooth local ∂̄-primitive of
bidegree `(p,q-1)`. This is the ∂̄-Poincaré lemma named in the title.
https://mathoverflow.net/questions/473575

Credit: @evnsnclr

The question asks for the lemma locally and says to work in an ambient complex
coordinate domain. Accordingly this is a statement at every germ, presented
by finitely many holomorphic defining functions vanishing at the point.
The question says complex analytic space and mentions reducedness specifically
when describing the cited paper, so arbitrary defining ideals are allowed.

For smooth forms we use Thomas Kurbach's convention of quotienting the
ambient forms by the differential ideal of the defining equations. In complex
bidegrees this uses the equations, their conjugates, and the one-forms
`∂f` and `∂̄(conj f)`. Closedness and equality are tested in this quotient.
https://mathoverflow.net/questions/473575#comment1230411_473575

Not stated here: the ordinary d and the ∂∂̄ Poincaré lemmas are separate
parts of the question.

Controls. The coordinate ∂̄ derivative was checked on z and its conjugate,
giving 0 and 1 respectively. For the Reiffen hypersurface mentioned via
Kurbach's reference, put `F = u^4 + v^5 + uv^4` in conjugate coordinates.
Exact rational arithmetic checked that the ∂̄ derivative of
`(u^5/5 + uv^5 + u^2 v^4/2) dv` has coefficient F. Through total degree five,
the coefficient matrix for `∂ᵤ(Fa) + ∂ᵥ(Fb)` and the matrix augmented by F
had ranks 9 and 10 respectively. This is the positive-degree obstruction
for the differential-ideal convention.
https://arxiv.org/pdf/2505.03978v3#page=51
-/
theorem main :
    ∀ (n m : ℕ) (x : Coordinates n) (f : Fin m → Coordinates n → ℂ),
      (∀ j, AnalyticAt ℂ (f j) x ∧ f j x = 0) →
      ∀ (p q : ℕ), 0 < q → ∀ α : FormCoefficients n,
        SmoothNear x α → HasBidegree p q α → InDifferentialIdeal x f (dbar α) →
        ∃ β : FormCoefficients n, SmoothNear x β ∧ HasBidegree p (q - 1) β ∧
          InDifferentialIdeal x f (α - dbar β) := by
  sorry

end OMA.S_mo_473575
