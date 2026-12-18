import Mathlib

namespace OMA.S_mo_157431

-- Counterexamples over k = ℂ on X = A¹ × Gₘ, with the flat line connection
-- d + a dx + b dy/y. Affineness and Cartan B compute both sides by global forms.
abbrev F := ℂ × ℂ → ℂ

def U : Set (ℂ × ℂ) := {z | z.2 ≠ 0}

def alg (f : F) : Prop :=
  f ∈ Algebra.adjoin ℂ ({Prod.fst, Prod.snd, fun z => z.2⁻¹} : Set F)

def hol (f : F) : Prop := DifferentiableOn ℂ f U

-- Values off U play no role in equality of sections.
def eqU (f g : F) : Prop := Set.EqOn f g U

noncomputable def dx (a : ℂ) (f : F) : F := fun z =>
  deriv (fun x => f (x, z.2)) z.1 + a * f z

noncomputable def dy (b : ℂ) (f : F) : F := fun z =>
  deriv (fun y => f (z.1, y)) z.2 + b / z.2 * f z

noncomputable def curl (a b : ℂ) (p q : F) : F := dx a q - dy b p

-- The inclusion induces a bijection in degrees 0, 1 and 2.
-- Injectivity in degree 0 is automatic and all higher groups vanish above 2.
def comparisonIso (a b : ℂ) : Prop :=
  (∀ f, hol f → eqU (dx a f) 0 → eqU (dy b f) 0 → ∃ g, alg g ∧ eqU f g) ∧
  (∀ p q, alg p → alg q →
    (∃ f, hol f ∧ eqU p (dx a f) ∧ eqU q (dy b f)) →
    ∃ g, alg g ∧ eqU p (dx a g) ∧ eqU q (dy b g)) ∧
  (∀ p q, hol p → hol q → eqU (curl a b p q) 0 →
    ∃ r s f, alg r ∧ alg s ∧ hol f ∧ eqU (curl a b r s) 0 ∧
      eqU (p - r) (dx a f) ∧ eqU (q - s) (dy b f)) ∧
  (∀ h, alg h → (∃ p q, hol p ∧ hol q ∧ eqU h (curl a b p q)) →
    ∃ r s, alg r ∧ alg s ∧ eqU h (curl a b r s)) ∧
  (∀ h, hol h → ∃ k p q, alg k ∧ hol p ∧ hol q ∧ eqU (h - k) (curl a b p q))

-- On P¹ × P¹ the y-term is already logarithmic. At t = 1/x = 0
-- a change of meromorphic frame shifts the residue by an integer
-- and adds a holomorphic term. Test for a logarithmic pole there.
def regular (a : ℂ) : Prop :=
  ∃ (m : ℤ) (g : ℂ → ℂ), AnalyticAt ℂ g 0 ∧
    ∀ᶠ t in nhdsWithin (0 : ℂ) {0}ᶜ, -a / t ^ 2 + (m : ℂ) / t = g t / t

theorem main : ∀ (a b : ℂ), a ≠ 0 → (∀ n : ℤ, b ≠ (n : ℂ)) →
    comparisonIso a b ∧ ¬ regular a := by sorry

end OMA.S_mo_157431
