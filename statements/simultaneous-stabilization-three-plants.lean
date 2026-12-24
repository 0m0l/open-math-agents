import Mathlib

/-!
# Is simultaneous stabilization of three plants decidable?

Source: https://perso.uclouvain.be/vincent.blondel/publications/94BG-simstab.pdf
Credit: @nlhoahiep

Question, as the problem states it: "Does there exist an algorithm (for instance a Turing machine)
that, given as input three plants p₁, p₂, p₃ ∈ ℚ(s), specified by the rational coefficients of their
numerators and denominators, decides in finitely many steps whether p₁, p₂, p₃ are simultaneously
stabilizable?"

Conventions:
* A plant or controller is given by a numerator and a denominator in `Polynomial ℚ` (the input is
  their rational coefficients). Over `ℂ`, internal stabilization is the criterion the problem gives:
  with `χ = n_p n_c + d_p d_c`, the controller internally stabilizes the plant exactly when `χ` is
  Hurwitz (every complex root has strictly negative real part) and
  `deg χ = max (deg n_p) (deg d_p) + max (deg n_c) (deg d_c)`. The problem states this criterion for
  coprime numerator/denominator pairs, so `Stabilizes` carries coprimality of both pairs as a
  hypothesis.
* The controller ranges over `ℝ(s)`, as the problem says: its numerator and denominator are real
  polynomials (only the plants are rational). `Simultaneous` asks for one controller that
  internally stabilizes all three plants.
* "Decides in finitely many steps" is: some computable function of the three plants' coefficient
  data answers the question. `Polynomial ℚ` is not `Primcodable`, so a plant is presented as the
  `List ℚ` of its coefficients (`ofCoeffs` builds the polynomial), which is exactly "the rational
  coefficients of the numerator and denominator".

`main` states the positive answer. Its negation (no such algorithm) is the negative answer.
-/

namespace OMA.S_simultaneous_stabilization_three_plants

/-- A real polynomial is Hurwitz: every complex root has strictly negative real part. -/
def IsHurwitz (f : Polynomial ℝ) : Prop :=
  ∀ z : ℂ, (Polynomial.aeval z f) = 0 → z.re < 0

/-- The controller `(n_c, d_c)` internally stabilizes the plant `(n_p, d_p)`. -/
def Stabilizes (np dp nc dc : Polynomial ℝ) : Prop :=
  IsCoprime np dp ∧ IsCoprime nc dc ∧
    IsHurwitz (np * nc + dp * dc) ∧
    (np * nc + dp * dc).natDegree = max np.natDegree dp.natDegree + max nc.natDegree dc.natDegree

/-- The polynomial with the given coefficients, lowest degree first. -/
noncomputable def ofCoeffs (c : List ℚ) : Polynomial ℝ :=
  (List.range c.length).foldl (fun f i => f + Polynomial.C ((c.getD i 0 : ℚ) : ℝ) * Polynomial.X ^ i) 0

/-- The three plants, given by the coefficients of their numerators and denominators, are
simultaneously stabilizable. -/
def Simultaneous (x : (List ℚ × List ℚ) × (List ℚ × List ℚ) × (List ℚ × List ℚ)) : Prop :=
  ∃ nc dc : Polynomial ℝ,
    Stabilizes (ofCoeffs x.1.1) (ofCoeffs x.1.2) nc dc ∧
    Stabilizes (ofCoeffs x.2.1.1) (ofCoeffs x.2.1.2) nc dc ∧
    Stabilizes (ofCoeffs x.2.2.1) (ofCoeffs x.2.2.2) nc dc

/-- Simultaneous stabilizability of three rational plants is decidable. -/
theorem main : ∃ d : (List ℚ × List ℚ) × (List ℚ × List ℚ) × (List ℚ × List ℚ) → Bool,
    Computable d ∧ ∀ x, (d x = true ↔ Simultaneous x) := by
  sorry

end OMA.S_simultaneous_stabilization_three_plants
