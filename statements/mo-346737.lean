import Mathlib

/-!
# Constructibility of LCTs of graded sequence of ideals from symbolic powers

Source: https://mathoverflow.net/questions/346737
Credit: @qadmium
Conventions: The standard affine chart sets the ith homogeneous coordinate equal to one. J and P are the lifted chart ideals of X and Y. Symbolic uses contraction from the localization of the coordinate ring at P/J (Stacks 05G9), with the unit ideal on charts missing Y. For the integrability formula see Mustata, arXiv:1107.2676, Theorem 1.2. The graded threshold is the supremum of m times the mth threshold (Jonsson and Mustata, arXiv:1011.3699, p. 2). Constructibility is local on this finite Zariski cover.
-/

namespace OMA.S_mo_346737

open MvPolynomial Set MeasureTheory
open scoped ENNReal

abbrev Coord (N : ℕ) := Fin N → ℂ
abbrev Forms (N : ℕ) := MvPolynomial (Fin N) ℂ
abbrev Equations (N : ℕ) := Ideal (Forms N)

variable {N : ℕ}

def ProjectiveIntegral (I : Equations N) (d : ℕ) : Prop :=
  I.IsPrime ∧ (∀ f ∈ I, ∀ k, homogeneousComponent k f ∈ I) ∧
    ringKrullDim (Forms N ⧸ I) = ↑(d + 1)

noncomputable def patch (I : Equations N) (i : Fin N) : Equations N :=
  I ⊔ Ideal.span {X i - 1}

def Coordinates (J : Equations N) (x : Coord N) (n : ℕ)
    (U : Set (Coord n)) (φ : Coord n → Coord N) : Prop :=
  IsOpen U ∧ 0 ∈ U ∧ φ 0 = x ∧ AnalyticOnNhd ℂ φ U ∧
  ∃ (V : Set (Coord N)) (ψ : Coord N → Coord n),
    IsOpen V ∧ AnalyticOnNhd ℂ ψ V ∧
    Set.BijOn φ U (V ∩ zeroLocus ℂ J) ∧ Set.LeftInvOn ψ φ U

def Symbolic (J P : Equations N) (k : ℕ) (f : Forms N) : Prop :=
  P = ⊤ ∨ ∃ g : Forms N, g ∉ P ∧ g * f ∈ J ⊔ P ^ k

def IntegrableAt (n : ℕ) (J : Equations N) (x : Coord N)
    {r : ℕ} (F : Fin r → Forms N) (s : ℝ) : Prop :=
  ∃ (U : Set (Coord n)) (φ : Coord n → Coord N),
    Coordinates J x n U φ ∧
    (∫⁻ z in U, (ENNReal.ofReal (∑ a, ‖eval (φ z) (F a)‖ ^ 2)) ^ (-s)) < ∞

noncomputable def Threshold (n c : ℕ) (J P : Equations N) (x : Coord N) : ℝ≥0∞ :=
  sSup {b : ℝ≥0∞ | ∃ (m r : ℕ) (F : Fin r → Forms N) (s : ℝ),
    0 < m ∧ 0 < s ∧
    (∀ f, f ∈ Ideal.span (range F) ↔ Symbolic J P (c * m) f) ∧
    IntegrableAt n J x F s ∧ b = ENNReal.ofReal (m * s)}

def ConstructibleOn (S : Set (Coord N)) (t : Coord N → ℝ≥0∞) : Prop :=
  ∃ (k : ℕ) (A B : Fin k → Equations N) (v : Fin k → ℝ≥0∞),
    (∀ x ∈ S, ∃ j, x ∈ zeroLocus ℂ (A j) \ zeroLocus ℂ (B j)) ∧
    ∀ j, ∀ x ∈ S ∩ (zeroLocus ℂ (A j) \ zeroLocus ℂ (B j)), t x = v j

theorem main :
    ∀ (N n c : ℕ) (I Y : Equations N), 4 ≤ n → c ≤ n →
      ProjectiveIntegral I n → ProjectiveIntegral Y (n - c) → I ≤ Y →
      (∀ i : Fin N, ∀ x ∈ zeroLocus ℂ (patch I i),
        ∃ U φ, Coordinates (patch I i) x n U φ) →
      ∀ i : Fin N, ConstructibleOn (zeroLocus ℂ (patch I i))
        (Threshold n c (patch I i) (patch Y i)) := by
  sorry

end OMA.S_mo_346737
