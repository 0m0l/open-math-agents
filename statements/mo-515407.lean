import Mathlib

/-!
# Approximation by squares of functions of half spectral type

Bazin, MathOverflow 515407. https://mathoverflow.net/questions/515407

We express Fourier transforms of distributions supported in a compact convex set using the
Paley–Wiener–Schwartz bound with kernel `exp(-i ⟨x, z⟩)`. The real exponential uses the
support function of the type set at `Im z`. An empty type set contributes only the zero
function. The enlargement of half the type set uses a closed Euclidean ball of radius `ε`,
written in coordinates. We use compact subsets of complex space and the holomorphic extension
of a real squared modulus, `g(z) * conj(g(conj z))`, as in the discussion of the question.
-/

namespace OMA.S_mo_515407

open scoped BigOperators

abbrev RealCoordinates (n : ℕ) := Fin n → ℝ
abbrev ComplexCoordinates (n : ℕ) := Fin n → ℂ

def HasType {n : ℕ} (K : Set (RealCoordinates n)) (F : ComplexCoordinates n → ℂ) : Prop :=
  Differentiable ℂ F ∧ ∃ (C : ℝ) (N : ℕ), 0 < C ∧
    ∀ z, ‖F z‖ ≤ C * (1 + ‖z‖) ^ N *
      Real.exp (sSup ((fun x : RealCoordinates n => ∑ i, x i * (z i).im) '' K))

def thickenedHalf {n : ℕ} (K : Set (RealCoordinates n)) (ε : ℝ) : Set (RealCoordinates n) :=
  {x | ∃ y ∈ K, ∃ d : RealCoordinates n,
    (∑ i, (d i) ^ 2) ≤ ε ^ 2 ∧ x = (1 / 2 : ℝ) • y + d}

theorem main :
    ∀ (n : ℕ), 2 ≤ n → ∀ K : Set (RealCoordinates n),
      K.Nonempty → IsCompact K → Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
        ∀ F : ComplexCoordinates n → ℂ, HasType K F →
          (∀ x : RealCoordinates n,
            let y := F (fun i => (x i : ℂ))
            0 ≤ y.re ∧ y.im = 0) →
          ∀ ε : ℝ, 0 < ε → ∀ S : Set (ComplexCoordinates n), IsCompact S →
            ∀ δ : ℝ, 0 < δ → ∃ (m : ℕ) (g : Fin m → ComplexCoordinates n → ℂ),
              (∀ j, HasType (thickenedHalf K ε) (g j)) ∧
              ∀ z ∈ S, ‖F z - ∑ j, g j z * star (g j (fun i => star (z i)))‖ < δ := by
  sorry

end OMA.S_mo_515407
