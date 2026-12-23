import Mathlib

/-!
# Iterated metric ultrapowers

Source: https://mathoverflow.net/questions/426077 (Anton Petrunin, 2022-07-05; CC BY-SA).
Credit: @Toolbloxindex

Is there a nonprincipal ultrafilter $\omega$ on $\mathbb N$ such that for any metric space $M$ there is an isometry
$$(M^\omega)^\omega\to M^\omega?$$
The source's paraphrase asks for the two ultrapowers to be isometric.

Conventions: The index type is Lean's `ℕ`. Nonprincipality means that the
ultrafilter refines the cofinite filter. Each ultrapower consists of all
sequences modulo zero ultralimit distance, with the limit taken in the compact
Hausdorff space `ENNReal`. The two iterations use the same ultrafilter.
The original spaces carry Mathlib's `MetricSpace` structure and range over
`Type u`, with `u` a universe parameter. The quotient carries its extended
distance as an `EDist`. An isometry here is a bijection preserving that
distance. This includes spaces of infinite diameter.

Not stated here: The harmonic-sequence example and the negative result
discussed under an additional condition on the isometry.
-/

namespace OMA.S_mo_426077

universe u

/-- Ultralimit of the coordinatewise extended distances between two sequences. -/
noncomputable def sequenceEDist {M : Type u} [EDist M] (ω : Ultrafilter ℕ)
    (x y : ℕ → M) : ENNReal :=
  (ω : Filter ℕ).limUnder (fun n => edist (x n) (y n))

/-- The metric ultrapower, formed by identifying sequences at zero ultralimit distance. -/
def Ultrapower (ω : Ultrafilter ℕ) (M : Type u) [EDist M] : Type u :=
  Quot (fun x y : ℕ → M => sequenceEDist ω x y = 0)

/-- Extended distance on the quotient, evaluated on representatives. -/
noncomputable instance ultrapowerEDist (ω : Ultrafilter ℕ) (M : Type u) [EDist M] :
    EDist (Ultrapower ω M) where
  edist x y := sequenceEDist ω (Quot.out x) (Quot.out y)

theorem main :
    ∃ ω : Ultrafilter ℕ, ((ω : Filter ℕ) ≤ Filter.cofinite) ∧
      (∀ (M : Type u) [MetricSpace M],
        ∃ f : Ultrapower ω (Ultrapower ω M) → Ultrapower ω M,
          Function.Bijective f ∧ (∀ x y, edist (f x) (f y) = edist x y)) := by
  sorry

end OMA.S_mo_426077
