import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Are model complex spaces Stein?

Source: https://mathoverflow.net/questions/287992 (user113452), question (2)
Credit: @samuelkahessay

For the zero locus of finitely many holomorphic functions in a domain in
ℂⁿ, we use the reduced analytic structure. Holomorphic functions locally
extend to the ambient space. The coordinates already separate points and
give local embeddings, so the remaining Stein condition is holomorphic
convexity. See Freitag, Complex Spaces, chapter on Stein spaces.

Question (2) asks for a counterexample and a characterization. The criterion
below tests whether the ambient closure of a holomorphic hull reaches the
boundary of the domain. The comment by nfdc23 suggests punctured domains.
-/

namespace OMA.S_mo_287992

open Set Topology Filter

abbrev Point (n : ℕ) := Fin n → ℂ

variable {n r : ℕ}

def ZeroLocus (U : Set (Point n)) (f : Fin r → Point n → ℂ) : Set (Point n) :=
  {x | x ∈ U ∧ ∀ i, f i x = 0}

def Holomorphic (Z : Set (Point n)) (g : Point n → ℂ) : Prop :=
  ∀ x ∈ Z, ∃ G : Point n → ℂ,
    (∀ᶠ y in 𝓝 x, DifferentiableAt ℂ G y) ∧ g =ᶠ[𝓝[Z] x] G

def HolHull (Z K : Set (Point n)) : Set (Point n) :=
  {z | z ∈ Z ∧ ∀ g, Holomorphic Z g → ∀ c : ℝ, (∀ w ∈ K, ‖g w‖ ≤ c) → ‖g z‖ ≤ c}

def Stein (Z : Set (Point n)) : Prop :=
  ∀ K ⊆ Z, IsCompact K → IsCompact (HolHull Z K)

theorem main :
    (∃ (n r : ℕ) (U : Set (Point n)) (f : Fin r → Point n → ℂ),
      IsOpen U ∧ IsConnected U ∧ (∀ i, DifferentiableOn ℂ (f i) U) ∧
      ¬ Stein (ZeroLocus U f)) ∧
    (∀ (n r : ℕ) (U : Set (Point n)) (f : Fin r → Point n → ℂ),
      IsOpen U → IsConnected U → (∀ i, DifferentiableOn ℂ (f i) U) →
      (Stein (ZeroLocus U f) ↔ ∀ K ⊆ ZeroLocus U f, IsCompact K →
        Disjoint (closure (HolHull (ZeroLocus U f) K)) (frontier U))) := by
  sorry

end OMA.S_mo_287992
