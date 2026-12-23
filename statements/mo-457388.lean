import Mathlib.Analysis.Distribution.Sobolev

/-!
# Can one apply elliptic regularity to the Sobolev graph closure?

Source: user259525, https://mathoverflow.net/questions/457388 (CC BY-SA).
Credit: @NotAnonymous33

Yes, including negative real orders. The issue is whether the ordinary
distributional equation holds. We prove this for the entire closed graph,
even before imposing ellipticity. No comparison of Sobolev and formal
adjoints and no equality of minimal and maximal extensions are needed.

Use Bessel coordinates A_s u ∈ L² for H^s, in Mathlib's convention
A_s = (1 - Δ/(4π²))^(s/2). Thus the graph closure really uses the product
H^s topology, and reading a coordinate as a distribution means A_{-s}.
Tests are the compactly supported Schwartz functions, exactly C_c^∞.
D and Dt are the test operator and its ordinary bilinear transpose,
characterized here by integration by parts (no conjugations).

For the last step use the classical properly supported elliptic parametrix
theorem, e.g. G. Grubb, Distributions and Operators, ch. 7. We state the
needed input explicitly rather than formalizing pseudodifferential calculus.
For an elliptic differential operator choose Q with QD + R = I, R smoothing.
On tests this is Dt Qt + Rt = I. Q preserves smooth functions and R maps
even distributions to smooth functions. These are mapping properties
of the auxiliary operators only. The equation for the closed graph is
proved independently of the parametrix, for arbitrary smooth coefficients.
-/

namespace OMA.S_mo_457388

open MeasureTheory TemperedDistribution
open scoped SchwartzMap ContDiff
noncomputable section

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Coord (d : ℕ) := Lp ℂ 2 (volume : Measure (Space d))
abbrev Test (d : ℕ) := {φ : 𝓢(Space d, ℂ) // HasCompactSupport (φ : Space d → ℂ)}

variable {d : ℕ}

def readH (s : ℝ) (a : Coord d) : 𝓢'(Space d, ℂ) :=
  besselPotential (Space d) ℂ (-s) (Lp.toTemperedDistributionCLM ℂ volume 2 a)

def core (s : ℝ) (D : Test d → Test d) : Set (Coord d × Coord d) :=
  {p | ∃ u : Test d, readH s p.1 = (u.val : 𝓢'(Space d, ℂ)) ∧
    readH s p.2 = ((D u).val : 𝓢'(Space d, ℂ))}

def smoothRep (F : Test d → ℂ) : Prop :=
  ∃ g : Space d → ℂ, ContDiff ℝ ∞ g ∧ ∀ φ, F φ = ∫ x, φ.val x * g x

def parametrix (Dt : Test d → Test d) : Prop :=
  ∃ Qt Rt : Test d → Test d,
    (∀ φ, (Dt (Qt φ)).val + (Rt φ).val = φ.val) ∧
    (∀ v : 𝓢'(Space d, ℂ), smoothRep (fun φ => v φ.val) →
       smoothRep (fun φ => v (Qt φ).val)) ∧
    (∀ u : 𝓢'(Space d, ℂ), smoothRep (fun φ => u (Rt φ).val))

theorem main : ∀ {d : ℕ} (s : ℝ) (D Dt : Test d → Test d),
    (∀ u φ : Test d, (u.val : 𝓢'(Space d, ℂ)) (Dt φ).val =
      ((D u).val : 𝓢'(Space d, ℂ)) φ.val) →
    ∀ p ∈ closure (core s D),
      MemSobolev s 2 (readH s p.1) ∧ MemSobolev s 2 (readH s p.2) ∧
      (∀ φ : Test d, readH s p.1 (Dt φ).val = readH s p.2 φ.val) ∧
      (parametrix Dt → smoothRep (fun φ => readH s p.2 φ.val) →
        smoothRep (fun φ => readH s p.1 φ.val)) := by
  sorry

end
end OMA.S_mo_457388
