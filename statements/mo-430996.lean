import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Linarith

/-!
# The two trace steps for Maxwell fields
Source: https://mathoverflow.net/questions/430996
See P. Monk, Finite Element Methods for Maxwell's Equations, Lemma 3.53,
and Ben Belgacem, Bernardi, Costabel and Dauge (1997) cited there.

We address the two isolated steps in the question. Use the real Hilbert
spaces V = H¹(Ω), E = H(curl,Ω) with graph inner products, L = L²(Ω).
m is inclusion and g is gradient. Since curl grad = 0 the E pairing
against g is just the volume L² pairing. Thus xt is exactly the weak
definition of H(curl) ∩ H₀(div), with witness minus the divergence.

For the first step, S is boundary L² and Y is tangential L². Use local
weak derivatives in flattening charts. The tests i are smooth compactly
supported chart tests with a coordinate direction. b tests the boundary
scalar against minus the derivative of the test; d pairs a tangential
field with that direction using covariant components in the chart.
The identities dᵢ w = bᵢ v are the weak definition of the H¹ trace v
having surface gradient w. As analytic inputs use the scalar trace,
density of smooth potentials, and continuous distributional tangential
trace tests t on E. These can be taken on the flat chart after covariant
pullback, with the surface Jacobian accounted for in the test. The
chain rule is needed only for smooth potentials. We deduce the weak
identity for every L² tangential representative.

For the second step we prove the stronger density guess in the question
in the H(curl) norm itself. Apply the last assertion to the two continuous
Green trace pairings. Their equality on all fields gives equality of the
traces by the definition of the weak trace.
-/

open scoped RealInnerProductSpace

namespace OMA.S_mo_430996

variable {V E L : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]

def xt (g : V →L[ℝ] E) (m : V →L[ℝ] L) : Submodule ℝ E where
  carrier := {u | ∃ d : L, ∀ q, ⟪u, g q⟫ = ⟪d, m q⟫}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro u v ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, fun q => by rw [inner_add_left, inner_add_left, ha, hb]⟩
  smul_mem' := by
    rintro c u ⟨a, ha⟩
    exact ⟨c • a, fun q => by rw [real_inner_smul_left, real_inner_smul_left, ha]⟩

def SurfaceGrad {ι S Y : Type} (b : ι → S → ℝ) (d : ι → Y → ℝ) (v : S) (w : Y) : Prop :=
  ∀ i, d i w = b i v

theorem main : ∀ {V E L S Y ι : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [TopologicalSpace S]
    (g : V →L[ℝ] E) (m : V →L[ℝ] L) (trace : V → S) (smooth : Set V)
    (b : ι → S → ℝ) (d : ι → Y → ℝ) (t : ι → E →L[ℝ] ℝ),
    Function.Injective m →
    (∀ p q, ⟪p, q⟫ = ⟪m p, m q⟫ + ⟪g p, g q⟫) →
    Continuous trace → Dense smooth → (∀ i, Continuous (b i)) →
    (∀ p ∈ smooth, ∀ i, t i (g p) = b i (trace p)) →
    (∀ p w, (∀ i, t i (g p) = d i w) → SurfaceGrad b d (trace p) w) ∧
    Dense (xt g m : Set E) ∧
    (∀ F G : E →L[ℝ] ℝ, (∀ u ∈ xt g m, F u = G u) → F = G) := by
  sorry

end OMA.S_mo_430996
