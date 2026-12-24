import Mathlib

/-!
# Tautly embedding a ball quotient

Source: https://mathoverflow.net/questions/258103
Credit: @qadmium
Shiga, J. Math. Soc. Japan 56 (2004), Definition 2.4, p. 1091: take the base point 0. The final question asks for an embedding in some complex manifold and specifies the disc criterion explicitly (compare Abate, §2.1, before Proposition 2.1.4). The free properly discontinuous action gives the usual covering. Thus an orbit-separating immersion open onto its image encodes precisely a holomorphic embedding of the quotient. Maps defined on an open ball are represented by arbitrary extensions outside it.
-/

namespace OMA.S_mo_258103

open Set Filter Topology
open scoped Manifold ContDiff

abbrev E (n : ℕ) := EuclideanSpace ℂ (Fin n)
abbrev Ball (n : ℕ) := ↥(Metric.ball (0 : E n) 1)

def FreeDiscreteHolomorphic {n : ℕ} (Γ : Subgroup (Equiv.Perm (Ball n))) : Prop :=
  (∀ g : Γ, ∃ A : E n → E n, DifferentiableOn ℂ A (Metric.ball 0 1) ∧
    ∀ z : Ball n, A z = (g.val z : E n)) ∧
  (∀ (g : Γ) (z : Ball n), g.val z = z → g = 1) ∧
  ∀ K : Set (Ball n), IsCompact K → {g : Γ | ∃ z ∈ K, g.val z ∈ K}.Finite

def DivergenceType {n : ℕ} (Γ : Subgroup (Equiv.Perm (Ball n))) : Prop :=
  let o : Ball n := ⟨0, by simp⟩
  ¬ Summable (fun g : Γ => (1 - ‖(g.val o : E n)‖) ^ n)

variable {n m : ℕ} {N : Type} [MetricSpace N] [ChartedSpace (E m) N]

def EmbedsQuotient (Γ : Subgroup (Equiv.Perm (Ball n))) (F : E n → N) : Prop :=
  MDifferentiableOn 𝓘(ℂ, E n) 𝓘(ℂ, E m) F (Metric.ball 0 1) ∧
  (∀ z ∈ Metric.ball (0 : E n) 1,
    Function.Injective (mfderiv 𝓘(ℂ, E n) 𝓘(ℂ, E m) F z)) ∧
  (∀ x y : Ball n, F x = F y ↔ ∃ g : Γ, g.val x = y) ∧
  ∀ V : Set (Ball n), IsOpen V →
    ∃ W : Set N, IsOpen W ∧
      (fun z : Ball n => F z) '' V = W ∩ range (fun z : Ball n => F z)

def TautIn (S : Set N) : Prop :=
  let Δ := Metric.ball (0 : ℂ) 1
  ∀ f : ℕ → ℂ → N,
    (∀ j, MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E m) (f j) Δ ∧ MapsTo (f j) Δ S) →
    ∃ (a : ℕ → ℕ) (h : ℂ → N), StrictMono a ∧
      MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E m) h Δ ∧ MapsTo h Δ (closure S) ∧
      ∀ K : Set ℂ, IsCompact K → K ⊆ Δ →
        TendstoUniformlyOn (fun j => f (a j)) h atTop K

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ Γ : Subgroup (Equiv.Perm (Ball n)),
      FreeDiscreteHolomorphic Γ → DivergenceType Γ →
        ∃ (m : ℕ) (N : Type) (_ : MetricSpace N) (_ : SecondCountableTopology N)
          (_ : ChartedSpace (E m) N) (_ : IsManifold 𝓘(ℂ, E m) ∞ N)
          (F : E n → N), EmbedsQuotient (m := m) Γ F ∧ TautIn (m := m) (F '' Metric.ball 0 1) := by
  sorry

end OMA.S_mo_258103
