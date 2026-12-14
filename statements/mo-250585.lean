import Mathlib

/-!
# Sharp smooth dependence of stable manifolds in compact-open differentiable topologies
Source: https://mathoverflow.net/questions/250585
Credit: @dzako

In a local graph chart a jointly Cʳ stable graph depends Cᵐ on the parameter
with values in compact-open Cˡ whenever l + m ≤ r. The formulation restricts
each spatial Fréchet derivative to an arbitrary compact set in the slice.
The supremum norm on these derivatives gives the compact-open differentiable
topology. The estimate applies to any graph of that joint regularity.

For every r ≥ 1 and every splitting l + m = r a three-dimensional hyperbolic
saddle realizes the bound sharply. Its equilibrium and linearization are
fixed throughout the family. The full stable graph and the global flow are
given explicitly. On arbitrarily small spatial slices the l-th spatial
derivative fails to be Cᵐ⁺¹ in the parameter at zero.
-/

noncomputable section
namespace OMA.S_mo_250585
open Set Filter MeasureTheory
open scoped Topology ContDiff

def profile : ℕ → ℝ → ℝ
  | 0 => abs
  | k+1 => fun x => ∫ t in (0:ℝ)..x, profile k t

abbrev State := (ℝ × ℝ) × ℝ

def graph (k : ℕ) (ν : ℝ) (u : ℝ × ℝ) : ℝ := profile k (u.1-ν*u.2)

def field (k : ℕ) (ν : ℝ) (p : State) : State :=
  ((-p.1.1,-p.1.2), p.2-(k+2 : ℝ)*graph k ν p.1)

def orbit (k : ℕ) (ν : ℝ) (p : State) (t : ℝ) : State :=
  let c := Real.exp (-t)
  let a := graph k ν p.1
  ((c*p.1.1,c*p.1.2),Real.exp t*(p.2-a)+c^(k+1)*a)

def stableSet (k : ℕ) (ν : ℝ) : Set State :=
  {p | ∃ u : ℝ → State, u 0 = p ∧ (∀ t, HasDerivAt u (field k ν (u t)) t) ∧ Tendsto u atTop (𝓝 0)}

def linearPart : State →L[ℝ] State :=
  (-(ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)

def ParameterRegularity : Prop :=
  ∀ (P X Y : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (l m r : ℕ), l+m ≤ r →
    ∀ (g : P×X → Y) (Ω : Set (P×X)), IsOpen Ω → ContDiffOn ℝ r g Ω →
    ∀ (a : P) (K : Set X) [CompactSpace ↥K], ({a} : Set P) ×ˢ K ⊆ Ω →
    ∃ (J : P → C(↥K,X [×l]→L[ℝ] Y)), ContDiff ℝ m J ∧
      ∀ᶠ b in 𝓝 a, ∀ x : K, J b x = iteratedFDeriv ℝ l (fun y => g (b,y)) x.val

def Sharpness : Prop :=
  ∀ l m : ℕ, 0 < l+m →
    ContDiff ℝ (l+m : ℕ) (fun p : ℝ × State => field (l+m) p.1 p.2) ∧
    ContDiff ℝ (l+m : ℕ) (fun p : ℝ × (ℝ×ℝ) => graph (l+m) p.1 p.2) ∧
    (∀ ν : ℝ, field (l+m) ν 0 = 0 ∧ HasFDerivAt (field (l+m) ν) linearPart 0) ∧
    (∀ ν : ℝ, ∀ p : State, orbit (l+m) ν p 0 = p ∧
      ∀ t, HasDerivAt (orbit (l+m) ν p) (field (l+m) ν (orbit (l+m) ν p t)) t) ∧
    (∀ ν : ℝ, stableSet (l+m) ν = {p : State | p.2 = graph (l+m) ν p.1}) ∧
    ∀ z : ℝ, z ≠ 0 → ¬ ContDiffAt ℝ (m+1 : ℕ)
      (fun ν : ℝ => iteratedFDeriv ℝ l (graph (l+m) ν) (0,z)) 0

theorem main : ParameterRegularity ∧ Sharpness := by
  sorry

end OMA.S_mo_250585
end
