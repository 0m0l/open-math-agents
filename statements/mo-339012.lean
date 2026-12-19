import Mathlib

/-!
# Perron–Frobenius operators for multidimensional piecewise expanding maps

Source: https://mathoverflow.net/questions/339012
Credit: @dzako

The question asks for higher-dimensional examples and transfer-operator
results. In every finite dimension, including dimension two, take the
fractional part of each coordinate after multiplication by an integer at
least two. The half-open grid cells are full branches. On the unit cube
Lebesgue measure is a probability measure. The transfer operator
is the mean over the inverse branches.

The theorem gives integral duality, exponential convergence for Lipschitz
densities, uniform convergence for continuous densities, and mixing of
integrable densities against bounded measurable observables. It also
gives the one-step Lasota–Yorke estimate for finite inverse-branch
operators with varying Lipschitz weights on a metric space. For smooth
branches the weights in that estimate are the inverse Jacobians.
Peyman Eslami studies general multidimensional maps under geometric
and distortion hypotheses in https://arxiv.org/abs/1711.09245 .
-/
noncomputable section
namespace OMA.S_mo_339012
open Set MeasureTheory Filter
open scoped Topology

abbrev E (d : ℕ) := Fin d → ℝ

abbrev Digit (d m : ℕ) := Fin d → Fin m

def cube (d : ℕ) : Set (E d) := Set.univ.pi (fun _ => Ico 0 1)

def step {d m : ℕ} (a : Digit d m) (x : E d) : E d := fun i => (x i + (a i:ℝ)) / m

def cell {d m : ℕ} (a : Digit d m) : Set (E d) :=
  Set.univ.pi fun i => Ico ((a i:ℝ)/m) (((a i:ℝ)+1)/m)

def expand {d : ℕ} (m : ℕ) (x : E d) : E d := fun i => Int.fract ((m:ℝ)*x i)

def weight (d m : ℕ) : ℝ := ((m:ℝ)^d)⁻¹

def transfer {d : ℕ} (m : ℕ) (f : E d → ℝ) (x : E d) : ℝ :=
  ∑ a : Digit d m, weight d m * f (step a x)
end OMA.S_mo_339012
end

noncomputable section
namespace OMA.S_mo_339012
open Set MeasureTheory Filter
open scoped Topology
variable {d m : ℕ}


def correlation {d : ℕ} (m n : ℕ) (f g : E d → ℝ) :=
  (∫ x in cube d, f x*g ((expand m)^[n] x)) - (∫ x in cube d, f x)*(∫ x in cube d, g x)
end OMA.S_mo_339012
end

noncomputable section
namespace OMA.S_mo_339012
open Set
variable {X κ : Type*} [PseudoMetricSpace X] [Fintype κ]

def weighted (b : κ → X → X) (w : κ → X → ℝ) (f : X → ℝ) (x : X) :=
  ∑ i, w i x * f (b i x)
end OMA.S_mo_339012
end

noncomputable section
namespace OMA.S_mo_339012
open Set MeasureTheory Filter
open scoped Topology

def CubeTheorem (d m : ℕ) : Prop :=
  ((⋃ a : Digit d m, cell a) = cube d ∧ Pairwise (fun a b : Digit d m => Disjoint (cell a) (cell b))) ∧
  (∀ a : Digit d m, (∀ x∈cube d, step a x∈cell a ∧ expand m (step a x)=x) ∧
    (∀ y∈cell a, step a (expand m y)=y) ∧
    ∀ x y, dist (step a x) (step a y) ≤ (m:ℝ)⁻¹*dist x y) ∧
  (volume (cube d)=1 ∧ MeasurePreserving (@expand d m) (volume.restrict (cube d)) (volume.restrict (cube d))) ∧
  (∀ (f g : E d → ℝ), Continuous f → Measurable g → ∀ B : ℝ, (∀ x∈cube d, |g x| ≤ B) →
    ∀ n : ℕ, (∫ x in cube d, (transfer m)^[n] f x * g x) = ∫ y in cube d, f y * g ((expand m)^[n] y)) ∧
  (∀ (f : E d → ℝ) (K : NNReal), LipschitzWith K f → ∀ n : ℕ, ∀ x∈cube d,
    |(transfer m)^[n] f x - ∫ y in cube d, f y| ≤ K*((m:ℝ)⁻¹)^n) ∧
  (∀ f : E d → ℝ, Continuous f → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x∈cube d,
    |(transfer m)^[n] f x - ∫ y in cube d, f y| ≤ ε) ∧
  (∀ (f g : E d → ℝ) (K : NNReal), LipschitzWith K f → Measurable g → ∀ B : ℝ, 0 ≤ B →
    (∀ x∈cube d, |g x| ≤ B) → ∀ n : ℕ, |correlation m n f g| ≤ (K*((m:ℝ)⁻¹)^n)*B) ∧
  (∀ f g : E d → ℝ, IntegrableOn f (cube d) → Measurable g → ∀ B : ℝ, 0 ≤ B →
    (∀ x∈cube d, |g x| ≤ B) → Tendsto (fun n => correlation m n f g) atTop (𝓝 0))

theorem main : (∀ d m : ℕ, 1 < m → CubeTheorem d m) ∧
    ∀ (X κ : Type*) [PseudoMetricSpace X] [Fintype κ]
    (b : κ → X → X) (w : κ → X → ℝ) (f : X → ℝ)
    (ρ M K B : ℝ) (L : κ → ℝ), 0 ≤ ρ → ρ < 1 → 0 ≤ K → 0 ≤ B →
    (∀ i x y, dist (b i x) (b i y) ≤ ρ*dist x y) →
    (∀ i x, 0 ≤ w i x) → (∀ x, ∑ i,w i x ≤ M) →
    (∀ i x y, |w i x-w i y| ≤ L i*dist x y) →
    (∀ x, |f x| ≤ B) → (∀ x y, |f x-f y| ≤ K*dist x y) →
    (∀ x, |weighted b w f x| ≤ M*B) ∧
    ∀ x y, |weighted b w f x-weighted b w f y| ≤ (M*ρ*K+B*(∑ i,L i))*dist x y := by
  sorry
end OMA.S_mo_339012
end
