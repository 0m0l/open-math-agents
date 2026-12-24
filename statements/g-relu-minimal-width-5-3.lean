import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Constructions.SumProd

/-!
# Minimal width of deep ReLU networks for uniform approximation: is w_min(5,3) = 8?

Source: https://doi.org/10.5281/zenodo.25087615
Problem: https://lefttosolve.com/cs/p/g-relu-minimal-width-5-3
Adapted from the Left to Solve working text by @thatoneguy006.
-/

namespace OMA.S_g_relu_minimal_width_5_3

abbrev Vec (n : ℕ) := Fin n → ℝ

noncomputable def layer {n m : ℕ} (A : Fin m → Fin n → ℝ) (b : Vec m)
    (x : Vec n) : Vec m := fun j => b j + ∑ i, A j i * x i

/-- The last affine layer has no activation. Width counts only hidden layers. -/
inductive Net (w : ℕ) : {n m : ℕ} → (Vec n → Vec m) → Prop
  | last {n m : ℕ} (A : Fin m → Fin n → ℝ) (b : Vec m) : Net w (layer A b)
  | hidden {n k m : ℕ} (A : Fin k → Fin n → ℝ) (b : Vec k)
      (tail : Vec k → Vec m) : k ≤ w → Net w tail →
      Net w (fun x => tail fun j => max 0 (layer A b x j))

def universal (w : ℕ) : Prop :=
  ∀ f : Vec 5 → Vec 3, Continuous f → ∀ K : Set (Vec 5), IsCompact K →
    ∀ ε : ℝ, 0 < ε → ∃ g : Vec 5 → Vec 3, Net w g ∧
      ∀ x ∈ K, ∀ i : Fin 3, |g x i - f x i| < ε

/-- With the known width-eight upper bound, is seven insufficient? -/
theorem main : ¬ universal 7 := by
  sorry

end OMA.S_g_relu_minimal_width_5_3
