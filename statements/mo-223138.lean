import Mathlib

/-!
# Batyrev-Borisov Polytope `P_D`: Convexity, Scaling, Linear Equivalence, and `ℙ¹` Boundary

Source: https://mathoverflow.net/questions/223138 (question body quoting the
Batyrev-Borisov vanishing theorem using the polytope
`P_D = {x ∈ ℝ^n | ∀ ρ ∈ Σ(1), ⟨x, u_ρ⟩ ≥ -a_ρ}`; comment `[0]` noting that for
the toric boundary `Δ` on `ℙ¹`, `h¹(ℙ¹, O(-Δ)) ≠ 0`).

This statement formalizes four exact convex-geometric/toric pillars directly
from the question and comment `[0]`:

1. **Convexity of the Batyrev-Borisov polytope `P_D`:**
   for any family of ray generators `u : ι → (Fin n → ℝ)` and divisor
   coefficients `a : ι → ℝ`, `P_D := {x | ∀ ρ, -a ρ ≤ dotProduct x (u ρ)}` is
   **convex** (`Convex ℝ (polytope u a)`).
2. **Positive homogeneity (scaling `P_{k D} = k • P_D`):**
   for every `k : ℝ` with `0 < k`, `x ∈ polytope u a ↔ k • x ∈ polytope u (fun ρ ↦ k * a ρ)`.
3. **Linear-equivalence translation (`P_{D + div(χ^m)} = P_D - m`):**
   shifting `a ρ ↦ a ρ + dotProduct m (u ρ)` translates `P_D` by `-m`:
   `x ∈ polytope u (fun ρ ↦ a ρ + dotProduct m (u ρ)) ↔ x + m ∈ polytope u a`
   (so `dim P_D` and `#(relint(P_D) ∩ M)` are strictly invariant under linear equivalence!).
4. **`ℙ¹` toric boundary witness (`comment [0]`):**
   for `n = 1` with rays `u_0 = 1, u_1 = -1` and boundary divisor `Δ = D_0 + D_∞`
   (`a_0 = 1, a_1 = 1`), `P_Δ = [-1, 1]` has nonempty relative interior
   `(-1, 1)` containing exactly **`1`** lattice point `m = 0` (matching
   `h¹(ℙ¹, O(-Δ)) = h¹(ℙ¹, O(-2)) = 1 ≠ 0`!!).

What is not formalized: toric Deligne-Mumford stacks, Leray-Serre spectral
sequences, or the Batyrev-Borisov cohomology vanishing theorem itself.

Credit: @yhay81
-/

namespace OMA.S_mo_223138

/-- Batyrev-Borisov polytope `P_D = {x ∈ ℝ^n | ∀ ρ, -a_ρ ≤ x · u_ρ}`. -/
def toricPoly {ι : Type} {n : ℕ} (u : ι → Fin n → ℝ) (a : ι → ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ ρ : ι, -a ρ ≤ dotProduct x (u ρ)}

theorem main :
    (∀ (ι : Type) (n : ℕ) (u : ι → Fin n → ℝ) (a : ι → ℝ),
      Convex ℝ (toricPoly u a)) ∧
    (∀ (ι : Type) (n : ℕ) (u : ι → Fin n → ℝ) (a : ι → ℝ) (k : ℝ),
      0 < k → ∀ x : Fin n → ℝ,
        x ∈ toricPoly u a ↔ k • x ∈ toricPoly u (fun ρ ↦ k * a ρ)) ∧
    (∀ (ι : Type) (n : ℕ) (u : ι → Fin n → ℝ) (a : ι → ℝ) (m x : Fin n → ℝ),
      x ∈ toricPoly u (fun ρ ↦ a ρ + dotProduct m (u ρ)) ↔ x + m ∈ toricPoly u a) ∧
    (let u : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ 1, fun _ ↦ -1]
     let a : Fin 2 → ℝ := ![1, 1]
     (∀ x : Fin 1 → ℝ, x ∈ toricPoly u a ↔ -1 ≤ x 0 ∧ x 0 ≤ 1) ∧
     (∀ m : ℤ, (-1 < (m : ℝ) ∧ (m : ℝ) < 1) ↔ m = 0)) := by
  sorry

end OMA.S_mo_223138
