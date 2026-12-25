import Mathlib

/-!
# Symplectic Hodge star vs Riemannian/Kähler Hodge star on `Λ^2(ℝ^4)`

Source: https://mathoverflow.net/q/231684 (question body: Tseng–Yau symplectic
Hodge theory and whether there is a connection between the symplectic Hodge
star `⋆_s` and the Kähler/Riemannian Hodge star `⋆_r`).

Formalized results (exact standard Kähler model `(ℝ^4, ω, J, g)` with
`ω = e_0 ∧ e_1 + e_2 ∧ e_3` and basis `(e_0∧e_1, e_0∧e_2, e_0∧e_3, e_1∧e_2, e_1∧e_3, e_2∧e_3)`):
1. Exact defining identities of both Hodge stars:
   - Riemannian Hodge star `⋆_r(α) = (α_5, -α_4, α_3, α_2, -α_1, α_0)` satisfies
     `α ∧ ⋆_r β = ⟨α, β⟩ vol` and `⋆_r^2 = I`.
   - Brylinski symplectic Hodge star `⋆_s(α) = (α_5, -α_1, -α_2, -α_3, -α_4, α_0)`
     satisfies `α ∧ ⋆_s β = G(α, β) vol` (where `G = ω^{-1} ⊗ ω^{-1}` is the
     induced symmetric bilinear form on `Λ^2(ℝ^4)`) and `⋆_s^2 = I`.
2. Exact commutativity `⋆_s ∘ ⋆_r = ⋆_r ∘ ⋆_s` and Lefschetz decomposition
   `Λ^2(ℝ^4) = ℝ·ω ⊕ P^2` (where `α_prim = α - (Λ α / 2) ω` satisfies
   `ω ∧ α_prim = 0` and `⋆_s(α_prim) = -α_prim`, while `⋆_s(ω) = ⋆_r(ω) = ω`).
3. Exact relationship between `⋆_s` and `⋆_r` across the Kähler Hodge-type
   decomposition `P^2 = Λ^{1,1}_0 ⊕ (Λ^{2,0} ⊕ Λ^{0,2})_ℝ`:
   - On `(1,1)`-forms (`J^* α = α`, i.e., `α_1 = α_4` and `α_2 = -α_3`),
     `⋆_s(α) = ⋆_r(α)` identically!
   - On `(2,0) ⊕ (0,2)`-forms (`J^* α = -α`, i.e., `α_0 = α_5 = 0`, `α_1 = -α_4`,
     `α_2 = α_3`), `⋆_s(α) = -⋆_r(α)` identically!
   - Globally, `⋆_s(α) = ⋆_r(J^* α)` for ALL `α ∈ Λ^2(ℝ^4)`!
4. Exact Lefschetz contraction identity `Λ(L c) = 2 c` and primitive
   annihilation `Λ(α_prim) = 0`.

Not formalized: global mirror-symmetry duality between symplectic cohomology
and Kähler Hodge cohomology on Calabi–Yau manifolds.

Credit: @yhay81
-/

namespace OMA.S_mo_231684

/-- Wedge product coefficient `α ∧ β` on `Λ^2(ℝ^4)` in basis `(01, 02, 03, 12, 13, 23)`. -/
noncomputable def wedge2 (α β : Fin 6 → ℝ) : ℝ :=
  α 0 * β 5 - α 1 * β 4 + α 2 * β 3 + α 3 * β 2 - α 4 * β 1 + α 5 * β 0

/-- Induced symplectic bilinear pairing `G = ω^{-1} ⊗ ω^{-1}` on `Λ^2(ℝ^4)`. -/
noncomputable def sympG (α β : Fin 6 → ℝ) : ℝ :=
  α 0 * β 0 + α 5 * β 5 + α 1 * β 4 - α 2 * β 3 - α 3 * β 2 + α 4 * β 1

/-- Riemannian Hodge star `⋆_r` on `Λ^2(ℝ^4)`. -/
noncomputable def hodgeR (α : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![α 5, -α 4, α 3, α 2, -α 1, α 0]

/-- Brylinski symplectic Hodge star `⋆_s` on `Λ^2(ℝ^4)` for `ω = e_0 ∧ e_1 + e_2 ∧ e_3`. -/
noncomputable def hodgeS (α : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![α 5, -α 1, -α 2, -α 3, -α 4, α 0]

/-- Pullback `J^*` of the standard complex structure `J(e_0)=e_1, J(e_1)=-e_0, J(e_2)=e_3, J(e_3)=-e_2` on `Λ^2(ℝ^4)`. -/
noncomputable def jStar2 (α : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![α 0, α 4, -α 3, -α 2, α 1, α 5]

/-- Standard symplectic 2-form `ω = e_0 ∧ e_1 + e_2 ∧ e_3`. -/
def sympW : Fin 6 → ℝ :=
  ![1, 0, 0, 0, 0, 1]

/-- Dual Lefschetz contraction `Λ(α) = α_0 + α_5` on `Λ^2(ℝ^4)`. -/
noncomputable def lamOp (α : Fin 6 → ℝ) : ℝ :=
  α 0 + α 5

/-- Symplectic and Riemannian Hodge star defining identities, involutivity, commutativity, Lefschetz decomposition, and the global Kähler bridge `⋆_s = ⋆_r ∘ J^*` on `Λ^2(ℝ^4)`. -/
theorem main : (∀ α β : Fin 6 → ℝ, wedge2 α (hodgeR β) = (∑ i : Fin 6, α i * β i) ∧ hodgeR (hodgeR α) = α ∧ wedge2 α (hodgeS β) = sympG α β ∧ hodgeS (hodgeS α) = α ∧ hodgeS (hodgeR α) = hodgeR (hodgeS α)) ∧ (∀ α : Fin 6 → ℝ, let c := lamOp α / 2; let p := fun i : Fin 6 => α i - c * sympW i; α = (fun i => p i + c * sympW i) ∧ lamOp p = 0 ∧ wedge2 sympW p = 0 ∧ hodgeS p = -p ∧ hodgeS sympW = sympW ∧ hodgeR sympW = sympW ∧ lamOp (fun i => c * sympW i) = 2 * c) ∧ (∀ α : Fin 6 → ℝ, hodgeS α = hodgeR (jStar2 α) ∧ jStar2 (jStar2 α) = α ∧ (jStar2 α = α → hodgeS α = hodgeR α) ∧ (jStar2 α = -α → hodgeS α = -hodgeR α)) := by sorry

end OMA.S_mo_231684
