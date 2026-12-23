import OMAStatements.S_mo_488236
import Mathlib.Data.Fintype.Prod

/-!
Disproof, following the MathOverflow answer of 18 June 2026. Let `Q = {1, 2}` be the trivial
quandle (`i * j = j`), `S = {1, 2}` and `σ = (1 2)`. Put `β_{1,2} = σ` and `β_{i,j} = 1`
otherwise, and `β'_{i,j} = β_{σ i, σ j}`. Both are cocycles (all values commute), and
`(i, s) ↦ (σ i, s)` is an isomorphism from `Q ×_β S` to `Q ×_{β'} S`. If `γ` made them
cohomologous, then `σ = β'_{2,1} = γ(2 * 1) β_{2,1} γ(1)⁻¹ = γ(1) γ(1)⁻¹ = 1`, a contradiction.
Here `1 = false`, `2 = true`; all finite checks are done by decide.
-/

open OMA.S_mo_488236

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488236.main) := fun H =>
  let s := Equiv.swap false true
  let ⟨_, h⟩ := H Bool Bool (fun _ y => y) ⟨by decide, by decide, by decide⟩ (fun x y => if !x && y then s else 1) (fun x y => if x && !y then s else 1) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨s.prodCongr 1, by decide⟩
  by simpa [s] using congr($(h true false) false)
