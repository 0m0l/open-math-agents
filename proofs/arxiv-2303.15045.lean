import OMAStatements.S_arxiv_2303_15045
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_15045.main := by
  intro A X hX hat hneg hconj hex
  have hall : ∀ φ : OMA.S_arxiv_2303_15045.Formula A, φ ∈ X := by
    intro φ
    induction φ with
    | atom a => exact hat a
    | neg φ ih => exact hneg _ ih
    | conj φ ψ ih1 ih2 => exact hconj _ ih1 _ ih2
    | ex m φ ih => exact hex m φ ih
  exact Set.Subset.antisymm hX (fun φ _ => hall φ)
