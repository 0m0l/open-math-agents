import OMAStatements.S_arxiv_1806_08731
import Mathlib

-- ID: arxiv-1806.08731
-- UTC: 2026-12-22T16:35:54Z
-- SHA: 9d7fd1ee99d26d03aefec16b7047d5d4254b9b5f
-- Model: GPT-6

open OMA.S_arxiv_1806_08731

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_08731.main := by
  intro m hm l
  let f : Source l → Target l := fun p =>
    ⟨(l - p.val.1 - p.val.2.1 - 1, p.val.1, 1 + p.val.2.1 + p.val.2.2), by
      have h := p.property
      dsimp only
      constructor <;> omega⟩
  let g : Target l → Source l := fun p =>
    ⟨(p.val.2.1, l - 1 - p.val.1 - p.val.2.1, p.val.1 + p.val.2.1 + p.val.2.2 - l), by
      have h := p.property
      dsimp only
      omega⟩
  have left : Function.LeftInverse g f := by
    intro p
    have h := p.property
    apply Subtype.ext
    dsimp [g, f]
    exact Prod.ext rfl (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
  have right : Function.RightInverse g f := by
    intro p
    have h := p.property
    apply Subtype.ext
    dsimp [g, f]
    exact Prod.ext (by dsimp only; omega) (Prod.ext rfl (by dsimp only; omega))
  refine ⟨⟨f, g, left, right⟩, fun _ => rfl, fun _ => rfl, ?_⟩
  intro p
  have h := p.property
  change weight (f p).val = _
  dsimp [f, weight]
  omega
