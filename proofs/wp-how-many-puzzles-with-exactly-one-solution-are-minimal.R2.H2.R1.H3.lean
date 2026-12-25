import OMAReductions.R_wp_how_many_puzzles_with_exactly_one_solution_are_minimal_R2_H2_R1
import Mathlib

-- Credit: @pankajarm

open OMA.S_wp_how_many_puzzles_with_exactly_one_solution_are_minimal

theorem OMA.solution : OMA.R_wp_how_many_puzzles_with_exactly_one_solution_are_minimal_R2_H2_R1.H3 := by
  rintro hact ⟨row, hrow⟩
  let M := {p : Puzzle // IsMinimal p}
  let N := {p : Puzzle // IsMinimal p ∧
    ∃ g : Grid, IsSolution p g ∧ ∀ j, g (0, j) = j}
  let f : Equiv.Perm Digit × N → M := fun z =>
    ⟨fun c => (z.2.val c).map z.1, (hact z.1 z.2.val).1 z.2.property.1⟩
  -- The completed row recovers the permutation, even if the row contains no clues.
  have recover (z : Equiv.Perm Digit × N) : row (f z) = z.1 := by
    obtain ⟨g, hg, hfirst⟩ := z.2.property.2
    have h : IsSolution (f z).val (z.1 ∘ g) := (hact z.1 z.2.val).2 g hg
    ext j
    rw [hrow (f z) _ h j, Function.comp_apply, hfirst]
  have hinj : Function.Injective f := by
    rintro ⟨e, p⟩ ⟨e', p'⟩ h
    have he : e = e' := (recover (e, p)).symm.trans ((congrArg row h).trans (recover (e', p')))
    subst e'
    have hp : p = p' := by
      apply Subtype.ext
      funext c
      apply Option.map_injective e.injective
      exact congrArg (fun z : M => z.val c) h
    rw [hp]
  -- Relabel by the inverse completed row to obtain the normalized puzzle.
  have hsurj : Function.Surjective f := by
    intro p
    obtain ⟨g, hg, _⟩ := p.property.1
    let e := row p
    let q : N := ⟨fun c => (p.val c).map e.symm, (hact e.symm p.val).1 p.property,
      e.symm ∘ g, (hact e.symm p.val).2 g hg, fun j => by
        rw [Function.comp_apply, ← hrow p g hg j]
        exact e.symm_apply_apply j⟩
    refine ⟨(e, q), ?_⟩
    apply Subtype.ext
    funext c
    change ((p.val c).map e.symm).map e = p.val c
    cases p.val c <;> simp
  have hcount : Nat.card (Equiv.Perm Digit) = 362880 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  change Nat.card M = 362880 * Nat.card N
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩), Nat.card_prod, hcount]
