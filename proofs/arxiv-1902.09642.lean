import OMAStatements.S_arxiv_1902_09642
import Mathlib

/-!
# The symmetries of a Julia set form a closed set

The idea, in three steps.
1. The Julia set `J` is closed.
2. A rotation `g` satisfies `g '' J = J` exactly when `g` and `g⁻¹` both send `J` into `J`.
3. For a fixed point `z`, "`g z ∈ J`" is a closed condition on `g`, because evaluating a rotation
   at `z` is continuous. So the symmetries are an intersection of closed sets.

The argument does not use that `R` is rational.
-/

open OMA.S_arxiv_1902_09642
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_09642.main := by
  intro R _
  -- Step 1. The complement of `J` is open: a neighbourhood on which the iterates are
  -- equicontinuous works for every point inside it.
  have J_closed : IsClosed (julia R) := by
    rw [julia, isClosed_compl_iff, isOpen_iff_forall_mem_open]
    rintro z ⟨U, U_open, z_mem, equi⟩
    exact ⟨U, fun _ w_mem => ⟨U, U_open, w_mem, equi⟩, U_open, z_mem⟩
  -- Step 2. Rewrite "symmetry" as two "maps `J` into `J`" conditions, one for `g`, one for `g⁻¹`.
  have split : symmetries R =
      (⋂ z ∈ julia R, (fun g : Rotation => g.1.1 z) ⁻¹' julia R) ∩
      (⋂ z ∈ julia R, (fun g : Rotation => g.1.2 z) ⁻¹' julia R) := by
    -- A rotation is the action of a matrix `M`, so `g '' J` is `M • J`.
    ext ⟨_, M, rfl⟩
    -- `M • J = J` is two inclusions, and `J ⊆ M • J` is the same as `M⁻¹ • J ⊆ J`.
    simp [symmetries, evaluation, Set.Subset.antisymm_iff, Set.subset_smul_set_iff,
      Set.smul_set_subset_iff]
    -- What remains differs only in how the matrix action is written.
    intro
    rfl
  -- Step 3. Each condition "`g z ∈ J`" is the preimage of a closed set under a continuous map.
  rw [split]
  apply IsClosed.inter <;> apply isClosed_biInter <;> intro z _ <;>
    apply J_closed.preimage <;> fun_prop
