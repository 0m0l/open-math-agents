import OMAStatements.S_mo_177045
import Mathlib

-- Problem: Vanishing patterns of maximal minors under column extension
-- Upstream: formal-conjectures statements/mo-177045.lean:0 (declaration OMA.S_mo_177045.main)
-- Credit: @YevhenDiachenko0 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-! Proof sketch

The `l × l` block `N = M[R, C]` is invertible, so its columns are linearly
independent; hence so are the `k` columns `C ∘ I` of the `l × k` block
`A = M[R, C ∘ I]`, and `rank A = k`. Row rank equals column rank, so the rows
of `A` span a `k`-dimensional space; `exists_linearIndependent'` extracts an
injective family of rows `a : κ → Fin l` that is linearly independent and
spans the same space, so `|κ| = k`. Reindex by `Fin k`: the resulting `k × k`
block `M[R ∘ J, C ∘ I]` has independent rows, hence is a unit, hence has
nonzero determinant.
-/

theorem OMA.solution : type_of% @OMA.S_mo_177045.main := by
  intro m n k l _ M R C I hdet
  -- the columns `C ∘ I` of the invertible block are linearly independent
  have hNu : IsUnit (M.submatrix R C) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
  have hNcols : LinearIndependent ℂ (M.submatrix R C).col :=
    Matrix.linearIndependent_cols_iff_isUnit.2 hNu
  set A : Matrix (Fin l) (Fin k) ℂ := M.submatrix R (C ∘ I) with hA
  have hAcols : LinearIndependent ℂ A.col := hNcols.comp I I.injective
  have hrank : A.rank = k := by
    have h := linearIndependent_iff_card_eq_finrank_span.1 hAcols
    rw [Set.finrank, Fintype.card_fin] at h
    rw [A.rank_eq_finrank_span_cols, ← h]
  -- so the rows span a `k`-dimensional space; extract `k` independent rows
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℂ A.row
  haveI : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = k := by
    rw [linearIndependent_iff_card_eq_finrank_span.1 hli, Set.finrank, hsp,
      ← A.rank_eq_finrank_span_row, hrank]
  let e : Fin k ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨e.toEmbedding.trans ⟨a, ha⟩, ?_⟩
  -- the chosen square block has independent rows, hence is invertible
  have hrows : LinearIndependent ℂ ((A.row ∘ a) ∘ e) := hli.comp e e.injective
  have hu : IsUnit (M.submatrix (R ∘ (e.toEmbedding.trans ⟨a, ha⟩)) (C ∘ I)) :=
    Matrix.linearIndependent_rows_iff_isUnit.1 hrows
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
