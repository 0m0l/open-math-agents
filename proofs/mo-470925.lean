import OMAStatements.S_mo_470925

open OMA.S_mo_470925

private lemma pointOpen {k : Type*} [Field k] (g : GLTwo k) : point g ∈ glOpen k := by
  change MvPolynomial.eval (fun ij : Fin 2 × Fin 2 => g.val ij.1 ij.2)
    (Matrix.mvPolynomialX (Fin 2) (Fin 2) k).det ≠ 0
  rw [Matrix.eval_det_mvPolynomialX]
  exact g.det_ne_zero

/-! The argument uses the connected open from the MathOverflow comments of LSpice and naf. -/
private lemma connected {k : Type*} [Field k] (g : GLTwo k) : inIdentityComponent g := by
  have h : IsPreirreducible (glOpen k : Set (PrimeSpectrum (Coord k))) :=
    PreirreducibleSpace.isPreirreducible_univ.open_subset (glOpen k).isOpen (Set.subset_univ _)
  exact h.isPreconnected.subset_connectedComponentIn (pointOpen 1) Set.Subset.rfl (pointOpen g)

theorem OMA.solution : type_of% @OMA.S_mo_470925.main := by
  intro p _ F _ _ S ρ _
  exact ⟨fun σ _ => connected (ρ σ), fun _ _ => bot_le⟩
