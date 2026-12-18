import OMAStatements.S_mo_361515

/-!
# Proof of MathOverflow 361515 (Principle of Condensation of Singularities)

Baire argument by contradiction: if every f has some i with bounded sup, the closed sets
{x | sup_j ofReal ‖φ i j x‖ ≤ M} cover V, so one has nonempty interior; it lies in the
submodule of x with (φ i j x)_j in l^∞, which is then everything, contradicting f_i.
-/

theorem OMA.solution : type_of% @OMA.S_mo_361515.main := fun 𝕜 _ V _ _ _ φ =>
  ⟨fun h => by
    by_contra! H
    let ⟨⟨i, M⟩, hM⟩ := nonempty_interior_of_iUnion_of_closed (fun p : ℕ × ℕ =>
      (lowerSemicontinuous_iSup fun j => (ENNReal.continuous_ofReal.comp
        (φ p.1 j).continuous.norm).lowerSemicontinuous).isClosed_preimage p.2)
      (Set.iUnion_eq_univ_iff.2 fun f =>
        let ⟨i, hi⟩ := H f; let ⟨M, hM⟩ := ENNReal.exists_nat_gt hi; ⟨(i, M), hM.le⟩)
    let ⟨f, hf⟩ := h i
    let ⟨C, hC⟩ := memℓp_infty_iff.1 (Submodule.eq_top_iff'.1
      (((lpSubmodule 𝕜 _ ⊤).comap (ContinuousLinearMap.pi (φ i)).toLinearMap).eq_top_of_nonempty_interior'
        (hM.mono (interior_mono fun x hx => memℓp_infty_iff.2 ⟨M, Set.forall_mem_range.2 fun j =>
          ENNReal.ofReal_le_natCast.1 ((le_iSup _ j).trans hx)⟩))) f)
    exact hf.not_lt ((iSup_le fun j => ENNReal.ofReal_le_ofReal (hC ⟨j, rfl⟩)).trans_lt
      ENNReal.ofReal_lt_top), fun ⟨f, hf⟩ i => ⟨f, hf i⟩⟩
