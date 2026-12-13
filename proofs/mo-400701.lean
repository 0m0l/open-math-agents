import OMAStatements.S_mo_400701

theorem OMA.solution : type_of% @OMA.S_mo_400701.main := by
  classical
  intro p hp F _ _ _ d hd
  let K := ZMod p
  obtain ⟨unit, hunit⟩ := IsCyclic.exists_generator (α := Fˣ)
  let g : F := unit
  have hgen : ∀ x : F, x ≠ 0 → ∃ k : ℕ, g ^ k = x := by
    intro x hx
    let u := Units.mk0 x hx
    have hu : u ∈ Submonoid.powers unit := mem_powers_iff_mem_zpowers.mpr (hunit u)
    obtain ⟨k, hk⟩ := hu
    exact ⟨k, by simpa [g, u] using congrArg (fun z : Fˣ => (z : F)) hk⟩
  have htop : Algebra.adjoin K ({g} : Set F) = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    by_cases hx : x = 0
    · exact hx.symm ▸ (Algebra.adjoin K ({g} : Set F)).zero_mem
    · obtain ⟨k, rfl⟩ := hgen x hx
      exact (Algebra.adjoin K ({g} : Set F)).pow_mem
        (Algebra.subset_adjoin (Set.mem_singleton g)) k
  let B := PowerBasis.ofAdjoinEqTop' (Algebra.IsIntegral.isIntegral (R := K) g) htop
  have hBg : B.gen = g := PowerBasis.ofAdjoinEqTop'_gen _ _
  let basis := B.basis.reindex (finCongr B.finrank.symm)
  have hb (i : Fin (Module.finrank K F)) : basis i = g ^ i.val := by
    change (B.basis.reindex (finCongr B.finrank.symm)) i = g ^ i.val
    rw [Module.Basis.reindex_apply, B.basis_eq_pow, hBg] <;> rfl
  let W := Submodule.span K (Set.range fun i => basis i ^ d)
  let h : F := g ^ d
  let H := Algebra.adjoin K ({h} : Set F)
  let C : PowerBasis K H := Algebra.adjoin.powerBasis' (Algebra.IsIntegral.isIntegral (R := K) h)
  have hCh : (C.gen : F) = h := by
    change ((Algebra.adjoin.powerBasis' (Algebra.IsIntegral.isIntegral (R := K) h)).gen : F) = h
    rw [Algebra.adjoin.powerBasis'_gen]
  have hdim : C.dim ≤ Module.finrank K F := by
    rw [← C.finrank]
    exact LinearMap.finrank_le_finrank_of_injective (f := H.val.toLinearMap) Subtype.val_injective
  have hpows (k : ℕ) : h ^ k ∈ W := by
    have hspan : Submodule.span K (Set.range C.basis) ≤ W.comap H.val.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change (C.basis i : F) ∈ W
      rw [C.basis_eq_pow, Subalgebra.coe_pow, hCh]
      let j : Fin (Module.finrank K F) := ⟨i.val, lt_of_lt_of_le i.isLt hdim⟩
      apply Submodule.subset_span
      refine ⟨j, ?_⟩
      change basis j ^ d = h ^ i.val
      rw [hb]
      exact pow_right_comm g i.val d
    have hk := hspan (C.basis.mem_span (C.gen ^ k))
    change ((C.gen ^ k : H) : F) ∈ W at hk
    simpa only [Subalgebra.coe_pow, hCh] using hk
  have heq : W = Submodule.span K (Set.range fun x : F => x ^ d) := by
    apply le_antisymm
    · exact Submodule.span_mono (by
        rintro _ ⟨i, rfl⟩
        exact ⟨basis i, rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨x, rfl⟩
      change x ^ d ∈ W
      by_cases hx : x = 0
      · rw [hx, zero_pow (Nat.ne_of_gt hd)]
        exact W.zero_mem
      · obtain ⟨k, rfl⟩ := hgen x hx
        simpa only [h, pow_right_comm g d k] using hpows k
  refine ⟨⟨basis, congrArg (fun U : Submodule K F => Module.finrank K U) heq⟩, ?_⟩
  rintro _ ⟨other, rfl⟩
  exact Submodule.finrank_mono (Submodule.span_mono (by
    rintro _ ⟨i, rfl⟩
    exact ⟨other i, rfl⟩))
