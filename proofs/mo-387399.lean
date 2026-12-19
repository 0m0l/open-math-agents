import OMAStatements.S_mo_387399

open OMA.S_mo_387399
open Set LieAlgebra LieModule RootPairing

theorem OMA.solution : type_of% @OMA.S_mo_387399.main := by
  classical
  intro L _ _ _ _ H _ E
  dsimp only
  let R := cartanRootSystem H
  have hroot : ∀ i : H.root, latticeSpace H (integralRoot R i) ≠ ⊥ := by
    intro i
    exact (LieSubmodule.toSubmodule_eq_bot _).not.mpr i.val.genWeightSpace_ne_bot
  have hclass : ∀ t : rootLattice R, latticeSpace H t ≠ ⊥ →
      t = 0 ∨ ∃ i : H.root, t = integralRoot R i := by
    intro t ht
    by_cases hz : t = 0
    · exact Or.inl hz
    right
    let w : Weight ℂ H L :=
      ⟨(t : Module.Dual ℂ H), fun e => ht ((LieSubmodule.toSubmodule_eq_bot _).mpr e)⟩
    have hw : w.IsNonZero := by
      intro h
      apply hz
      apply Subtype.ext
      ext x
      exact congrFun h x
    let i : H.root := ⟨w, by simpa [LieSubalgebra.root] using hw⟩
    refine ⟨i, ?_⟩
    apply Subtype.ext
    ext x
    rfl
  have hind : iSupIndep (latticeSpace H) := by
    have hn : iSupIndep (fun f : H → ℂ => (rootSpace H f).toSubmodule) :=
      LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace ℂ H L)
    exact hn.comp (f := fun t : rootLattice R => ((t : Module.Dual ℂ H) : H → ℂ))
      (fun t u h => Subtype.ext (LinearMap.ext fun x => congrFun h x))
  have htop : (⨆ t : rootLattice R, latticeSpace H t) = ⊤ := by
    have htop' : (⨆ w : Weight ℂ H L, (rootSpace H w).toSubmodule) = ⊤ :=
      LieSubmodule.iSup_toSubmodule_eq_top.mpr (iSup_genWeightSpace_eq_top' ℂ H L)
    apply top_unique
    rw [← htop', iSup_le_iff]
    intro w
    by_cases hw : w.IsZero
    · apply le_iSup_of_le (0 : rootLattice R)
      change (rootSpace H (w : H → ℂ)).toSubmodule ≤
        (rootSpace H (0 : H → ℂ)).toSubmodule
      rw [hw.eq]
    · let i : H.root := ⟨w, by simpa [LieSubalgebra.root, Weight.IsNonZero] using hw⟩
      exact le_iSup_of_le (integralRoot R i) le_rfl
  have hle : ∀ t : rootLattice R, latticeSpace H t ≤ gradedPiece H E (degree R E t) :=
    fun t => le_iSup (fun x : {x : rootLattice R // degree R E x = degree R E t} =>
      latticeSpace H x) ⟨t, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [sub_self]
    rintro ⟨j, hj, h⟩
    exact R.ne_zero j h
  · apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    · rw [iSupIndep_def]
      intro a
      have hd : Disjoint {t : rootLattice R | degree R E t = a}
          {t : rootLattice R | degree R E t ≠ a} := by
        exact Set.disjoint_left.mpr fun t ht hu => hu ht
      have hh := hind.disjoint_biSup_biSup hd
      apply Disjoint.mono _ _ hh
      · rw [gradedPiece, iSup_subtype]
        exact le_rfl
      · refine iSup₂_le fun b hb => ?_
        rw [gradedPiece]
        exact iSup_le fun t => le_iSup₂_of_le t.val (by change degree R E t.val ≠ a; rw [t.property]; exact hb) le_rfl
    · apply top_unique
      rw [← htop]
      exact iSup_le fun t => (hle t).trans (le_iSup _ _)
  · intro a c x y hx hy
    change x ∈ (⨆ t : {t : rootLattice R // degree R E t = a}, latticeSpace H t) at hx
    change y ∈ (⨆ t : {t : rootLattice R // degree R E t = c}, latticeSpace H t) at hy
    induction hx using Submodule.iSup_induction' with
    | mem t x hx =>
      induction hy using Submodule.iSup_induction' with
      | mem u y hy =>
        have e : degree R E (t.val + u.val) = a + c := by rw [map_add, t.property, u.property]
        apply Submodule.mem_iSup_of_mem (⟨t.val + u.val, e⟩ :
          {v : rootLattice R // degree R E v = a + c})
        exact lie_mem_genWeightSpace_of_mem_genWeightSpace hx hy
      | zero => simp
      | add y z hy hz ihy ihz => exact lie_add x y z ▸ Submodule.add_mem _ ihy ihz
    | zero => simp
    | add x z hx hz ihx ihz => exact add_lie x z y ▸ Submodule.add_mem _ ihx ihz
  · intro i j
    exact Submodule.Quotient.eq _
  · intro a ha
    constructor
    · intro hn
      by_contra h
      apply hn
      rw [gradedPiece, iSup_eq_bot]
      intro t
      by_contra ht
      rcases hclass t.val ht with hz | ⟨i, hi⟩
      · exact ha (by rw [← t.property, hz, map_zero])
      · exact h ⟨i, by rw [← hi, t.property]⟩
    · rintro ⟨i, hi⟩ h
      apply hroot i
      apply bot_unique
      rw [← h, ← hi]
      exact hle _
