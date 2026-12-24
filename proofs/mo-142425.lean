import OMAStatements.S_mo_142425

open OMA.S_mo_142425

theorem OMA.solution : type_of% @OMA.S_mo_142425.main := by
  have forward (P : CohomologyProfile) (m : Int) :
      ModuleRegular P m → SheafRegular P m := by
    intro h j hj d hd
    rw [P.serre_comparison j hj d]
    exact h (j + 1) d (by omega)
  have gap (P : CohomologyProfile) (m : Int) :
      ModuleRegular P m ↔ SheafRegular P m ∧
        (∀ d : Int, d > m → P.dimH 0 d = 0) ∧
        (∀ d : Int, d ≥ m → P.dimH 1 d = 0) := by
    constructor
    · intro h
      exact ⟨forward P m h, fun d hd => h 0 d (by omega),
        fun d hd => h 1 d (by omega)⟩
    · rintro ⟨hs, h0, h1⟩ i d hd
      match i with
      | 0 => exact h0 d (by omega)
      | 1 => exact h1 d (by omega)
      | k + 2 =>
        rw [← P.serre_comparison (k + 1) (by omega) d]
        exact hs (k + 1) (by omega) d (by omega)
  have lower (P : CohomologyProfile) (r : Int)
      (hne : P.dimSheafH 0 (r - 1) ≠ 0) :
      ∀ m : Int, m < r → ¬ ModuleRegular (truncateProfile P r) m := by
    intro m hm h
    have hz := h 1 (r - 1) (by omega)
    apply hne
    simpa [truncateProfile, show r - 1 < r by omega] using hz
  refine ⟨forward, gap, ?_, fun P r => ⟨fun _ => Iff.rfl, lower P r⟩, ?_⟩
  · intro P h0 h1 m
    exact ⟨forward P m, fun hs =>
      (gap P m).mpr ⟨hs, fun d _ => h0 d, fun d _ => h1 d⟩⟩
  · intro r hr
    let P : CohomologyProfile := {
      dimH := fun i d => if i = 2 ∧ d = -1 then 1 else 0
      dimSheafH := fun j d => if j = 0 ∨ (j = 1 ∧ d = -1) then 1 else 0
      dimMod := fun _ => 1
      serre_comparison := by
        intro j hj d
        simp [show j ≠ 0 by omega]
      exact_euler := by intro d; simp
    }
    have hs : SheafRegular P 1 := by
      intro j hj d hd
      exact if_neg (by omega)
    refine ⟨truncateProfile P r, hs, ?_, (gap _ r).mpr ?_, lower P r (by simp [P])⟩
    · intro h
      have hz := h 1 (by decide) (-1) (by decide)
      simp [truncateProfile, P] at hz
    · refine ⟨?_, fun _ _ => rfl, ?_⟩
      · intro j hj d hd
        exact hs j hj d (by omega)
      · intro d hd
        simp [truncateProfile, show ¬ d < r by omega]
