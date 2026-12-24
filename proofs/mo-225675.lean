import OMAStatements.S_mo_225675
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_225675 in
theorem OMA.S225675.cle_refl (S : CuSystem) (x : S.Carrier) : CuntzLe S x x :=
  fun s' hs => ⟨s', hs, S.iso_refl s'⟩

open OMA.S_mo_225675 in
theorem OMA.S225675.cle_trans (S : CuSystem) {x y z : S.Carrier} (h1 : CuntzLe S x y)
    (h2 : CuntzLe S y z) : CuntzLe S x z := by
  intro s' hs
  obtain ⟨t', ht, hi⟩ := h1 s' hs
  obtain ⟨u', hu, hi2⟩ := h2 t' ht
  exact ⟨u', hu, S.iso_trans hi hi2⟩

open OMA.S_mo_225675 in
theorem OMA.S225675.mono {A B : CuSystem} {F : A.Carrier → B.Carrier} (hF : IsCuMorphism A B F)
    {s t : A.Carrier} (h : CuntzLe A s t) : CuntzLe B (F s) (F t) := by
  intro y hy
  obtain ⟨s', hs', hc⟩ := hF.wb_cofinal s y hy
  obtain ⟨t', ht', hi⟩ := h s' hs'
  rcases hc with hc | hc
  · exact ⟨y, B.wb_trans (B.wb_iso_right hc (hF.map_iso hi)) (hF.map_wb ht'), B.iso_refl y⟩
  · exact ⟨F t', hF.map_wb ht', B.iso_trans hc (hF.map_iso hi)⟩

open OMA.S_mo_225675 in
def OMA.S225675.cuMap {A B : CuSystem} {F : A.Carrier → B.Carrier} (hF : IsCuMorphism A B F) :
    Cu A → Cu B :=
  Quot.lift (fun s => cuMk B (F s)) (fun _ _ h =>
    Quot.sound ⟨OMA.S225675.mono hF h.1, OMA.S225675.mono hF h.2⟩)

open OMA.S_mo_225675 in
theorem OMA.S225675.cuMap_mono {A B : CuSystem} {F : A.Carrier → B.Carrier}
    (hF : IsCuMorphism A B F) {q1 q2 : Cu A} (h : CuLe A q1 q2) :
    CuLe B (OMA.S225675.cuMap hF q1) (OMA.S225675.cuMap hF q2) := by
  induction q1 using Quot.ind
  induction q2 using Quot.ind
  exact OMA.S225675.mono hF h

open OMA.S_mo_225675 in
theorem OMA.S225675.comp {A B C : CuSystem} {F : A.Carrier → B.Carrier} {G : B.Carrier → C.Carrier}
    (hF : IsCuMorphism A B F) (hG : IsCuMorphism B C G) :
    IsCuMorphism A C (fun x => G (F x)) where
  map_iso h := hG.map_iso (hF.map_iso h)
  map_wb h := hG.map_wb (hF.map_wb h)
  wb_cofinal s y hy := by
    obtain ⟨b, hb, hc⟩ := hG.wb_cofinal (F s) y hy
    obtain ⟨s', hs', hc2⟩ := hF.wb_cofinal s b hb
    refine ⟨s', hs', ?_⟩
    rcases hc with hc | hc <;> rcases hc2 with hc2 | hc2
    · exact Or.inl (C.wb_trans hc (hG.map_wb hc2))
    · exact Or.inl (C.wb_iso_right hc (hG.map_iso hc2))
    · exact Or.inl (C.wb_iso_left (C.iso_symm hc) (hG.map_wb hc2))
    · exact Or.inr (C.iso_trans hc (hG.map_iso hc2))

theorem OMA.solution : type_of% @OMA.S_mo_225675.main := by
  open OMA.S_mo_225675 in
  refine ⟨fun S => ⟨OMA.S225675.cle_refl S, fun h1 h2 => OMA.S225675.cle_trans S h1 h2, ?_, ?_, ?_⟩,
    fun A B C F G hF hG => ⟨OMA.S225675.comp hF hG, OMA.S225675.cuMap hF, OMA.S225675.cuMap hG,
      OMA.S225675.cuMap (OMA.S225675.comp hF hG), fun _ => rfl,
      fun h => OMA.S225675.cuMap_mono hF h, fun _ => rfl,
      fun h => OMA.S225675.cuMap_mono hG h, fun _ => rfl, ?_⟩, ?_⟩
  · intro q; induction q using Quot.ind; exact OMA.S225675.cle_refl S _
  · intro q1 q2 q3 h1 h2
    induction q1 using Quot.ind
    induction q2 using Quot.ind
    induction q3 using Quot.ind
    exact OMA.S225675.cle_trans S h1 h2
  · intro q1 q2 h1 h2
    induction q1 using Quot.ind
    induction q2 using Quot.ind
    exact Quot.sound ⟨h1, h2⟩
  · intro q; induction q using Quot.ind; rfl
  · refine ⟨?_, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have h0 := congrArg (fun q => CuLe cuSysA (cuMk cuSysA ⟨1, by omega⟩) q) h
      have h1 : CuLe cuSysA (cuMk cuSysA ⟨1, by omega⟩) (cuMk cuSysA ⟨0, by omega⟩) :=
        h0.mpr (OMA.S225675.cle_refl cuSysA _)
      obtain ⟨t, ht, _⟩ := h1 ⟨0, by omega⟩ ⟨rfl, Or.inl rfl⟩
      simp [cuSysA] at ht
    · refine ⟨fun h => congrArg swap12 h, ?_, ?_⟩
      · intro x y h
        revert h; revert x y; simp only [cuSysA]; decide
      · intro s y hy
        refine ⟨⟨0, by omega⟩, ?_, Or.inr ?_⟩ <;>
        · obtain ⟨s, hs⟩ := s; obtain ⟨y, hy2⟩ := y
          interval_cases s <;> interval_cases y <;> simp_all [cuSysA, swap12]
    · intro x y h; exact congrArg incBad h
    · intro x y h; revert h; revert x y; simp only [cuSysA, cuSysB]; decide
    · intro h
      obtain ⟨s', hs', hc⟩ := h.wb_cofinal ⟨1, by omega⟩ ⟨3, by omega⟩ (Or.inr ⟨rfl, rfl⟩)
      revert hs' hc; revert s'; simp only [cuSysA, cuSysB]; decide
    · refine ⟨?_, ?_⟩ <;>
      · intro s' hs'
        exact ⟨⟨0, by omega⟩, ⟨rfl, by simp⟩, by
          revert hs'; revert s'; simp only [cuSysA]; decide⟩
    · intro h
      obtain ⟨t, ht, hi⟩ := h ⟨3, by omega⟩ (Or.inr ⟨rfl, rfl⟩)
      simp only [cuSysB] at hi ht; subst hi; simp [incBad] at ht
    · intro h
      obtain ⟨t, ht, hi⟩ := h.1 ⟨3, by omega⟩ (Or.inr ⟨rfl, rfl⟩)
      simp only [cuSysB] at hi ht; subst hi; simp [incBad] at ht
