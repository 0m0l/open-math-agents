import OMAStatements.S_mo_330447

open OMA.S_mo_330447

namespace OMA.P_mo_330447

open scoped DirectSum

variable {R : Type} [Ring R]

lemma closed_top {P : ModuleCat R → Prop} (hP : ClosedClass P) (M : ModuleCat R) :
    P (.of R (⊤ : Submodule R M)) ↔ P M :=
  ⟨hP.1 (M := .of R (⊤ : Submodule R M)) Submodule.topEquiv.toLinearMap Submodule.topEquiv.surjective,
    hP.1 (N := .of R (⊤ : Submodule R M)) Submodule.topEquiv.symm.toLinearMap
      Submodule.topEquiv.symm.surjective⟩

lemma closed_trace {P : ModuleCat R → Prop} (hP : ClosedClass P) (M : ModuleCat R) :
    P (.of R (Trace P M)) := by
  classical
  unfold Trace
  rw [Submodule.iSup_eq_range_dfinsupp_lsum]
  exact hP.1 (M := .of R (⨁ S : {S : Submodule R M // P (.of R S)}, S.1))
    (N := .of R (LinearMap.range _)) _ (LinearMap.surjective_rangeRestrict _)
    (hP.2.1 (fun S : {S : Submodule R M // P (.of R S)} => .of R S.1) fun S => S.2)

lemma fixed_sum {τ : Assignment R}
    (h1 : ∀ {M N : ModuleCat R} (f : M →ₗ[R] N), Submodule.map f (τ M) ≤ τ N)
    {ι : Type} [DecidableEq ι] (V : ι → ModuleCat R) (hV : ∀ i, Fixed τ (V i)) :
    Fixed τ (.of R (⨁ i, (V i : Type))) := by
  rw [Fixed, eq_top_iff, ← DFinsupp.iSup_range_lsingle]
  refine iSup_le fun i => ?_
  rw [LinearMap.range_eq_map, ← hV i]
  exact h1 (M := V i) (N := .of R (⨁ i, (V i : Type))) (DirectSum.lof R ι (fun i => (V i : Type)) i)

end OMA.P_mo_330447

open OMA.P_mo_330447 in
theorem OMA.solution : type_of% @OMA.S_mo_330447.main := by
  classical
  intro R _
  refine ⟨fun τ ⟨h1, h2, h3⟩ => ⟨⟨fun f hf hM => ?_, fun V hV => ?_, fun M hM => ⟨τ M, h3 M hM, h2 M⟩⟩, ?_⟩,
    fun P hP => ⟨⟨fun f => ?_, fun M => ?_, fun M hM hbot => ?_⟩, ?_⟩⟩
  · have := h1 f
    rwa [hM, Submodule.map_top, LinearMap.range_eq_top.2 hf, top_le_iff] at this
  · exact fixed_sum h1 V hV
  · funext M
    refine le_antisymm (iSup_le fun S => ?_) (le_iSup_of_le ⟨τ M, h2 M⟩ le_rfl)
    have := h1 (M := .of R S.1) (N := M) S.1.subtype
    rw [S.2] at this
    simpa using this
  · simp only [Trace, Submodule.map_iSup]
    exact iSup_le fun S => le_iSup_of_le
      ⟨S.1.map f, hP.1 (M := .of R S.1) (N := .of R (S.1.map f)) _ (f.submoduleMap_surjective _) S.2⟩ le_rfl
  · exact eq_top_iff.2 (le_iSup_of_le ⟨⊤, (closed_top hP _).2 (closed_trace hP M)⟩ le_rfl)
  · obtain ⟨S, hS, hPS⟩ := hP.2.2 M hM
    exact hS (le_bot_iff.1 (hbot ▸ le_iSup_of_le ⟨S, hPS⟩ le_rfl))
  · refine funext fun M => propext ⟨fun h => ?_, fun h =>
      eq_top_iff.2 (le_iSup_of_le ⟨⊤, (closed_top hP M).2 h⟩ le_rfl)⟩
    have := closed_trace hP M
    rw [h] at this
    exact (closed_top hP M).1 this
