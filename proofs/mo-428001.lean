import OMAStatements.S_mo_428001
import Mathlib

/-! The norm closures of both bounded sets give the compact witness relation. -/

open OMA.S_mo_428001

theorem OMA.solution : type_of% @OMA.S_mo_428001.main := by
  intro E _ _ _ _ _ _ _ _ A hA
  let := FiniteDimensional.proper ℝ E
  have hj : Continuous (J (E := E)) :=
    WeakDual.continuous_of_continuous_eval fun f => f.continuous
  obtain ⟨r, hr⟩ := hA.exists_norm_le
  have hs : Bornology.IsBounded (sol A) :=
    isBounded_iff_forall_norm_le.mpr ⟨r, fun _ ⟨y, hy, hxy⟩ =>
      (norm_le_norm_of_abs_le_abs hxy).trans (hr y hy)⟩
  let F := J ∘ (Prod.fst : E × E → E)
  let K := (closure (sol A) ×ˢ closure A) ∩ {p : E × E | |p.1| ≤ |p.2|}
  have ha : Continuous (abs : E → E) := continuous_id.sup continuous_neg
  have hc : IsClosed (F '' K) :=
    (((hs.isCompact_closure.prod hA.isCompact_closure).inter_right
      (isClosed_le (ha.comp continuous_fst) (ha.comp continuous_snd))).image
      (hj.comp continuous_fst)).isClosed
  have sub : J '' sol A ⊆ F '' K := by
    rintro _ ⟨x, ⟨y, hy, hxy⟩, rfl⟩
    exact ⟨(x,y), ⟨⟨subset_closure ⟨y,hy,hxy⟩, subset_closure hy⟩,hxy⟩, rfl⟩
  intro z hz
  obtain ⟨⟨x,y⟩, ⟨⟨_,hy⟩,hxy⟩, rfl⟩ := closure_minimal sub hc hz
  exact ⟨x, ⟨y, image_closure_subset_closure_image hj ⟨y,hy,rfl⟩, hxy⟩, rfl⟩
