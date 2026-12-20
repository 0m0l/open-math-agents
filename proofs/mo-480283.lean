import OMAStatements.S_mo_480283
import Mathlib

-- Problem: mo-480283
-- Upstream: https://mathoverflow.net/questions/480283
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_480283
open OMA.S_mo_480283 CategoryTheory CategoryTheory.Limits

noncomputable def shear (t : ℝ) : Plane ≃ₗ[ℝ] Plane where
  toFun v := (v.1 + t * v.2, v.2)
  invFun v := (v.1 - t * v.2, v.2)
  left_inv v := by simp
  right_inv v := by simp
  map_add' v w := by ext <;> simp; ring
  map_smul' c v := by ext <;> simp; ring

theorem obstruction : Obstruction := by
  refine ⟨shear, ?_, ?_, ?_⟩
  · let L := (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have h : (fun t => (shear t).toLinearMap.toContinuousLinearMap) =
        fun t : ℝ => ContinuousLinearMap.id ℝ Plane + t • L := by
      funext t
      apply ContinuousLinearMap.ext
      intro v
      change (v.1 + t * v.2, v.2) = (v.1 + t * v.2, v.2 + t * 0)
      simp
    rw [h]
    exact continuous_const.add (continuous_id.smul continuous_const)
  · apply LinearEquiv.ext
    intro v
    change (v.1 + 0 * v.2, v.2) = v
    simp
  · intro W Z hW p q e he
    rintro ⟨r, hr⟩
    obtain ⟨w⟩ := hW
    obtain ⟨ha,hb⟩ := hr (0,1) w
    have h := congrArg (fun x : Plane × W => x.1.1) (he (ha.trans hb.symm))
    change (0 : ℝ) = 0 + 1 * 1 - 1 * (-1) at h
    norm_num at h

variable {C A : Type*} [Category C] [HasZeroMorphisms C] [HasZeroObject C]
  [HasBinaryBiproducts C] [AddCommGroup A] {w : Values C A}

omit [HasZeroObject C] in
theorem compareZero (hw : TripleLaws w) {P N Z M P' N' Z' M' : C}
    (f : P ⊞ N ≅ Z ⊞ M) (g : P' ⊞ N' ≅ Z' ⊞ M')
    (a : P ≅ P') (b : N ≅ N') (z : IsZero Z) (z' : IsZero Z') :
    w P N Z M f = w P' N' Z' M' g := by
  let d : M ≅ M' := isoZeroBiprod z ≪≫ f.symm ≪≫ biprod.mapIso a b ≪≫ g ≪≫
    (isoZeroBiprod z').symm
  apply hw.1 _ _ _ _ _ _ _ _ f g a b (z.iso z') d
  apply biprod.hom_ext
  · apply z'.eq_of_tgt
  · have h : (biprod.snd : Z ⊞ M ⟶ M) ≫ biprod.inr = 𝟙 _ :=
      (isoZeroBiprod (Y := M) z).inv_hom_id
    simp [d, reassoc_of% h]

open scoped ZeroObject

theorem classify (hw : TripleLaws w) :
    ∃! k : C → A, SplitAdditive k ∧
      ∀ (P N Q M : C) (f : P ⊞ N ≅ Q ⊞ M), w P N Q M f = k P - k Q := by
  let z := isZero_zero C
  let zz := (biprod_isZero_iff (0 : C) 0).mpr ⟨z,z⟩
  let e (P N : C) : P ⊞ N ≅ (0 : C) ⊞ (P ⊞ N) := isoZeroBiprod z
  let k (P : C) := w P 0 0 (P ⊞ 0) (e P 0)
  have hid (N : C) : w 0 N 0 N (Iso.refl _) = 0 := by
    have h := hw.2.2 0 N 0 N 0 N (Iso.refl _) (Iso.refl _)
    simp at h
    exact h
  have hn (P N : C) : w P N 0 (P ⊞ N) (e P N) = k P := by
    have h := hw.2.1 P 0 0 (P ⊞ 0) 0 N 0 N (e P 0) (Iso.refl _)
    rw [hid, add_zero] at h
    exact (compareZero hw (e P N) _ (isoBiprodZero z) (isoZeroBiprod z) z zz).trans h
  refine ⟨k, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro X Y i
    exact compareZero hw (e X 0) (e Y 0) i (Iso.refl _) z z
  · intro X Y
    have h := hw.2.1 X 0 0 (X ⊞ 0) Y 0 0 (Y ⊞ 0) (e X 0) (e Y 0)
    exact (compareZero hw (e (X ⊞ Y) 0) _ (Iso.refl _) (isoZeroBiprod z) z zz).trans h
  · intro P N Q M f
    apply eq_sub_iff_add_eq.mpr
    rw [← hn Q M, hw.2.2, ← hn P N]
    exact compareZero hw _ _ (Iso.refl _) (Iso.refl _) z z
  · rintro l ⟨hl, h⟩
    have hzero : l 0 = 0 := by
      have ht := hl.2 0 0
      rw [← hl.1 0 _ (isoZeroBiprod z)] at ht
      simpa using ht
    funext P
    unfold k
    rw [h, hzero, sub_zero]

end OMA.Aux_mo_480283

open OMA.S_mo_480283 OMA.Aux_mo_480283 CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_480283.main := by
  refine ⟨obstruction, ?_⟩
  intro C A _ _ _ _ _ w
  refine ⟨classify, ?_⟩
  rintro ⟨k, ⟨hk, h⟩, _⟩
  refine ⟨?_, ?_, ?_⟩
  · intro P N Q M P' N' Q' M' f g a b c d _
    rw [h, h, hk.1 P P' a, hk.1 Q Q' c]
  · intro P N Q M R S T U f g
    rw [h, h, h, hk.2, hk.2]
    abel
  · intro P N Q M R S f g
    rw [h, h, h]
    abel
