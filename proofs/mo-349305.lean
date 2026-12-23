import OMAStatements.S_mo_349305

open OMA.S_mo_349305
open Module


theorem OMA.solution : type_of% @OMA.S_mo_349305.main := by
  intro A P _ _ s ι _ _ b c
  let N := LinearMap.range s
  let e := b.equiv c (Equiv.refl ι)
  let f : P →ₗ[ℤ] P := N.subtype.comp e.toLinearMap
  have det : (LinearMap.det f).natAbs = Nat.card (P ⧸ N) := by
    letI := Module.Free.of_basis b
    letI := Module.Finite.of_basis b
    exact N.natAbs_det_equiv e
  have lift : ∀ i, ∃ a, s a = f (b i) := fun i => (e (b i)).property
  choose v hv using lift
  have att : (b.det (s ∘ v)).natAbs = Nat.card (P ⧸ N) := by
    have he : s ∘ v = f ∘ b := funext hv
    rw [he, b.det_comp, b.det_self, mul_one, det]
  have div (w : ι → A) : Nat.card (P ⧸ N) ∣ (b.det (s ∘ w)).natAbs := by
    let u : ι → P := fun i => e.symm (s.rangeRestrict (w i))
    have he : s ∘ w = f ∘ u := by
      funext i
      change s (w i) = (e (e.symm (s.rangeRestrict (w i))) : N).val
      rw [e.apply_symm_apply]
      rfl
    rw [he, b.det_comp, Int.natAbs_mul, det]
    exact dvd_mul_right _ _
  refine ⟨⟨v, att⟩, fun d => ⟨fun hd w => dvd_trans hd (div w), ?_⟩, ?_⟩
  · intro h
    rw [← att]
    exact h v
  · have one : Nat.card (P ⧸ N) = 1 ↔ Function.Surjective s := by
      change N.toAddSubgroup.index = 1 ↔ _
      rw [AddSubgroup.index_eq_one, ← LinearMap.range_eq_top]
      exact ⟨fun h => by
        apply top_unique
        intro x _
        change x ∈ N.toAddSubgroup
        rw [h]
        trivial, fun h => by simp [N, h]⟩
    constructor
    · exact fun hs => ⟨v, att.trans (one.mpr hs)⟩
    · rintro ⟨w, hw⟩
      exact one.mp (Nat.eq_one_of_dvd_one (hw ▸ div w))
