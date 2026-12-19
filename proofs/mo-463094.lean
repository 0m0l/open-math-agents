import OMAStatements.S_mo_463094
import Mathlib

/-!
At each stage, index its predecessors by ordinals below the first uncountable ordinal.
At a given coordinate take the supremum of the successors of the earlier values
whose indices are smaller than that coordinate.
-/

open OMA.S_mo_463094 Ordinal Order in
theorem OMA.solution : type_of% @OMA.S_mo_463094.main := by
  classical
  let W := Set.Iio (omega 1 : Ordinal.{0})
  have ct (a : Ordinal.{0}) (ha : a < omega 1) : Countable (Set.Iio a) := by
    have hc : Countable a.ToType := Cardinal.mk_le_aleph0_iff.mp (by
      rw [Cardinal.mk_toType]
      exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp ha))
    exact (ToType.mk (o := a)).injective.countable
  have grow (a : Ordinal.{0}) (F : ∀ b, b < a → W → W) :
      ∃ t : W → W, ∀ b (hb : b < a), a < omega 2 → ∃ d : W,
        ∀ γ : W, d < γ → F b hb γ < t γ := by
    by_cases ha : a < omega 2
    · have hcard : Cardinal.mk a.ToType ≤ Cardinal.mk (omega 1 : Ordinal.{0}).ToType := by
        rw [Cardinal.mk_toType, Cardinal.mk_toType, card_omega]
        apply (lt_succ_iff).mp
        rw [Cardinal.succ_aleph, one_add_one_eq_two]
        exact Cardinal.lt_omega_iff_card_lt.mp ha
      let e := (Cardinal.le_def _ _ |>.mp hcard).some
      let ix : Set.Iio a ↪ W := ToType.mk.toEquiv.toEmbedding.trans
        (e.trans ToType.mk.symm.toEquiv.toEmbedding)
      let J (γ : W) := {i : Set.Iio a // ix i < γ}
      have jc (γ : W) : Countable (J γ) := by
        have := ct γ.val γ.property
        let embed (i : J γ) : Set.Iio γ.val := ⟨(ix i.val).val, i.property⟩
        have hinj : Function.Injective embed := fun i j h => Subtype.ext
          (ix.injective (Subtype.ext (congrArg (fun z : Set.Iio γ.val => z.val) h)))
        exact hinj.countable
      let val (γ : W) (i : J γ) := succ (F i.val.val i.val.property γ).val
      let t (γ : W) : W := ⟨⨆ i : J γ, val γ i,
        Ordinal.iSup_lt_omega_one (fun i => (Cardinal.isSuccLimit_omega 1).succ_lt
          (F i.val.val i.val.property γ).property)⟩
      refine ⟨t, fun b hb _ => ⟨ix ⟨b, hb⟩, ?_⟩⟩
      intro γ h
      exact (lt_succ (F b hb γ).val).trans_le (Ordinal.le_iSup (val γ) (⟨⟨b, hb⟩, h⟩ : J γ))
    · exact ⟨fun γ => γ, fun _ _ h => (ha h).elim⟩
  let step (a : Ordinal.{0}) (F : ∀ b, b < a → W → W) := (grow a F).choose
  let G : Ordinal.{0} → W → W := Ordinal.lt_wf.fix step
  let g (a γ : Ordinal.{0}) := if h : γ < omega 1 then (G a ⟨γ, h⟩).val else 0
  refine ⟨g, ?_, ?_⟩
  · intro a _ γ h
    unfold g
    split
    · exact (G a ⟨γ, h⟩).property
    · contradiction
  · intro b a hb ha
    obtain ⟨d, hd⟩ := (grow a (fun c _ => G c)).choose_spec b hb ha
    have eqn : G a = step a (fun c _ => G c) := WellFounded.fix_eq _ _ _
    apply (ct (succ d.val) ((Cardinal.isSuccLimit_omega 1).succ_lt d.property)).to_set.mono
    rintro γ ⟨hγ, hn⟩
    change γ < succ d.val
    apply lt_succ_of_le
    by_contra! h
    apply hn
    simp only [g, dif_pos hγ, eqn]
    exact hd ⟨γ, hγ⟩ h
