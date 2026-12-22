import OMAStatements.S_mo_501555

open OMA.S_mo_501555
open Cardinal Ordinal Set
open scoped Cardinal

namespace OMA.P_mo_501555

lemma kinf : Cardinal.aleph0 ≤ cSucc := by
  unfold cSucc
  rw [Cardinal.two_power_aleph0]
  exact Cardinal.aleph0_le_continuum.trans (Order.le_succ _)

lemma kbig : Cardinal.continuum < cSucc := by
  unfold cSucc
  rw [Cardinal.two_power_aleph0]
  exact Order.lt_succ _

lemma kreg : Cardinal.IsRegular cSucc := by
  unfold cSucc
  rw [Cardinal.two_power_aleph0]
  exact Cardinal.isRegular_succ Cardinal.aleph0_le_continuum

lemma exists_family : HasAlmostDisjointCofinal cSucc.ord := by
  classical
  let T := cSucc.ord.ToType
  have hT : Cardinal.mk T = cSucc := Cardinal.mk_ord_toType _
  have hp : Cardinal.mk (T × T) = Cardinal.mk T := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, hT, Cardinal.mul_eq_self kinf]
  let e : T × T ≃ T := (Cardinal.eq.mp hp).some
  let X : Ordinal.{0} → Set Ordinal.{0} := fun i =>
    {x | ∃ hi : i < cSucc.ord, ∃ y : T,
      x = (e (Ordinal.ToType.mk ⟨i, hi⟩, y)).toOrd.val}
  refine ⟨X, ?_, ?_⟩
  · intro i hi
    constructor
    · rintro x ⟨hi', y, rfl⟩
      exact (e (Ordinal.ToType.mk ⟨i, hi'⟩, y)).toOrd.property
    · intro β hβ
      by_contra! hb
      let b : T := Ordinal.ToType.mk ⟨β, hβ⟩
      let g : T → Set.Iio b := fun y =>
        ⟨e (Ordinal.ToType.mk ⟨i, hi⟩, y), by
          have h := hb _ ⟨hi, y, rfl⟩
          apply (Ordinal.ToType.mk.symm.lt_iff_lt).mp
          change (e (Ordinal.ToType.mk ⟨i, hi⟩, y)).toOrd.val < (Ordinal.ToType.mk.symm b).val
          rw [show Ordinal.ToType.mk.symm b = ⟨β, hβ⟩ from OrderIso.symm_apply_apply _ _]
          exact h⟩
      have hg : Function.Injective g := by
        intro a a' ha
        exact congrArg Prod.snd (e.injective (congrArg Subtype.val ha))
      have hc := Cardinal.mk_le_of_injective hg
      rw [hT] at hc
      exact (not_lt_of_ge hc) (Cardinal.mk_Iio_toType_ord_lt b)
  · intro i j hij hj
    refine ⟨0, ?_, ?_⟩
    · rw [Cardinal.lt_ord, Ordinal.card_zero]
      exact Cardinal.aleph0_pos.trans_le kinf
    · rintro x ⟨⟨hi, y, hy⟩, ⟨hj', z, hz⟩⟩
      have h : e (Ordinal.ToType.mk ⟨i, hi⟩, y) =
          e (Ordinal.ToType.mk ⟨j, hj'⟩, z) := by
        apply Ordinal.ToType.mk.symm.injective
        apply Subtype.ext
        exact hy.symm.trans hz
      have h' := congrArg Prod.fst (e.injective h)
      have h'' := congrArg Subtype.val (Ordinal.ToType.mk.injective h')
      exact (hij.ne h'').elim

lemma not_small_cof {α : Ordinal.{0}} (ha : α < cSucc.ord)
    (hf : HasAlmostDisjointCofinal α) : ¬ α.cof ≤ Cardinal.aleph0 := by
  classical
  intro hc
  obtain ⟨s, hs, hcard⟩ := Order.exists_cof_eq α.ToType
  rw [Ordinal.cof_toType] at hcard
  obtain ⟨X, hX, hdis⟩ := hf
  let T := cSucc.ord.ToType
  have hT : Cardinal.mk T = cSucc := Cardinal.mk_ord_toType _
  have hex : ∀ (i : T) (t : s), ∃ x : α.ToType,
      x.toOrd.val ∈ X i.toOrd.val ∧ t.val.toOrd.val ≤ x.toOrd.val := by
    intro i t
    obtain ⟨x, hx, hle⟩ := (hX i.toOrd.val i.toOrd.property).2 t.val.toOrd.val t.val.toOrd.property
    refine ⟨Ordinal.ToType.mk ⟨x, (hX i.toOrd.val i.toOrd.property).1 hx⟩, ?_, ?_⟩
    · change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk _)).val ∈ _
      simpa only [OrderIso.symm_apply_apply] using hx
    · change _ ≤ (Ordinal.ToType.mk.symm (Ordinal.ToType.mk _)).val
      simpa only [OrderIso.symm_apply_apply] using hle
  choose f hfmem hfle using hex
  have hne : ∀ i j : T, i < j → f i ≠ f j := by
    intro i j hij heq
    have hij' : i.toOrd.val < j.toOrd.val := Ordinal.ToType.mk.symm.strictMono hij
    obtain ⟨δ, hδ, hbound⟩ := hdis _ _ hij' j.toOrd.property
    obtain ⟨t, ht, hle⟩ := hs (Ordinal.ToType.mk ⟨δ, hδ⟩)
    let u : s := ⟨t, ht⟩
    have hd : δ ≤ u.val.toOrd.val := by
      have h := Ordinal.ToType.mk.symm.monotone hle
      rw [OrderIso.symm_apply_apply] at h
      exact h
    have hx := hfmem i u
    have hy := hfmem j u
    rw [← heq] at hy
    exact (not_lt_of_ge (hd.trans (hfle i u))) (hbound _ ⟨hx, hy⟩)
  have hinj : Function.Injective f := by
    intro i j h
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (hne i j hij h).elim
    · exact hij
    · exact (hne j i hij h.symm).elim
  have hle : α.card ≤ Cardinal.continuum := by
    apply Order.lt_succ_iff.mp
    rw [← Cardinal.two_power_aleph0, ← cSucc, ← Cardinal.lt_ord]
    exact ha
  have h := Cardinal.mk_le_of_injective hinj
  simp only [hT, Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.mk_toType] at h
  have hpow : α.card ^ Cardinal.mk s ≤ Cardinal.continuum := by
    calc
      _ ≤ Cardinal.continuum ^ Cardinal.mk s := Cardinal.power_le_power_right hle
      _ ≤ Cardinal.continuum ^ Cardinal.aleph0 :=
        Cardinal.power_le_power_left Cardinal.continuum_ne_zero (hcard.trans_le hc)
      _ = Cardinal.continuum := Cardinal.continuum_power_aleph0
  exact kbig.not_ge (h.trans hpow)

end OMA.P_mo_501555

open OMA.P_mo_501555

theorem OMA.solution : type_of% @OMA.S_mo_501555.main := by
  have hmem : cSucc.ord ∈ {γ : Ordinal.{0} | Order.IsSuccLimit γ ∧ HasAlmostDisjointCofinal γ} :=
    ⟨Cardinal.isSuccLimit_ord kinf, exists_family⟩
  obtain ⟨α, ha, hmin⟩ := wellFounded_lt.has_min _ ⟨_, hmem⟩
  have hl : IsLeast {γ : Ordinal.{0} | Order.IsSuccLimit γ ∧ HasAlmostDisjointCofinal γ} α :=
    ⟨ha, fun x hx => le_of_not_gt (hmin x hx)⟩
  refine ⟨α, hl, ?_⟩
  rcases lt_or_eq_of_le (hl.2 hmem) with hlt | heq
  · exact lt_of_not_ge (not_small_cof hlt ha.2)
  · rw [heq, kreg.cof_ord]
    exact Cardinal.aleph0_le_continuum.trans_lt kbig
