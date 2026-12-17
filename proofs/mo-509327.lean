import OMAStatements.S_mo_509327

namespace OMA.S_mo_509327

lemma curveLt_irrefl (C : Set (ℝ × ℝ)) : ¬ CurveLt C C := by
  rintro ⟨⟨x, ⟨p, hp, rfl⟩, -⟩, h⟩
  exact lt_irrefl _ (h p.1 p.2 p.2 hp hp)

lemma curveLt_asymm (C C' : Set (ℝ × ℝ)) : CurveLt C C' → ¬ CurveLt C' C := by
  rintro ⟨⟨x, ⟨p, hp, rfl⟩, ⟨q, hq, hpq⟩⟩, h⟩ ⟨-, h'⟩
  have h1 := h p.1 p.2 q.2 hp (by rw [← hpq]; exact hq)
  have h2 := h' p.1 q.2 p.2 (by rw [← hpq]; exact hq) hp
  exact lt_asymm h1 h2

lemma key {T W : Type} [LinearOrder T] [WellFoundedLT T] [LinearOrder W] (g : T → W)
    (e : W → ℝ) (he : Function.Injective e) (ψ : W → T → ℝ)
    (hψ : ∀ w t t', g t ≤ w → g t' ≤ w → t < t' → ψ w t < ψ w t') :
    ∃ U : Set (Set (ℝ × ℝ)),
        (∀ C ∈ U, IsCurve C) ∧
        (∀ C ∈ U, ∀ C' ∈ U, Prod.fst '' C ⊆ Prod.fst '' C' ∨ Prod.fst '' C' ⊆ Prod.fst '' C) ∧
        (∀ C ∈ U, ∀ C' ∈ U, C ≠ C' → CurveLt C C' ∨ CurveLt C' C) ∧
        ∃ hwo : IsWellOrder U (fun C C' => CurveLt C.1 C'.1),
          @Ordinal.type U (fun C C' => CurveLt C.1 C'.1) hwo = Ordinal.type ((· < ·) : T → T → Prop) := by
  let C : T → Set (ℝ × ℝ) := fun t => (fun w => (e w, ψ w t)) '' Set.Ici (g t)
  have hproj : ∀ t, Prod.fst '' C t = e '' Set.Ici (g t) := by
    intro t; simp only [C, Set.image_image]
  have hlt : ∀ t t', t < t' → CurveLt (C t) (C t') := by
    intro t t' htt
    refine ⟨⟨e (max (g t) (g t')), ?_, ?_⟩, ?_⟩
    · rw [hproj]; exact ⟨_, le_max_left _ _, rfl⟩
    · rw [hproj]; exact ⟨_, le_max_right _ _, rfl⟩
    · rintro x y y' ⟨w, hw, hwe⟩ ⟨w', hw', hwe'⟩
      simp only [Prod.mk.injEq] at hwe hwe'
      have : w = w' := he (hwe.1.trans hwe'.1.symm)
      subst this
      rw [← hwe.2, ← hwe'.2]
      exact hψ w t t' hw hw' htt
  have hiff : ∀ t t', CurveLt (C t) (C t') ↔ t < t' := by
    intro t t'
    refine ⟨fun h => ?_, hlt t t'⟩
    rcases lt_trichotomy t t' with h1 | rfl | h1
    · exact h1
    · exact absurd h (curveLt_irrefl _)
    · exact absurd (hlt _ _ h1) (curveLt_asymm _ _ h)
  have hinj : Function.Injective C := by
    intro t t' h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · have := hlt _ _ h1; rw [h] at this; exact curveLt_irrefl _ this
    · have := hlt _ _ h1; rw [h] at this; exact curveLt_irrefl _ this
  refine ⟨Set.range C, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩ x y₁ y₂ ⟨w, hw, hwe⟩ ⟨w', hw', hwe'⟩
    simp only [Prod.mk.injEq] at hwe hwe'
    have : w = w' := he (hwe.1.trans hwe'.1.symm)
    subst this
    rw [← hwe.2, ← hwe'.2]
  · rintro _ ⟨t, rfl⟩ _ ⟨t', rfl⟩
    rw [hproj, hproj]
    rcases le_total (g t) (g t') with h | h
    · right; exact Set.image_mono (Set.Ici_subset_Ici.mpr h)
    · left; exact Set.image_mono (Set.Ici_subset_Ici.mpr h)
  · rintro _ ⟨t, rfl⟩ _ ⟨t', rfl⟩ hne
    rcases lt_trichotomy t t' with h1 | rfl | h1
    · exact Or.inl (hlt _ _ h1)
    · exact absurd rfl hne
    · exact Or.inr (hlt _ _ h1)
  · let emb : ((· < ·) : T → T → Prop) ↪r (fun A B : Set.range C => CurveLt A.1 B.1) :=
      ⟨⟨fun t => ⟨C t, t, rfl⟩, fun a b h => hinj (congrArg Subtype.val h)⟩,
        fun {a b} => hiff a b⟩
    let iso := RelIso.ofSurjective emb (by rintro ⟨_, t, rfl⟩; exact ⟨t, rfl⟩)
    have : IsWellOrder (Set.range C) (fun A B : Set.range C => CurveLt A.1 B.1) :=
      RelEmbedding.isWellOrder iso.symm.toRelEmbedding
    exact ⟨this, (RelIso.ordinalType_congr iso).symm⟩

end OMA.S_mo_509327

theorem OMA.solution : type_of% @OMA.S_mo_509327.main := by
  intro α hα
  have hcard : α.card ≤ Cardinal.aleph 1 := by
    have h := Cardinal.lt_ord.mp hα
    have h2 : Cardinal.aleph.{0} 2 = Order.succ (Cardinal.aleph 1) := by
      rw [← Cardinal.aleph_succ]; norm_num
    rw [h2] at h
    exact Order.lt_succ_iff.mp h
  let W := (Cardinal.aleph.{0} 1).ord.ToType
  obtain ⟨g⟩ : Nonempty (α.ToType ↪ W) := by
    rw [← Cardinal.le_def, Cardinal.mk_toType, Cardinal.mk_ord_toType]; exact hcard
  obtain ⟨e⟩ : Nonempty (W ↪ ℝ) := by
    rw [← Cardinal.le_def, Cardinal.mk_ord_toType, Cardinal.mk_real]
    exact Cardinal.aleph_one_le_continuum
  have hcount : ∀ w : W, {t : α.ToType | g t ≤ w}.Countable := by
    intro w
    have hI : (Set.Iic w).Countable := by
      rw [← Set.Iio_insert]
      refine Set.Countable.insert _ ?_
      rw [Cardinal.countable_iff_lt_aleph_one]
      exact Cardinal.mk_Iio_toType_ord_lt w
    exact hI.preimage g.injective
  have hφ : ∀ w : W, Nonempty ({t : α.ToType | g t ≤ w} ↪o ℝ) := by
    intro w
    have := (hcount w).to_subtype
    exact Order.embedding_from_countable_to_dense _ _
  let φ := fun w => Classical.choice (hφ w)
  let ψ : W → α.ToType → ℝ := fun w t =>
    if h : g t ≤ w then φ w ⟨t, h⟩ else 0
  obtain ⟨U, h1, h2, h3, hwo, hty⟩ := OMA.S_mo_509327.key (T := α.ToType) g e e.injective ψ
    (by
      intro w t t' ht ht' htt
      simp only [ψ, dif_pos ht, dif_pos ht']
      exact (φ w).strictMono (show (⟨t, ht⟩ : {t : α.ToType | g t ≤ w}) < ⟨t', ht'⟩ from htt))
  exact ⟨U, h1, h2, h3, hwo, hty.trans (Ordinal.type_toType α)⟩
