import OMAStatements.S_mo_440030

open OMA.S_mo_440030

theorem OMA.solution : type_of% @OMA.S_mo_440030.main := by
  intro L
  let periods : ℂ × ℂ →+ (ℂ ⧸ P L) × (ℂ ⧸ Q L) :=
    (QuotientAddGroup.mk' (P L)).prodMap (QuotientAddGroup.mk' (Q L))
  have addition_periods (x : ℂ × ℂ) :
      addition L (periods x) = QuotientAddGroup.mk' L x := by
    change QuotientAddGroup.mk' L (x.1, 0) + QuotientAddGroup.mk' L (0, x.2) = _
    rw [← map_add]
    congr 1
    exact Prod.ext (add_zero _) (zero_add _)
  have periods_surjective : Function.Surjective periods := by
    rintro ⟨a, b⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (P L) a
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (Q L) b
    exact ⟨(x, y), rfl⟩
  let restrict : L →+ (addition L).ker :=
    (periods.comp L.subtype).codRestrict (addition L).ker fun x => by
      change addition L (periods x.val) = 0
      rw [addition_periods]
      exact (QuotientAddGroup.eq_zero_iff x.val).2 x.property
  have restrict_surjective : Function.Surjective restrict := by
    intro y
    obtain ⟨x, hx⟩ := periods_surjective y.val
    have hy : addition L y.val = 0 := y.property
    have hxL : x ∈ L := (QuotientAddGroup.eq_zero_iff x).1
      ((addition_periods x).symm.trans (hx ▸ hy))
    exact ⟨⟨x, hxL⟩, Subtype.ext hx⟩
  have restrict_ker : restrict.ker = splitPeriods L := by
    rw [AddMonoidHom.ker_codRestrict]
    ext x
    change (QuotientAddGroup.mk' (P L) x.val.1, QuotientAddGroup.mk' (Q L) x.val.2) =
      (0, 0) ↔ x.val.1 ∈ P L ∧ x.val.2 ∈ Q L
    rw [Prod.mk.injEq]
    exact and_congr (QuotientAddGroup.eq_zero_iff _) (QuotientAddGroup.eq_zero_iff _)
  let e : (addition L).ker ≃+ (L ⧸ splitPeriods L) :=
    (QuotientAddGroup.quotientKerEquivOfSurjective restrict restrict_surjective).symm.trans
      (QuotientAddGroup.quotientAddEquivOfEq restrict_ker)
  refine ⟨?_, ⟨e⟩, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective L y
    exact ⟨periods x, addition_periods x⟩
  · intro d
    rw [Nat.card_congr e.toEquiv, AddSubgroup.index_eq_card]
