import OMAStatements.S_mo_406968

open Cardinal OMA.S_mo_406968

theorem OMA.solution : type_of% @OMA.S_mo_406968.main := by
  classical
  constructor
  · intro κ hκ L _ hsize hchain hanti
    by_contra! hlarge
    obtain ⟨f⟩ := (Cardinal.le_def _ _).mp ((mk_ord_toType κ).le.trans hlarge)
    let color := fun i j : κ.ord.ToType => decide (f i ≤ f j ∨ f j ≤ f i)
    obtain ⟨H, hH, b, hb⟩ := hκ.2 color
    have hcomp (i j : κ.ord.ToType) (hi : i ∈ H) (hj : j ∈ H) (hne : i ≠ j) :
        (f i ≤ f j ∨ f j ≤ f i) ↔ b = true := by
      rcases lt_or_gt_of_ne hne with hij | hji
      · rw [← hb i hi j hj hij]
        simp [color]
      · rw [← hb j hj i hi hji]
        simp [color, or_comm]
    have hcard : #(f '' H) = κ := (mk_image_eq_of_injOn _ _ f.injective.injOn).trans hH
    cases b
    · have hA : IsAntichain (· ≤ ·) (f '' H) := by
        rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hne hij
        exact Bool.noConfusion ((hcomp i j hi hj (mt (congrArg f) hne)).mp (Or.inl hij))
      exact (hanti _ hA).ne hcard
    · have hC : IsChain (· ≤ ·) (f '' H) := by
        rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hne
        exact (hcomp i j hi hj (mt (congrArg f) hne)).mpr rfl
      exact (hchain _ hC).ne hcard
  · intro κ hκ
    let : Infinite κ.ord.ToType := aleph0_le_mk_iff.mp
      ((mk_ord_toType κ).ge.trans' hκ.aleph0_lt.le)
    refine ⟨Finset κ.ord.ToType, inferInstance, (mk_finset_of_infinite _).trans (mk_ord_toType κ), ?_⟩
    intro C hC
    have hinj : Function.Injective (fun s : C => s.val.card) := by
      intro s t h
      have hcard : s.val.card = t.val.card := h
      apply Subtype.ext
      by_contra hne
      rcases hC s.property t.property hne with hst | hts
      · exact hne (Finset.eq_of_subset_of_card_le hst hcard.ge)
      · exact hne (Finset.eq_of_subset_of_card_le hts hcard.le).symm
    exact (mk_le_aleph0_iff.mpr hinj.countable).trans_lt hκ.aleph0_lt
