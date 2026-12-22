import OMAStatements.S_mo_206908

open OMA.S_mo_206908

private lemma ec (T : excludedTriples) : T.val.card = 3 := (by decide +kernel : ∀ U : excludedTriples, U.val.card = 3) T
private lemma ei (T U : excludedTriples) (h : T ≠ U) : (T.val ∩ U.val).card ≤ 1 :=
  (by decide +kernel : ∀ A B : excludedTriples, A ≠ B → (A.val ∩ B.val).card ≤ 1) T U h

private def idp (I : Finset (Fin 13)) : Prop := I.card ≤ 3 ∧ ∀ T ∈ excludedTriples, ¬T ⊆ I

private lemma isb {I J : Finset (Fin 13)} (hJ : idp J) (hIJ : I ⊆ J) : idp I :=
  ⟨(Finset.card_le_card hIJ).trans hJ.1, fun T hT hTI => hJ.2 T hT (hTI.trans hIJ)⟩

private lemma ism {I : Finset (Fin 13)} (hI : I.card < 3) : idp I :=
  ⟨hI.le, fun T hT hTI => (not_le_of_gt hI) ((ec ⟨T, hT⟩).symm ▸ Finset.card_le_card hTI)⟩

private lemma itr {I : Finset (Fin 13)} (hI : I.card = 3) : idp I ↔ I ∉ excludedTriples :=
  ⟨fun h hm => h.2 I hm (Finset.Subset.refl _), fun h => ⟨hI.le, fun T hT hTI => h (Finset.eq_of_subset_of_card_le hTI (hI.trans (ec ⟨T, hT⟩).symm).le ▸ hT)⟩⟩

private lemma iaug {I J : Finset (Fin 13)} (_ : idp I) (hJ : idp J) (hc : I.card < J.card) :
    ∃ e ∈ J, e ∉ I ∧ idp (insert e I) := by
  obtain ⟨a, haJ, haI⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  by_cases hIJ : I ⊆ J
  · exact ⟨a, haJ, haI, isb hJ (Finset.insert_subset haJ hIJ)⟩
  by_cases hs : I.card < 2
  · exact ⟨a, haJ, haI, ism (by rw [Finset.card_insert_of_notMem haI]; omega)⟩
  have := hJ.1; have hI2 : I.card = 2 := by omega
  have hi : (I ∩ J).card < I.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,
    fun he => hIJ (he ▸ Finset.inter_subset_right)⟩)
  have hd : 1 < (J \ I).card := by have h := Finset.card_sdiff_add_card_inter J I; rw [Finset.inter_comm] at h; omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hd
  obtain ⟨hxJ, hxI⟩ := Finset.mem_sdiff.mp hx; obtain ⟨hyJ, hyI⟩ := Finset.mem_sdiff.mp hy
  have ip : idp (insert x I) ∨ idp (insert y I) := by
    rw [itr (by rw [Finset.card_insert_of_notMem hxI, hI2]), itr (by rw [Finset.card_insert_of_notMem hyI, hI2])]
    by_contra! h
    have hne : insert x I ≠ insert y I := fun he => (Finset.mem_insert.mp (he ▸ Finset.mem_insert_self x I)).elim hxy hxI
    have hc := ei ⟨insert x I, h.1⟩ ⟨insert y I, h.2⟩ fun he => hne (congrArg Subtype.val he)
    have hle : I ⊆ insert x I ∩ insert y I := fun w hw => Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hw, Finset.mem_insert_of_mem hw⟩
    exact (by decide : ¬(2 : ℕ) ≤ 1) (hI2 ▸ (Finset.card_le_card hle).trans hc)
  exact ip.elim (fun hx' => ⟨x, hxJ, hxI, hx'⟩) fun hy' => ⟨y, hyJ, hyI, hy'⟩

theorem OMA.solution : type_of% @OMA.S_mo_206908.main := by
  let N : IndepMatroid (Fin 13) := IndepMatroid.ofFinset Set.univ idp (ism (by decide))
    (fun ⦃_ _⦄ hJ hIJ => isb hJ hIJ) (fun ⦃_ _⦄ hI hJ hc => iaug hI hJ hc) (fun ⦃_⦄ _ => Set.subset_univ _)
  let M := N.matroid
  have hI (B : Finset (Fin 13)) : M.Indep (↑B : Set (Fin 13)) ↔ idp B := IndepMatroid.matroid_indep_iff.trans (IndepMatroid.ofFinset_indep ..)
  have bt (B : Finset (Fin 13)) (hB : B.card = 3) (hm : B ∉ excludedTriples) : M.IsBase (↑B : Set (Fin 13)) :=
    ((hI B).mpr ((itr hB).mpr hm)).isBase_of_maximal fun C hC hBC => by
      obtain ⟨T, hT⟩ := C.toFinite.exists_finset_coe; subst C
      exact congrArg (fun S : Finset (Fin 13) => (S : Set (Fin 13))) (Finset.eq_of_subset_of_card_le (Finset.coe_subset.mp hBC) (hB ▸ ((hI T).mp hC).1))
  have hR : M.eRank = 3 := by
    have hB := bt {0, 1, 3} (by decide) (by decide); rw [← hB.encard_eq_eRank, Set.encard_coe_eq_coe_finsetCard]; decide
  refine ⟨M, fun B => by rw [show concurrentTriples = excludedTriples by decide +kernel]; exact hI B, rfl, hR, fun B => ⟨fun hB => ?_, fun h => bt B h.1 h.2⟩⟩
  have hc : B.card = 3 := by have h := hB.encard_eq_eRank; rw [hR, Set.encard_coe_eq_coe_finsetCard] at h; exact_mod_cast h
  exact ⟨hc, (itr hc).mp ((hI B).mp hB.indep)⟩
