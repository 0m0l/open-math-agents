import OMAStatements.S_mo_353740

open OMA.S_mo_353740

private def classAnnihilator {R : Type*} [CommRing R] (I : Ideal R) (a : R) : Ideal R :=
  (⊥ : Submodule R (R ⧸ I)).colon {Ideal.Quotient.mk I a}

private theorem mem_classAnnihilator {R : Type*} [CommRing R] {I : Ideal R} {a r : R} :
    r ∈ classAnnihilator I a ↔ r * a ∈ I := by
  rw [classAnnihilator, Submodule.mem_colon_singleton, Submodule.mem_bot]
  change Ideal.Quotient.mk I (r * a) = 0 ↔ r * a ∈ I
  exact Ideal.Quotient.eq_zero_iff_mem

private theorem associated_quotient {R : Type*} [CommRing R] (I P : Ideal R) :
    P ∈ associatedPrimes R (R ⧸ I) ↔
      P.IsPrime ∧ ∃ a : R, P = (classAnnihilator I a).radical := by
  rw [AssociatedPrimes.mem_iff]
  change (⊥ : Submodule R (R ⧸ I)).IsAssociatedPrime P ↔ _
  rw [Submodule.isAssociatedPrime_def]
  constructor
  · rintro ⟨hp, x, hx⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨hp, a, hx⟩
  · rintro ⟨hp, a, ha⟩
    exact ⟨hp, Ideal.Quotient.mk I a, ha⟩

private theorem union_associated {R : Type*} [CommRing R] {J K m : Ideal R}
    (hJ : J.IsPrime) (hm : m.IsMaximal) (hle : J < m) (hK : K.radical = m)
    (hred : (J ⊓ K).radical = J) (P : Ideal R) :
    P ∈ associatedPrimes R (R ⧸ (J ⊓ K)) ↔ P = J ∨ (P = m ∧ ¬ J ≤ K) := by
  rw [associated_quotient]
  constructor
  · rintro ⟨hp, a, ha⟩
    have bottom_le_ann : J ⊓ K ≤ classAnnihilator (J ⊓ K) a := by
      intro r hr
      exact mem_classAnnihilator.mpr ((J ⊓ K).mul_mem_right a hr)
    have J_le_P : J ≤ P := by
      calc
        J = (J ⊓ K).radical := hred.symm
        _ ≤ (classAnnihilator (J ⊓ K) a).radical := Ideal.radical_mono bottom_le_ann
        _ = P := ha.symm
    by_cases hj : a ∈ J
    · have kle : K ≤ classAnnihilator (J ⊓ K) a := by
        intro r hr
        exact mem_classAnnihilator.mpr ⟨J.mul_mem_left r hj, K.mul_mem_right a hr⟩
      have mle : m ≤ P := by
        rw [← hK, ha]
        exact Ideal.radical_mono kle
      refine Or.inr ⟨(hm.eq_of_le hp.ne_top mle).symm, ?_⟩
      intro hJK
      have hone : (1 : R) ∈ classAnnihilator (J ⊓ K) a := by
        apply mem_classAnnihilator.mpr
        rw [one_mul]
        exact ⟨hj, hJK hj⟩
      have honeP : (1 : R) ∈ P := by
        rw [ha]
        exact Ideal.le_radical hone
      exact hp.ne_top ((Ideal.eq_top_iff_one P).mpr honeP)
    · have ann_le_J : classAnnihilator (J ⊓ K) a ≤ J := by
        intro r hr
        exact (hJ.mem_or_mem (mem_classAnnihilator.mp hr).1).resolve_right hj
      have P_le_J : P ≤ J := by
        rw [ha]
        exact hJ.radical_le_iff.mpr ann_le_J
      exact Or.inl (le_antisymm P_le_J J_le_P)
  · rintro (hPJ | ⟨hPm, hnot⟩)
    · subst P
      have hnot : ¬ K ≤ J := by
        intro hkj
        apply hle.not_ge
        rw [← hK]
        exact hJ.radical_le_iff.mpr hkj
      obtain ⟨a, hak, haj⟩ : ∃ a : R, a ∈ K ∧ a ∉ J := by
        simpa only [SetLike.not_le_iff_exists] using hnot
      refine ⟨hJ, a, ?_⟩
      have hann : classAnnihilator (J ⊓ K) a = J := by
        ext r
        constructor
        · intro hr
          exact (hJ.mem_or_mem (mem_classAnnihilator.mp hr).1).resolve_right haj
        · intro hr
          exact mem_classAnnihilator.mpr ⟨J.mul_mem_right a hr, K.mul_mem_left r hak⟩
      rw [hann, hJ.isRadical.radical]
    · subst P
      obtain ⟨a, haj, hak⟩ : ∃ a : R, a ∈ J ∧ a ∉ K := by
        simpa only [SetLike.not_le_iff_exists] using hnot
      refine ⟨hm.isPrime, a, ?_⟩
      have kle : K ≤ classAnnihilator (J ⊓ K) a := by
        intro r hr
        exact mem_classAnnihilator.mpr ⟨J.mul_mem_left r haj, K.mul_mem_right a hr⟩
      have hmle : m ≤ (classAnnihilator (J ⊓ K) a).radical := hK ▸ Ideal.radical_mono kle
      refine hm.eq_of_le (fun htop => hak ?_) hmle
      have hone : (1 : R) ∈ classAnnihilator (J ⊓ K) a := by
        rw [Ideal.radical_eq_top.mp htop]
        trivial
      have ha_mem : (1 : R) * a ∈ J ⊓ K := mem_classAnnihilator.mp hone
      rw [one_mul] at ha_mem
      exact (show a ∈ J ∧ a ∈ K from ha_mem).2

private theorem restrict_injective {R : Type*} [CommRing R] (J K : Ideal R) :
    Function.Injective (restrictPair J K) := by
  intro a b h
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hleft := congrArg Prod.fst h
  have hright := congrArg Prod.snd h
  simp only [restrictPair, Ideal.Quotient.factor_mk] at hleft hright
  exact Ideal.Quotient.eq.mpr ⟨Ideal.Quotient.eq.mp hleft, Ideal.Quotient.eq.mp hright⟩

private theorem restrict_range {R : Type*} [CommRing R] (J K : Ideal R)
    (a : R ⧸ J) (b : R ⧸ K) :
    Ideal.Quotient.factor (le_sup_left : J ≤ J ⊔ K) a =
      Ideal.Quotient.factor (le_sup_right : K ≤ J ⊔ K) b ↔
    (a, b) ∈ Set.range (restrictPair J K) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  simp only [Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
  constructor
  · intro hab
    obtain ⟨j, hj, k, hk, hjk⟩ := Submodule.mem_sup.mp hab
    refine ⟨Ideal.Quotient.mk (J ⊓ K) (a - j), ?_⟩
    apply Prod.ext
    · simp only [restrictPair, Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
      convert J.neg_mem hj using 1
      ring
    · simp only [restrictPair, Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
      convert hk using 1
      linear_combination -hjk
  · rintro ⟨c, hc⟩
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    have hleft := congrArg Prod.fst hc
    have hright := congrArg Prod.snd hc
    simp only [restrictPair, Ideal.Quotient.factor_mk, Ideal.Quotient.eq] at hleft hright
    exact Submodule.mem_sup.mpr ⟨-(c - a), J.neg_mem hleft, c - b, hright, by ring⟩

theorem OMA.solution : type_of% @OMA.S_mo_353740.main := by
  intro R _ _ J K m hJ hm hlt hK
  have hred : (J ⊓ K).radical = J := by
    rw [Ideal.radical_inf, hJ.isRadical.radical, hK, inf_eq_left.mpr hlt.le]
  refine ⟨hred, union_associated hJ hm hlt hK hred, ?_, restrict_injective J K, restrict_range J K⟩
  intro hsup hnonreduced
  apply (union_associated hJ hm hlt hK hred m).mpr
  refine Or.inr ⟨rfl, fun hJK => hnonreduced.ne ?_⟩
  simpa [sup_eq_right.mpr hJK] using hsup
