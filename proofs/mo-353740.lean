import OMAStatements.S_mo_353740

open OMA.S_mo_353740

theorem OMA.solution : type_of% @OMA.S_mo_353740.main := by
  classical
  intro R _ _ J K m hJ hm hlt hK
  have hr : (J ⊓ K).radical = J := by
    rw [Ideal.radical_inf, hJ.radical, hK, inf_eq_left.mpr hlt.le]
  have hmem (x r : R) :
      r ∈ (⊥ : Submodule R (R ⧸ (J ⊓ K))).colon {Ideal.Quotient.mk (J ⊓ K) x} ↔
        r * x ∈ J ⊓ K := by
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  have hasJ : J ∈ associatedPrimes R (R ⧸ (J ⊓ K)) := by
    have hn : ¬ K ≤ J := by
      intro h
      have hh := Ideal.radical_mono h
      rw [hK, hJ.radical] at hh
      exact hlt.not_ge hh
    obtain ⟨x, hxK, hxJ⟩ := SetLike.not_le_iff_exists.mp hn
    apply isAssociatedPrime_iff.mpr
    refine ⟨hJ, Ideal.Quotient.mk _ x, ?_⟩
    ext r
    rw [hmem]
    constructor
    · intro hr
      exact ⟨J.mul_mem_right x hr, K.mul_mem_left r hxK⟩
    · intro h
      exact (hJ.mem_or_mem h.1).resolve_right hxJ
  have hasm (h : ¬ J ≤ K) : m ∈ associatedPrimes R (R ⧸ (J ⊓ K)) := by
    obtain ⟨x, hxJ, hxK⟩ := SetLike.not_le_iff_exists.mp h
    let C : Ideal R := (⊥ : Submodule R (R ⧸ (J ⊓ K))).colon {Ideal.Quotient.mk _ x}
    have hKC : K ≤ C := fun r hr => (hmem x r).mpr ⟨J.mul_mem_left r hxJ, K.mul_mem_right x hr⟩
    have hproper : C ≠ ⊤ := by
      intro he
      have h1 : (1 : R) ∈ C := by rw [he]; exact Submodule.mem_top
      have hh := (hmem x 1).mp h1
      rw [one_mul] at hh
      exact hxK hh.2
    have he : m = C.radical := hm.eq_of_le (fun he => hproper (Ideal.radical_eq_top.mp he))
      (hK ▸ Ideal.radical_mono hKC)
    exact ⟨hm.isPrime, Ideal.Quotient.mk _ x, he⟩
  refine ⟨hr, ?_, ?_, ?_, ?_⟩
  · intro P
    constructor
    · intro hP
      obtain ⟨hp, x, he⟩ := isAssociatedPrime_iff.mp hP
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      let C : Ideal R := (⊥ : Submodule R (R ⧸ (J ⊓ K))).colon {Ideal.Quotient.mk _ x}
      have hPC : P = C := he
      have hIC : J ⊓ K ≤ C := fun r h => (hmem x r).mpr
        ⟨J.mul_mem_right x h.1, K.mul_mem_right x h.2⟩
      have hJP : J ≤ P := by
        have h := Ideal.radical_mono hIC
        rw [hr, ← hPC, hp.radical] at h
        exact h
      by_cases hx : x ∈ J
      · have hKC : K ≤ C := fun r hr => (hmem x r).mpr
          ⟨J.mul_mem_left r hx, K.mul_mem_right x hr⟩
        have hmP : m ≤ P := by
          have h := Ideal.radical_mono hKC
          rw [hK, ← hPC, hp.radical] at h
          exact h
        right
        refine ⟨(hm.eq_of_le hp.ne_top hmP).symm, ?_⟩
        intro hJK
        have h1 : (1 : R) ∈ C := (hmem x 1).mpr (by simpa using And.intro hx (hJK hx))
        apply hp.ne_top
        rw [hPC, Ideal.eq_top_iff_one]
        exact h1
      · left
        refine le_antisymm (fun r h => ?_) hJP
        have hC : r ∈ C := by rw [← hPC]; exact h
        exact (hJ.mem_or_mem ((hmem x r).mp hC).1).resolve_right hx
    · rintro (rfl | ⟨rfl, h⟩)
      · exact hasJ
      · exact hasm h
  · intro hsup hltK
    apply hasm
    intro h
    have he := sup_eq_right.mpr h
    rw [hsup] at he
    exact hltK.ne he.symm
  · intro a b hab
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    simp only [restrictPair, Ideal.Quotient.factor_mk] at h1 h2
    exact Ideal.Quotient.eq.mpr ⟨Ideal.Quotient.eq.mp h1, Ideal.Quotient.eq.mp h2⟩
  · intro a b
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    simp only [Ideal.Quotient.factor_mk]
    constructor
    · intro h
      obtain ⟨j, hj, k, hk, he⟩ := Submodule.mem_sup.mp (Ideal.Quotient.eq.mp h)
      refine ⟨Ideal.Quotient.mk _ (x - j), ?_⟩
      apply Prod.ext
      · change Ideal.Quotient.factor _ (Ideal.Quotient.mk _ (x - j)) = _
        rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
        convert J.neg_mem hj using 1 <;> ring
      · change Ideal.Quotient.factor _ (Ideal.Quotient.mk _ (x - j)) = _
        rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
        convert K.neg_mem (K.neg_mem hk) using 1 <;> linear_combination -he
    · rintro ⟨c, hc⟩
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective c
      have h1 := congrArg Prod.fst hc
      have h2 := congrArg Prod.snd hc
      simp only [restrictPair, Ideal.Quotient.factor_mk] at h1 h2
      apply Ideal.Quotient.eq.mpr
      refine Submodule.mem_sup.mpr ⟨-(z - x), J.neg_mem (Ideal.Quotient.eq.mp h1),
        z - y, Ideal.Quotient.eq.mp h2, ?_⟩
      ring
