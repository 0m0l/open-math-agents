import FormalConjectures.Wikipedia.DedekindNumber

/-! Simplified proof of Kisielewicz formula for Dedekind numbers. -/

namespace OMA.Dedekind

open Finset Classical

private lemma tS (T : Finset ℕ) (m : ℕ) : (∑ i ∈ T, 2 ^ i).testBit m = true ↔ m ∈ T := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, toFinset_bitIndices_sum_two_pow]

private def c {n : ℕ} (s : Finset (Fin n)) : ℕ := ∑ i ∈ s.map Fin.valEmbedding, 2 ^ i

private lemma c_lt {n : ℕ} (s : Finset (Fin n)) : c s < 2 ^ n :=
  Nat.geomSum_lt le_rfl fun _ hk => by obtain ⟨x, _, rfl⟩ := mem_map.1 hk; exact x.2

private lemma c_inj {n : ℕ} : Function.Injective (c (n := n)) :=
  (geomSum_injective (by decide : 2 ≤ 2)).comp (map_injective Fin.valEmbedding)

private lemma c_sub {n : ℕ} (s t : Finset (Fin n)) :
    (∀ m, (c s).testBit m = true → (c t).testBit m = true) ↔ s ⊆ t := by
  rw [c, c]; simp_rw [tS]
  exact ⟨fun h => map_subset_map.1 fun m hm => h m hm, fun h m hm => map_subset_map.2 h hm⟩

private def phi {n : ℕ} (A : Finset (Finset (Fin n))) : ℕ := ∑ i ∈ A.image c, 2 ^ i

private lemma phi_lt {n : ℕ} (A : Finset (Finset (Fin n))) : phi A < 2 ^ (2 ^ n) :=
  Nat.geomSum_lt le_rfl fun _ hk => by obtain ⟨s, _, rfl⟩ := mem_image.1 hk; exact c_lt s

private def good (n k : ℕ) : Prop :=
  ∀ j ∈ Icc 1 (2 ^ n), ∀ i ∈ range j,
    ¬ (k.testBit i = true ∧ k.testBit j = true ∧ ∀ m, i.testBit m = true → j.testBit m = true)

private lemma good_iff {n : ℕ} (A : Finset (Finset (Fin n))) :
    good n (phi A) ↔ DedekindNumber.IsSperner A := by
  constructor
  · intro hg s hs t ht hne hst
    have hlt : c s < c t := lt_of_le_of_ne
      (sum_le_sum_of_subset (map_subset_map.2 hst)) (c_inj.ne hne)
    exact hg (c t) (mem_Icc.2 ⟨by omega, (c_lt t).le⟩) (c s) (mem_range.2 hlt)
      ⟨(tS _ _).2 (mem_image.2 ⟨s, hs, rfl⟩),
       (tS _ _).2 (mem_image.2 ⟨t, ht, rfl⟩), (c_sub s t).2 hst⟩
  · rintro hA j _ i hi ⟨h1, h2, h3⟩
    obtain ⟨s, hs, rfl⟩ := mem_image.1 ((tS _ _).1 h1)
    obtain ⟨t, ht, rfl⟩ := mem_image.1 ((tS _ _).1 h2)
    exact hA hs ht (by rintro rfl; simp at hi) ((c_sub s t).1 h3)

private lemma card_eq (n : ℕ) :
    (univ.filter (fun A : Finset (Finset (Fin n)) => DedekindNumber.IsSperner A)).card =
      ((range (2 ^ (2 ^ n))).filter (good n)).card := by
  have c_surj : ∀ {i}, i < 2 ^ n → ∃ s : Finset (Fin n), c s = i := fun {i} hi =>
    have h : Function.Bijective (fun s : Finset (Fin n) => (⟨c s, c_lt s⟩ : Fin (2 ^ n))) :=
      (Fintype.bijective_iff_injective_and_card _).2
        ⟨fun _ _ h => c_inj (congrArg Fin.val h), by simp⟩
    (h.2 ⟨i, hi⟩).imp fun _ hs => congrArg Fin.val hs
  refine card_bij (fun A _ => phi A)
    (fun A hA => mem_filter.2 ⟨mem_range.2 (phi_lt A), (good_iff A).2 (mem_filter.1 hA).2⟩)
    (fun A _ B _ h => image_injective c_inj (geomSum_injective (by decide : 2 ≤ 2) h))
    fun k hk => ?_
  obtain ⟨hk1, hk2⟩ := mem_filter.1 hk
  rw [mem_range] at hk1
  have hphi : phi (univ.filter (fun s : Finset (Fin n) => k.testBit (c s) = true)) = k := by
    apply Nat.eq_of_testBit_eq
    intro m
    by_cases hm : m < 2 ^ n
    · obtain ⟨s, rfl⟩ := c_surj hm
      rw [Bool.eq_iff_iff, phi, tS, mem_image]
      exact ⟨fun ⟨s', hs', he⟩ => c_inj he ▸ (mem_filter.1 hs').2,
        fun h => ⟨s, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩⟩
    · have hp : 2 ^ (2 ^ n) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (not_lt.1 hm)
      rw [Nat.testBit_lt_two_pow (hk1.trans_le hp), Nat.testBit_lt_two_pow ((phi_lt _).trans_le hp)]
  exact ⟨_, mem_filter.2 ⟨mem_univ _, (good_iff _).1 (by rwa [hphi])⟩, hphi⟩

private lemma key (n k : ℕ) :
    (∏ j ∈ Icc 1 (2 ^ n), ∏ i ∈ range j,
      (1 - (k.testBit i).toNat * (k.testBit j).toNat * ∏ m ∈ range (i.log2 + 1),
        (1 - (i.testBit m).toNat + (i.testBit m).toNat * (j.testBit m).toNat))) =
    if good n k then 1 else 0 := by
  have hP (i j : ℕ) : (∏ m ∈ range (i.log2 + 1),
      (1 - (i.testBit m).toNat + (i.testBit m).toNat * (j.testBit m).toNat)) =
      if (∀ m, i.testBit m = true → j.testBit m = true) then 1 else 0 := by
    split_ifs with h
    · exact prod_eq_one fun m _ => by
        have := h m; cases hi : i.testBit m <;> cases hj : j.testBit m <;> simp_all
    · push Not at h; obtain ⟨m, h1, h2⟩ := h
      refine prod_eq_zero (i := m) (mem_range.2 ?_) (by simp [h1, h2])
      by_contra hc
      rw [Nat.testBit_lt_two_pow (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hc)))] at h1
      simp at h1
  simp_rw [hP]
  by_cases h : good n k
  · rw [if_pos h]
    refine prod_eq_one fun j hj => prod_eq_one fun i hi => ?_
    have := h j hj i hi
    split_ifs <;> cases hb1 : k.testBit i <;> cases hb2 : k.testBit j <;> simp_all
  · rw [if_neg h]
    unfold good at h; push Not at h; obtain ⟨j, hj, i, hi, hc⟩ := h
    exact prod_eq_zero hj (prod_eq_zero hi (by simp_all))

end OMA.Dedekind

theorem OMA.solution : type_of% @DedekindNumber.M_eq_kisielewiczFormula := by
  rw [DedekindNumber.M_eq_M']
  funext n
  unfold DedekindNumber.M' DedekindNumber.kisielewiczFormula
  rw [Fintype.card_subtype, Finset.sum_congr rfl (fun k _ => OMA.Dedekind.key n k)]
  classical
  rw [Finset.sum_boole, Nat.cast_id]
  convert OMA.Dedekind.card_eq n using 2
