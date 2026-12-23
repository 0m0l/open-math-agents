import OMAReductions.R_arxiv_2608_04760_R1

namespace H1Proof

lemma reflect_lt (l x a : ℕ) (hx : x < l) (ha : a < l) :
    (if a ≤ x then x - a else l + x - a) < l := by
  split_ifs <;> omega

lemma reflect_injective (l x a b : ℕ) (_hx : x < l) (ha : a < l)
    (hb : b < l)
    (h : (if a ≤ x then x - a else l + x - a) =
      (if b ≤ x then x - b else l + x - b)) : a = b := by
  split_ifs at h <;> omega

lemma reflect_fixed (l x a : ℕ) (ha : a < l)
    (h : (if a ≤ x then x - a else l + x - a) = a) :
    a ∈ ({x / 2, (l + x) / 2} : Finset ℕ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  split_ifs at h with hax
  · left
    omega
  · right
    omega

lemma missing_pair_bound (A : Finset ℕ) (l x : ℕ) (hl : l ∈ A)
    (hA : ∀ a ∈ A, a ≤ l) (hx : 0 < x) (hxl : x < l)
    (hxS : x ∉ OMA.S_arxiv_2608_04760.restrictedSumset A)
    (hlxS : l + x ∉ OMA.S_arxiv_2608_04760.restrictedSumset A) :
    2 * A.card ≤ l + 4 := by
  classical
  let B := A.erase l
  let f := fun a : ℕ => if a ≤ x then x - a else l + x - a
  have hB : ∀ a ∈ B, a < l := by
    intro a ha
    have haA := Finset.mem_of_mem_erase ha
    have hal := Finset.ne_of_mem_erase ha
    have hle := hA a haA
    omega
  have hf : (B.image f).card = B.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    exact reflect_injective l x a b hxl (hB a ha) (hB b hb) hab
  have hu : B ∪ B.image f ⊆ Finset.range l := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact Finset.mem_range.mpr (hB a ha)
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_range.mpr (reflect_lt l x b hxl (hB b hb))
  have hi : B ∩ B.image f ⊆ ({x / 2, (l + x) / 2} : Finset ℕ) := by
    intro a ha
    obtain ⟨haB, haF⟩ := Finset.mem_inter.mp ha
    obtain ⟨b, hbB, hba⟩ := Finset.mem_image.mp haF
    have haA : a ∈ A := Finset.mem_of_mem_erase haB
    have hbA : b ∈ A := Finset.mem_of_mem_erase hbB
    have hbl := hB b hbB
    change (if b ≤ x then x - b else l + x - b) = a at hba
    have hab : a = b := by
      by_contra hab
      have hs := OMA.R_arxiv_2608_04760_R1.add_mem_restrictedSumset haA hbA hab
      by_cases hbx : b ≤ x
      · rw [if_pos hbx] at hba
        have he : a + b = x := by omega
        exact hxS (he ▸ hs)
      · rw [if_neg hbx] at hba
        have he : a + b = l + x := by omega
        exact hlxS (he ▸ hs)
    apply reflect_fixed l x a (hB a haB)
    simpa only [← hab] using hba
  have huc : (B ∪ B.image f).card ≤ l := by
    simpa only [Finset.card_range] using Finset.card_le_card hu
  have hic : (B ∩ B.image f).card ≤ 2 := by
    have htwo : ({x / 2, (l + x) / 2} : Finset ℕ).card ≤ 2 := by
      simpa only [Finset.card_singleton] using
        Finset.card_insert_le (x / 2) ({(l + x) / 2} : Finset ℕ)
    exact (Finset.card_le_card hi).trans htwo
  have hc := Finset.card_union_add_card_inter B (B.image f)
  have hbc : B.card = A.card - 1 := Finset.card_erase_of_mem hl
  rw [hf, hbc] at hc
  omega

lemma sumset_subset (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    OMA.S_arxiv_2608_04760.restrictedSumset A ⊆ Finset.Icc 1 (2 * l - 1) := by
  intro s hs
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨habA, hne⟩ := Finset.mem_filter.mp hab
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp habA
  have hal := hA a ha
  have hbl := hA b hb
  apply Finset.mem_Icc.mpr
  change a ≠ b at hne
  change 1 ≤ a + b ∧ a + b ≤ 2 * l - 1
  omega

lemma missing_info (A : Finset ℕ) (l s : ℕ) (hlpos : 0 < l)
    (h0 : 0 ∈ A) (hl : l ∈ A)
    (hs : s ∈ Finset.Icc 1 (2 * l - 1))
    (hsS : s ∉ OMA.S_arxiv_2608_04760.restrictedSumset A) :
    0 < (if s < l then s else s - l) ∧
      (if s < l then s else s - l) < l ∧
      (if s < l then s else s - l) ∉ A := by
  have hbounds := Finset.mem_Icc.mp hs
  have hsl : s ≠ l := by
    intro he
    have hmem := OMA.R_arxiv_2608_04760_R1.add_mem_restrictedSumset h0 hl
      (Nat.ne_of_lt hlpos)
    apply hsS
    simpa only [Nat.zero_add, he] using hmem
  by_cases h : s < l
  · simp only [if_pos h]
    refine ⟨by omega, h, ?_⟩
    intro hsA
    have hmem := OMA.R_arxiv_2608_04760_R1.add_mem_restrictedSumset h0 hsA
      (by omega : 0 ≠ s)
    exact hsS (by simpa only [Nat.zero_add] using hmem)
  · simp only [if_neg h]
    have hls : l < s := by omega
    have hdiff : s - l < l := by omega
    refine ⟨by omega, hdiff, ?_⟩
    intro hsA
    have hmem := OMA.R_arxiv_2608_04760_R1.add_mem_restrictedSumset hl hsA
      (Nat.ne_of_gt hdiff)
    have he : l + (s - l) = s := by omega
    exact hsS (he ▸ hmem)

lemma missing_injective (A : Finset ℕ) (l : ℕ) (hl : l ∈ A)
    (hA : ∀ a ∈ A, a ≤ l) (hdense : l + 5 ≤ 2 * A.card) :
    Set.InjOn (fun s : ℕ => if s < l then s else s - l)
      ↑(Finset.Icc 1 (2 * l - 1) \ OMA.S_arxiv_2608_04760.restrictedSumset A) := by
  intro s hs t ht he
  obtain ⟨hsI, hsS⟩ := Finset.mem_sdiff.mp hs
  obtain ⟨htI, htS⟩ := Finset.mem_sdiff.mp ht
  have hsbound := Finset.mem_Icc.mp hsI
  have htbound := Finset.mem_Icc.mp htI
  have hpair : ∀ x : ℕ, 0 < x → x < l →
      x ∉ OMA.S_arxiv_2608_04760.restrictedSumset A →
      l + x ∉ OMA.S_arxiv_2608_04760.restrictedSumset A → False := by
    intro x hx hxl hxS hlxS
    have hb := missing_pair_bound A l x hl hA hx hxl hxS hlxS
    omega
  by_cases hsl : s < l
  · by_cases htl : t < l
    · simpa only [if_pos hsl, if_pos htl] using he
    · simp only [if_pos hsl, if_neg htl] at he
      have ht : l + s = t := by omega
      exact False.elim (hpair s (by omega) hsl hsS (by rwa [ht]))
  · by_cases htl : t < l
    · simp only [if_neg hsl, if_pos htl] at he
      have hs : l + t = s := by omega
      exact False.elim (hpair t (by omega) htl htS (by rwa [hs]))
    · simp only [if_neg hsl, if_neg htl] at he
      omega

lemma dense_bound (A : Finset ℕ) (l : ℕ) (hlpos : 0 < l)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hA : ∀ a ∈ A, a ≤ l)
    (hdense : l + 5 ≤ 2 * A.card) :
    l + A.card - 2 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card := by
  classical
  let S := OMA.S_arxiv_2608_04760.restrictedSumset A
  let M := Finset.Icc 1 (2 * l - 1) \ S
  let H := Finset.range (l + 1) \ A
  have hM : M.card ≤ H.card := by
    apply Finset.card_le_card_of_injOn (fun s : ℕ => if s < l then s else s - l)
    · intro s hs
      obtain ⟨hsI, hsS⟩ := Finset.mem_sdiff.mp hs
      have hi := missing_info A l s hlpos h0 hl hsI hsS
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_range.mpr (hi.2.1.trans (Nat.lt_succ_self l)), hi.2.2⟩
    · exact missing_injective A l hl hA hdense
  have hsubA : A ⊆ Finset.range (l + 1) := by
    intro a ha
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hA a ha))
  have hholes := Finset.card_sdiff_add_card_eq_card hsubA
  change H.card + A.card = (Finset.range (l + 1)).card at hholes
  rw [Finset.card_range] at hholes
  have hsums := Finset.card_sdiff_add_card_eq_card (sumset_subset A l hA)
  change M.card + S.card = (Finset.Icc 1 (2 * l - 1)).card at hsums
  rw [Nat.card_Icc] at hsums
  change l + A.card - 2 ≤ S.card
  omega

end H1Proof

theorem OMA.solution : OMA.R_arxiv_2608_04760_R1.H1 := by
  intro A l hk hkl h0 hl hA _hg hdense
  exact H1Proof.dense_bound A l (by omega) h0 hl hA hdense
